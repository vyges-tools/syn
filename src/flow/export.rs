// SPDX-License-Identifier: Apache-2.0
//! The mapped netlist into a design database: a port per input and output bit, an instance per
//! library cell, a net per graph net, named after the design's names where it has one.

use std::collections::{HashMap, HashSet};

use vyges_opendb::Db;

use crate::ir::instance::{LibCell, LibDirection};
use crate::ir::{Graph, Kind, Net};

/// Each net's name from the design's names: a vector name's bit `i` is `name[from + i]`; a name on
/// an inverter's output names the inverter's input with a `*` after it; the first name a net is
/// given wins, names in instance order.
fn collect_net_names(g: &Graph) -> Vec<String> {
    let mut net_names = vec![String::new(); g.table_size() as usize];
    for id in g.instance_list() {
        let Kind::Name(nm) = &g.inst(id).kind else { continue };
        for (i, &bit) in nm.value.iter().enumerate() {
            let mut net = bit;
            if net.is_const() {
                continue;
            }
            let mut suffix = "";
            let (producer, off) = g.resolve(net);
            if let Kind::Not(a) = &g.inst(producer).kind {
                net = a[off as usize];
                if net.is_const() {
                    continue;
                }
                suffix = "*";
            }
            let slot = &mut net_names[net.id() as usize];
            if !slot.is_empty() {
                continue;
            }
            *slot = if nm.is_vector { format!("{}[{}]{suffix}", nm.name, nm.from as usize + i) } else { format!("{}{suffix}", nm.name) };
        }
    }
    net_names
}

/// The names the written netlist declares for the design: a bus once, by its name without the index
/// (`n1[2]` declares `n1`). No made-up name may be one of these, whether for a net or an instance:
/// they share one name space in Verilog. The database alone would take a net `n1` beside `n1[2]`.
fn declared_names(g: &Graph, net_names: &[String]) -> HashSet<String> {
    let ports = g.instance_list().into_iter().filter_map(|id| match &g.inst(id).kind {
        Kind::Input(name, _) | Kind::Output(name, _) => Some(name.as_str()),
        _ => None,
    });
    let base = |n: &str| n.split(['[', '*']).next().unwrap_or_default().to_string();
    net_names.iter().map(String::as_str).chain(ports).map(base).filter(|n| !n.is_empty()).collect()
}

/// The next `<letter><counter>` the design does not use itself.
fn made_up_name(letter: char, counter: &mut u32, declared: &HashSet<String>) -> String {
    loop {
        let name = format!("{letter}{counter}");
        *counter += 1;
        if !declared.contains(&name) {
            return name;
        }
    }
}

/// A port's pin names, least significant bit first ([`LibPort::bus_bit_name`](crate::ir::instance::LibPort::bus_bit_name)).
fn pin_names(port: &crate::ir::instance::LibPort) -> Vec<String> {
    let bus_bit = |j| if port.is_bus { port.bus_bit_name(j as i64) } else { None };
    (0..port.size).map(|j| bus_bit(j).unwrap_or_else(|| port.name.clone())).collect()
}

struct Export<'a> {
    db: &'a mut Db,
    net_names: Vec<String>,
    declared: HashSet<String>,
    /// Graph net id to its database net, made when first used; empty when it could not be made.
    net2db: Vec<Option<String>>,
    net_counter: u32,
    inst_counter: u32,
    inst_count: u32,
}

/// An error as the run reports it.
fn syn_error(code: u32, message: String) -> String {
    format!("[ERROR SYN-{code:04}] {message}")
}

fn odb_err(code: u32) -> impl Fn(vyges_opendb::Error) -> String {
    move |e| syn_error(code, format!("Export to ODB: {e}"))
}

/// A net that could not be made: a pin connected to it is an error, a port or a loop breaker on
/// it ends the reference's run on a signal.
/// The name of bit `i` of a port `width` bits wide.
fn port_bit(name: &str, i: usize, width: usize) -> String {
    if width > 1 {
        format!("{name}[{i}]")
    } else {
        name.to_string()
    }
}

fn require_net(net: String, what: &str) -> Result<String, String> {
    if net.is_empty() {
        return Err(syn_error(26, format!("Export to ODB: {what} on a net that could not be made")));
    }
    Ok(net)
}

impl Export<'_> {
    /// The net's database net, made on first use: named after the design's name for it, else
    /// `n<counter>`, passing over the design's own names (D11); a name already taken falls back to the next `n<counter>`, and when that is
    /// taken too the net is empty (none made) and stays so.
    fn get_or_create_net(&mut self, net: Net) -> Result<String, String> {
        let id = net.id() as usize;
        if let Some(n) = &self.net2db[id] {
            return Ok(n.clone());
        }
        if net.is_const() {
            return Err(syn_error(
                26,
                format!("Export to ODB: constant net (id={id}) used as instance pin; tie cells should have been inserted"),
            ));
        }
        let mut name = if self.net_names[id].is_empty() {
            made_up_name('n', &mut self.net_counter, &self.declared)
        } else {
            self.net_names[id].clone()
        };
        if self.db.create_net(&name).is_err() {
            name = made_up_name('n', &mut self.net_counter, &self.declared);
            if self.db.create_net(&name).is_err() {
                name.clear();
            }
        }
        self.net2db[id] = Some(name.clone());
        Ok(name)
    }

    /// Everything on net `from` moved onto `to` (instance pins, then ports), and `from` removed.
    fn merge_net(&mut self, from: &str, to: &str) -> Result<(), String> {
        for iterm in self.db.net_get_i_terms(from) {
            let (inst, pin) = iterm.split_once('/').unwrap_or((&iterm, ""));
            self.db.connect(inst, pin, to).map_err(odb_err(26))?;
        }
        for bterm in self.db.net_get_b_terms(from) {
            self.db.bterm_connect(&bterm, to).map_err(odb_err(26))?;
        }
        self.db.destroy_net(from).map_err(odb_err(26))
    }

    /// A loop breaker's output net merged into its input's: the output net's terminals move onto
    /// the input net (instance pins, then ports) and it is removed; the input net stands for both.
    fn loop_breaker(&mut self, out: &[Net], a: &[Net]) -> Result<(), String> {
        for (i, &o) in out.iter().enumerate() {
            let db_out = require_net(self.get_or_create_net(o)?, "a loop breaker")?;
            let db_in = require_net(self.get_or_create_net(a[i])?, "a loop breaker")?;
            if db_in != db_out {
                self.merge_net(&db_out, &db_in)?;
            }
            self.net2db[o.id() as usize] = Some(db_in);
        }
        Ok(())
    }

    /// A net and an input port per bit, `name[i]` when wider than one bit. An output port that only
    /// repeats an input may come first (ports are visited in the module's order); what is on its net
    /// moves onto the input's. The reference makes a second net, so that output has no driver (D9).
    fn input(&mut self, name: &str, out: &[Net]) -> Result<(), String> {
        for (i, &o) in out.iter().enumerate() {
            let port = port_bit(name, i, out.len());
            self.db.create_net(&port).map_err(odb_err(26))?;
            let before = self.net2db[o.id() as usize].replace(port.clone());
            self.db.create_bterm(&port, &port).map_err(odb_err(26))?;
            self.db.bterm_set_io_type(&port, "INPUT").map_err(odb_err(26))?;
            if let Some(old) = before.filter(|n| !n.is_empty()) {
                self.merge_net(&old, &port)?;
            }
        }
        Ok(())
    }

    /// The output half of an `inout` port, whose input half made the port: each bit must read that
    /// same bit, that is, nothing inside drives it, and the port becomes `INOUT`. ⛔ DIVERGENCE
    /// (register D12): the reference makes the port a second time and stops on the database's
    /// refusal. A bit driven from inside is refused: the frontend writes `oe ? d : 1'bz` as
    /// `oe ? d : x`, so what is left of a three-state driver here is one that always drives.
    fn inout(&mut self, name: &str, value: &[Net], input: &[Net]) -> Result<(), String> {
        for (i, &v) in value.iter().enumerate() {
            let port = port_bit(name, i, value.len());
            if input.get(i) != Some(&v) {
                return Err(syn_error(
                    26,
                    format!(
                        "Export to ODB: inout port {port} is driven from inside; three-state drivers are not \
                         modelled, put a pad cell or a black box there"
                    ),
                ));
            }
            self.db.bterm_set_io_type(&port, "INOUT").map_err(odb_err(26))?;
        }
        Ok(())
    }

    /// An output port per bit on the net it reads.
    fn output(&mut self, name: &str, value: &[Net]) -> Result<(), String> {
        for (i, &v) in value.iter().enumerate() {
            let port = port_bit(name, i, value.len());
            let net = require_net(self.get_or_create_net(v)?, "an output port")?;
            self.db.create_bterm(&net, &port).map_err(odb_err(26))?;
            self.db.bterm_set_io_type(&port, "OUTPUT").map_err(odb_err(26))?;
        }
        Ok(())
    }

    /// An instance `u<counter>` of the cell, its pins in the cell's port order (supply pins
    /// skipped), each input pin on the next input bit and each output pin on the next output bit.
    fn target(&mut self, cell: &LibCell, inputs: &[Net], out: &[Net]) -> Result<(), String> {
        let inst = made_up_name('u', &mut self.inst_counter, &self.declared);
        self.inst_count += 1;
        self.db
            .create_inst(&cell.name, &inst)
            .map_err(|_| syn_error(27, format!("Export to ODB: no dbMaster for cell '{}'", cell.name)))?;
        let (mut input_idx, mut output_idx) = (0, 0);
        for port in cell.ports.iter().filter(|p| !p.pwr_gnd) {
            let (code, bits) = match port.direction {
                LibDirection::Input => (28, inputs),
                LibDirection::Output => (29, out),
                _ => continue,
            };
            for pin in pin_names(port) {
                let idx = if code == 28 { &mut input_idx } else { &mut output_idx };
                let Some(&bit) = bits.get(*idx) else {
                    return Err(syn_error(
                        34,
                        format!(
                            "Export to ODB: output index {} exceeds output width {} for cell '{}' instance '{inst}'",
                            *idx,
                            bits.len(),
                            cell.name
                        ),
                    ));
                };
                *idx += 1;
                let net = self.get_or_create_net(bit)?;
                if net.is_empty() {
                    // ⚠️ The database's own refusal, not the exporter's.
                    return Err(format!("[ERROR ODB-0440] Attempt to connect iterm {inst}/{pin} to a null net"));
                }
                self.db.connect(&inst, &pin, &net).map_err(|_| {
                    syn_error(code, format!("Export to ODB: cannot find mterm '{pin}' on master '{}'", cell.name))
                })?;
            }
        }
        Ok(())
    }
}

/// The graph into a fresh database's chip and block (the block named after the design, `syn` when
/// unnamed): names collected, then every instance in order (ties, names and inverters skipped).
/// `db` holds the LEFs read and no chip yet. An error comes back as the line the run reports.
pub fn export_to_odb(g: &mut Graph, db: &mut Db) -> Result<(), String> {
    g.normalize();
    // ⚠️ A die is refused without a technology: that is the no-LEF case.
    db.create_chip("", "", "DIE")
        .map_err(|_| syn_error(33, "Export to ODB: no tech in database; read LEF files first".into()))?;
    let block_name = if g.name.is_empty() { "syn".to_string() } else { g.name.clone() };
    db.create_chip_block("", &block_name).map_err(odb_err(33))?;

    let net_names = collect_net_names(g);
    let mut ex = Export {
        db,
        declared: declared_names(g, &net_names),
        net_names,
        net2db: vec![None; g.table_size() as usize],
        net_counter: 0,
        inst_counter: 0,
        inst_count: 0,
    };
    let ids = g.instance_list();
    let inputs: HashMap<&str, Vec<Net>> = ids
        .iter()
        .filter_map(|&id| match &g.inst(id).kind {
            Kind::Input(name, _) => Some((name.as_str(), g.output(id).to_vec())),
            _ => None,
        })
        .collect();
    let mut inouts = Vec::new();
    for &id in &ids {
        let out = g.output(id);
        match &g.inst(id).kind {
            Kind::TieLow | Kind::TieHigh | Kind::TieX | Kind::Name(_) | Kind::Not(_) => {}
            Kind::LoopBreaker(a) => ex.loop_breaker(&out, a)?,
            Kind::Input(name, _) => ex.input(name, &out)?,
            Kind::Output(name, value) => match inputs.get(name.as_str()) {
                Some(input) => inouts.push((name, value, input)),
                None => ex.output(name, value)?,
            },
            Kind::Target(cell, inputs) => ex.target(cell, inputs, &out)?,
            k => println!("[WARNING SYN-0030] Export to ODB: skipping unexpected instance type '{}'", k.keyword()),
        }
    }
    // After the ports they share are made, whichever half came first.
    for (name, value, input) in inouts {
        ex.inout(name, value, input)?;
    }
    let ports = ex.db.bterm_names().len();
    println!(
        "[INFO SYN-0031] Export to ODB: created {} instances, {} nets, {ports} ports",
        ex.inst_count, ex.net_counter
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::instance::LibPort;

    fn port(name: &str, size: u32, bus: Option<(i64, i64)>) -> LibPort {
        LibPort {
            name: name.into(),
            direction: LibDirection::Input,
            size,
            is_bus: bus.is_some(),
            bus,
            pwr_gnd: false,
            function: None,
        }
    }

    // Rule (Verilog: a connection joins the most significant bits; a range's first index is its most
    // significant): bit j of the value is at the bus's LAST index plus j on a descending range, minus
    // j on an ascending one; a scalar pin is its name. The reference counts from the first (D8).
    #[test]
    fn bus_pins_count_from_the_last_index() {
        assert_eq!(pin_names(&port("A", 1, None)), ["A"]);
        assert_eq!(pin_names(&port("D", 3, Some((0, 2)))), ["D[2]", "D[1]", "D[0]"]);
        assert_eq!(pin_names(&port("D", 2, Some((3, 2)))), ["D[2]", "D[3]"]);
    }

    // Rule (Verilog: nets and instances share one name space, and a bus is one declaration): a
    // made-up name is none the design uses, a bus's by its name without the index. The reference
    // writes `wire n1;` beside `wire [3:0] n1;` (D11).
    #[test]
    fn made_up_names_pass_over_the_designs_own() {
        let taken: HashSet<String> = ["n1", "n2", "u0"].map(String::from).into();
        let mut c = 0;
        assert_eq!([(); 3].map(|()| made_up_name('n', &mut c, &taken)), ["n0", "n3", "n4"]);
        assert_eq!(made_up_name('u', &mut 0, &taken), "u1");

        let g = crate::ir::parse::parse("%3:2 = input \"n1\"\n%5:0 = output \"u0\" %3:2\n", None).unwrap();
        let names = ["n2[3]", "ok*", "", "n4"].map(String::from);
        let mut d: Vec<String> = declared_names(&g, &names).into_iter().collect();
        d.sort();
        assert_eq!(d, ["n1", "n2", "n4", "ok", "u0"]);
    }

    const LEF: &str = "VERSION 5.8 ;\nUNITS\n DATABASE MICRONS 1000 ;\nEND UNITS\nLAYER m1\n TYPE ROUTING ;\n DIRECTION HORIZONTAL ;\n PITCH 0.4 ;\n WIDTH 0.2 ;\nEND m1\nEND LIBRARY\n";

    // Rule (Verilog): an inout nothing inside drives is one port, read inside; one driven from inside
    // needs a three-state cell, and what is left of `oe ? d : 1'bz` in the graph is not one (D12).
    #[test]
    fn an_inout_port_is_one_port_and_never_a_plain_driver() {
        let lef = std::env::temp_dir().join(format!("vyges-syn-inout-{}.lef", std::process::id()));
        std::fs::write(&lef, LEF).unwrap();
        let run = |ir: &str| {
            let mut db = Db::new();
            db.read_lef(lef.to_str().unwrap()).unwrap();
            let mut g = crate::ir::parse::parse(ir, None).unwrap();
            export_to_odb(&mut g, &mut db).map(|()| db)
        };
        for ir in [
            "%3:2 = input \"p\"\n%5:0 = output \"p\" %3:2\n%6:0 = output \"y\" %3\n",
            "%3:0 = output \"p\" %4:2\n%4:2 = input \"p\"\n%6:0 = output \"y\" %4\n",
        ] {
            let db = run(ir).unwrap();
            let mut ports = db.bterm_names();
            ports.sort();
            assert_eq!(ports, ["p[0]", "p[1]", "y"]);
            assert_eq!(db.bterm_get_io_type("p[0]"), "INOUT");
            assert_eq!(db.bterm_get_io_type("p[1]"), "INOUT");
            assert_eq!(db.bterm_get_io_type("y"), "OUTPUT");
        }
        for ir in [
            "%3:2 = input \"p\"\n%5:1 = input \"a\"\n%6:0 = output \"p\" [ %5 %3 ]\n",
            "%3:2 = input \"p\"\n%5:0 = output \"p\" [ %3 %3+1 ]\n",
        ] {
            let e = run(ir).err().expect("driven from inside must be refused");
            assert!(e.contains("inout port p[") && e.contains("driven from inside"), "{e}");
        }
        let _ = std::fs::remove_file(lef);
    }

    // Rule (Verilog): an output assigned from an input is that input, whichever port is declared
    // first. The reference gives the output declared first a net of its own, with no driver (D9).
    #[test]
    fn an_output_declared_before_the_input_it_repeats_is_driven() {
        let lef = std::env::temp_dir().join(format!("vyges-syn-export-{}.lef", std::process::id()));
        std::fs::write(&lef, LEF).unwrap();
        let (out_first, in_first) = ("%3:0 = output \"q\" %4:2\n%4:2 = input \"a\"\n", "%3:2 = input \"a\"\n%5:0 = output \"q\" %3:2\n");
        for (first, ir) in [("output", out_first), ("input", in_first)] {
            let mut db = Db::new();
            db.read_lef(lef.to_str().unwrap()).unwrap();
            let mut g = crate::ir::parse::parse(ir, None).unwrap();
            export_to_odb(&mut g, &mut db).unwrap();
            for i in 0..2 {
                let mut t = db.net_get_b_terms(&format!("a[{i}]"));
                t.sort();
                assert_eq!(t, [format!("a[{i}]"), format!("q[{i}]")], "{first} first");
            }
            assert_eq!(db.net_names().len(), 2, "{first} first: no net left over");
        }
        let _ = std::fs::remove_file(lef);
    }
}
