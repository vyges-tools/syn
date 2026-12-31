// SPDX-License-Identifier: Apache-2.0
//! Clock gates from enables: registers that keep their value unless an enable is on get their
//! clock through one of the library's integrated clock gates, so that it stands still meanwhile.
//!
//! DIVERGENCE D11, only when asked for (`--clock-gating`): the reference flow inserts none.
//!
//! The frontend writes `if (en) q <= d;` as `q <= en ? d : q`. For each register bit the paths
//! through the choices in front of it are followed; those that end at the bit itself are the
//! hold, and the enable is on exactly where the chosen path ends anywhere else. Bits with the same
//! clock and the same enable share a gate. The gates are latch-based, for registers on the rising
//! edge: the enable may change at any time in the clock's low half without a pulse getting through.

use std::collections::BTreeMap;
use std::sync::Arc;

use crate::ir::instance::{BinOp, LibCell, LibDirection, ShiftOp};
use crate::ir::{ControlNet, Graph, Kind, Net};
use crate::library::Libraries;

/// Multiplexers followed from a register bit; what lies behind counts as a load, which is always
/// right (the register then loads its own value back).
const MAX_DEPTH: u32 = 24;

/// Select bits of one choice (a `case` over 64 values).
const MAX_SELECT: usize = 6;

/// Index bits of a written word, and mask bits that may land on one place.
const MAX_INDEX: usize = 12;
const MAX_TERMS: usize = 4;

/// What the caller asks for.
#[derive(Clone, Debug)]
pub struct Options {
    /// Fewest register bits worth a gate.
    pub min_bits: usize,
    /// The gate to use, by name, also one the libraries or `--dont-use` withhold; otherwise the
    /// smallest that is not withheld.
    pub cell: Option<String>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Count {
    pub gates: usize,
    /// Register bits behind a gate, and all of them.
    pub gated: usize,
    pub bits: usize,
}

/// The gate, with the positions of its pins among its inputs.
#[derive(Clone, Debug)]
struct Gate {
    cell: Arc<LibCell>,
    clock_in: usize,
    enable_in: usize,
    inputs: usize,
}

/// A cell as a gate for rising-edge registers: `latch_posedge` with or without test control, whose
/// inputs are the clock, the enable and at most a test pin (held off here), with one output.
fn detect_gate(cell: &Arc<LibCell>) -> Option<Gate> {
    let pins = cell.clock_gate.as_ref()?;
    if !matches!(pins.kind.as_str(), "latch_posedge" | "latch_posedge_precontrol" | "latch_posedge_postcontrol") {
        return None;
    }
    let of = |d: LibDirection| cell.ports.iter().filter(move |p| !p.pwr_gnd && p.direction == d);
    let inputs: Vec<&str> = of(LibDirection::Input).map(|p| p.name.as_str()).collect();
    if of(LibDirection::Input).any(|p| p.is_bus) || of(LibDirection::Output).count() != 1 {
        return None;
    }
    let known = |n: &str| n == pins.clock || n == pins.enable || pins.test.as_deref() == Some(n);
    if !inputs.iter().all(|n| known(n)) {
        return None;
    }
    let at = |name: &str| inputs.iter().position(|n| *n == name);
    Some(Gate { cell: cell.clone(), clock_in: at(&pins.clock)?, enable_in: at(&pins.enable)?, inputs: inputs.len() })
}

fn choose_gate(libs: &Libraries, name: Option<&str>) -> Result<Gate, String> {
    if let Some(n) = name {
        let cell = libs.find_cell(n).ok_or_else(|| format!("no cell {n} in the libraries"))?;
        return detect_gate(&cell).ok_or_else(|| format!("cell {n} is not a latch-based clock gate for rising-edge registers"));
    }
    libs.cells()
        .filter(|c| !c.dont_use)
        .filter_map(detect_gate)
        .min_by(|a, b| a.cell.area.total_cmp(&b.cell.area).then_with(|| a.cell.name.cmp(&b.cell.name)))
        .ok_or_else(|| "the libraries have no usable clock gate for rising-edge registers (name one with --clock-gate-cell)".to_string())
}

/// An enable, kept apart from the graph until its gate is decided on. Enables built alike get the
/// same id.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Expr {
    /// Always on, always off.
    On,
    Off,
    Net(Net),
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
    Mux(u32, u32, u32),
}

const OFF: u32 = 0;
const ON: u32 = 1;

struct Exprs {
    list: Vec<Expr>,
    ids: BTreeMap<Expr, u32>,
}

impl Exprs {
    fn new() -> Self {
        let mut e = Exprs { list: Vec::new(), ids: BTreeMap::new() };
        e.id(Expr::Off);
        e.id(Expr::On);
        e
    }

    fn id(&mut self, e: Expr) -> u32 {
        let next = self.list.len() as u32;
        let list = &mut self.list;
        *self.ids.entry(e).or_insert_with(|| {
            list.push(e);
            next
        })
    }

    fn not(&mut self, a: u32) -> u32 {
        match self.list[a as usize] {
            Expr::Off => ON,
            Expr::On => OFF,
            Expr::Not(b) => b,
            _ => self.id(Expr::Not(a)),
        }
    }

    fn and(&mut self, a: u32, b: u32) -> u32 {
        match (a.min(b), a.max(b)) {
            (OFF, _) => OFF,
            (ON, x) => x,
            (x, y) if x == y => x,
            (x, y) => self.id(Expr::And(x, y)),
        }
    }

    fn or(&mut self, a: u32, b: u32) -> u32 {
        match (a.min(b), a.max(b)) {
            (OFF, x) => x,
            (ON, _) => ON,
            (x, y) if x == y => x,
            (x, y) => self.id(Expr::Or(x, y)),
        }
    }

    /// `s ? one : zero`.
    fn mux(&mut self, s: u32, one: u32, zero: u32) -> u32 {
        match (one, zero) {
            (o, z) if o == z || s == ON => o,
            (_, z) if s == OFF => z,
            (ON, z) => self.or(s, z),
            (o, OFF) => self.and(s, o),
            (OFF, z) => {
                let n = self.not(s);
                self.and(n, z)
            }
            (o, ON) => {
                let n = self.not(s);
                self.or(n, o)
            }
            (o, z) => self.id(Expr::Mux(s, o, z)),
        }
    }

    /// A select net. One bit of a mask shifted left by an index, which is how the frontend writes
    /// `mem[index] <= data`, is taken as what it means: the index is this word's, and the mask bit
    /// shifted there is on. So all bits of a word have the same select, each on a net of its own.
    fn select(&mut self, g: &Graph, net: Net) -> u32 {
        let net = through_buffers(g, net);
        match net {
            Net::ZERO => return OFF,
            Net::ONE => return ON,
            _ => {}
        }
        let Some((id, off)) = g.try_resolve(net) else { return self.id(Expr::Net(net)) };
        let Kind::Shift(ShiftOp::Shl, mask, by, stride) = &g.inst(id).kind else { return self.id(Expr::Net(net)) };
        let (off, stride) = (off as usize, *stride as usize);
        if by.len() > MAX_INDEX || stride == 0 {
            return self.id(Expr::Net(net));
        }
        let words = (off / stride + 1).min(1 << by.len());
        let on: Vec<(usize, Net)> = (0..words)
            .filter_map(|v| mask.get(off - v * stride).map(|&n| (v, n)))
            .filter(|&(_, n)| n != Net::ZERO)
            .collect();
        if on.len() > MAX_TERMS {
            return self.id(Expr::Net(net));
        }
        let mut any = OFF;
        for (v, n) in on {
            let mut term = if n == Net::ONE { ON } else { self.id(Expr::Net(n)) };
            for (k, &b) in by.iter().enumerate() {
                let mut bit = match b {
                    Net::ZERO => OFF,
                    Net::ONE => ON,
                    _ => self.id(Expr::Net(b)),
                };
                if v >> k & 1 == 0 {
                    bit = self.not(bit);
                }
                term = self.and(term, bit);
            }
            any = self.or(any, term);
        }
        any
    }

    /// The expression as logic in the graph; `made` holds what was built already.
    fn emit(&self, g: &mut Graph, e: u32, made: &mut BTreeMap<u32, Net>) -> Net {
        if let Some(&n) = made.get(&e) {
            return n;
        }
        let kind = match self.list[e as usize] {
            Expr::Off => return Net::ZERO,
            Expr::On => return Net::ONE,
            Expr::Net(n) => return n,
            Expr::Not(a) => Kind::Not(vec![self.emit(g, a, made)]),
            Expr::And(a, b) => Kind::Bin(BinOp::And, vec![self.emit(g, a, made)], vec![self.emit(g, b, made)]),
            Expr::Or(a, b) => Kind::Bin(BinOp::Or, vec![self.emit(g, a, made)], vec![self.emit(g, b, made)]),
            Expr::Mux(s, a, b) => Kind::Mux(self.emit(g, s, made), vec![self.emit(g, a, made)], vec![self.emit(g, b, made)]),
        };
        let n = g.add(kind)[0];
        made.insert(e, n);
        n
    }
}

/// The net behind any buffers.
fn through_buffers(g: &Graph, mut net: Net) -> Net {
    while let Some((id, off)) = g.try_resolve(net) {
        let Kind::Buffer(a) = &g.inst(id).kind else { break };
        net = a[off as usize];
    }
    net
}

/// The choice driving `net`: its select bits, least significant first, and for each value of them
/// the net chosen. A multiplexer, or what the frontend makes of an `if` or a `case`: a right shift
/// of all the options by the select times their width.
fn choice_at(g: &Graph, net: Net) -> Option<(Vec<Net>, Vec<Net>)> {
    let (id, off) = g.try_resolve(net)?;
    match &g.inst(id).kind {
        Kind::Mux(s, one, zero) => Some((vec![*s], vec![zero[off as usize], one[off as usize]])),
        Kind::Shift(op, a, by, stride) if (1..=MAX_SELECT).contains(&by.len()) => {
            let past_the_end = match op {
                ShiftOp::UShr => Net::ZERO,
                ShiftOp::XShr => Net::UNDEF,
                ShiftOp::Shl | ShiftOp::SShr => return None,
            };
            let slot = |v: usize| a.get(off as usize + v * *stride as usize).copied().unwrap_or(past_the_end);
            Some((by.clone(), (0..1 << by.len()).map(slot).collect()))
        }
        _ => None,
    }
}

/// Where the value `net` has is not the register bit `held` itself. `seen` holds the answers for
/// this bit.
fn enable_of(g: &Graph, net: Net, held: Net, depth: u32, exprs: &mut Exprs, seen: &mut BTreeMap<Net, u32>) -> u32 {
    let net = through_buffers(g, net);
    if net == held {
        return OFF;
    }
    if depth == 0 || net.is_const() {
        return ON;
    }
    if let Some(&e) = seen.get(&net) {
        return e;
    }
    let e = match choice_at(g, net) {
        None => ON,
        Some((select, slots)) => {
            let mut level: Vec<u32> = slots.iter().map(|&n| enable_of(g, n, held, depth - 1, exprs, seen)).collect();
            for &s in &select {
                let s = exprs.select(g, s);
                level = level.chunks(2).map(|c| exprs.mux(s, c[1], c[0])).collect();
            }
            level[0]
        }
    };
    seen.insert(net, e);
    e
}

/// The data without the choices whose only other option is to hold: with the clock standing still
/// then, they decide nothing.
fn without_hold(g: &Graph, net: Net, held: Net) -> Net {
    let mut net = through_buffers(g, net);
    while let Some((_, slots)) = choice_at(g, net) {
        let mut others = slots.iter().map(|&n| through_buffers(g, n)).filter(|&n| n != held);
        let Some(first) = others.next() else { break };
        if !others.all(|n| n == first) {
            break;
        }
        net = first;
    }
    net
}

/// Gives registers with a common enable a common clock gate. An error, and nothing changed, when
/// there is no gate to use.
pub fn insert_clock_gates(g: &mut Graph, libs: &Libraries, options: &Options) -> Result<Count, String> {
    let gate = choose_gate(libs, options.cell.as_deref())?;
    let mut exprs = Exprs::new();
    let mut count = Count::default();
    // the bits of each clock and enable, each as (register, bit), in the order of the netlist
    let mut groups: BTreeMap<(Net, u32), Vec<(crate::ir::InstId, usize)>> = BTreeMap::new();
    let registers = g.instance_list();
    for &id in &registers {
        let Kind::Dff(d) = &g.inst(id).kind else { continue };
        count.bits += d.data.len();
        if !d.clock.positive || d.clock.net.is_const() {
            continue;
        }
        let held = g.output(id);
        for (bit, (&data, &q)) in d.data.iter().zip(&held).enumerate() {
            let e = enable_of(g, data, q, MAX_DEPTH, &mut exprs, &mut BTreeMap::new());
            if e != ON && e != OFF {
                groups.entry((d.clock.net, e)).or_default().push((id, bit));
            }
        }
    }
    let mut made = BTreeMap::new();
    let mut clock_of: BTreeMap<crate::ir::InstId, Vec<(usize, Net)>> = BTreeMap::new();
    for ((clock, e), bits) in groups {
        if bits.len() < options.min_bits.max(1) {
            continue;
        }
        let mut inputs = vec![Net::ZERO; gate.inputs];
        inputs[gate.clock_in] = clock;
        inputs[gate.enable_in] = exprs.emit(g, e, &mut made);
        let gated = g.add(Kind::Target(gate.cell.clone(), inputs))[0];
        count.gates += 1;
        count.gated += bits.len();
        for (id, bit) in bits {
            clock_of.entry(id).or_default().push((bit, gated));
        }
    }
    for id in registers {
        if let Some(bits) = clock_of.remove(&id) {
            reclock(g, id, &bits);
        }
    }
    Ok(count)
}

/// Clock gates whose enable has become a constant in the steps since: always open, the registers go
/// back to the clock itself; never open, they keep what they have, which folding constants then
/// turns into their reset value. How many registers were changed: 0 when there is nothing left to do,
/// also where such a gate stays because something else than a register reads its clock.
///
/// 🔑 Without gates that clean-up needs nothing: the hold's multiplexer folds away. Behind a gate it
/// would never be seen, and a register that cannot change would stay in the netlist.
pub fn settle_clock_gates(g: &mut Graph) -> usize {
    let is_const = |g: &Graph, n: Net| Some(through_buffers(g, n)).filter(|n| *n == Net::ZERO || *n == Net::ONE);
    // the gated clock, the clock it comes from, and whether it is always open
    let mut settled: BTreeMap<Net, (Net, bool)> = BTreeMap::new();
    let mut changed = 0;
    let ids = g.instance_list();
    for &id in &ids {
        let Kind::Target(cell, inputs) = &g.inst(id).kind else { continue };
        let Some(gate) = detect_gate(cell) else { continue };
        let test_off = (0..inputs.len()).all(|i| i == gate.clock_in || i == gate.enable_in || is_const(g, inputs[i]) == Some(Net::ZERO));
        if let (true, Some(e)) = (test_off, is_const(g, inputs[gate.enable_in])) {
            settled.insert(g.output(id)[0], (inputs[gate.clock_in], e == Net::ONE));
        }
    }
    if settled.is_empty() {
        return 0;
    }
    for id in ids {
        let Kind::Dff(d) = &g.inst(id).kind else { continue };
        let Some(&(clock, open)) = settled.get(&through_buffers(g, d.clock.net)).filter(|_| d.clock.positive) else { continue };
        let mut d = d.as_ref().clone();
        d.clock = ControlNet::pos(clock);
        if !open {
            d.data = g.output(id);
        }
        g.inst_mut(id).kind = Kind::Dff(Box::new(d));
        changed += 1;
    }
    changed
}

/// The register's named bits on their new clocks: in place when it is all of them on one, else as
/// registers of their own, one for each clock.
fn reclock(g: &mut Graph, id: crate::ir::InstId, bits: &[(usize, Net)]) {
    let held = g.output(id);
    let Kind::Dff(d) = &g.inst(id).kind else { unreachable!("collected as a register") };
    let mut whole = d.as_ref().clone();
    for &(bit, _) in bits {
        whole.data[bit] = without_hold(g, whole.data[bit], held[bit]);
    }
    let mut parts: BTreeMap<Net, Vec<usize>> = BTreeMap::new();
    let on: BTreeMap<usize, Net> = bits.iter().copied().collect();
    for bit in 0..held.len() {
        parts.entry(on.get(&bit).copied().unwrap_or(whole.clock.net)).or_default().push(bit);
    }
    if parts.len() == 1 {
        whole.clock = ControlNet::pos(bits[0].1);
        g.inst_mut(id).kind = Kind::Dff(Box::new(whole));
        return;
    }
    let (mut old, mut new) = (Vec::new(), Vec::new());
    for (clock, bits) in parts {
        let mut part = whole.clone();
        part.clock = ControlNet::pos(clock);
        part.data = bits.iter().map(|&b| whole.data[b]).collect();
        part.init_value = bits.iter().map(|&b| whole.init_value[b]).collect();
        part.reset_value = bits.iter().map(|&b| whole.reset_value[b]).collect();
        part.clear_value = bits.iter().map(|&b| whole.clear_value[b]).collect();
        new.extend(g.add(Kind::Dff(Box::new(part))));
        old.extend(bits.iter().map(|&b| held[b]));
    }
    g.force_replace(&old, &new);
    g.remove_instance(id);
}

#[cfg(test)]
mod tests;
