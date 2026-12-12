// SPDX-License-Identifier: Apache-2.0
//! Kept instances inlined into their parent: the graph the frontend built for a module it did not
//! dissolve, copied in at the instance.
//!
//! ⛔ DIVERGENCE (syn register D6). sv-elab never dissolves a module with an `inout` port
//! connection (`NetlistContext::should_dissolve`): it elaborates that module as a graph of its own
//! (`start_new_graph`, named by `module_type_id`: `name$path`) and asks its parent's graph for an
//! instance of it (`add_instance`). The reference `syn` builds sv-elab without Yosys and refuses
//! that request (code 97), so a design with such a port does not synthesize there at all. The Yosys
//! flow the reference is scored against (ORFS: `read_slang`, then `synth -flatten`) keeps the module
//! and its `flatten` pass inlines it. This module does what that `flatten` does:
//! - leaves first: a kept module's own kept instances are inlined before it is (flatten F2);
//! - every name in it gets the instance's path, relative to its parent's, joined by `.` (F1, with
//!   ORFS's default separator; `hierarchy::flatten_names` re-joins module boundaries afterwards);
//! - an input or inout port reads the net the parent connects; an output port drives the net the
//!   parent connects; a port left unconnected reads `x` (F7: connections, by port name).
//!
//! An `inout` port reaches the module's graph as an input and an output on the same nets (sv-elab
//! `handle(PortSymbol)` without Yosys): the output half is the input half again, so it is not
//! driven a second time. Nothing here models a three-state driver.

use std::collections::HashMap;

use super::backend::{Backend, ElabError, KeptInstance, PortConnection, PortDir};
use crate::ir::net::{Bundle, Net};
use crate::ir::{Graph, Kind};

const CODE: u32 = 97;

fn fail<T>(message: String) -> Result<T, ElabError> {
    Err(ElabError { code: CODE, message })
}

/// The hierarchical path a graph id names: `name$path` is `path`; the top's id is its own name.
fn path_of(module: &str) -> &str {
    module.split_once('$').map_or(module, |(_, path)| path)
}

/// The instance's name below its parent: its path with the parent's path and `.` taken off.
fn relative<'a>(child: &'a str, parent: &str) -> &'a str {
    child.strip_prefix(parent).and_then(|r| r.strip_prefix('.')).unwrap_or(child)
}

/// Graph 0 (the top `top`) with every kept instance inlined, leaves first.
pub fn inline_kept(mut graphs: Vec<Backend>, top: &str) -> Result<Graph, ElabError> {
    let by_module: HashMap<String, usize> =
        graphs.iter().enumerate().skip(1).map(|(i, b)| (b.module.clone(), i)).collect();
    let mut slots: Vec<Option<Backend>> = graphs.drain(..).map(Some).collect();
    flatten(&mut slots, &by_module, 0, top)
}

fn flatten(slots: &mut [Option<Backend>], by_module: &HashMap<String, usize>, at: usize, path: &str) -> Result<Graph, ElabError> {
    let Some(mut b) = slots.get_mut(at).and_then(Option::take) else {
        return fail(format!("graph {at} ({path}) is inlined twice or does not exist"));
    };
    let kept = std::mem::take(&mut b.kept);
    for KeptInstance { module, ports } in kept {
        let Some(&child) = by_module.get(&module) else {
            return fail(format!("Hierarchical (non-dissolved) module instantiation of `{module}`: the frontend built no graph for it"));
        };
        let child_path = path_of(&module).to_string();
        let g = flatten(slots, by_module, child, &child_path)?;
        inline_into(&mut b, &g, relative(&child_path, path), &ports)?;
    }
    Ok(b.graph)
}

/// Copies `child` into `b` as instance `prefix`, wired through `ports`.
pub fn inline_into(b: &mut Backend, child: &Graph, prefix: &str, ports: &[PortConnection]) -> Result<(), ElabError> {
    let by_name: HashMap<&str, &PortConnection> = ports.iter().map(|p| (p.name.as_str(), p)).collect();
    let ids = child.instance_list();
    // Pass 1: a child net becomes the parent's connection (an input port) or a placeholder the
    // copied cell drives (pass 2), so cells may read nets of cells copied after them.
    let mut map: HashMap<u32, Net> = HashMap::new();
    let mut placeholders: HashMap<u32, Bundle> = HashMap::new();
    for &id in &ids {
        // A cell's real outputs: a zero-width cell (a name) still holds one table slot.
        let width = child.inst(id).output_width() as usize;
        let out = &child.output(id)[..width];
        match &child.inst(id).kind {
            Kind::Input(name, width) => {
                let value = match by_name.get(name.as_str()) {
                    Some(pc) if pc.direction != PortDir::Output => {
                        if pc.value.len() != *width as usize {
                            return fail(format!("{prefix}.{name}: the port is {width} bits, its connection {}", pc.value.len()));
                        }
                        pc.value.clone()
                    }
                    _ => vec![Net::UNDEF; *width as usize],
                };
                for (c, p) in out.iter().zip(value) {
                    map.insert(c.0, p);
                }
            }
            Kind::Output(..) => {}
            _ if width == 0 => {}
            _ => {
                let ph = b.graph.add(Kind::Buffer(vec![Net::UNDEF; width]));
                for (c, p) in out.iter().zip(&ph) {
                    map.insert(c.0, *p);
                }
                placeholders.insert(id, ph);
            }
        }
    }
    let to_parent = |n: Net| -> Net {
        if n.is_const() {
            n
        } else {
            *map.get(&n.0).expect("every net a child cell reads is the output of a child cell")
        }
    };
    // Pass 2: each cell copied with its inputs moved to the parent's nets; output ports drive the
    // parent's connections.
    for &id in &ids {
        let mut kind = child.inst(id).kind.clone();
        kind.map_inputs(to_parent);
        match kind {
            Kind::Input(..) => {}
            Kind::Output(name, value) => {
                let Some(pc) = by_name.get(name.as_str()).filter(|pc| pc.direction == PortDir::Output) else {
                    continue;
                };
                if pc.value.len() != value.len() {
                    return fail(format!("{prefix}.{name}: the port is {} bits, its connection {}", value.len(), pc.value.len()));
                }
                b.connect(&pc.value, &value)?;
            }
            mut kind => {
                if let Kind::Name(nm) = &mut kind {
                    nm.name = format!("{prefix}.{}", nm.name);
                }
                let out = b.graph.add(kind);
                if let Some(ph) = placeholders.get(&id) {
                    b.connect(ph, &out[..ph.len()])?;
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::instance::NameInst;

    fn port(name: &str, direction: PortDir, value: Bundle) -> PortConnection {
        PortConnection { name: name.to_string(), direction, value }
    }

    fn name(g: &mut Graph, n: &str, value: Bundle) {
        let w = value.len() as u32;
        g.add(Kind::Name(Box::new(NameInst { name: n.to_string(), value, from: 0, to: w, tentative: false, is_vector: w > 1 })));
    }

    /// `module leaf(input a, inout p, output y); wire t = ~a; assign y = t; endmodule`, as the
    /// frontend builds it without Yosys: the inout is an input and an output on the same nets.
    fn leaf() -> Graph {
        let mut g = Graph::new();
        let a = g.add(Kind::Input("a".into(), 1));
        let p = g.add(Kind::Input("p".into(), 1));
        let t = g.add(Kind::Not(a.clone()));
        name(&mut g, "t", t.clone());
        g.add(Kind::Output("y".into(), t));
        g.add(Kind::Output("p".into(), p));
        g
    }

    // Rule (Yosys `flatten`, F1/F7, as the reference Yosys flow runs it on a module sv-elab kept for
    // its inout port): the instance's cells move into the parent, the input port reads the parent's
    // connection, the output port drives the parent's net, and names take the instance's path + `.`.
    #[test]
    fn a_kept_instance_is_inlined_with_its_ports_wired_and_its_names_prefixed() {
        let mut b = Backend::new();
        let a = b.graph.add(Kind::Input("a".into(), 1));
        let pad = b.graph.add(Kind::Input("pad".into(), 1));
        let y = b.graph.add(Kind::Buffer(vec![Net::UNDEF]));
        b.graph.add(Kind::Output("y".into(), y.clone()));
        let ports = vec![port("a", PortDir::Input, a.clone()), port("p", PortDir::InOut, pad), port("y", PortDir::Output, y.clone())];
        inline_into(&mut b, &leaf(), "u_leaf", &ports).unwrap();
        b.graph.normalize();
        let g = &b.graph;
        // y is the NOT of the parent's a.
        let out = g.instance_list().into_iter().find_map(|id| match &g.inst(id).kind {
            Kind::Output(n, v) if n == "y" => Some(v[0]),
            _ => None,
        }).unwrap();
        let (driver, _) = g.resolve(out);
        match &g.inst(driver).kind {
            Kind::Not(v) => assert_eq!(v, &a, "y must be NOT of the parent's a"),
            k => panic!("y is driven by {}, not a NOT", k.keyword()),
        }
        let names: Vec<String> = g.instance_list().into_iter().filter_map(|id| match &g.inst(id).kind {
            Kind::Name(n) => Some(n.name.clone()),
            _ => None,
        }).collect();
        assert_eq!(names, vec!["u_leaf.t".to_string()]);
        // The inout's output half is not copied: the parent's own output is the only one.
        let outputs = g.instance_list().into_iter().filter(|&id| matches!(g.inst(id).kind, Kind::Output(..))).count();
        assert_eq!(outputs, 1);
    }

    // Rule (F7): a port the parent leaves unconnected reads x.
    #[test]
    fn an_unconnected_input_reads_x() {
        let mut b = Backend::new();
        let y = b.graph.add(Kind::Buffer(vec![Net::UNDEF]));
        b.graph.add(Kind::Output("y".into(), y.clone()));
        inline_into(&mut b, &leaf(), "u", &[port("y", PortDir::Output, y)]).unwrap();
        b.graph.normalize();
        let g = &b.graph;
        let not = g.instance_list().into_iter().find(|&id| matches!(g.inst(id).kind, Kind::Not(_))).unwrap();
        assert_eq!(g.inst(not).kind.inputs(), vec![Net::UNDEF]);
    }

    // Rule (F2, leaves first): a kept module inside a kept module is inlined into it before it is
    // inlined into the top, so the deep name carries both instance names.
    #[test]
    fn nested_kept_instances_are_inlined_leaves_first() {
        let mut top = Backend::new();
        let a = top.graph.add(Kind::Input("a".into(), 1));
        let y = top.graph.add(Kind::Buffer(vec![Net::UNDEF]));
        top.graph.add(Kind::Output("y".into(), y.clone()));
        top.add_instance("mid$top.u_mid", vec![port("a", PortDir::Input, a), port("y", PortDir::Output, y)]).unwrap();

        let mut mid = Backend::new();
        mid.module = "mid$top.u_mid".into();
        let ma = mid.graph.add(Kind::Input("a".into(), 1));
        let mp = mid.graph.add(Kind::Input("p".into(), 1));
        let my = mid.graph.add(Kind::Buffer(vec![Net::UNDEF]));
        mid.graph.add(Kind::Output("y".into(), my.clone()));
        mid.graph.add(Kind::Output("p".into(), mp.clone()));
        mid.add_instance("leaf$top.u_mid.u_leaf", vec![port("a", PortDir::Input, ma), port("p", PortDir::InOut, mp), port("y", PortDir::Output, my)]).unwrap();

        let mut lf = Backend::new();
        lf.module = "leaf$top.u_mid.u_leaf".into();
        lf.graph = leaf();

        let mut g = inline_kept(vec![top, mid, lf], "top").unwrap();
        g.normalize();
        let names: Vec<String> = g.instance_list().into_iter().filter_map(|id| match &g.inst(id).kind {
            Kind::Name(n) => Some(n.name.clone()),
            _ => None,
        }).collect();
        assert_eq!(names, vec!["u_mid.u_leaf.t".to_string()]);
    }

    // A kept instance whose module has no graph names the module (the reference's 97 names none).
    #[test]
    fn a_kept_instance_without_a_graph_is_refused_by_name() {
        let mut top = Backend::new();
        top.add_instance("ghost$top.u_g", Vec::new()).unwrap();
        let e = inline_kept(vec![top], "top").unwrap_err();
        assert_eq!(e.code, 97);
        assert!(e.message.contains("ghost$top.u_g"), "{}", e.message);
    }

    #[test]
    fn paths_are_relative_to_the_parent() {
        assert_eq!(path_of("otp_macro$top.u_m.u_o"), "top.u_m.u_o");
        assert_eq!(path_of("top"), "top");
        assert_eq!(relative("top.u_m.u_o", "top.u_m"), "u_o");
        assert_eq!(relative("top.g[1].u_o", "top"), "g[1].u_o");
        assert_eq!(relative("other.u", "top"), "other.u");
    }
}
