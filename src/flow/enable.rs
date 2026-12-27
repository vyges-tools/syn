// SPDX-License-Identifier: Apache-2.0
//! Clock enables become logic: a register that loads only while its enable is active reads its own
//! output otherwise.
//!
//! DIVERGENCE D10: the reference has no such pass. An ordinary `if (en) q <= d` never needs it (the
//! frontend writes the feedback itself), but the frontend does ask for an enable in two cases: a
//! register the reset branch of its process leaves alone (`if (!rst_n) a <= 0; else b <= d;` holds
//! `b` while `rst_n` is low), and an event control with an `iff`. The reference's mapper does not
//! look at the enable, so there the register loads at every clock edge.

use crate::ir::{ControlNet, Graph, Kind};

/// Every register with an enable reads `enable ? data : its own output` and loses the enable.
/// Returns the register bits changed.
pub fn lower_enables(g: &mut Graph) -> usize {
    let mut bits = 0;
    for id in g.instance_list() {
        let Kind::Dff(d) = &g.inst(id).kind else { continue };
        if d.enable.is_always(true) {
            continue;
        }
        let (enable, data) = (d.enable, d.data.clone());
        let held = g.output(id);
        bits += data.len();
        // the multiplexer gives its first operand on 1
        let next = if enable.positive { Kind::Mux(enable.net, data, held) } else { Kind::Mux(enable.net, held, data) };
        let next = g.add(next);
        let Kind::Dff(d) = &mut g.inst_mut(id).kind else { unreachable!("read as a register above") };
        d.data = next;
        d.enable = ControlNet::ONE;
    }
    bits
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::eval::Eval;
    use crate::ir::instance::Dff;
    use crate::ir::net::Trit;

    /// IEEE 1800 9.4.2 with an asynchronous reset pattern: a register the reset branch does not
    /// assign keeps its value at a clock edge inside reset, and loads outside it. Both polarities.
    #[test]
    fn a_register_holds_while_its_enable_is_inactive() {
        for positive in [true, false] {
            let mut g = Graph::new();
            let ck = g.add(Kind::Input("ck".into(), 1))[0];
            let en = g.add(Kind::Input("en".into(), 1))[0];
            let d = g.add(Kind::Input("d".into(), 2));
            let q = g.add(Kind::Dff(Box::new(Dff {
                data: d,
                clock: ControlNet::with_polarity(ck, true),
                clear: ControlNet::ZERO,
                reset: ControlNet::ZERO,
                enable: ControlNet::with_polarity(en, positive),
                init_value: vec![Trit::Undef; 2],
                reset_value: vec![Trit::Undef; 2],
                clear_value: vec![Trit::Undef; 2],
            })));
            g.add(Kind::Output("q".into(), q));
            assert_eq!(lower_enables(&mut g), 2);
            assert_eq!(lower_enables(&mut g), 0, "nothing is left to do");
            g.normalize();
            let (on, off) = if positive { (Trit::One, Trit::Zero) } else { (Trit::Zero, Trit::One) };
            let mut e = Eval::new(&g);
            let mut edge = |en: Trit, d: [Trit; 2]| {
                e.set_input("en", &[en]);
                e.set_input("d", &d);
                e.step();
                e.output("q")
            };
            assert_eq!(edge(on, [Trit::One, Trit::Zero]), [Trit::One, Trit::Zero]);
            assert_eq!(edge(off, [Trit::Zero, Trit::One]), [Trit::One, Trit::Zero], "held");
            assert_eq!(edge(on, [Trit::Zero, Trit::One]), [Trit::Zero, Trit::One]);
        }
    }
}
