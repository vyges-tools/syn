// SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::ir::eval::{all_values, Eval};
use crate::ir::instance::Dff;
use crate::ir::net::Trit;

const LIB: &str = r#"library (gates) {
  cell (CGN) { area : 0.5; clock_gating_integrated_cell : "latch_negedge";
    pin (CK) { direction : input; clock_gate_clock_pin : true; } pin (E) { direction : input; clock_gate_enable_pin : true; }
    pin (GCK) { direction : output; clock_gate_out_pin : true; } }
  cell (CG1) { area : 1.0; dont_use : true; clock_gating_integrated_cell : "latch_posedge";
    pin (CK) { direction : input; clock_gate_clock_pin : true; } pin (E) { direction : input; clock_gate_enable_pin : true; }
    pin (GCK) { direction : output; clock_gate_out_pin : true; } }
  cell (CG2) { area : 2.0; clock_gating_integrated_cell : "latch_posedge_precontrol";
    pin (TE) { direction : input; clock_gate_test_pin : true; }
    pin (E) { direction : input; clock_gate_enable_pin : true; } pin (CK) { direction : input; clock_gate_clock_pin : true; }
    pin (GCK) { direction : output; clock_gate_out_pin : true; } }
  cell (CG4) { area : 4.0; clock_gating_integrated_cell : "latch_posedge";
    pin (CK) { direction : input; clock_gate_clock_pin : true; } pin (E) { direction : input; clock_gate_enable_pin : true; }
    pin (GCK) { direction : output; clock_gate_out_pin : true; } }
  cell (INV) { area : 0.1; pin (A) { direction : input; } pin (Y) { direction : output; function : "!A"; } }
}"#;

fn libs() -> Libraries {
    let mut l = Libraries::default();
    l.add(&vyges_loom::liberty::Lib::parse(LIB).unwrap());
    l
}

fn options(min_bits: usize) -> Options {
    Options { min_bits, cell: None }
}

/// The library's own don't-use holds; a negative-edge gate is never one for us; a gate asked for by
/// name is taken even when withheld; what is no such gate is refused.
#[test]
fn the_smallest_usable_gate_or_the_one_named() {
    let l = libs();
    let g = choose_gate(&l, None).unwrap();
    assert_eq!((g.cell.name.as_str(), g.clock_in, g.enable_in, g.inputs), ("CG2", 2, 1, 3));
    assert_eq!(choose_gate(&l, Some("CG1")).unwrap().cell.name, "CG1");
    for bad in ["CGN", "INV", "NONE"] {
        assert!(choose_gate(&l, Some(bad)).is_err(), "{bad}");
    }
    assert!(choose_gate(&Libraries::default(), None).is_err());
}

struct Design {
    g: Graph,
    ck: Net,
    s: Vec<Net>,
    d: Vec<Net>,
    e: Vec<Net>,
}

fn design() -> Design {
    let mut g = Graph::new();
    let ck = g.add(Kind::Input("ck".into(), 1))[0];
    let s = g.add(Kind::Input("s".into(), 3));
    let d = g.add(Kind::Input("d".into(), 2));
    let e = g.add(Kind::Input("e".into(), 2));
    Design { g, ck, s, d, e }
}

/// A register of two bits whose data `next` builds from its own output.
fn register(x: &mut Design, positive: bool, next: impl Fn(&mut Graph, &[Net]) -> Vec<Net>) -> crate::ir::InstId {
    let q = x.g.add(Kind::Dff(Box::new(Dff {
        data: vec![Net::ZERO; 2],
        clock: ControlNet::with_polarity(x.ck, positive),
        clear: ControlNet::ZERO,
        reset: ControlNet::ZERO,
        enable: ControlNet::ONE,
        init_value: vec![Trit::Undef; 2],
        reset_value: vec![Trit::Undef; 2],
        clear_value: vec![Trit::Zero, Trit::One],
    })));
    let data = next(&mut x.g, &q);
    let id = x.g.resolve(q[0]).0;
    let Kind::Dff(d) = &mut x.g.inst_mut(id).kind else { unreachable!() };
    d.data = data;
    x.g.add(Kind::Output("q".into(), q));
    id
}

/// One register bit as it stands: its data, its clock, itself.
fn bits_of(g: &Graph) -> Vec<(Net, Net, Net)> {
    let q = g.instance_list().into_iter().find_map(|i| match &g.inst(i).kind {
        Kind::Output(n, v) if n == "q" => Some(v.clone()),
        _ => None,
    });
    q.unwrap()
        .into_iter()
        .map(|q| {
            let q = through_buffers(g, q); // a split register's old nets are buffers of its parts
            let (id, off) = g.resolve(q);
            let Kind::Dff(d) = &g.inst(id).kind else { panic!("q is not a register") };
            (d.data[off as usize], d.clock.net, q)
        })
        .collect()
}

/// The rule, for every input and every state: with the gate's enable on, the register loads what
/// it loaded before; with it off, it would have loaded its own value.
fn same_behaviour(before: &Graph, after: &Graph) -> usize {
    let (b, a) = (bits_of(before), bits_of(after));
    let set = |e: &mut Eval, g: &Graph, bits: &[(Net, Net, Net)], v: &[Trit]| {
        e.set_input("s", &v[0..3]);
        e.set_input("d", &v[3..5]);
        e.set_input("e", &v[5..7]);
        let mut state: BTreeMap<_, Vec<Trit>> = BTreeMap::new();
        for (k, (_, _, q)) in bits.iter().enumerate() {
            let (id, off) = g.resolve(*q);
            let w = g.output(id).len();
            state.entry(id).or_insert_with(|| vec![Trit::Zero; w])[off as usize] = v[7 + k];
        }
        for (id, s) in state {
            e.set_register(id, &s);
        }
    };
    let mut held = 0;
    for v in all_values(9, false) {
        let (mut eb, mut ea) = (Eval::new(before), Eval::new(after));
        set(&mut eb, before, &b, &v);
        set(&mut ea, after, &a, &v);
        for k in 0..2 {
            let old = eb.net(b[k].0);
            let on = match after.resolve(a[k].1) {
                (id, _) if matches!(&after.inst(id).kind, Kind::Target(..)) => {
                    let Kind::Target(cell, ins) = &after.inst(id).kind else { unreachable!() };
                    let gate = detect_gate(cell).unwrap();
                    ea.net(ins[gate.enable_in])
                }
                _ => Trit::One,
            };
            if on == Trit::One {
                assert_eq!(ea.net(a[k].0), old, "bit {k} loads something else at {v:?}");
            } else {
                held += 1;
                assert_eq!(old, v[7 + k], "bit {k} is held where it loaded, at {v:?}");
            }
        }
    }
    held
}

fn gated(x: &mut Design, min: usize) -> Count {
    let before = x.g.clone();
    let c = insert_clock_gates(&mut x.g, &libs(), &options(min)).unwrap();
    let held = same_behaviour(&before, &x.g);
    assert_eq!(held > 0, c.gates > 0);
    x.g.normalize();
    same_behaviour(&before, &x.g);
    c
}

/// `if (en) q <= d`: one gate for both bits, and the hold's multiplexer is gone.
#[test]
fn an_enable_becomes_a_gate() {
    let mut x = design();
    let (s, d) = (x.s[0], x.d.clone());
    register(&mut x, true, |g, q| g.add(Kind::Mux(s, d.clone(), q.to_vec())));
    assert_eq!(gated(&mut x, 2), Count { gates: 1, gated: 2, bits: 2 });
    assert!(!x.g.instance_list().iter().any(|&i| matches!(x.g.inst(i).kind, Kind::Mux(..))));
}

/// Every order of hold and load in three nested choices, the hold in the middle too.
#[test]
fn nested_choices_keep_their_meaning() {
    for shape in 0..81u32 {
        let mut x = design();
        let (s, d, e) = (x.s.clone(), x.d.clone(), x.e.clone());
        register(&mut x, true, |g, q| {
            let pick = |k: u32| match shape / 3u32.pow(k) % 3 {
                0 => q.to_vec(),
                1 => d.clone(),
                _ => e.clone(),
            };
            let a = g.add(Kind::Mux(s[0], pick(0), pick(1)));
            let b = g.add(Kind::Mux(s[1], pick(2), pick(3)));
            g.add(Kind::Mux(s[2], a, b))
        });
        gated(&mut x, 2);
    }
}

/// A `case` as the frontend writes it, a shift over the options, with every pattern of hold, two
/// loads and a clear in its four; and a shift past its options, which gives 0.
#[test]
fn choices_written_as_shifts() {
    for shape in 0..256u32 {
        let mut x = design();
        let (s, d, e) = (x.s.clone(), x.d.clone(), x.e.clone());
        register(&mut x, true, |g, q| {
            let options = (0..4).flat_map(|k| match shape >> (2 * k) & 3 {
                0 => q.to_vec(),
                1 => d.clone(),
                2 => e.clone(),
                _ => vec![Net::ZERO; 2],
            });
            let options: Vec<Net> = options.collect();
            g.add(Kind::Shift(ShiftOp::UShr, options, vec![s[0], s[1]], 2))[0..2].to_vec()
        });
        let c = gated(&mut x, 2);
        let holds = (0..4).filter(|k| shape >> (2 * k) & 3 == 0).count();
        assert_eq!(c.gates, usize::from(holds > 0 && holds < 4), "{shape:08b}");
    }
    let mut x = design();
    let (s, d) = (x.s.clone(), x.d.clone());
    register(&mut x, true, |g, q| {
        let options: Vec<Net> = q.iter().chain(&d).copied().collect();
        g.add(Kind::Shift(ShiftOp::UShr, options, vec![s[0], s[1]], 2))[0..2].to_vec()
    });
    assert_eq!(gated(&mut x, 2).gates, 1);
}

/// `mem[index] <= data` with one word per register bit pair: the mask is a shift, each of its bits a
/// net of its own; the bits of a word still get one gate. With masks that can land twice, with an
/// index that cannot reach the word, and with constants in the index.
#[test]
fn an_indexed_write_gates_each_word() {
    for (word, stride, ones, gates) in [(0, 2, 2, 1), (1, 2, 2, 1), (3, 2, 2, 1), (4, 2, 2, 0), (1, 2, 4, 1), (1, 1, 2, 0)] {
        let mut x = design();
        let (s, d) = (x.s.clone(), x.d.clone());
        register(&mut x, true, |g, q| {
            let mask: Vec<Net> = (0..10).map(|k| if k < ones { s[2] } else { Net::ZERO }).collect();
            let at = g.add(Kind::Shift(ShiftOp::Shl, mask, vec![s[0], s[1]], stride));
            (0..2).map(|k| g.add(Kind::Mux(at[2 * word + k], vec![d[k]], vec![q[k]]))[0]).collect()
        });
        let c = gated(&mut x, 2);
        assert_eq!(c.gates, gates, "word {word}, stride {stride}, {ones} mask bits");
    }
}

/// Bits with an enable each become registers of their own, each with its data, clear value and
/// name; a bit without one stays on the clock.
#[test]
fn bits_with_different_enables_part() {
    let mut x = design();
    let (s, d) = (x.s.clone(), x.d.clone());
    register(&mut x, true, |g, q| {
        let a = g.add(Kind::Mux(s[0], vec![d[0]], vec![q[0]]))[0];
        let b = g.add(Kind::Mux(s[1], vec![q[1]], vec![d[1]]))[0];
        vec![a, b]
    });
    assert_eq!(gated(&mut x, 1), Count { gates: 2, gated: 2, bits: 2 });
    let clears: Vec<Trit> = bits_of(&x.g)
        .iter()
        .map(|b| {
            let (id, off) = x.g.resolve(b.2);
            let Kind::Dff(d) = &x.g.inst(id).kind else { unreachable!() };
            d.clear_value[off as usize]
        })
        .collect();
    assert_eq!(clears, [Trit::Zero, Trit::One]);
    let mut x = design();
    let (s, d) = (x.s.clone(), x.d.clone());
    register(&mut x, true, |g, q| vec![g.add(Kind::Mux(s[0], vec![d[0]], vec![q[0]]))[0], d[1]]);
    assert_eq!(gated(&mut x, 1), Count { gates: 1, gated: 1, bits: 2 });
}

/// Too few bits, no enable, or a falling-edge clock: left alone.
#[test]
fn what_is_not_worth_or_not_possible_is_left_alone() {
    for (min, positive, enable) in [(3, true, true), (1, true, false), (1, false, true)] {
        let mut x = design();
        let (s, d) = (x.s[0], x.d.clone());
        let id = register(&mut x, positive, |g, q| if enable { g.add(Kind::Mux(s, d.clone(), q.to_vec())) } else { d.clone() });
        let c = insert_clock_gates(&mut x.g, &libs(), &options(min)).unwrap();
        assert_eq!(c, Count { gates: 0, gated: 0, bits: 2 });
        let Kind::Dff(d) = &x.g.inst(id).kind else { panic!() };
        assert_eq!(d.clock, ControlNet::with_polarity(x.ck, positive));
    }
}

/// An enable that turns out constant later: never on, the register keeps its value on the free
/// clock, for the folding to see; always on, it loads its data on the free clock. An enable that is
/// a signal, or a test pin that is on, leaves the gate alone.
#[test]
fn gates_with_a_constant_enable_are_taken_out() {
    let on_enable = |enable: Option<Net>, test: Net| {
        let mut x = design();
        let (e, d) = (x.e[0], x.d.clone());
        register(&mut x, true, |g, q| g.add(Kind::Mux(e, d.clone(), q.to_vec())));
        assert_eq!(gated(&mut x, 1).gates, 1);
        let ids = x.g.instance_list();
        let id = ids.into_iter().find(|&i| matches!(x.g.inst(i).kind, Kind::Target(..))).unwrap();
        let Kind::Target(cell, ins) = &mut x.g.inst_mut(id).kind else { unreachable!() };
        let gate = detect_gate(cell).unwrap();
        if let Some(n) = enable {
            ins[gate.enable_in] = n;
        }
        ins[0] = test; // CG2's test pin
        let clock = x.g.output(id)[0];
        x.g.add(Kind::Output("clock".into(), vec![clock])); // the gate stays: its clock leaves the design
        let settled = settle_clock_gates(&mut x.g);
        assert_eq!(settle_clock_gates(&mut x.g), 0, "nothing left to do the second time");
        let free = bits_of(&x.g).iter().all(|b| b.1 == x.ck);
        let data: Vec<bool> = bits_of(&x.g).iter().zip(&x.d).map(|(b, d)| if b.0 == *d { true } else { assert_eq!(b.0, b.2); false }).collect();
        (settled, free, data)
    };
    assert_eq!(on_enable(Some(Net::ZERO), Net::ZERO), (1, true, vec![false; 2]));
    assert_eq!(on_enable(Some(Net::ONE), Net::ZERO), (1, true, vec![true; 2]));
    assert_eq!(on_enable(None, Net::ZERO), (0, false, vec![true; 2]));
    assert_eq!(on_enable(Some(Net::ZERO), Net::ONE), (0, false, vec![true; 2]));
}
