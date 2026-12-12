//! Our own slang compiles beside the elaboration (latch processes, module boundaries, declared
//! ranges) read the design the elaboration reads: they take the options the frontend adds before
//! it compiles (sv-elab `fixup_options`). The witness is OpenTitan's: prim files without a
//! `` `timescale `` beside files that set one. The elaboration accepts that (the frontend's default
//! time scale, `1ns/1ns`); a plain slang compile reports "design element does not have a time
//! scale defined but others in the design do", so latch inference read no processes (SYN-0084),
//! every clock-gate latch stayed a loop, and the design stopped at SYN-0080.

use vyges_syn::ir::{Graph, Kind};
use vyges_syn::library::Libraries;

const LIB: &str = r#"library (latches) {
  cell (LATL) {
    area : 1.0;
    pin (D) { direction : input; }
    pin (E) { direction : input; }
    pin (Q) { direction : output; function : "IQ"; }
    latch (IQ, IQN) { enable : "!E"; data_in : "D"; }
  }
}
"#;

/// A generic clock gate (as OpenTitan's `prim_clock_gating`), in a file with no time scale.
const GATE: &str = "\
module gate(input clk_i, input en_i, output clk_o);
  logic en_latch;
  always_latch begin
    if (!clk_i) begin
      en_latch = en_i;
    end
  end
  assign clk_o = en_latch & clk_i;
endmodule
";

/// The top, in a file that sets one.
const TOP: &str = "\
`timescale 1ns/1ps
module top(input clk_i, input en_i, output clk_o);
  gate u_gate (.clk_i, .en_i, .clk_o);
endmodule
";

fn elaborate() -> Graph {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("side_compile_options");
    std::fs::create_dir_all(&dir).unwrap();
    let (gate, top, lib) = (dir.join("gate.sv"), dir.join("top.sv"), dir.join("latches.lib"));
    std::fs::write(&gate, GATE).unwrap();
    std::fs::write(&top, TOP).unwrap();
    std::fs::write(&lib, LIB).unwrap();
    let mut libs = Libraries::default();
    libs.read(&lib.to_string_lossy()).unwrap();
    let args = [gate.to_string_lossy().into_owned(), top.to_string_lossy().into_owned(), "--top".into(), "top".into()];
    vyges_syn::synthesis::sv_elaborate(&args, &libs, &Default::default()).unwrap()
}

// Rule (sv-elab `fixup_options`: a time scale of `1ns/1ns` when none is given, before the
// compile): with files that only partly set a time scale, the clock gate's latch is still
// inferred (one library latch, no loop breaker left).
#[test]
fn a_partly_timescaled_design_still_infers_its_clock_gate_latch() {
    let g = elaborate();
    let latches = g.instance_list().into_iter().filter(|&id| matches!(&g.inst(id).kind, Kind::Target(c, _) if c.name == "LATL")).count();
    let breakers = g.instance_list().into_iter().filter(|&id| matches!(g.inst(id).kind, Kind::LoopBreaker(_))).count();
    assert_eq!((latches, breakers), (1, 0), "one LATL and no loop breaker\n{}", g.dump());
}

// Rule (same source): the side compile defines SYNTHESIS and gives a default time scale; a time
// scale or `--no-synthesis-define` given by the user is kept as given.
#[test]
fn side_compile_words_add_the_frontends_options() {
    use vyges_syn::elab::frontend::side_compile_words;
    let w = side_compile_words(&["a.sv".into(), "--top".into(), "t".into()]);
    let joined = w.join(" ");
    for want in ["--ignore-unknown-modules", "-D SYNTHESIS=1", "--timescale 1ns/1ns", "--translate-off-format pragma,translate_off,translate_on"] {
        assert!(joined.contains(want), "{want} missing from {joined}");
    }
    let w = side_compile_words(&["a.sv".into(), "--timescale".into(), "1ps/1ps".into(), "--no-synthesis-define".into()]).join(" ");
    assert!(!w.contains("1ns/1ns") && !w.contains("SYNTHESIS=1"), "{w}");
}
