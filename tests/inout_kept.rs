//! A module with an `inout` port, on a real elaboration (divergence D6). sv-elab never dissolves
//! such a module (`NetlistContext::should_dissolve`), and the reference `syn` (sv-elab without
//! Yosys) then refuses the design with SYN-0097. The Yosys flow (`read_slang`; `synth -flatten`)
//! keeps it and flattens it: the design synthesizes, with the kept module's names under its
//! instance path. The shape is OpenTitan's `otp_macro` (an unused `ext_voltage_h_io` pad) inside a
//! model wrapper that passes the pad through.

use vyges_syn::elab::frontend::Failed;
use vyges_syn::elab::hierarchy::HierNaming;
use vyges_syn::ir::{Graph, Kind};
use vyges_syn::library::Libraries;

const SRC: &str = "\
module macro_core(input logic clk_i, input logic [1:0] d_i, inout wire pad_io, output logic [1:0] q_o);
  wire unused_pad;
  assign unused_pad = pad_io;
  logic [1:0] r;
  always_ff @(posedge clk_i) r <= ~d_i;
  assign q_o = r;
endmodule
module macro_model(input logic clk_i, input logic [1:0] d_i, inout wire pad_io, output logic [1:0] q_o);
  macro_core u_core (.clk_i, .d_i, .pad_io, .q_o);
endmodule
module top(input logic clk_i, input logic [1:0] d_i, inout wire pad_io, output logic [1:0] q_o, output logic x_o);
  macro_model u_model (.clk_i, .d_i, .pad_io, .q_o);
  assign x_o = q_o[0] ^ d_i[1];
endmodule
";

fn elaborate(naming: &HierNaming) -> Result<Graph, Failed> {
    static CALL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let k = CALL.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("inout_kept");
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join(format!("design-{k}.sv"));
    std::fs::write(&src, SRC).unwrap();
    let args = [src.to_string_lossy().into_owned(), "--top".into(), "top".into()];
    vyges_syn::synthesis::elaborate(&args, &Libraries::default(), naming)
}

fn names(g: &Graph) -> Vec<String> {
    g.instance_list().into_iter().filter_map(|id| match &g.inst(id).kind {
        Kind::Name(n) => Some(n.name.clone()),
        _ => None,
    }).collect()
}

// Rule (Yosys `flatten` F1/F2 on the modules sv-elab kept): the design elaborates, the inner kept
// module's names carry both instance names, and its flops are in the flat graph.
#[test]
fn a_module_with_an_inout_port_is_inlined_not_refused() {
    let g = elaborate(&HierNaming::default()).expect("a module with an inout port must elaborate (D6)");
    let n = names(&g);
    for want in ["u_model.u_core.r", "u_model.u_core.unused_pad"] {
        assert!(n.iter().any(|x| x == want), "{want} missing from {n:?}");
    }
    let flops = g.instance_list().into_iter().filter(|&id| matches!(g.inst(id).kind, Kind::Dff(_))).count();
    assert!(flops >= 1, "the kept module's register must be in the graph");
    let outputs: Vec<&str> = g.instance_list().into_iter().filter_map(|id| match &g.inst(id).kind {
        Kind::Output(n, _) => Some(n.as_str()),
        _ => None,
    }).collect();
    assert!(outputs.contains(&"q_o") && outputs.contains(&"x_o"), "{outputs:?}");
}

// Rule (F1 then ORFS SYNTH_HIER_SEPARATOR): a kept module's boundary takes the separator as any
// flattened boundary does.
#[test]
fn the_separator_applies_at_a_kept_modules_boundary() {
    let g = elaborate(&HierNaming { separator: Some("/".into()), keep_modules: vec![] }).unwrap();
    let n = names(&g);
    assert!(n.iter().any(|x| x == "u_model/u_core/r"), "{n:?}");
}
