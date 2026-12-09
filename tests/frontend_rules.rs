//! Rules of the SystemVerilog frontend (sv-elab, in vyges-slang-lib) and of the backend it drives,
//! on a real elaboration. Each case was run through the reference's `sv_elaborate` at the pin
//! (OpenROAD b6cfa691) and states what it printed.

use vyges_syn::elab::frontend::Failed;
use vyges_syn::ir::Graph;
use vyges_syn::library::Libraries;

fn elaborate(src: &str, top: &str) -> Result<Graph, Failed> {
    // One file per call: the tests run in parallel.
    static CALL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let k = CALL.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("frontend_rules");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("design-{k}.sv"));
    std::fs::write(&path, src).unwrap();
    let args = [path.to_string_lossy().into_owned(), "--top".into(), top.into()];
    vyges_syn::synthesis::sv_elaborate(&args, &Libraries::default(), &Default::default())
}

// Rule (sv-elab 2026-11-24 infers a flop with an asynchronous set and an asynchronous clear and asks
// for it with `add_dffsre`; the reference backend refuses it): a process with two asynchronous
// branches loading 1 and 0 into one bit ends the elaboration with 96. Reference: `[ERROR SYN-0096]
// Flops with asynchronous set/reset are unsupported`.
#[test]
fn a_flop_with_asynchronous_set_and_clear_is_refused_with_96() {
    let src = "module top(input clk, s, r, d, output logic q);\n  always_ff @(posedge clk or posedge s or posedge r)\n    if (r) q <= 1'b0; else if (s) q <= 1'b1; else q <= d;\nendmodule\n";
    match elaborate(src, "top") {
        Err(Failed::Error(code, msg)) => assert_eq!((code, msg.as_str()), (96, "Flops with asynchronous set/reset are unsupported")),
        other => panic!("expected error 96, got {:?}", other.map(|g| g.dump())),
    }
}

// Rule (sv-elab 2026-11-24 `GraphBuilder::Biop`, which folds constant operators before the backend is
// asked, as the reference relies on from OpenROAD b6cfa691): an addition with any x bit in a constant
// operand folds to all x (not bit by bit), and `===` compares x bits as values. Reference dump of these
// two modules: `output "y" XXXX` and `output "y" 1`.
#[test]
fn constant_operators_fold_in_the_frontend() {
    let xadd = "module top(output logic [3:0] y);\n  logic [3:0] t;\n  always_comb begin t = 4'b00x1; y = t + 4'd1; end\nendmodule\n";
    let dump = elaborate(xadd, "top").unwrap().dump();
    assert!(dump.contains("output \"y\" XXXX"), "{dump}");
    let ceq = "module top(output logic y);\n  logic [1:0] t;\n  always_comb begin t = 2'b0x; y = (t === 2'b0x); end\nendmodule\n";
    let dump = elaborate(ceq, "top").unwrap().dump();
    assert!(dump.contains("output \"y\" 1"), "{dump}");
}

// Rule (OpenROAD b6cfa691 `driver.cc`: `diag::setup_messages` right after the frontend's options):
// the frontend's own diagnostics carry their severities, so an unsupported construct stops the
// elaboration with a report instead of being dropped. Reference: three asynchronous load branches
// and a `fork` in a clocked block each fail (`Elaboration failed`).
#[test]
fn frontend_diagnostics_stop_the_elaboration() {
    let three = "module top(input clk, a, b, c, d, output logic q);\n  always_ff @(posedge clk or posedge a or posedge b or posedge c)\n    if (a) q <= 1'b0; else if (b) q <= 1'b1; else if (c) q <= 1'b0; else q <= d;\nendmodule\n";
    let fork = "module top(input clk, x, output reg y);\n  always @(posedge clk) begin fork y <= x; join end\nendmodule\n";
    for src in [three, fork] {
        assert_eq!(elaborate(src, "top").err(), Some(Failed::Reported), "{src}");
    }
}
