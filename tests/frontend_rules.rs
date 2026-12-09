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
