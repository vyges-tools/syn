//! Clock gates from enables, on a real elaboration (divergence D11): what the frontend makes of
//! `if`, `else if`, `case` and part-selects must be recognised as registers that hold.

use vyges_syn::flow::clock_gating::{insert_clock_gates, Count, Options};
use vyges_syn::ir::{Graph, Kind};
use vyges_syn::library::Libraries;

const LIB: &str = r#"library (gates) {
  cell (CG) { area : 1.0; clock_gating_integrated_cell : "latch_posedge";
    pin (CK) { direction : input; clock : true; clock_gate_clock_pin : true; }
    pin (E) { direction : input; clock_gate_enable_pin : true; }
    pin (GCK) { direction : output; clock_gate_out_pin : true; } }
}"#;

const SRC: &str = "\
module enable(input clk, rst_n, en, sel, input [7:0] d, e, output reg [7:0] q);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) q <= 8'h5a; else if (en) q <= sel ? d : e;
endmodule
module cases(input clk, en, sel, input [7:0] d, e, output reg [7:0] q);
  always_ff @(posedge clk) if (en) case (e[1:0]) 0: q <= d; 1: q <= q + 8'd1; default: ; endcase
endmodule
module nibbles(input clk, en, sel, input [7:0] d, e, output reg [7:0] q);
  always_ff @(posedge clk) begin if (en) q[3:0] <= d[3:0]; if (sel) q[7:4] <= d[7:4]; end
endmodule
module later(input clk, en, sel, input [7:0] d, e, output reg [7:0] q);
  always_ff @(posedge clk) begin if (en) q <= d; if (sel) q <= e; end
endmodule
module buffer(input clk, en, sel, input [7:0] d, e, output reg [7:0] q);
  reg [3:0] m [2];
  always_ff @(posedge clk) if (en) m[sel] <= d[3:0];
  assign q = {m[1], m[0]};
endmodule
module always_loads(input clk, en, sel, input [7:0] d, e, output reg [7:0] q);
  always_ff @(posedge clk) q <= en ? d : e;
endmodule
module falling(input clk, en, sel, input [7:0] d, e, output reg [7:0] q);
  always_ff @(negedge clk) if (en) q <= d;
endmodule
";

fn gates_of(top: &str) -> (Count, Graph) {
    let mut libs = Libraries::default();
    libs.add(&vyges_loom::liberty::Lib::parse(LIB).unwrap());
    let path = std::env::temp_dir().join(format!("vyges-syn-clock-gating-{}-{top}.sv", std::process::id()));
    std::fs::write(&path, SRC).unwrap();
    let args = [path.to_str().unwrap().to_string(), "--top".to_string(), top.to_string()];
    let graph = vyges_syn::synthesis::sv_elaborate(&args, &libs, &Default::default());
    let _ = std::fs::remove_file(&path);
    let mut g = graph.unwrap();
    let count = insert_clock_gates(&mut g, &libs, &Options { min_bits: 4, cell: None }).unwrap();
    g.normalize();
    (count, g)
}

#[test]
fn enables_as_people_write_them() {
    for (top, gates, gated) in
        [("enable", 1, 8), ("cases", 1, 8), ("nibbles", 2, 8), ("later", 1, 8), ("buffer", 2, 8), ("always_loads", 0, 0), ("falling", 0, 0)]
    {
        let (count, g) = gates_of(top);
        assert_eq!(count, Count { gates, gated, bits: 8 }, "{top}");
        let cells = g.instance_list().into_iter().filter(|&i| matches!(g.inst(i).kind, Kind::Target(..))).count();
        assert_eq!(cells, gates, "{top}: gates left after normalizing");
    }
}
