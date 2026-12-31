// SPDX-License-Identifier: Apache-2.0
//! `vyges-syn` — integrated logic synthesis from RTL to a mapped netlist, on the shared AIG core.
//!
//! ## Exit codes
//!
//! ⛔ **"found something" and "could not run" never share a code.** A CI gate that cannot tell a
//! broken tool from a bad design will eventually read a missing engine as a clean run.
//!
//! | code | meaning |
//! | --- | --- |
//! | 0 | ok |
//! | 1 | a finding (the check ran and failed) |
//! | 2 | usage, or input that could not be read |
//! | 3 | the command is NOT IMPLEMENTED in this build |

use std::process::ExitCode;

use vyges_syn::elab::hierarchy::HierNaming;
use vyges_syn::events;

const USAGE: &str = "\
vyges physical syn — integrated logic synthesis from RTL to a mapped netlist, on the shared AIG core

USAGE:
  vyges physical syn run  <job>  RTL to a technology-mapped netlist
  vyges physical syn ir-normalize <in.ir> -o OUT.ir
                                  read a netlist in the IR text form, normalize it (topological
                                  order, dead logic dropped, loops broken) and write it back
  vyges physical syn sv-elaborate [--raw] [--liberty LIB]... [--hier-separator SEP]
                                  [--keep-module NAME]... -o OUT.ir <slang arguments...>
                                  elaborate SystemVerilog and write the netlist in the IR text
                                  form, cleaned up (library cells imported, constants folded);
                                  --raw: as the frontend built it, before any pass; --liberty:
                                  read a library, whose cells the design may instantiate;
                                  --hier-separator, --keep-module: as for synthesize
  vyges physical syn sv-ranges -o OUT.json <slang arguments...>
                                  each vector's range as declared ([11:8]), by the name the
                                  netlist gives it (elaboration numbers every vector's bits from
                                  0), as JSON: ranges (name to [left, right]; an instance's
                                  vector by its path, u_sub.t) and skipped; what a constraint
                                  file's RTL bit index needs to be translated (`vyges physical
                                  sdc map --ranges`)
  vyges physical syn ir-pass [--liberty LIB]... <in.ir> -o OUT.ir PASS...
                                  read a netlist in the IR text form (its library cells imported),
                                  run the passes in order, write it back. PASS: normalize, opt,
                                  bitblast, bitblast-no-arith, liveness, abc-fraig, abc-dc2
                                  (the ABC round trips of synthesize), map-sequentials,
                                  map-combinationals, gate-fuse, stats (printed)
  vyges physical syn ir-pass [--liberty LIB]... -o OUT.ir PASS... --sv <slang arguments...>
                                  the same on the design as sv-elaborate leaves it, in memory
                                  (what the text form does not carry, register reset and clear
                                  values, kept)
  vyges physical syn synthesize [--liberty LIB]... [--lef LEF]... [--dont-use PATTERN]...
                                  [--hier-separator SEP] [--keep-module NAME]...
                                  [--fraig-conflicts N] [--clock-gating N [--clock-gate-cell CELL]]
                                  -o OUT.v <slang arguments...>
                                  elaborate SystemVerilog, synthesize it onto the libraries' cells
                                  and write the mapped netlist as structural Verilog; the LEFs (the
                                  technology first) give the cells' masters; --dont-use withholds
                                  the cells it names (globs, whitespace-separated) from mapping.
                                  The netlist is flat. Its design names join a module-instance
                                  boundary with SEP (default `.`, as elaborated; `/` names them as
                                  Yosys `flatten -separator /`); an instance of a --keep-module
                                  definition (names whitespace-separated, ORFS SYNTH_KEEP_MODULES)
                                  is joined with `/`, as the reference names a kept module once
                                  its netlist reader flattens it. Instance names stay u<N>.
                                  --fraig-conflicts bounds each equivalence check of the first
                                  clean-up (default 1000000); a lower limit, 1000 say, can save
                                  hours on a large design and leaves unproven pairs unmerged.
                                  --clock-gating gives every N or more registers with the same
                                  clock and enable a clock gate (off by default): the smallest the
                                  libraries allow, or CELL, even when --dont-use withholds it
  vyges physical syn acd-resynth --liberty LIB... --sdc SDC [-o OUT.odb] [--verilog OUT.v] DESIGN.odb
                                  [--apply] [--effort E] [--max-leaves N] [--max-cells N]
                                  [--max-intermediate-leaves N] [--max-outerfans N]
                                  [--exclude-buffers] [--allow-lateral] [--name-index N]
                                  [--debug N] [--debug-acd N] [--trace]
                                  resynthesize the logic around each gate output failing timing
                                  from Ashenhurst-Curtis decompositions; --apply commits the
                                  substitutions (instances remap<N>, nets remap_net<N>, N from
                                  --name-index); --debug: the command's debug lines at that level;
                                  --trace: the call-sequence trace lines
  vyges physical syn --describe
  vyges physical syn --help
  vyges physical syn --version

OPTIONS:
  -o FILE               write the report (or the output database) to FILE
  --json                machine-readable output instead of the text report
  -q, --quiet           raise the causal trail's floor to error (VYGES_LOG)
  -v, --verbose         lower it to debug: each step of the command
                        (both go BEFORE the command: after it, -v is slang's)
  --describe            print a machine-readable JSON description of the command
  --bug-report          file a bug (central: vyges/community)
  --feature-request     request a feature (central)

EVENTS:
  The causal trail (vyges-events JSON lines) goes to stderr; netlists, reports and log lines go
  to stdout or -o. SYN-INPUT, SYN-REFUSED, SYN-STEP (debug) and SYN-DONE (every command: its
  status and exit code). An explicit VYGES_LOG wins over -q and -v.

EXIT STATUS:
  0  ok
  1  a finding — the check ran and failed
  2  usage or unreadable input
  3  refused — this build does not implement the command yet
";

/// The commands this engine will answer. Each is refused (exit 3) until its stage is built.
pub const COMMANDS: &[&str] = &["run", "ir-normalize", "sv-elaborate", "sv-ranges", "ir-pass", "synthesize", "acd-resynth"];

const DESCRIBE: &str = r#"{
  "schema": "vyges-tool-descriptor/1.1",
  "name": "syn",
  "summary": "Integrated logic synthesis from RTL to a mapped netlist, on the shared AIG core.",
  "maturity": "discovered",
  "provenance_limitations": [
    "`ir-normalize`, `sv-elaborate`, `sv-ranges`, `ir-pass`, `synthesize` and `acd-resynth` are built; `run` refuses with exit 3.",
    "`acd-resynth` times one scene without wire parasitics.",
    "The described call is `synthesize`: one SystemVerilog source elaborated, synthesized onto one Liberty's cells and written as structural Verilog. The technology LEF and the cell LEF are required: without a technology the export to the database stops (SYN-0033).",
    "`synthesize` prints its log and writes the netlist; it has no --json output (a --json is read as an elaborator argument and elaboration fails), so emits_json is false and the result is the printed log.",
    "Every argument after the first source is passed to the elaborator, so only an elaborator option (`top`) can follow it. More than one source, Liberty or cell LEF, include directories and defines need the engine's own arguments.",
    "Synthesis establishes no claim about the design: the assertion is not_applicable. A design that does not elaborate or map exits 1 with its error line printed and writes no netlist.",
    "input_hash covers the argument vector, not the content of the source, Liberty or LEF files it names, nor any file the source includes."
  ],
  "invocation": {
    "args_template": ["synthesize", "--liberty", "{liberty}", "--lef", "{tech_lef}", "--lef", "{cell_lef}", "-o", "{out}", "{rtl}"],
    "optional": [ { "arg": "dont_use", "flag": "--dont-use" }, { "arg": "top", "flag": "--top" } ],
    "emits_json": false
  },
  "inputs": {
    "type": "object",
    "required": ["liberty", "tech_lef", "cell_lef", "out", "rtl"],
    "properties": {
      "liberty": { "type": "string", "description": "Liberty library (.lib) whose cells the design is mapped onto" },
      "tech_lef": { "type": "string", "description": "technology LEF (layers and vias), read first" },
      "cell_lef": { "type": "string", "description": "standard-cell LEF giving the library cells' masters" },
      "out": { "type": "string", "description": "structural Verilog netlist to write" },
      "rtl": { "type": ["string", "array"], "items": { "type": "string" }, "description": "SystemVerilog source files to synthesize, packages first (one entry per file)" },
      "dont_use": { "type": ["string", "array"], "items": { "type": "string" }, "description": "cells withheld from mapping: globs, whitespace-separated (e.g. the PDK's synthesis and P&R exclude lists)" },
      "top": { "type": "string", "description": "top-level module name, when the source holds more than one" }
    }
  },
  "artifacts": [ { "role": "netlist", "from_arg": "out" } ],
  "assertion": { "id": "syn-synthesized", "not_applicable": true },
  "consumes": ["rtl", "liberty", "lef"]
}"#;

fn refuse(what: &str) -> ExitCode {
    events::refused(&format!("{what} is not implemented in this build"));
    ExitCode::from(3)
}

/// `--hier-separator SEP` / `--keep-module NAMES` at `args[i]`, taken anywhere on the line (neither
/// is a slang argument): Some(Ok) when one was read (its value consumed), Some(Err) for a bad one.
fn hier_naming_flag(args: &[String], i: &mut usize, naming: &mut HierNaming) -> Option<Result<(), ExitCode>> {
    let flag = args[*i].as_str();
    if !matches!(flag, "--hier-separator" | "--keep-module") || *i + 1 >= args.len() {
        return None;
    }
    *i += 1;
    let v = &args[*i];
    if flag == "--hier-separator" {
        if v.is_empty() {
            eprintln!("vyges-syn: --hier-separator needs a non-empty separator");
            return Some(Err(ExitCode::from(2)));
        }
        naming.separator = Some(v.clone());
        return Some(Ok(()));
    }
    for m in v.split_whitespace() {
        // ORFS's second pattern (`name$*`, slang's per-specialization module names) needs the
        // frontend's canonical bodies, which the flat elaboration does not report.
        if m.contains('$') {
            return Some(Err(refuse(&format!("--keep-module `{m}` (a specialization name; give the definition name)"))));
        }
        naming.keep_modules.push(m.to_string());
    }
    Some(Ok(()))
}

/// An elaboration failure as the run reports it: a kept module the design lacks is usage (2),
/// anything else the design's (1).
fn elab_failed(e: vyges_syn::elab::frontend::Failed) -> ExitCode {
    match e {
        vyges_syn::elab::frontend::Failed::Reported => {
            println!("[ERROR SYN-0001] Elaboration failed.");
            ExitCode::from(1)
        }
        vyges_syn::elab::frontend::Failed::Error(code, msg) => {
            println!("[ERROR SYN-{code:04}] {msg}");
            ExitCode::from(if code == 73 { 2 } else { 1 })
        }
    }
}

/// `ir-normalize IN -o OUT`: parse, normalize, dump.
fn ir_normalize(args: &[String]) -> ExitCode {
    let (mut input, mut out) = (None, None);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" if i + 1 < args.len() => {
                out = Some(args[i + 1].clone());
                i += 1;
            }
            a if input.is_none() && !a.starts_with('-') => input = Some(a.to_string()),
            a => {
                eprintln!("vyges-syn ir-normalize: unexpected argument `{a}`");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }
    let (Some(input), Some(out)) = (input, out) else {
        eprintln!("vyges-syn ir-normalize: needs <in.ir> -o OUT.ir");
        return ExitCode::from(2);
    };
    let text = match std::fs::read_to_string(&input) {
        Ok(t) => t,
        Err(e) => {
            events::input(&format!("cannot read {input}: {e}"));
            return ExitCode::from(2);
        }
    };
    let mut g = match vyges_syn::ir::parse::parse(&text, None) {
        Ok(g) => g,
        Err(e) => {
            events::input(&format!("{input}: {e}"));
            return ExitCode::from(2);
        }
    };
    g.normalize();
    if let Err(e) = std::fs::write(&out, g.dump()) {
        events::input(&format!("cannot write {out}: {e}"));
        return ExitCode::from(2);
    }
    ExitCode::SUCCESS
}

/// `ir-pass [--liberty LIB]... IN -o OUT PASS...`: read as the reference's `syn::parse` reads (parse,
/// then the library cells imported), run each pass, dump. `--sv ARGS...` in place of IN: the graph
/// `sv_elaborate` leaves, never written out in between.
fn ir_pass(args: &[String]) -> ExitCode {
    let (mut input, mut out, mut passes) = (None, None, Vec::new());
    let mut sv: Option<Vec<String>> = None;
    let mut libs = vyges_syn::library::Libraries::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--sv" => {
                sv = Some(args[i + 1..].to_vec());
                break;
            }
            "-o" if i + 1 < args.len() => {
                out = Some(args[i + 1].clone());
                i += 1;
            }
            "--liberty" if i + 1 < args.len() => {
                if let Err(e) = libs.read(&args[i + 1]) {
                    events::input(&format!("cannot read {e}"));
                    return ExitCode::from(2);
                }
                i += 1;
            }
            a if matches!(a, "normalize" | "opt" | "bitblast" | "bitblast-no-arith" | "liveness" | "abc-fraig" | "abc-dc2" | "map-sequentials" | "map-combinationals" | "gate-fuse" | "stats") => {
                passes.push(a.to_string())
            }
            a if input.is_none() && !a.starts_with('-') => input = Some(a.to_string()),
            a => {
                eprintln!("vyges-syn ir-pass: unexpected argument `{a}`");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }
    let Some(out) = out else {
        eprintln!("vyges-syn ir-pass: needs -o OUT.ir");
        return ExitCode::from(2);
    };
    let mut g = match (input, sv) {
        (None, Some(sv)) => match vyges_syn::synthesis::sv_elaborate(&sv, &libs, &Default::default()) {
            Ok(g) => g,
            Err(vyges_syn::elab::frontend::Failed::Reported) => {
                println!("[ERROR SYN-0001] Elaboration failed.");
                return ExitCode::from(1);
            }
            Err(vyges_syn::elab::frontend::Failed::Error(code, msg)) => {
                println!("[ERROR SYN-{code:04}] {msg}");
                return ExitCode::from(1);
            }
        },
        (Some(input), None) => {
            let text = match std::fs::read_to_string(&input) {
                Ok(t) => t,
                Err(e) => {
                    events::input(&format!("cannot read {input}: {e}"));
                    return ExitCode::from(2);
                }
            };
            let lookup = |name: &str| libs.find_cell(name);
            let mut g = match vyges_syn::ir::parse::parse(&text, Some(&lookup)) {
                Ok(g) => g,
                Err(e) => {
                    events::input(&format!("{input}: {e}"));
                    return ExitCode::from(2);
                }
            };
            g.check_consistency();
            if let Err(e) = vyges_syn::flow::import::import_targets(&mut g, &libs) {
                println!("[ERROR SYN-{:04}] {}", e.code, e.message);
                return ExitCode::from(1);
            }
            g
        }
        _ => {
            eprintln!("vyges-syn ir-pass: needs one of <in.ir> or --sv <slang arguments...>");
            return ExitCode::from(2);
        }
    };
    let mut abc: Option<vyges_abc_lib::Abc> = None;
    for pass in &passes {
        match pass.as_str() {
            p @ ("abc-fraig" | "abc-dc2") => {
                if abc.is_none() {
                    match vyges_abc_lib::Abc::start() {
                        Ok(a) => abc = Some(a),
                        Err(e) => {
                            events::input(&format!("ABC: {e}"));
                            return ExitCode::from(2);
                        }
                    }
                }
                let script = if p == "abc-fraig" { vyges_syn::synthesis::ABC_FRAIG } else { vyges_syn::synthesis::ABC_DC2 };
                if let Err(e) = vyges_syn::flow::abc::abc_roundtrip(&mut g, abc.as_mut().unwrap(), script, -1) {
                    println!("{e}");
                    return ExitCode::from(1);
                }
            }
            "normalize" => g.normalize(),
            "opt" => vyges_syn::flow::constant_fold::constant_fold(&mut g),
            "bitblast" => vyges_syn::flow::bitblast::bitblast(&mut g, true),
            "map-sequentials" => {
                if let Err(e) = vyges_syn::flow::sequential_mapper::map_sequentials(&mut g, &libs) {
                    println!("[ERROR SYN-{:04}] {}", e.code, e.message);
                    return ExitCode::from(1);
                }
            }
            "map-combinationals" => {
                if let Err(e) = vyges_syn::flow::combinational_mapper::map_combinationals(&mut g, &libs) {
                    println!("[ERROR SYN-{:04}] {}", e.code, e.message);
                    return ExitCode::from(1);
                }
            }
            "stats" => print!("{}", g.stats()),
            "gate-fuse" => vyges_syn::flow::opt_gatefusion::gate_fusion_opt(&mut g, &libs),
            "liveness" => {
                let (regs, combs) = vyges_syn::flow::liveness::liveness_opt(&mut g, false);
                println!("[INFO SYN-0056] liveness: replaced {regs} register bits, {combs} combinational bits");
            }
            _ => vyges_syn::flow::bitblast::bitblast(&mut g, false),
        }
    }
    if let Err(e) = std::fs::write(&out, g.dump()) {
        events::input(&format!("cannot write {out}: {e}"));
        return ExitCode::from(2);
    }
    ExitCode::SUCCESS
}

/// `synthesize [--liberty LIB]... [--lef LEF]... [--dont-use PATTERN]... -o OUT.v <slang arguments...>`: elaborate,
/// synthesize, export into a database holding the LEFs, write it as Verilog.
fn synthesize(args: &[String]) -> ExitCode {
    let (mut out, mut lefs, mut rest, mut dont_use) = (None, Vec::new(), Vec::new(), Vec::new());
    let mut options = vyges_syn::synthesis::Options::default();
    let mut gate_cell = None;
    let mut libs = vyges_syn::library::Libraries::default();
    let mut naming = HierNaming::default();
    let mut i = 0;
    while i < args.len() {
        match hier_naming_flag(args, &mut i, &mut naming) {
            Some(Ok(())) => {
                i += 1;
                continue;
            }
            Some(Err(code)) => return code,
            None => {}
        }
        match args[i].as_str() {
            "--fraig-conflicts" if rest.is_empty() && i + 1 < args.len() => {
                match args[i + 1].parse::<u32>() {
                    Ok(n) if n > 0 => options.fraig_conflicts = Some(n),
                    _ => {
                        events::input(&format!("--fraig-conflicts needs a whole number above 0, not {}", args[i + 1]));
                        return ExitCode::from(2);
                    }
                }
                i += 1;
            }
            "--clock-gating" if rest.is_empty() && i + 1 < args.len() => {
                match args[i + 1].parse::<usize>() {
                    Ok(n) if n > 0 => options.clock_gating = Some(vyges_syn::flow::clock_gating::Options { min_bits: n, cell: None }),
                    _ => {
                        events::input(&format!("--clock-gating needs a whole number above 0, not {}", args[i + 1]));
                        return ExitCode::from(2);
                    }
                }
                i += 1;
            }
            "--clock-gate-cell" if rest.is_empty() && i + 1 < args.len() => {
                gate_cell = Some(args[i + 1].clone());
                i += 1;
            }
            "--liberty" if rest.is_empty() && i + 1 < args.len() => {
                if let Err(e) = libs.read(&args[i + 1]) {
                    events::input(&format!("cannot read {e}"));
                    return ExitCode::from(2);
                }
                i += 1;
            }
            // anywhere, also after the sources: it is never a slang argument, and `vyges mcp`
            // appends optional flags after the template's `{rtl}` (0.1.51: MCP `syn` with
            // `dont_use` handed `--dont-use` to slang, which refused it)
            "--dont-use" if i + 1 < args.len() => {
                dont_use.extend(args[i + 1].split_whitespace().map(str::to_string));
                i += 1;
            }
            "--lef" if rest.is_empty() && i + 1 < args.len() => {
                lefs.push(args[i + 1].clone());
                i += 1;
            }
            "-o" if rest.is_empty() && i + 1 < args.len() => {
                out = Some(args[i + 1].clone());
                i += 1;
            }
            "--" if rest.is_empty() => {}
            a => rest.push(a.to_string()),
        }
        i += 1;
    }
    let Some(out) = out else {
        eprintln!("vyges-syn synthesize: needs -o OUT.v");
        return ExitCode::from(2);
    };
    // The netlist is written from the database the LEFs build: without them the whole synthesis
    // would run only to fail at the export (SYN-0033), so refuse before it starts.
    if lefs.is_empty() {
        events::input("synthesize needs the technology and cell LEFs (--lef TECH --lef CELLS): \
                       the netlist is written from the database they build");
        return ExitCode::from(2);
    }
    match (&mut options.clock_gating, gate_cell) {
        (Some(o), cell) => o.cell = cell,
        (None, Some(_)) => {
            events::input("--clock-gate-cell needs --clock-gating N");
            return ExitCode::from(2);
        }
        (None, None) => {}
    }
    // After every library is read, as `set_dont_use` follows `read_liberty`.
    let mut withheld = 0;
    for p in &dont_use {
        let n = libs.set_dont_use(p);
        if n == 0 {
            events::dont_use_unmatched(p);
        }
        withheld += n;
    }
    if !dont_use.is_empty() {
        events::withheld(withheld, dont_use.len());
    }
    let mut db = vyges_opendb::Db::new();
    for lef in &lefs {
        if let Err(e) = db.read_lef(lef) {
            events::input(&format!("cannot read {lef}: {e}"));
            return ExitCode::from(2);
        }
    }
    let mut g = match vyges_syn::synthesis::sv_elaborate(&rest, &libs, &naming) {
        Ok(g) => g,
        Err(e) => return elab_failed(e),
    };
    events::step("synthesize", &format!("elaborated {}", if g.name.is_empty() { "the design" } else { &g.name }));
    let mut abc = match vyges_abc_lib::Abc::start() {
        Ok(a) => a,
        Err(e) => {
            events::input(&format!("ABC: {e}"));
            return ExitCode::from(2);
        }
    };
    if let Err(e) = vyges_syn::synthesis::synthesize_with(&mut g, &libs, &mut abc, &options) {
        println!("{e}");
        return ExitCode::from(1);
    }
    events::step("synthesize", "mapped onto the libraries' cells; exporting");
    if let Err(e) = vyges_syn::flow::export::export_to_odb(&mut g, &mut db) {
        println!("{e}");
        return ExitCode::from(1);
    }
    let verilog = match vyges_opendb::verilog::write_verilog(&db, false, &[]) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("vyges-syn: {e}");
            return ExitCode::from(1);
        }
    };
    if let Err(e) = std::fs::write(&out, verilog) {
        events::input(&format!("cannot write {out}: {e}"));
        return ExitCode::from(2);
    }
    events::output(&out);
    ExitCode::SUCCESS
}

/// `acd-resynth`: time the database, enumerate and evaluate the cuts around each failing gate
/// output, and (with `--apply`) commit the substitutions; the database written back with `-o`.
fn acd_resynth(args: &[String]) -> ExitCode {
    use vyges_syn::flow::acd;
    use vyges_syn::flow::acd_resynth::{Netlist, Options, Resynthesis};
    let (mut liberty, mut sdc, mut out, mut verilog, mut pos) = (Vec::new(), None, None, None, Vec::new());
    let mut o = Options::default();
    let (mut name_index, mut debug, mut debug_acd, mut trace) = (0i64, 0u32, 0u32, false);
    let mut it = args.iter();
    while let Some(f) = it.next() {
        let mut value = || it.next().cloned().ok_or(());
        macro_rules! num {
            ($t:ty) => {
                match value().ok().and_then(|v| v.parse::<$t>().ok()) {
                    Some(n) => n,
                    None => {
                        eprintln!("vyges-syn acd-resynth: {f} needs a number");
                        return ExitCode::from(2);
                    }
                }
            };
        }
        match f.as_str() {
            "--liberty" | "--sdc" | "-o" | "--verilog" => {
                let Ok(v) = value() else {
                    eprintln!("vyges-syn acd-resynth: {f} needs a value");
                    return ExitCode::from(2);
                };
                match f.as_str() {
                    "--liberty" => liberty.push(v),
                    "--sdc" => sdc = Some(v),
                    "-o" => out = Some(v),
                    _ => verilog = Some(v),
                }
            }
            "--apply" => o.apply = true,
            "--exclude-buffers" => o.exclude_buffers = true,
            "--allow-lateral" => o.allow_lateral = true,
            "--trace" => trace = true,
            "--effort" => o.timing_opt_effort = num!(f32),
            "--max-leaves" => o.max_leaves = num!(usize),
            "--max-intermediate-leaves" => o.max_intermediate_leaves = num!(usize),
            "--max-cells" => o.max_cells = num!(usize),
            "--max-outerfans" => o.max_outerfans = num!(usize),
            "--name-index" => name_index = num!(i64),
            "--debug" => debug = num!(u32),
            "--debug-acd" => debug_acd = num!(u32),
            x if x.starts_with('-') => {
                eprintln!("vyges-syn acd-resynth: unknown option `{x}`");
                return ExitCode::from(2);
            }
            x => pos.push(x.to_string()),
        }
    }
    let ([design], Some(sdc)) = (pos.as_slice(), sdc) else {
        eprintln!("vyges-syn acd-resynth: needs a design database and --sdc FILE");
        return ExitCode::from(2);
    };
    let mut libs = vyges_syn::library::Libraries::default();
    let mut texts = Vec::new();
    let mut corner = acd::Corner::default();
    for l in &liberty {
        let text = match std::fs::read_to_string(l) {
            Ok(t) => t,
            Err(e) => {
                events::input(&format!("cannot read {l}: {e}"));
                return ExitCode::from(2);
            }
        };
        if let Err(e) = libs.read(l) {
            events::input(&format!("cannot read {e}"));
            return ExitCode::from(2);
        }
        match vyges_sta::liberty_parse::parse(&text).and_then(|g| vyges_sta::liberty::Library::read(&g)) {
            Ok(lib) => corner.add(lib),
            Err(e) => {
                events::input(&format!("cannot read {l}: {e}"));
                return ExitCode::from(2);
            }
        }
        texts.push(text);
    }
    let sdc = match std::fs::read_to_string(&sdc) {
        Ok(t) => t,
        Err(e) => {
            events::input(&format!("cannot read {sdc}: {e}"));
            return ExitCode::from(2);
        }
    };
    let mut db = match vyges_opendb::Db::open(design) {
        Ok(db) => db,
        Err(e) => {
            events::input(&format!("cannot read {design}: {e}"));
            return ExitCode::from(2);
        }
    };
    let timer = vyges_syn::timer::Timer { liberties: texts, sdc };
    let tlibs = match timer.libs() {
        Ok(l) => l,
        Err(e) => return refuse_why(&e),
    };
    let fixed_slew = match timer.target_slews(&db, &tlibs) {
        Ok(s) => s,
        Err(e) => return refuse_why(&e),
    };
    let time_scale = tlibs.default_library().map_or(1e-9, |l| l.time_scale);
    let index = vyges_syn::flow::target_index::build_index(&libs);
    events::step("acd-resynth", &format!("read {design}; timing"));
    let say = |lines: &[String]| {
        use std::io::Write;
        let mut so = std::io::stdout().lock();
        for l in lines {
            let _ = writeln!(so, "{l}");
        }
    };
    let found = timer.with_search(&db, &tlibs, |graph, search| {
        let nl = Netlist::read(&db, graph)?;
        let mc = match acd::MatchCache::new(&index, acd::MAX_BOUND_VARS) {
            Ok(m) => m,
            Err(e) => return Ok(Err(format!("[ERROR SYN-{:04}] {}", e.code, e.message))),
        };
        let dbg = acd::DebugLog { acd: debug_acd, acd_resynth: debug, lines: Vec::new() };
        let mut r = match Resynthesis::init(&nl, graph, search, &corner, &libs, mc, fixed_slew, time_scale, dbg, trace) {
            Ok(r) => r,
            Err(e) => return Ok(Err(e.0)),
        };
        r.resynthesize(o.clone());
        say(&std::mem::take(&mut r.lines));
        Ok(Ok((r.substitutions.clone(), r.stats.clone(), nl)))
    });
    let (subs, stats, nl) = match found {
        Ok(Ok(x)) => x,
        Ok(Err(line)) => {
            println!("{line}");
            return ExitCode::from(1);
        }
        Err(e) => return refuse_why(&e),
    };
    // The commit edits the database the timer read, so it runs once the timing is done with.
    let (mut made, mut stats, mut lines) = (name_index, stats, Vec::new());
    if o.apply {
        if let Err(e) = vyges_syn::flow::acd_resynth::commit(&nl, &mut db, &subs, &mut made, trace, &mut stats, &mut lines) {
            say(&lines);
            return refuse_why(&e);
        }
    }
    vyges_syn::flow::acd_resynth::report_stats(&stats, debug, &mut lines);
    say(&lines);
    if trace {
        println!("VYG made {made}");
    }
    if let Some(out) = out {
        if let Err(e) = db.write(&out) {
            events::input(&format!("cannot write {out}: {e}"));
            return ExitCode::from(2);
        }
        events::step("acd-resynth", &format!("wrote {out}"));
    }
    if let Some(v) = verilog {
        match vyges_opendb::verilog::write_verilog(&db, false, &[]) {
            Ok(text) => {
                if let Err(e) = std::fs::write(&v, text) {
                    events::input(&format!("cannot write {v}: {e}"));
                    return ExitCode::from(2);
                }
            }
            Err(e) => {
                eprintln!("vyges-syn: {e}");
                return ExitCode::from(1);
            }
        }
    }
    ExitCode::SUCCESS
}

fn refuse_why(why: &str) -> ExitCode {
    events::refused(why);
    ExitCode::from(3)
}

/// `sv-elaborate [--raw] [--liberty LIB]... -o OUT <slang arguments...>`: elaborate (and clean up), dump the graph.
fn sv_elaborate(args: &[String]) -> ExitCode {
    let (mut raw, mut out, mut rest) = (false, None, Vec::new());
    let mut libs = vyges_syn::library::Libraries::default();
    let mut naming = HierNaming::default();
    let mut i = 0;
    while i < args.len() {
        match hier_naming_flag(args, &mut i, &mut naming) {
            Some(Ok(())) => {
                i += 1;
                continue;
            }
            Some(Err(code)) => return code,
            None => {}
        }
        match args[i].as_str() {
            "--raw" if rest.is_empty() => raw = true,
            "--liberty" if rest.is_empty() && i + 1 < args.len() => {
                if let Err(e) = libs.read(&args[i + 1]) {
                    events::input(&format!("cannot read {e}"));
                    return ExitCode::from(2);
                }
                i += 1;
            }
            "-o" if rest.is_empty() && i + 1 < args.len() => {
                out = Some(args[i + 1].clone());
                i += 1;
            }
            "--" if rest.is_empty() => {}
            a => rest.push(a.to_string()),
        }
        i += 1;
    }
    let Some(out) = out else {
        eprintln!("vyges-syn sv-elaborate: needs -o OUT.ir");
        return ExitCode::from(2);
    };
    let result = if raw {
        vyges_syn::synthesis::elaborate(&rest, &libs, &naming)
    } else {
        vyges_syn::synthesis::sv_elaborate(&rest, &libs, &naming)
    };
    match result {
        Ok(g) => {
            if let Err(e) = std::fs::write(&out, g.dump()) {
                events::input(&format!("cannot write {out}: {e}"));
                return ExitCode::from(2);
            }
            ExitCode::SUCCESS
        }
        Err(e) => elab_failed(e),
    }
}

/// `sv-ranges -o OUT.json <slang arguments...>`: the declared vector ranges, as JSON.
fn sv_ranges(args: &[String]) -> ExitCode {
    let (mut out, mut rest) = (None, Vec::new());
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" if rest.is_empty() && i + 1 < args.len() => {
                out = Some(args[i + 1].clone());
                i += 1;
            }
            "--" if rest.is_empty() => {}
            a => rest.push(a.to_string()),
        }
        i += 1;
    }
    let Some(out) = out else {
        eprintln!("vyges-syn sv-ranges: needs -o OUT.json");
        return ExitCode::from(2);
    };
    match vyges_syn::elab::ranges::sv_ranges(&rest) {
        Ok(r) => {
            let ranges: serde_json::Map<String, serde_json::Value> =
                r.ranges.iter().map(|(n, (l, rt))| (n.clone(), serde_json::json!([l, rt]))).collect();
            let doc = serde_json::json!({ "schema": "vyges-syn-ranges/1.0", "ranges": ranges, "skipped": r.skipped });
            if let Err(e) = std::fs::write(&out, format!("{doc:#}\n")) {
                events::input(&format!("cannot write {out}: {e}"));
                return ExitCode::from(2);
            }
            events::step("sv-ranges", &format!("{} range(s), {} skipped", r.ranges.len(), r.skipped.len()));
            ExitCode::SUCCESS
        }
        Err(e) => {
            println!("{e}");
            println!("[ERROR SYN-0001] Elaboration failed.");
            ExitCode::from(1)
        }
    }
}

/// The exit code's number, for the trail.
fn code_of(c: ExitCode) -> u8 {
    (0..=u8::MAX).find(|&n| ExitCode::from(n) == c).unwrap_or(u8::MAX)
}

/// The trail's flags: before the command only, since a command's arguments run on into slang's.
const TRAIL_FLAGS: &[&str] = &["-q", "--quiet", "-v", "--verbose"];

// On Linux the whole binary (Rust, C and C++) allocates through TCMalloc, as the reference does: naming
// the crate links it in place of `malloc` and `operator new`. See Cargo.toml for the pin.
// Not when this file is built into the library as `cli_main` (feature `suite`): the suite's binaries link
// it themselves.
#[cfg(all(feature = "tcmalloc", not(feature = "suite")))]
extern crate vyges_tcmalloc_lib;

pub fn main() -> ExitCode {
    let all: Vec<String> = std::env::args().skip(1).collect();
    let lead = all.iter().take_while(|a| TRAIL_FLAGS.contains(&a.as_str())).count();
    // ⛔ Both flags SET SOMETHING: `vyges-events` reads its floor from `VYGES_LOG` once, so they
    // land there before the first event. An explicit `VYGES_LOG` in the environment wins.
    if std::env::var_os("VYGES_LOG").is_none() {
        if all[..lead].iter().any(|a| a == "-q" || a == "--quiet") {
            std::env::set_var("VYGES_LOG", "error");
        } else if lead > 0 {
            std::env::set_var("VYGES_LOG", "debug");
        }
    }
    let args = &all[lead..];
    let code = run(args);
    if let Some(cmd) = args.first().filter(|c| COMMANDS.contains(&c.as_str())) {
        events::done(cmd, code_of(code));
    }
    code
}

fn run(args: &[String]) -> ExitCode {
    match args.first().map(String::as_str) {
        None | Some("-h") | Some("--help") => {
            print!("{USAGE}");
            ExitCode::SUCCESS
        }
        Some("-V") | Some("--version") => {
            println!("vyges-syn {} ({})", env!("CARGO_PKG_VERSION"), env!("VYGES_GIT_SHA"));
            println!("Copyright 2026 Vyges. Apache-2.0.");
            ExitCode::SUCCESS
        }
        Some("--describe") => {
            println!("{DESCRIBE}");
            ExitCode::SUCCESS
        }
        Some("ir-normalize") => ir_normalize(&args[1..]),
        Some("sv-elaborate") => sv_elaborate(&args[1..]),
        Some("sv-ranges") => sv_ranges(&args[1..]),
        Some("ir-pass") => ir_pass(&args[1..]),
        Some("synthesize") => synthesize(&args[1..]),
        Some("acd-resynth") => acd_resynth(&args[1..]),
        Some(cmd) if COMMANDS.contains(&cmd) => refuse(cmd),
        Some(other) => {
            eprintln!("vyges-syn: unknown command `{other}`\n\n{USAGE}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Rule: the trail's DONE event reports the number the process exits with.
    #[test]
    fn the_trail_reports_the_exit_code_given() {
        for n in [0, 1, 2, 3] {
            assert_eq!(code_of(ExitCode::from(n)), n);
        }
    }

    #[test]
    fn the_descriptor_is_valid_json_with_a_legal_maturity() {
        let d: serde_json::Value = serde_json::from_str(DESCRIBE).expect("descriptor is valid JSON");
        assert_eq!(d["schema"], "vyges-tool-descriptor/1.1");
        assert_eq!(d["name"], "syn");
        // Anything else is read as `discovered` and every verdict becomes `unknown`.
        let m = d["maturity"].as_str().unwrap();
        assert!(["discovered", "structured", "workflow-validated"].contains(&m), "{m}");
        // Synthesis is a transform: it makes no claim a verdict could be read from.
        assert_eq!(d["assertion"]["not_applicable"], true);

        // Rule: the command an MCP caller is handed is one this build answers. Called with no
        // arguments a built command is a usage error (2); a refused one is exit 3.
        let inv = &d["invocation"];
        let template: Vec<&str> = inv["args_template"].as_array().unwrap().iter().map(|t| t.as_str().unwrap()).collect();
        assert!(COMMANDS.contains(&template[0]), "{}", template[0]);
        assert_ne!(run(&[template[0].to_string()]), ExitCode::from(3), "`{}` is refused", template[0]);
        // The command takes no --json (it would reach the elaborator), so none may be appended.
        assert_eq!(inv["emits_json"], false);
        // Rule: a `{token}` is a required input, and every optional is a declared input.
        let props = d["inputs"]["properties"].as_object().unwrap();
        let required: Vec<&str> = d["inputs"]["required"].as_array().expect("inputs name their required parameters").iter().map(|r| r.as_str().unwrap()).collect();
        let tokens: Vec<&str> = template.iter().filter_map(|t| t.strip_prefix('{').and_then(|t| t.strip_suffix('}'))).collect();
        assert!(!tokens.is_empty(), "the command needs its inputs");
        for t in &tokens {
            assert!(required.contains(t) && props.contains_key(*t), "{t}");
        }
        for r in &required {
            assert!(tokens.contains(r), "required `{r}` is never passed");
        }
        for o in inv["optional"].as_array().into_iter().flatten() {
            assert!(props.contains_key(o["arg"].as_str().unwrap()) && o["flag"].is_string(), "{o}");
        }
        // Rule: an artifact without `field`/`from_arg` is dropped by the registry without a word.
        let artifacts = d["artifacts"].as_array().unwrap();
        assert!(!artifacts.is_empty(), "the netlist written is the point of the call");
        for a in artifacts {
            assert!(a["role"].is_string() && a["from_arg"].as_str().is_some_and(|f| props.contains_key(f)), "{a}");
        }
        assert!(!d["consumes"].as_array().unwrap().is_empty());
    }

    /// Without LEFs the netlist cannot be written (SYN-0033 at the export): refused as a usage
    /// error before anything is elaborated. Before 2026-12-06 a design ran the whole synthesis
    /// first and failed at the end (exit 1).
    #[test]
    fn synthesize_without_lefs_is_refused_before_it_starts() {
        let dir = std::env::temp_dir().join(format!("vyges-syn-nolef-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let sv = dir.join("t.sv");
        std::fs::write(&sv, "module t(input a, output y); assign y = ~a; endmodule\n").unwrap();
        let lib = dir.join("t.lib");
        std::fs::write(&lib, "library (t) {\n  cell (INV) { area : 1; pin (A) { direction : input; } \
                              pin (Y) { direction : output; function : \"!A\"; } }\n}\n").unwrap();
        let out = dir.join("t.v");
        let args: Vec<String> = ["synthesize", "--liberty", lib.to_str().unwrap(), "-o",
                                 out.to_str().unwrap(), sv.to_str().unwrap(), "--top", "t"]
            .iter().map(|s| s.to_string()).collect();
        assert_eq!(run(&args), ExitCode::from(2));
        assert!(!out.exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_usage_spells_the_engine_under_its_group() {
        // The dispatcher REFUSES a wrong group prefix, so the help must spell the right one.
        for c in COMMANDS {
            assert!(USAGE.contains(&format!("vyges physical syn {c}")), "{c}");
        }
    }
}

#[cfg(test)]
mod descriptor_args_tests {
    use super::DESCRIBE;
    /// Every advertised input reaches the command line, and every command-line token is
    /// advertised -- for the main operation and each `tools[]` entry. `vyges mcp` builds the
    /// argv from these and refuses an argument the template would drop; 0.1.51 shipped inputs
    /// that never arrived (ifp's die area, ppl's layers, fin's rules).
    #[test]
    fn every_advertised_input_reaches_the_command_line() {
        use std::collections::BTreeSet;
        let d: serde_json::Value = serde_json::from_str(DESCRIBE).expect("descriptor is valid JSON");
        let mut ops = vec![d.clone()];
        ops.extend(d["tools"].as_array().cloned().unwrap_or_default());
        for op in &ops {
            let inv = &op["invocation"];
            let mut used: BTreeSet<String> = inv["args_template"]
                .as_array()
                .expect("an args_template")
                .iter()
                .filter_map(|t| t.as_str())
                .filter(|t| t.starts_with('{') && t.ends_with('}'))
                .map(|t| t[1..t.len() - 1].to_string())
                .collect();
            if let Some(o) = inv.get("optional") {
                let o = o.as_array().expect("invocation.optional is an array of {arg, flag}");
                used.extend(o.iter().map(|x| x["arg"].as_str().expect("an arg").to_string()));
            }
            let props: BTreeSet<String> = op["inputs"]["properties"]
                .as_object()
                .expect("inputs.properties")
                .keys()
                .cloned()
                .collect();
            assert_eq!(used, props, "{}: command line vs advertised inputs", op["name"]);
        }
    }
}
