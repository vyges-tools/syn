# vyges-syn

Integrated logic synthesis from RTL to a mapped netlist, on the shared AIG core.

> **Status: in development.** `synthesize` (SystemVerilog elaborated, synthesized onto the
> libraries' cells and written as a structural Verilog netlist), `acd-resynth` (timing-driven
> resynthesis of a linked netlist), `sv-elaborate`, `sv-ranges`, `ir-pass` and `ir-normalize` are built; `run`
> refuses with exit 3. Commands are enabled one at a time as each is
> validated.

## Why this exists

Synthesis inside the suite, on the same AIG core as restructuring and formal, so a flow can run from RTL to layout without leaving it.

## Usage

```
vyges physical syn synthesize --liberty LIB... --lef TECH.lef --lef CELLS.lef -o OUT.v \
    [--hier-separator SEP] [--keep-module NAME]... [--clock-gating N [--clock-gate-cell CELL]] -- top.sv [--top NAME] [other slang arguments]
vyges physical syn sv-elaborate [--raw] [--liberty LIB]... [--hier-separator SEP] [--keep-module NAME]... -o OUT.ir <slang arguments...>
vyges physical syn sv-ranges -o OUT.json <slang arguments...>
vyges physical syn ir-pass [--liberty LIB]... <in.ir> -o OUT.ir PASS...
vyges physical syn ir-normalize <in.ir> -o OUT.ir
vyges physical syn acd-resynth --liberty LIB... --sdc SDC [--apply] [-o OUT.odb] [--verilog OUT.v] DESIGN.odb
vyges physical syn run <job>
vyges physical syn --describe
```

The netlist is flat. Names from the design join a module-instance boundary with `.` by default;
`--hier-separator /` joins them as Yosys `flatten -separator /` does (generate blocks keep `.`), and
an instance of a `--keep-module` definition is joined with `/`, as a flow that keeps that module and
then reads its netlist flat names it. Instance names are `u<N>` either way.

`--clock-gating N` puts N or more registers that share a clock and an enable behind one of the library's
latch-based clock gates: their clock stands still while they hold, and the multiplexers that fed their own
value back go. Off by default. The gate is the smallest the libraries allow, or the one
`--clock-gate-cell` names, also when `--dont-use` withholds it. Rising-edge registers only; a gate's test
pin is tied off, for scan insertion to connect.

## Events

Every command leaves a causal trail of [`vyges-events`](https://github.com/vyges-tools/events) JSON
lines on **stderr**; netlists, reports and log lines go to stdout or `-o`, so either can be parsed without the other.

| code | meaning |
|---|---|
| `SYN-INPUT` | an input could not be read or an output written (exit 2) |
| `SYN-REFUSED` | the command, or what it was asked to do, is not implemented in this build (exit 3) |
| `SYN-STEP` | one step of the command, at `debug` |
| `SYN-DONE` | every command: its status (`ok`, `finding`, `input`, `refused`) and exit code |

`-q` / `--quiet`, given before the command (after it, `-v` belongs to the
SystemVerilog frontend), raises the trail's floor to `error`; `-v` / `--verbose` lowers it to `debug`.
An explicit `VYGES_LOG` in the environment wins over both.

## Install

```
vyges install physical
```

## License

Apache-2.0. See `LICENSE` and `NOTICE`.
