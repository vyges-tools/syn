// SPDX-License-Identifier: Apache-2.0
//! The graph builder the SystemVerilog frontend drives: one method per node kind it asks for.
//!
//! Values are bundles of nets, least significant first. Every operator becomes a graph cell, constant
//! operands included: the frontend folds constant operators before it asks (sv-elab 2026-11-24,
//! `GraphBuilder::Unop`/`Biop`), and the passes fold what is left. Signals are created as buffers of
//! undefined bits (placeholders) and wired to their drivers later with `connect`.

use std::collections::HashMap;

use crate::ir::constant as k;
use crate::ir::instance::{Dff, NameInst, OtherPort, PortDirection};
use crate::ir::net::{is_const, Bundle, ControlNet, Net, Trit};
use crate::ir::parse::other;
use crate::ir::{BinOp, Graph, Kind, ShiftOp};

/// SystemVerilog unary operators.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnaryOp {
    Plus,
    Minus,
    BitwiseNot,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
    BitwiseNand,
    BitwiseNor,
    BitwiseXnor,
    LogicalNot,
    /// Anything else the frontend may pass (increments and the like).
    Other,
}

/// SystemVerilog binary operators.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinaryOp {
    Add,
    Subtract,
    Multiply,
    Divide,
    Mod,
    BinaryAnd,
    BinaryOr,
    BinaryXor,
    BinaryXnor,
    Equality,
    Inequality,
    CaseEquality,
    CaseInequality,
    GreaterThanEqual,
    GreaterThan,
    LessThanEqual,
    LessThan,
    LogicalAnd,
    LogicalOr,
    LogicalShiftLeft,
    LogicalShiftRight,
    ArithmeticShiftLeft,
    ArithmeticShiftRight,
    /// `**`: only the forms the reference maps (see `power`).
    Power,
    Other,
}

/// A failure the elaboration stops on: its message id and text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElabError {
    pub code: u32,
    pub message: String,
}

fn err<T>(code: u32, message: &str) -> Result<T, ElabError> {
    Err(ElabError { code, message: message.to_string() })
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PortDir {
    Input,
    Output,
    InOut,
}

#[derive(Clone, Debug)]
pub struct PortConnection {
    pub name: String,
    pub direction: PortDir,
    pub value: Bundle,
}

/// A module instance the frontend did not dissolve (sv-elab `should_dissolve`: one with an `inout`
/// port connection, or a kept one): its module's graph is inlined at the end of elaboration
/// (`super::inline`).
#[derive(Clone, Debug)]
pub struct KeptInstance {
    /// The module's graph id (sv-elab `module_type_id`): `name$path`, or the name at the top.
    pub module: String,
    pub ports: Vec<PortConnection>,
}

pub type R = Result<Bundle, ElabError>;

fn to_const(b: &[Net]) -> Vec<Trit> {
    b.iter().map(|n| n.const_trit()).collect()
}

fn from_const(c: &[Trit]) -> Bundle {
    c.iter().map(|&t| Net::from_trit(t)).collect()
}

/// A constant cut or padded to `w` bits: sign-padded (with the top bit, even an undefined one)
/// when signed, zero-padded otherwise.
fn extend_const(c: &[Trit], signed: bool, w: u64) -> Vec<Trit> {
    let w = w as usize;
    if c.len() >= w {
        return c[..w].to_vec();
    }
    let fill = if signed && !c.is_empty() { *c.last().unwrap() } else { Trit::Zero };
    let mut v = c.to_vec();
    v.resize(w, fill);
    v
}

fn zero_extend(b: &[Net], w: u64) -> Bundle {
    assert!(w as usize >= b.len(), "zero extension narrows");
    let mut v = b.to_vec();
    v.resize(w as usize, Net::ZERO);
    v
}

fn sign_extend(b: &[Net], w: u64) -> Bundle {
    assert!(w as usize >= b.len() && !b.is_empty(), "sign extension narrows or of an empty value");
    let mut v = b.to_vec();
    v.resize(w as usize, *b.last().unwrap());
    v
}

fn extend_to(b: &[Net], signed: bool, w: u64) -> Bundle {
    if signed {
        sign_extend(b, w)
    } else {
        zero_extend(b, w)
    }
}

/// Widen (never narrow) to `w`.
fn widen(v: &mut Bundle, signed: bool, w: u64) {
    if (v.len() as u64) < w {
        *v = extend_to(v, signed, w);
    }
}

pub struct Backend {
    pub graph: Graph,
    /// The module this graph elaborates (sv-elab `module_type_id`); empty for the top's graph.
    pub module: String,
    /// The instances in this graph the frontend did not dissolve, in request order.
    pub kept: Vec<KeptInstance>,
    /// Each negation made here, result to operand (both of the result's width).
    negated: HashMap<Bundle, Bundle>,
}

impl Default for Backend {
    fn default() -> Self {
        Self::new()
    }
}

impl Backend {
    pub fn new() -> Self {
        Backend { graph: Graph::new(), module: String::new(), kept: Vec::new(), negated: HashMap::new() }
    }

    fn add(&mut self, kind: Kind) -> Bundle {
        self.graph.add(kind)
    }

    fn not(&mut self, a: Bundle) -> Bundle {
        self.add(Kind::Not(a))
    }

    fn bin(&mut self, op: BinOp, a: Bundle, b: Bundle) -> Bundle {
        self.add(Kind::Bin(op, a, b))
    }

    pub fn unop(&mut self, op: UnaryOp, a: Bundle, a_signed: bool, y_width: u64) -> R {
        use UnaryOp::*;
        if y_width == 0 {
            return Ok(Vec::new());
        }
        match op {
            // Identity; widened when the result is wider, never cut.
            Plus => {
                if y_width > a.len() as u64 {
                    return Ok(extend_to(&a, a_signed, y_width));
                }
                Ok(a)
            }
            // Two's complement: ~a + 1 over the widened operand.
            Minus => {
                let ext = extend_to(&a, a_signed, y_width);
                let inv = self.not(ext.clone());
                let sum = self.add(Kind::Adc(inv, vec![Net::ZERO; y_width as usize], Net::ONE));
                let r = sum[..y_width as usize].to_vec();
                self.negated.insert(r.clone(), ext);
                Ok(r)
            }
            BitwiseNot => {
                let ext = extend_to(&a, a_signed, y_width);
                Ok(self.not(ext))
            }
            // Reductions: a chain of two-input cells, least significant bit first. Over no bits the
            // result is one constant-0 bit, whatever the operator and the result width.
            BitwiseAnd | BitwiseOr | BitwiseXor | BitwiseNand | BitwiseNor | BitwiseXnor => {
                if a.is_empty() {
                    return Ok(vec![Net::ZERO]);
                }
                let gate = match op {
                    BitwiseAnd | BitwiseNand => BinOp::And,
                    BitwiseOr | BitwiseNor => BinOp::Or,
                    _ => BinOp::Xor,
                };
                let mut r = a[0];
                for &bit in &a[1..] {
                    r = self.bin(gate, vec![r], vec![bit])[0];
                }
                if matches!(op, BitwiseNand | BitwiseNor | BitwiseXnor) {
                    r = self.not(vec![r])[0];
                }
                Ok(zero_extend(&[r], y_width))
            }
            LogicalNot => {
                if a.is_empty() {
                    // Vacuously true, cut or padded to the result.
                    let mut v = vec![Net::ONE];
                    v.resize(y_width as usize, Net::ZERO);
                    return Ok(v);
                }
                let mut any = a[0];
                for &bit in &a[1..] {
                    any = self.bin(BinOp::Or, vec![any], vec![bit])[0];
                }
                let r = self.not(vec![any])[0];
                Ok(zero_extend(&[r], y_width))
            }
            Other => err(70, "Unsupported unary operator"),
        }
    }

    pub fn biop(&mut self, op: BinaryOp, a: Bundle, b: Bundle, a_signed: bool, b_signed: bool, y_width: u64) -> R {
        use BinaryOp::*;
        let (mut a, mut b) = (a, b);
        let both_signed = a_signed && b_signed;
        let y = y_width;
        let cmp_w = |a: &Bundle, b: &Bundle| a.len().max(b.len()) as u64;
        let r = match op {
            BinaryAnd | BinaryOr | BinaryXor | BinaryXnor => {
                widen(&mut a, a_signed, y);
                widen(&mut b, b_signed, y);
                match op {
                    BinaryAnd => self.bin(BinOp::And, a, b),
                    BinaryOr => self.bin(BinOp::Or, a, b),
                    BinaryXor => self.bin(BinOp::Xor, a, b),
                    _ => {
                        let x = self.bin(BinOp::Xor, a, b);
                        self.not(x)
                    }
                }
            }
            Add => {
                widen(&mut a, a_signed, y);
                widen(&mut b, b_signed, y);
                self.add(Kind::Adc(a, b, Net::ZERO))[..y as usize].to_vec()
            }
            // a + ~b + 1
            Subtract => {
                widen(&mut a, a_signed, y);
                widen(&mut b, b_signed, y);
                let nb = self.not(b);
                self.add(Kind::Adc(a, nb, Net::ONE))[..y as usize].to_vec()
            }
            Multiply => {
                let w = (a.len() as u64).max(b.len() as u64).max(y);
                widen(&mut a, a_signed, w);
                widen(&mut b, b_signed, w);
                let mut r = self.bin(BinOp::Mul, a, b);
                r.truncate(y as usize);
                r
            }
            Divide | Mod => {
                widen(&mut a, a_signed, y);
                widen(&mut b, b_signed, y);
                let signed = a_signed || b_signed;
                let cell = match (op, signed) {
                    (Divide, true) => BinOp::SDivTrunc,
                    (Divide, false) => BinOp::UDiv,
                    (_, true) => BinOp::SModTrunc,
                    (_, false) => BinOp::UMod,
                };
                self.bin(cell, a, b)
            }
            Equality | CaseEquality | Inequality | CaseInequality => {
                let w = cmp_w(&a, &b);
                widen(&mut a, a_signed, w);
                widen(&mut b, b_signed, w);
                let mut r = self.bin(BinOp::Eq, a, b);
                if matches!(op, Inequality | CaseInequality) {
                    r = self.not(r);
                }
                zero_extend(&r, y)
            }
            // a < b; a <= b is !(b < a); a > b is b < a; a >= b is !(a < b).
            LessThan | LessThanEqual | GreaterThan | GreaterThanEqual => {
                let w = cmp_w(&a, &b);
                widen(&mut a, a_signed, w);
                widen(&mut b, b_signed, w);
                let lt = if both_signed { BinOp::SLt } else { BinOp::ULt };
                let r = match op {
                    LessThan => self.bin(lt, a, b),
                    LessThanEqual => {
                        let gt = self.bin(lt, b, a);
                        self.not(gt)
                    }
                    GreaterThan => self.bin(lt, b, a),
                    _ => {
                        let l = self.bin(lt, a, b);
                        self.not(l)
                    }
                };
                zero_extend(&r, y)
            }
            // Each side reduced to a bool by an OR chain (the left first), then combined.
            LogicalAnd | LogicalOr => {
                let mut a_bool = a[0];
                for &bit in &a[1..] {
                    a_bool = self.bin(BinOp::Or, vec![a_bool], vec![bit])[0];
                }
                let mut b_bool = b[0];
                for &bit in &b[1..] {
                    b_bool = self.bin(BinOp::Or, vec![b_bool], vec![bit])[0];
                }
                let gate = if op == LogicalAnd { BinOp::And } else { BinOp::Or };
                let r = self.bin(gate, vec![a_bool], vec![b_bool]);
                zero_extend(&r, y)
            }
            LogicalShiftLeft | LogicalShiftRight | ArithmeticShiftLeft | ArithmeticShiftRight => {
                widen(&mut a, a_signed, y);
                let s = match op {
                    LogicalShiftLeft | ArithmeticShiftLeft => ShiftOp::Shl,
                    ArithmeticShiftRight if a_signed => ShiftOp::SShr,
                    _ => ShiftOp::UShr,
                };
                self.add(Kind::Shift(s, a, b, 1))
            }
            Power => return self.power(a, b, a_signed, b_signed, y),
            Other => return err(71, "Unsupported binary operator"),
        };
        Ok(r)
    }

    /// `a ** b` as the reference maps it. sv-elab folds a constant expression before it reaches a
    /// backend (`EvalContext::operator()`), and hands any other `**` on as a `$pow` cell; Yosys
    /// (`opt_expr`, 0.68) rewrites a `$pow` whose base is a constant power of two 2^k, unsigned or
    /// positive, and whose exponent is unsigned, as `1 << (k * b)` (k = 1: `1 << b`), and its techmap
    /// refuses every other `$pow` (`_90_pow`: `_TECHMAP_FAIL_`). Refused here the same way.
    ///
    /// ⛔ DIVERGENCE (register: the run-time `**`, user decision 2026-11-20): the reference `syn`
    /// refuses every `**` that reaches its backend (SYN-0071), constant operands included (the
    /// frontend's constant folding has no case for it). Both operands constant still fold here, as
    /// slang folds a constant `**` (`fold_power`): the one constant fold this backend keeps.
    fn power(&mut self, a: Bundle, b: Bundle, a_signed: bool, b_signed: bool, y: u64) -> R {
        if is_const(&a) && is_const(&b) {
            return Ok(from_const(&Self::fold_power(&to_const(&a), &to_const(&b), a_signed, b_signed, y)));
        }
        if !is_const(&a) || b_signed {
            return err(71, "Unsupported power: only a constant power-of-two base with an unsigned exponent is mapped (as the reference maps it)");
        }
        let c = to_const(&a);
        let ones: Vec<usize> = c.iter().enumerate().filter(|(_, &t)| t == Trit::One).map(|(i, _)| i).collect();
        let onehot = ones.len() == 1 && c.iter().all(|&t| t != Trit::Undef);
        if !onehot || (a_signed && ones[0] == c.len() - 1) {
            return err(71, "Unsupported power: only a constant power-of-two base with an unsigned exponent is mapped (as the reference maps it)");
        }
        let k = ones[0];
        let amount = if k == 1 {
            b
        } else {
            // `$mul` of the constant k (the base's width) and b, kept to the result width.
            let mut kc: Bundle = (0..c.len()).map(|i| if i < usize::BITS as usize && (k >> i) & 1 == 1 { Net::ONE } else { Net::ZERO }).collect();
            let mut bb = b;
            let w = (kc.len() as u64).max(bb.len() as u64).max(y);
            widen(&mut kc, false, w);
            widen(&mut bb, false, w);
            let mut r = self.bin(BinOp::Mul, kc, bb);
            r.truncate(y as usize);
            r
        };
        Ok(self.add(Kind::Shift(ShiftOp::Shl, zero_extend(&[Net::ONE], y), amount, 1)))
    }

    /// A constant `a ** b`, as the reference's frontend folds it (slang `SVInt::pow`, IEEE 1800
    /// table 11-4). `a` is context-determined (extended to the result width `y`, sign by its own
    /// signedness), `b` self-determined. In order: any unknown bit gives all-x; `0**0` is 1, `0**-b`
    /// all-x, `0**b` 0; `a**0` and `1**b` are 1; a signed `-1` gives -1 for an odd `b`, else 1; any
    /// other `a` to a negative `b` is 0; otherwise `a^b` kept to `y` bits (a negative `a` included:
    /// slang negates, raises and re-negates, which is the same two's-complement product).
    fn fold_power(ac: &[Trit], bc: &[Trit], a_signed: bool, b_signed: bool, y: u64) -> Vec<Trit> {
        let yu = y as usize;
        let fill = |t: Trit| vec![t; yu];
        let int = |v: u64| extend_const(&[if v == 1 { Trit::One } else { Trit::Zero }], false, y);
        if ac.iter().chain(bc).any(|&t| t == Trit::Undef) {
            return fill(Trit::Undef);
        }
        let a = extend_const(ac, a_signed, y);
        let zero = |c: &[Trit]| c.iter().all(|&t| t == Trit::Zero);
        let b_neg = b_signed && bc.last() == Some(&Trit::One);
        let b_odd = bc.first() == Some(&Trit::One);
        if zero(&a) {
            return if zero(bc) { int(1) } else if b_neg { fill(Trit::Undef) } else { int(0) };
        }
        if zero(bc) || a.iter().skip(1).all(|&t| t == Trit::Zero) {
            return int(1);
        }
        if a_signed && a.iter().all(|&t| t == Trit::One) {
            return if b_odd { fill(Trit::One) } else { int(1) };
        }
        if b_neg {
            return int(0);
        }
        let mut r = int(1);
        // Square-and-multiply over b's bits, most significant first; every product kept to y bits.
        for &t in bc.iter().rev() {
            r = k::mul(&r, &r)[..yu].to_vec();
            if t == Trit::One {
                r = k::mul(&r, &a)[..yu].to_vec();
            }
        }
        r
    }

    /// The frontend selects `a` on 0; the cell selects its first operand on 1: swapped.
    pub fn mux(&mut self, a: Bundle, b: Bundle, s: Net) -> R {
        Ok(self.add(Kind::Mux(s, b, a)))
    }

    /// Bits `s .. s + width` of `a`, by a right shift; a signed negative `s` is a left shift by `-s`.
    ///
    /// DIVERGENCE D7: the reference drops `s_signed` and shifts right by the bit pattern. The
    /// frontend writes a variable index or part select as a shift by the NEGATED index
    /// (`AddressingResolver::shift_up_bitwise`), so there every write but the one at index 0 landed
    /// nowhere. Bits that come from outside `a` are the op's fill on a right shift, 0 on a left one
    /// (for `xshr` a legal choice: they are undefined).
    fn shift_right(&mut self, op: ShiftOp, a: Bundle, s: Bundle, s_signed: bool, width: u64) -> R {
        let w = (width as usize).max(a.len()) as u64;
        let a = zero_extend(&a, w);
        let sign = if s_signed { s.last().copied().unwrap_or(Net::ZERO) } else { Net::ZERO };
        if sign == Net::ZERO {
            let r = self.add(Kind::Shift(op, a, s, 1));
            return Ok(r[..width as usize].to_vec());
        }
        // -s: the value this module negated to make s, when it did, instead of a second negation.
        let up = match self.negated.get(&s) {
            Some(x) => x.clone(),
            None => {
                let n = s.len() as u64;
                self.unop(UnaryOp::Minus, s.clone(), true, n)?
            }
        };
        let left = self.add(Kind::Shift(ShiftOp::Shl, a.clone(), up.clone(), 1))[..width as usize].to_vec();
        // An index that is never negative: s <= 0, and a shift by 0 is the same either way.
        if up.last() == Some(&Net::ZERO) {
            return Ok(left);
        }
        let right = self.add(Kind::Shift(op, a, s, 1))[..width as usize].to_vec();
        self.mux(right, left, sign)
    }

    pub fn shift(&mut self, a: Bundle, s: Bundle, s_signed: bool, width: u64) -> R {
        self.shift_right(ShiftOp::UShr, a, s, s_signed, width)
    }

    pub fn shiftx(&mut self, a: Bundle, s: Bundle, s_signed: bool, width: u64) -> R {
        self.shift_right(ShiftOp::XShr, a, s, s_signed, width)
    }

    /// `a` placed in slot `s` of `2^|s|` slots: a left shift by `s` times `|a|`.
    pub fn demux(&mut self, a: Bundle, s: Bundle) -> R {
        let out_width = (a.len() as u64) << s.len();
        let stride = a.len() as u32;
        let a = zero_extend(&a, out_width);
        Ok(self.add(Kind::Shift(ShiftOp::Shl, a, s, stride)))
    }

    /// A mux per run of bits sharing one select net.
    pub fn bwmux(&mut self, a: Bundle, b: Bundle, s: Bundle) -> R {
        let mut out = Vec::with_capacity(a.len());
        let mut base = 0;
        while base < a.len() {
            let mut width = 1;
            while base + width < s.len() && s[base + width] == s[base] {
                width += 1;
            }
            let m = self.mux(a[base..base + width].to_vec(), b[base..base + width].to_vec(), s[base])?;
            out.extend(m);
            base += width;
        }
        Ok(out)
    }

    /// Slot `s` of `a` cut into `2^|s|` slots: a right shift by `s` times the slot width.
    pub fn bmux(&mut self, a: Bundle, s: Bundle) -> R {
        let width = a.len() >> s.len();
        let r = self.add(Kind::Shift(ShiftOp::UShr, a, s, width as u32));
        Ok(r[..width].to_vec())
    }

    /// A buffer of undefined bits, wired later; named when the name is public.
    pub fn add_placeholder_signal(&mut self, width: u64, name: &str, public_name: bool) -> R {
        let sig = self.add(Kind::Buffer(vec![Net::UNDEF; width as usize]));
        if public_name && !name.is_empty() {
            let w = sig.len() as u32;
            self.add(Kind::Name(Box::new(NameInst { name: name.to_string(), value: sig.clone(), from: 0, to: w, tentative: false, is_vector: w > 1 })));
        }
        Ok(sig)
    }

    pub fn add_input(&mut self, name: &str, signal: Bundle) -> Result<(), ElabError> {
        let input = self.add(Kind::Input(name.to_string(), signal.len() as u32));
        self.connect(&signal, &input)
    }

    pub fn add_output(&mut self, name: &str, signal: Bundle) -> Result<(), ElabError> {
        self.add(Kind::Output(name.to_string(), signal));
        Ok(())
    }

    /// A module instance the frontend did not dissolve: recorded, and its module's graph inlined
    /// after elaboration (`super::inline`). ⛔ DIVERGENCE (syn register D6): the reference `syn`
    /// refuses it (code 97, sv-elab built without Yosys); the Yosys flow it is scored against keeps
    /// the module and `flatten`s it, which is what the inlining reproduces. Library cells do not
    /// come here; they arrive as blackboxes.
    pub fn add_instance(&mut self, module: &str, ports: Vec<PortConnection>) -> Result<(), ElabError> {
        self.kept.push(KeptInstance { module: module.to_string(), ports });
        Ok(())
    }

    /// An opaque cell; its output ports' placeholders are wired to its outputs in port order.
    pub fn instantiate_blackbox(&mut self, cell_type: &str, ports: Vec<PortConnection>) -> Result<(), ElabError> {
        let cell_ports = ports
            .iter()
            .map(|pc| {
                let width = pc.value.len() as u32;
                let (direction, value) = match pc.direction {
                    PortDir::Input => (PortDirection::Input, pc.value.clone()),
                    PortDir::Output => (PortDirection::Output, Vec::new()),
                    PortDir::InOut => (PortDirection::InOut, pc.value.clone()),
                };
                OtherPort { name: pc.name.clone(), direction, width, value }
            })
            .collect();
        let outputs = self.add(Kind::Other(Box::new(other(cell_type.to_string(), cell_ports))));
        let mut off = 0;
        for pc in &ports {
            if pc.direction == PortDir::Output {
                let w = pc.value.len();
                self.connect(&pc.value, &outputs[off..off + w])?;
                off += w;
            }
        }
        Ok(())
    }

    /// Point each placeholder bit's buffer at its driver.
    pub fn connect(&mut self, target: &[Net], source: &[Net]) -> Result<(), ElabError> {
        for (i, &t) in target.iter().enumerate() {
            let (id, offset) = self.graph.resolve(t);
            let inst = self.graph.inst_mut(id);
            assert!(matches!(inst.kind, Kind::Buffer(_)), "connect to a non-placeholder");
            inst.kind.set(crate::ir::instance::Pin::V(offset), source[i]);
        }
        Ok(())
    }

    fn dff(&mut self, d: &[Net], clock: ControlNet, clear: ControlNet, enable: ControlNet, clear_value: Vec<Trit>, q: &[Net]) -> Result<(), ElabError> {
        let w = d.len();
        let out = self.add(Kind::Dff(Box::new(Dff {
            data: d.to_vec(),
            clock,
            clear,
            reset: ControlNet::ZERO,
            enable,
            init_value: vec![Trit::Undef; w],
            reset_value: vec![Trit::Undef; w],
            clear_value,
        })));
        self.connect(q, &out)
    }

    pub fn add_dff(&mut self, clk: &[Net], d: &[Net], q: &[Net], clk_polarity: bool) -> Result<(), ElabError> {
        let clock = ControlNet::with_polarity(as_net(clk), clk_polarity);
        self.dff(d, clock, ControlNet::ZERO, ControlNet::ONE, vec![Trit::Undef; d.len()], q)
    }

    pub fn add_dffe(&mut self, clk: &[Net], en: &[Net], d: &[Net], q: &[Net], clk_polarity: bool, en_polarity: bool) -> Result<(), ElabError> {
        let clock = ControlNet::with_polarity(as_net(clk), clk_polarity);
        let enable = ControlNet::with_polarity(as_net(en), en_polarity);
        self.dff(d, clock, ControlNet::ZERO, enable, vec![Trit::Undef; d.len()], q)
    }

    /// An asynchronous load of a constant is a clear to that constant.
    #[allow(clippy::too_many_arguments)]
    pub fn add_aldff(&mut self, clk: &[Net], aload: &[Net], d: &[Net], q: &[Net], ad: &[Net], clk_polarity: bool, aload_polarity: bool) -> Result<(), ElabError> {
        let clock = ControlNet::with_polarity(as_net(clk), clk_polarity);
        let clear = ControlNet::with_polarity(as_net(aload), aload_polarity);
        if !is_const(ad) {
            return err(91, "Flops with non-constant asynchronous load unsupported");
        }
        self.dff(d, clock, clear, ControlNet::ONE, to_const(ad), q)
    }

    /// As `add_aldff`, with an enable: one flop, clear to the constant load, enable on its own pin.
    #[allow(clippy::too_many_arguments)]
    pub fn add_aldffe(
        &mut self,
        clk: &[Net],
        en: &[Net],
        aload: &[Net],
        d: &[Net],
        q: &[Net],
        ad: &[Net],
        clk_polarity: bool,
        en_polarity: bool,
        aload_polarity: bool,
    ) -> Result<(), ElabError> {
        let clock = ControlNet::with_polarity(as_net(clk), clk_polarity);
        let clear = ControlNet::with_polarity(as_net(aload), aload_polarity);
        let enable = ControlNet::with_polarity(as_net(en), en_polarity);
        if !is_const(ad) {
            return err(91, "Flops with non-constant asynchronous load unsupported");
        }
        self.dff(d, clock, clear, enable, to_const(ad), q)
    }

    /// Memories are not supported: each memory request is refused with the reference's code.
    pub fn add_memory(&mut self) -> Result<(), ElabError> {
        err(92, "Memories are unsupported")
    }

    pub fn add_read_port(&mut self) -> Result<(), ElabError> {
        err(93, "Memories are unsupported")
    }

    pub fn add_write_port(&mut self) -> Result<(), ElabError> {
        err(94, "Memories are unsupported")
    }

    pub fn add_memory_init(&mut self) -> Result<(), ElabError> {
        err(95, "Memories are unsupported")
    }

    /// A flop with an asynchronous set and an asynchronous clear (sv-elab 2026-11-24 infers them):
    /// refused, as the reference refuses it.
    pub fn add_dffsre(&mut self) -> Result<(), ElabError> {
        err(96, "Flops with asynchronous set/reset are unsupported")
    }

    pub fn add_dual_edge_aldff(&mut self) -> Result<(), ElabError> {
        err(72, "Flops with a dual-edge asynchronous load are unsupported")
    }
}

fn as_net(v: &[Net]) -> Net {
    assert_eq!(v.len(), 1, "a one-bit value");
    v[0]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn konst(v: u64, w: usize) -> Bundle {
        (0..w).map(|i| if (v >> i) & 1 == 1 { Net::ONE } else { Net::ZERO }).collect()
    }
    fn ops(b: &Backend, op: &str) -> usize {
        b.graph.dump().lines().filter(|l| l.contains(&format!(" {op} "))).count()
    }

    // Rule (sv-elab `AddressingResolver::shift_up_bitwise` / `shift_down_bitwise`, which pass a signed
    // amount, negated for a write; Yosys `$shift` / `$shiftx` with B_SIGNED): bit i of the result is
    // bit i + s of `a`, for s of either sign, and 0 (`shift`) or undefined (`shiftx`) from outside it.
    // The reference drops the sign (D7). Every amount, given directly and as a negation.
    #[test]
    fn a_signed_shift_amount_moves_bits_either_way() {
        use crate::ir::eval::Eval;
        use crate::ir::Trit;
        const A: u64 = 0b1011_0010_0110;
        for (negated, undefined, width) in [(false, false, 12), (true, false, 12), (false, true, 12), (true, true, 9), (false, false, 16)] {
            let mut b = Backend::new();
            let (a, x) = (b.add(Kind::Input("a".into(), 12)), b.add(Kind::Input("x".into(), 5)));
            let s = if negated { b.unop(UnaryOp::Minus, x, true, 5).unwrap() } else { x };
            let y = if undefined { b.shiftx(a, s, true, width) } else { b.shift(a, s, true, width) }.unwrap();
            assert_eq!(y.len(), width as usize);
            b.add(Kind::Output("y".into(), y));
            let mut e = Eval::new(&b.graph);
            e.set_input_u64("a", 12, A);
            for v in 0..32u64 {
                e.set_input_u64("x", 5, v);
                let signed = if v >= 16 { v as i64 - 32 } else { v as i64 };
                // -(-16) in 5 bits is -16 again: the pattern the shift is given
                let amount = if negated && signed != -16 { -signed } else { signed };
                for (i, got) in e.output("y").into_iter().enumerate() {
                    let from = i as i64 + amount;
                    let want = (0..12).contains(&from).then(|| (A >> from) & 1 == 1);
                    match want {
                        Some(w) => assert_eq!(got, if w { Trit::One } else { Trit::Zero }, "x={v} bit {i} negated={negated}"),
                        None if undefined => {}
                        None => assert_eq!(got, Trit::Zero, "x={v} bit {i} from outside, negated={negated}"),
                    }
                }
            }
        }
    }

    // Rule (as above): source-level index forms against the language: a variable index or part
    // select, written and read, up and down, on descending and ascending ranges and on array
    // elements; a write outside the vector changes nothing. Found by equivalence checking
    // OpenTitan's `prim_trivium` (`state_seed[state_idx_q * PartialSeedWidth +: PartialSeedWidth]`).
    #[test]
    fn variable_index_writes_and_reads_follow_the_language() {
        use crate::ir::eval::Eval;
        use crate::ir::Trit;
        const SRC: &str = "\
module t(input logic [3:0] i, input logic [3:0] s, input logic [12:0] q, input logic [3:14] r,
         output logic [12:0] up, dn, one, off, output logic [3:14] asc, output logic [3:14] ascp,
         output logic [3:0] rup, output logic rasc, output logic [2:0][3:0] arr, output logic [0:2][3:0] arra);
  always_comb begin up = q; up[i * 4 +: 4] = s; end
  always_comb begin dn = q; dn[i -: 4] = s; end
  always_comb begin one = q; one[i] = s[0]; end
  always_comb begin off = q; off[i - 4'd3] = s[1]; end
  always_comb begin asc = r; asc[i] = s[0]; end
  always_comb begin ascp = r; ascp[i +: 4] = s; end
  assign rup = q[i +: 4];
  assign rasc = r[i];
  always_comb begin arr = q[11:0]; arr[i[1:0]] = s; end
  always_comb begin arra = q[11:0]; arra[i[1:0]] = s; end
endmodule
";
        let dir = std::env::temp_dir().join(format!("vyges-syn-index-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let src = dir.join("t.sv");
        std::fs::write(&src, SRC).unwrap();
        let args = [src.to_string_lossy().into_owned(), "--top".into(), "t".into()];
        let g = crate::synthesis::elaborate(&args, &crate::library::Libraries::default(), &Default::default()).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        let mut e = Eval::new(&g);
        let bit = |v: u64, k: i64| (v >> k) & 1 == 1;
        for (q, r) in [(0x0a5c, 0x3c6u64), (0x15a3, 0xc39)] {
            for i in 0..16i64 {
                for s in 0..16u64 {
                    e.set_input_u64("q", 13, q);
                    e.set_input_u64("r", 12, r);
                    e.set_input_u64("i", 4, i as u64);
                    e.set_input_u64("s", 4, s);
                    // (port, width, base value, the written bit offsets, least significant first)
                    let asc = |k: i64| 14 - k; // offset of element k of a [3:14] vector
                    let writes: [(&str, i64, u64, Vec<i64>, u64); 8] = [
                        ("up", 13, q, (0..4).map(|k| i * 4 + k).collect(), s),
                        ("dn", 13, q, (0..4).map(|k| i - 3 + k).collect(), s),
                        ("one", 13, q, vec![i], s & 1),
                        ("off", 13, q, vec![(i - 3).rem_euclid(16)], (s >> 1) & 1),
                        ("asc", 12, r, vec![asc(i)], s & 1),
                        ("ascp", 12, r, (0..4).map(|k| asc(i + 3) + k).collect(), s),
                        ("arr", 12, q & 0xfff, (0..4).map(|k| (i & 3) * 4 + k).collect(), s),
                        ("arra", 12, q & 0xfff, (0..4).map(|k| (2 - (i & 3)) * 4 + k).collect(), s),
                    ];
                    for (port, width, base, at, v) in writes {
                        let mut want: Vec<bool> = (0..width).map(|k| bit(base, k)).collect();
                        for (k, &o) in at.iter().enumerate() {
                            if (0..width).contains(&o) {
                                want[o as usize] = bit(v, k as i64);
                            }
                        }
                        let want: Vec<Trit> = want.into_iter().map(|b| if b { Trit::One } else { Trit::Zero }).collect();
                        assert_eq!(e.output(port), want, "{port} at i={i} s={s:#x} q={q:#x} r={r:#x}");
                    }
                    // reads: undefined from outside, so only the bits inside are checked
                    for (k, got) in e.output("rup").into_iter().enumerate() {
                        if i + (k as i64) < 13 {
                            assert_eq!(got == Trit::One, bit(q, i + k as i64), "rup[{k}] at {i}");
                        }
                    }
                    if (3..=14).contains(&i) {
                        assert_eq!(e.output("rasc")[0] == Trit::One, bit(r, asc(i)), "rasc at {i}");
                    }
                }
            }
        }
    }

    // Rule (sv-elab `EvalContext::operator()` + Yosys `opt_expr`, 0.68, as ORFS runs them): sv-elab
    // folds a constant `**` itself and hands any other on as `$pow`; Yosys rewrites a `$pow` whose base
    // is a constant 2^k (unsigned, or signed and positive) and whose exponent is unsigned as
    // `1 << (k * b)` (k = 1: `1 << b`); its techmap refuses every other `$pow` (`_TECHMAP_FAIL_`).
    // Witness: CoralNPU's FPU, `2**fpnew_pkg::exp_bits(dst_fmt_q2)` with a run-time format.
    #[test]
    fn power_maps_a_power_of_two_base_as_a_shift_and_refuses_the_rest() {
        use BinaryOp::Power;
        // Constant operands fold: 2**5, 3**4, and 3**5 kept to 8 bits.
        let mut b = Backend::new();
        assert_eq!(b.biop(Power, konst(2, 32), konst(5, 32), true, false, 32).unwrap(), konst(32, 32));
        assert_eq!(b.biop(Power, konst(3, 32), konst(4, 32), true, false, 8).unwrap(), konst(81, 8));
        assert_eq!(b.biop(Power, konst(3, 32), konst(5, 32), true, false, 8).unwrap(), konst(243, 8));
        // The rest of the constant table (slang `SVInt::pow`): a signed negative base, a signed
        // negative exponent, 0 and -1 and 1 as bases, and an unknown bit.
        let neg = |v: i64, w: usize| konst(v as u64 & ((1u64 << w) - 1), w);
        assert_eq!(b.biop(Power, neg(-2, 8), konst(3, 8), true, false, 8).unwrap(), neg(-8, 8));
        assert_eq!(b.biop(Power, neg(-3, 8), konst(2, 8), true, false, 8).unwrap(), konst(9, 8));
        assert_eq!(b.biop(Power, konst(2, 8), neg(-1, 8), false, true, 8).unwrap(), konst(0, 8));
        assert_eq!(b.biop(Power, konst(1, 8), neg(-3, 8), false, true, 8).unwrap(), konst(1, 8));
        assert_eq!(b.biop(Power, neg(-1, 8), neg(-3, 8), true, true, 8).unwrap(), neg(-1, 8));
        assert_eq!(b.biop(Power, neg(-1, 8), konst(4, 8), true, false, 8).unwrap(), konst(1, 8));
        assert_eq!(b.biop(Power, konst(0, 8), konst(0, 8), false, false, 8).unwrap(), konst(1, 8));
        assert_eq!(b.biop(Power, konst(0, 8), konst(3, 8), false, false, 8).unwrap(), konst(0, 8));
        assert_eq!(b.biop(Power, konst(0, 8), neg(-3, 8), false, true, 8).unwrap(), vec![Net::UNDEF; 8]);
        // Unsigned 0xff is 255, not -1: 255**3 kept to 8 bits.
        assert_eq!(b.biop(Power, konst(255, 8), konst(3, 8), false, false, 8).unwrap(), konst(255, 8));
        // A signed literal 2 (positive) with a run-time unsigned exponent: one shift of 1, no multiply.
        let mut b = Backend::new();
        let e = b.add_placeholder_signal(4, "", false).unwrap();
        let r = b.biop(Power, konst(2, 32), e.clone(), true, false, 16).unwrap();
        assert_eq!(r.len(), 16);
        assert_eq!((ops(&b, "shl"), ops(&b, "mul")), (1, 0));
        // Base 4 = 2^2: a multiply by 2 and a shift.
        let mut b = Backend::new();
        let e = b.add_placeholder_signal(4, "", false).unwrap();
        b.biop(Power, konst(4, 32), e, false, false, 16).unwrap();
        assert_eq!((ops(&b, "shl"), ops(&b, "mul")), (1, 1));
        // Refused, as the reference's techmap refuses them: base 3, a run-time base, a signed
        // exponent, and a signed base whose one set bit is its sign bit (negative).
        let mut b = Backend::new();
        let e = b.add_placeholder_signal(4, "", false).unwrap();
        assert_eq!(b.biop(Power, konst(3, 32), e.clone(), false, false, 16).unwrap_err().code, 71);
        assert_eq!(b.biop(Power, e.clone(), konst(2, 32), false, false, 16).unwrap_err().code, 71);
        assert_eq!(b.biop(Power, konst(2, 32), e.clone(), true, true, 16).unwrap_err().code, 71);
        assert_eq!(b.biop(Power, konst(8, 4), e, true, false, 16).unwrap_err().code, 71);
    }

    // Rule (reference `syn/src/elab/backend_builder.cc` at OpenROAD b6cfa691, sv-elab 2026-11-24): the
    // backend no longer folds an operator whose operands are all constant; that folding moved into the
    // frontend (`GraphBuilder::Unop`/`Biop` fold before they ask the backend, with their own rules for
    // x bits), so a request that still reaches the backend with constant operands is built as a cell
    // like any other and the passes fold it. `**` is the exception: see `power` (a divergence).
    #[test]
    fn operators_with_constant_operands_are_cells_not_folded_here() {
        use BinaryOp::*;
        let mut b = Backend::new();
        let y = b.biop(Add, konst(1, 4), konst(2, 4), false, false, 4).unwrap();
        assert_eq!(y.len(), 4);
        assert_ne!(y, konst(3, 4), "folded in the backend");
        assert_eq!(ops(&b, "adc"), 1, "{}", b.graph.dump());
        b.biop(BinaryAnd, konst(5, 4), konst(3, 4), false, false, 4).unwrap();
        assert_eq!(ops(&b, "and"), 1, "{}", b.graph.dump());
        b.biop(Equality, konst(5, 4), konst(5, 4), false, false, 1).unwrap();
        assert_eq!(ops(&b, "eq"), 1, "{}", b.graph.dump());
        let n = b.unop(UnaryOp::BitwiseNot, konst(5, 4), false, 4).unwrap();
        assert_ne!(n, konst(10, 4), "folded in the backend");
        assert_eq!(ops(&b, "not"), 1, "{}", b.graph.dump());
        b.unop(UnaryOp::BitwiseOr, konst(5, 4), false, 1).unwrap();
        assert_eq!(ops(&b, "or"), 3, "{}", b.graph.dump());
    }

    // Rule (reference `syn/src/elab/backend_builder.cc` at OpenROAD b6cfa691): a reduction operator
    // (`&`, `|`, `^` and their negations) over an empty operand returns ONE constant-0 bit, not x,
    // and is not widened to the result width. (sv-elab 2026-11-24 folds an empty operand itself
    // before asking, so this is the backend's answer when one does arrive.)
    #[test]
    fn a_reduction_of_no_bits_is_one_zero_bit() {
        let mut b = Backend::new();
        for op in [UnaryOp::BitwiseAnd, UnaryOp::BitwiseOr, UnaryOp::BitwiseXor, UnaryOp::BitwiseNand, UnaryOp::BitwiseNor, UnaryOp::BitwiseXnor] {
            assert_eq!(b.unop(op, Vec::new(), false, 4).unwrap(), vec![Net::ZERO], "{op:?}");
        }
    }

    #[test]
    fn bwmux_is_one_mux_per_run_of_a_shared_select() {
        // The reference cuts the select into runs of the SAME net and builds one mux per run (the
        // corpus never reaches a mask with a repeated net: every mask it builds is per-bit).
        let mut b = Backend::new();
        let x = b.add_placeholder_signal(3, "", false).unwrap();
        let y = b.add_placeholder_signal(3, "", false).unwrap();
        let s = b.add_placeholder_signal(2, "", false).unwrap();
        let out = b.bwmux(x, y, vec![s[0], s[0], s[1]]).unwrap();
        assert_eq!(out.len(), 3);
        let muxes: Vec<String> = b.graph.dump().lines().filter(|l| l.contains(" mux ")).map(str::to_string).collect();
        assert_eq!(muxes.len(), 2, "{muxes:?}");
        // Runs: bits 0-1 on s[0] (%9), bit 2 on s[1]; the cell takes (select, on-1, on-0).
        assert!(muxes[0].ends_with(":2 = mux %9 %6:2 %3:2"), "{muxes:?}");
        assert!(muxes[1].ends_with(":1 = mux %9+1 %6+2:1 %3+2:1"), "{muxes:?}");
    }

    // Rule (reference `syn/src/elab/backend_builder.cc` at OpenROAD f11b4276, sv-elab 2026-11-09):
    // `add_aldffe` is ONE flop: clock, a clear driven by the async load whose value is the constant
    // load data, and the enable on its own pin (not a feedback mux); a non-constant load is refused
    // with 91, as for `add_aldff`.
    #[test]
    fn aldffe_is_one_flop_with_clear_and_enable() {
        let mut b = Backend::new();
        let sig = b.add_placeholder_signal(4, "", false).unwrap();
        let (clk, en, al, d) = (vec![sig[0]], vec![sig[1]], vec![sig[2]], vec![sig[3]]);
        let q = b.add_placeholder_signal(1, "", false).unwrap();
        b.add_aldffe(&clk, &en, &al, &d, &q, &konst(1, 1), true, false, true).unwrap();
        let dump = b.graph.dump();
        let flops: Vec<&str> = dump.lines().filter(|l| l.contains("dff")).collect();
        assert_eq!(flops.len(), 1, "{dump}");
        assert_eq!(ops(&b, "mux"), 0, "{dump}");
        let mut b = Backend::new();
        let sig = b.add_placeholder_signal(5, "", false).unwrap();
        let q = b.add_placeholder_signal(1, "", false).unwrap();
        let e = b.add_aldffe(&[sig[0]], &[sig[1]], &[sig[2]], &[sig[3]], &q, &[sig[4]], true, true, true).unwrap_err();
        assert_eq!(e.code, 91);
    }

    // Rule (same source): every memory request is refused, each with its own code: add_memory 92,
    // add_read_port 93, add_write_port 94, add_memory_init 95. A module instance the frontend did
    // not dissolve is refused there with 97; ⛔ D6: we record it for inlining instead.
    #[test]
    fn memories_are_refused_with_the_reference_codes_and_a_kept_instance_is_recorded() {
        let mut b = Backend::new();
        assert_eq!(b.add_memory().unwrap_err().code, 92);
        assert_eq!(b.add_read_port().unwrap_err().code, 93);
        assert_eq!(b.add_write_port().unwrap_err().code, 94);
        assert_eq!(b.add_memory_init().unwrap_err().code, 95);
        b.add_instance("leaf$top.u", Vec::new()).unwrap();
        assert_eq!(b.kept.len(), 1);
        assert_eq!(b.kept[0].module, "leaf$top.u");
    }

    // Rule (reference `syn/src/elab/backend_builder.cc` at OpenROAD b6cfa691): `add_dffsre`, a flop
    // with both an asynchronous set and an asynchronous clear, is refused with 96 and the text
    // "Flops with asynchronous set/reset are unsupported" (witness: the pin's `sv_elaborate` on such a
    // flop prints `[ERROR SYN-0096]` with that text).
    #[test]
    fn a_set_reset_flop_is_refused_with_96() {
        let e = Backend::new().add_dffsre().unwrap_err();
        assert_eq!((e.code, e.message.as_str()), (96, "Flops with asynchronous set/reset are unsupported"));
    }
}
