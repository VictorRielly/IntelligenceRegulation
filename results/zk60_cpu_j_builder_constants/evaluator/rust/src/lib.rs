pub mod field;

use field::{Fp, Fp2};

const SLOTS: u64 = 23;
const DRAWS_PER_SLOT: u64 = 64;
const STACK_LIMIT: usize = 16;
const MAX_EXPONENT: u64 = 64;
const CALIBRATION_MAX: u64 = 1 << 20;

pub struct Inputs {
    pub alpha: Fp2,
    pub beta: Fp2,
    pub gamma: Fp2,
    pub cn_a: u64,
    pub cn_m: u64,
}

enum Instruction {
    Push(Fp2),
    Add,
    Sub,
    Mul,
    Neg,
    Pow(usize),
}

macro_rules! require_some {
    ($value:expr) => {
        match $value {
            Some(value) => value,
            None => return None,
        }
    };
}

fn take(words: &[u64], cursor: &mut usize) -> Option<u64> {
    if *cursor >= words.len() {
        return None;
    }
    let next = words[*cursor];
    *cursor += 1;
    Some(next)
}

fn instruction(
    words: &[u64],
    cursor: &mut usize,
    inputs: &Inputs,
    draws: &[Fp2],
) -> Option<Instruction> {
    let ins = match require_some!(take(words, cursor)) {
        0 => Instruction::Push(Fp2::ONE),
        1 => Instruction::Push(Fp2::ONE.neg()),
        2 => Instruction::Push(Fp2::ZERO),
        3 => {
            let sign = require_some!(take(words, cursor));
            let magnitude = Fp2::from_u64(require_some!(take(words, cursor)));
            match sign {
                0 => Instruction::Push(magnitude),
                1 => Instruction::Push(magnitude.neg()),
                _ => return None,
            }
        }
        4 => {
            let shift = require_some!(take(words, cursor));
            if shift >= 4 {
                return None;
            }
            Instruction::Push(Fp2::from_u64(1 << (16 * shift)))
        }
        5 => {
            let shift = require_some!(take(words, cursor));
            if shift >= 8 {
                return None;
            }
            Instruction::Push(Fp2::from_u64(1 << (8 * shift)))
        }
        6 => Instruction::Push(Fp2::from_u64(require_some!(take(words, cursor)))),
        7 => Instruction::Push(inputs.alpha),
        8 => Instruction::Push(inputs.beta),
        9 => Instruction::Push(inputs.gamma.mul_base(Fp::new(require_some!(take(words, cursor))))),
        10 => {
            let slot = require_some!(take(words, cursor));
            let draw = require_some!(take(words, cursor));
            if slot >= SLOTS || draw >= DRAWS_PER_SLOT {
                return None;
            }
            let index = (slot * DRAWS_PER_SLOT + draw) as usize;
            Instruction::Push(draws[index])
        }
        11 => Instruction::Add,
        12 => Instruction::Sub,
        13 => Instruction::Mul,
        14 => Instruction::Neg,
        15 => {
            let exponent = require_some!(take(words, cursor));
            if exponent > MAX_EXPONENT {
                return None;
            }
            Instruction::Pow(exponent as usize)
        }
        16 => Instruction::Push(Fp2::from_u64(2 * inputs.cn_a)),
        17 => Instruction::Push(Fp2::from_u64(2 * inputs.cn_m)),
        _ => return None,
    };
    Some(ins)
}

fn power(value: Fp2, exponent: usize) -> Fp2 {
    let mut result = Fp2::ONE;
    let mut i = 0;
    while i < exponent {
        result = result.mul(value);
        i += 1;
    }
    result
}

fn apply(ins: Instruction, stack: &mut [Fp2; STACK_LIMIT], depth: &mut usize) -> Option<()> {
    match ins {
        Instruction::Push(value) => {
            if *depth == STACK_LIMIT {
                return None;
            }
            stack[*depth] = value;
            *depth += 1;
        }
        Instruction::Neg | Instruction::Pow(_) => {
            if *depth == 0 {
                return None;
            }
            let last = *depth - 1;
            stack[last] = match ins {
                Instruction::Neg => stack[last].neg(),
                Instruction::Pow(n) => power(stack[last], n),
                _ => return None,
            };
        }
        Instruction::Add | Instruction::Sub | Instruction::Mul => {
            if *depth < 2 {
                return None;
            }
            let a = stack[*depth - 2];
            let b = stack[*depth - 1];
            *depth -= 1;
            stack[*depth - 1] = match ins {
                Instruction::Add => a.add(b),
                Instruction::Sub => a.sub(b),
                Instruction::Mul => a.mul(b),
                _ => return None,
            };
        }
    }
    Some(())
}

// The draws are the zero-filled history and current draws in slot order.
pub fn evaluate(words: &[u64], inputs: &Inputs, draws: &[Fp2]) -> Option<Fp2> {
    if inputs.cn_a == 0
        || inputs.cn_m == 0
        || inputs.cn_a > CALIBRATION_MAX
        || inputs.cn_m > CALIBRATION_MAX
        || draws.len() != (SLOTS * DRAWS_PER_SLOT) as usize
    {
        return None;
    }
    let mut stack = [Fp2::ZERO; STACK_LIMIT];
    let mut depth = 0;
    let mut cursor = 0;
    while cursor < words.len() {
        let ins = require_some!(instruction(words, &mut cursor, inputs, draws));
        require_some!(apply(ins, &mut stack, &mut depth));
    }
    if depth == 1 {
        Some(stack[0])
    } else {
        None
    }
}

pub enum EvaluationError {
    MalformedTable,
}

pub fn evaluate_required(
    words: &[u64],
    inputs: &Inputs,
    draws: &[Fp2],
) -> Result<Fp2, EvaluationError> {
    match evaluate(words, inputs, draws) {
        Some(value) => Ok(value),
        None => Err(EvaluationError::MalformedTable),
    }
}
