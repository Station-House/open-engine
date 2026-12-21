//! Integer helpers, each the Lean definition it is proved equal to (`refinement/`).
//!
//! The pinned Aeneas library models neither `div_euclid` nor `ilog2`, so they are written here
//! with `/`, `%` and a loop. Division follows Lean's conventions: `Int` division by a positive
//! divisor is the **floor** (Lean's `/` on `Int` is Euclidean; Rust's `/` truncates toward
//! zero), and division by zero gives 0.

/// `OpenEngine.capAt c x = min(c, x)`, as Lean writes it.
pub fn cap_at(c: u64, x: u64) -> u64 {
    if x <= c {
        x
    } else {
        c
    }
}

/// Lean's `a / d` on `Int` for `d ≥ 0`: the floor of `a / d`, and 0 for `d = 0`. (A negative
/// `d` gives 0 here; the proof assumes `0 ≤ d`.)
pub fn div_floor(a: i128, d: i128) -> i128 {
    if d <= 0 {
        0
    } else {
        let q = a / d;
        let r = a % d;
        if r < 0 {
            q - 1
        } else {
            q
        }
    }
}

/// `Nat.log2 x`: the floor of the base-2 logarithm, 0 for `x ≤ 1`.
pub fn log2(x: u64) -> u64 {
    let mut v = x;
    let mut r: u64 = 0;
    while v >= 2 {
        v /= 2;
        r += 1;
    }
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floor_division() {
        assert_eq!(div_floor(-7, 2), -4);
        assert_eq!(div_floor(7, 2), 3);
        assert_eq!(div_floor(-6, 2), -3);
        assert_eq!(div_floor(5, 0), 0);
        assert_eq!(div_floor(i128::MIN, 1), i128::MIN);
    }

    #[test]
    fn log2_values() {
        assert_eq!(log2(0), 0);
        assert_eq!(log2(1), 0);
        assert_eq!(log2(2), 1);
        assert_eq!(log2(127), 6);
        assert_eq!(log2(128), 7);
        assert_eq!(log2(u64::MAX), 63);
    }

    #[test]
    fn cap() {
        assert_eq!(cap_at(5, 3), 3);
        assert_eq!(cap_at(5, 9), 5);
    }
}
