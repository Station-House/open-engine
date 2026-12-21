//! The rank (`OpenEngine.ahead`): how many other sessions are ahead of a session in the
//! `(−P, tie-break)` order, that is, with a higher priority, or an equal priority and a smaller
//! tie-break. A session's position in the ranking is this count plus one.

/// One other session's ranking key: its priority `P` and its tie-break.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Key {
    pub p: i64,
    pub tb: u64,
}

/// `1` if the key `k` is ahead of `(p, tb)`, else `0`: one term of `OpenEngine.ahead`.
pub fn ahead_of(p: i64, tb: u64, k: &Key) -> u64 {
    if p < k.p {
        1
    } else if p == k.p {
        if k.tb < tb {
            1
        } else {
            0
        }
    } else {
        0
    }
}

/// `OpenEngine.ahead P tb others`: the number of keys ahead of `(p, tb)`.
pub fn ahead(p: i64, tb: u64, others: &[Key]) -> u64 {
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    while i < others.len() {
        acc += ahead_of(p, tb, &others[i]);
        i += 1;
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;

    fn k(p: i64, tb: u64) -> Key {
        Key { p, tb }
    }

    #[test]
    fn counts_higher_priority_and_earlier_ties() {
        let others = [k(9, 5), k(7, 1), k(7, 3), k(4, 0), k(-2, 9)];
        assert_eq!(ahead(7, 2, &others), 2); // 9, and the tie with tie-break 1
        assert_eq!(ahead(10, 0, &others), 0);
        assert_eq!(ahead(-5, 0, &others), 5);
        assert_eq!(ahead(7, 0, &[]), 0);
    }

    #[test]
    fn raising_priority_never_moves_back() {
        let others = [k(3, 1), k(5, 2), k(5, 0), k(8, 4)];
        let mut prev = ahead(0, 3, &others);
        let mut p = 1;
        while p <= 10 {
            let now = ahead(p, 3, &others);
            assert!(now <= prev);
            prev = now;
            p += 1;
        }
    }
}
