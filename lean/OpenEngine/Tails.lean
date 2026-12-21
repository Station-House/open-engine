/-!
# Panel tails

A panel of `m` seats is drawn from a pool of identities, some of them adversarial. Every outcome
of the draw is equally likely, so a probability is a count of outcomes over the number of
outcomes, and every bound below is a cross-multiplied comparison of two counts
(`den · #bad ≤ num · #all`).

The pool is a `List Bool` (`true` = adversarial). Two outcome spaces:
- `choices pool m`: the `m`-element subsets of the pool (by position). This is exact sampling,
  without replacement: the hypergeometric tail.
- `seqs pool m`: the length-`m` sequences of draws with replacement: the binomial tail.

`tail outs t` counts the outcomes with at least `t` adversarial seats. The counting identities
`tail_choices` and `tail_seqs` give closed forms (`hypTail`, `binTail`) for any pool and any
threshold. Headline theorems, for any pool, seat count and threshold:
- `tail_union`: the union bound, `P(≥ t adversaries) ≤ C(m,t)·(pa/pd)^t` when the adversarial
  share is at most `pa/pd`;
- `tail_inclusion`: exact sampling against the binomial, `m!·tail(choices) ≤ tail(seqs)`;
- `binTail_share`: the binomial tail at the pool's share is at most the tail at any larger share;
- `tail_sublist` and `tail_history`: a panel seated from a larger set of distinct draws is
  bounded by the tail of all the identities drawn.

Binomial coefficients: core has none, so `choose` is Pascal's rule, and `chooseF` is the product
formula (`chooseF_eq`).
-/

namespace OpenEngine.Tails

/-! ## Binomial coefficients -/

/-- `C(n, k)` by Pascal's rule. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

@[simp] theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

private theorem choose_above : ∀ n d : Nat, choose n (n + d + 1) = 0
  | 0, d => by simp
  | n + 1, d => by
    rw [show n + 1 + d + 1 = (n + d + 1) + 1 by omega, choose_succ_succ, choose_above n d,
      show n + d + 1 + 1 = n + (d + 1) + 1 by omega, choose_above n (d + 1)]

private theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_one n, choose_zero_right]; omega

private theorem succ_mul_choose : ∀ (n k : Nat),
    (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by simp [choose_succ_succ]
  | n + 1, 0 => by
    rw [choose_succ_succ, choose_one, choose_zero_right]; simp only [Nat.mul_one, Nat.zero_add]
    omega
  | n + 1, k + 1 => by
    have h0 := succ_mul_choose n k
    have h1 := succ_mul_choose n (k + 1)
    rw [choose_succ_succ (n + 1) (k + 1)]
    rw [choose_succ_succ n k] at h0 ⊢
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h0 h1 ⊢
    omega

/-- `C(n,k)·(n−k) = C(n,k+1)·(k+1)`: the step of the product formula. -/
private theorem choose_mul_sub (n k : Nat) :
    choose n k * (n - k) = choose n (k + 1) * (k + 1) := by
  by_cases h : k ≤ n
  · have e := succ_mul_choose n k
    rw [choose_succ_succ, Nat.add_mul (choose n k) (choose n (k + 1)) (k + 1)] at e
    have e2 : choose n k * (n - k) + choose n k * (k + 1) = (n + 1) * choose n k := by
      rw [← Nat.mul_add, Nat.mul_comm]; congr 1; omega
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, k = n + d + 1 := ⟨k - n - 1, by omega⟩
    rw [choose_above, show n + d + 1 + 1 = n + (d + 1) + 1 by omega, choose_above]
    simp

/-- `C(n, k)` by the product formula `C(n,k+1) = C(n,k)·(n−k)/(k+1)`: `k` steps of
multiplication and exact division. -/
def chooseF (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => chooseF n k * (n - k) / (k + 1)

theorem chooseF_eq (n k : Nat) : chooseF n k = choose n k := by
  induction k with
  | zero => simp [chooseF]
  | succ k ih => rw [chooseF, ih, choose_mul_sub, Nat.mul_div_cancel _ (Nat.succ_pos k)]

/-! ## Outcome spaces and tail counts -/

/-- `Σ_{i<k} f (t + i)`. -/
def sumFrom (f : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => f t + sumFrom f (t + 1) k

/-- Exact sampling: every `m`-element subset of the pool, by position. Each is one
outcome of an exactly uniform draw of `m` seats without replacement. -/
def choices {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, m + 1 => (choices xs m).map (x :: ·) ++ choices xs (m + 1)

/-- Sampling with replacement (the binomial approximation): every length-`m`
sequence of draws from the pool. -/
def seqs {α : Type} (pool : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 => pool.flatMap (fun x => (seqs pool m).map (x :: ·))

/-- The outcomes with at least `t` adversarial seats (`true` = adversarial). -/
def tail (outs : List (List Bool)) (t : Nat) : Nat :=
  outs.countP (fun s => decide (t ≤ s.count true))

/-- Exact sampling's tail in closed form (hypergeometric numerator):
`Σ_{j=t}^{m} C(A,j)·C(B,m−j)`, for `A` adversarial and `B` honest identities. -/
def hypTail (A B m t : Nat) : Nat :=
  sumFrom (fun j => chooseF A j * chooseF B (m - j)) t (m + 1 - t)

/-- Sampling with replacement's tail (binomial numerator, over `(A+B)^m` sequences):
`Σ_{j≥t} C(m,j)·A^j·B^(m−j)`, by the first draw. -/
def binTail (A B : Nat) : Nat → Nat → Nat
  | 0, t => if t = 0 then 1 else 0
  | m + 1, t => A * binTail A B m (t - 1) + B * binTail A B m t

private theorem count_bool (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

theorem length_choices {α : Type} :
    ∀ (pool : List α) (m : Nat), (choices pool m).length = choose pool.length m
  | _, 0 => by simp [choices]
  | [], m + 1 => by simp [choices]
  | x :: xs, m + 1 => by
    simp [choices, length_choices xs m, length_choices xs (m + 1), choose_succ_succ]

/-- Every outcome in `choices pool m` has `m` seats (stated with `List.all`, no hypothesis). -/
private theorem choices_length {α : Type} :
    ∀ (pool : List α) (m : Nat), (choices pool m).all (fun s => decide (s.length = m)) = true
  | _, 0 => by simp [choices]
  | [], m + 1 => by simp [choices]
  | x :: xs, m + 1 => by
    have h0 := List.all_eq_true.mp (choices_length xs m)
    have h1 := List.all_eq_true.mp (choices_length xs (m + 1))
    simp only [choices, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun s hs => ?_, fun s hs => h1 s hs⟩
    have := h0 s hs
    simp at this ⊢; omega

private theorem countP_false {α : Type} (l : List α) : l.countP (fun _ => false) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.countP_cons, ih]; rfl

/-- How many `m`-subsets hold exactly `j` adversaries: `C(A,j)·C(B,m−j)`. -/
private theorem exact_choices : ∀ (pool : List Bool) (m j : Nat),
    (choices pool m).countP (fun s => decide (s.count true = j)) =
      if j ≤ m then choose (pool.count true) j * choose (pool.count false) (m - j) else 0
  | _, 0, j => by
    simp only [choices]
    cases j with
    | zero => rw [ite_eq_left (Nat.le_refl 0), Nat.sub_self, choose_zero_right, choose_zero_right]; rfl
    | succ j => rw [ite_eq_right (by omega)]; rfl
  | [], m + 1, j => by
    simp only [choices]
    cases j with
    | zero => rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero]; rfl
    | succ j =>
      by_cases h : j + 1 ≤ m + 1
      · rw [ite_eq_left h]
        show 0 = choose 0 (j + 1) * _
        rw [choose_zero_succ, Nat.zero_mul]
      · rw [ite_eq_right h]; rfl
  | x :: xs, m + 1, j => by
    have ih0 := exact_choices xs m
    have ih1 := exact_choices xs (m + 1) j
    simp only [choices, List.countP_append, List.countP_map, ih1]
    cases x with
    | true =>
      have c1 : (true :: xs).count true = xs.count true + 1 := by simp
      have c2 : (true :: xs).count false = xs.count false := by simp
      rw [c1, c2]
      cases j with
      | zero =>
        have : ((fun s : List Bool => decide (s.count true = 0)) ∘ (true :: ·)) = fun _ => false :=
            by
          funext s; simp
        rw [this, countP_false _,
          ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _), choose_zero_right,
          choose_zero_right, Nat.zero_add]
      | succ j =>
        have : ((fun s : List Bool => decide (s.count true = j + 1)) ∘ (true :: ·)) =
            fun s => decide (s.count true = j) := by
          funext s; simp
        rw [this, ih0 j, choose_succ_succ]
        by_cases h : j ≤ m
        · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_mul,
            show m + 1 - (j + 1) = m - j by omega]
        · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]
    | false =>
      have c1 : (false :: xs).count true = xs.count true := by simp
      have c2 : (false :: xs).count false = xs.count false + 1 := by simp
      rw [c1, c2]
      have : ((fun s : List Bool => decide (s.count true = j)) ∘ (false :: ·)) =
          fun s => decide (s.count true = j) := by
        funext s; simp
      rw [this, ih0 j]
      by_cases h : j ≤ m
      · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega),
          show m + 1 - j = (m - j) + 1 by omega, choose_succ_succ, Nat.mul_add]
      · by_cases h' : j = m + 1
        · subst h'
          simp only [Nat.le_refl, ite_true, Nat.sub_self, choose_zero_right, Nat.mul_one]
          rw [ite_eq_right h]; simp
        · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem countP_split (L : List (List Bool)) (t : Nat) :
    L.countP (fun s => decide (t ≤ s.count true)) =
      L.countP (fun s => decide (s.count true = t)) +
        L.countP (fun s => decide (t + 1 ≤ s.count true)) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [List.countP_cons, ih]
    rcases Nat.lt_trichotomy (s.count true) t with h | h | h
    · have h1 : ¬ t ≤ s.count true := by omega
      have h2 : ¬ t + 1 ≤ s.count true := by omega
      have h3 : decide (s.count true = t) = false := decide_eq_false (fun e => by omega)
      simp [h1, h2, h3]
    · have h2 : ¬ t + 1 ≤ t := by omega
      simp [h, h2]; omega
    · have h1 : t ≤ s.count true := by omega
      have h2 : t + 1 ≤ s.count true := by omega
      have h3 : decide (s.count true = t) = false := decide_eq_false (fun e => by omega)
      simp [h1, h2, h3]; omega

/-- **Exact sampling, closed form.** The `m`-seat outcomes with at least `t` adversarial seats
number `Σ_{j=t}^{m} C(A,j)·C(B,m−j)`, for a pool of `A` adversarial and `B` honest identities. -/
theorem tail_choices (pool : List Bool) (m t : Nat) :
    tail (choices pool m) t = hypTail (pool.count true) (pool.count false) m t := by
  unfold hypTail
  generalize hk : m + 1 - t = k
  have hle : m + 1 ≤ t + k := by omega
  have hrange : ∀ j, t ≤ j → j < t + k → j ≤ m := fun j _ _ => by omega
  clear hk
  induction k generalizing t with
  | zero =>
    simp only [tail, sumFrom]
    refine Nat.le_zero.mp (Nat.le_trans (List.countP_mono_left ?_) (Nat.le_of_eq (countP_false _)))
    intro s hs h
    have h1 := of_decide_eq_true (List.all_eq_true.mp (choices_length pool m) s hs)
    have h2 := List.count_le_length (a := true) (l := s)
    have h3 := of_decide_eq_true h
    exact absurd h3 (by omega)
  | succ k ih =>
    simp only [sumFrom]
    rw [← ih (t + 1) (by omega) (fun j h1 h2 => hrange j (by omega) (by omega)), tail, tail,
      countP_split, exact_choices, ite_eq_left (hrange t (Nat.le_refl t) (by omega)),
      chooseF_eq, chooseF_eq]

/-- `l.flatMap` of a prefix map, counted: each adversarial first draw shifts the threshold. -/
private theorem countP_flatMap_cons (S : List (List Bool)) (t : Nat) : ∀ l : List Bool,
    (l.flatMap (fun x => S.map (x :: ·))).countP (fun s => decide (t ≤ s.count true)) =
      l.count true * tail S (t - 1) + l.count false * tail S t
  | [] => by simp
  | b :: l => by
    rw [List.flatMap_cons, List.countP_append, List.countP_map, countP_flatMap_cons S t l]
    cases b with
    | true =>
      have : ((fun s : List Bool => decide (t ≤ s.count true)) ∘ (true :: ·)) =
          fun s => decide (t - 1 ≤ s.count true) := by
        funext s; simp only [Function.comp, List.count_cons_self]
        exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      rw [this]
      simp only [List.count_cons_self, tail, Nat.add_mul, Nat.one_mul]
      simp; omega
    | false =>
      have : ((fun s : List Bool => decide (t ≤ s.count true)) ∘ (false :: ·)) =
          fun s => decide (t ≤ s.count true) := by
        funext s; simp
      rw [this]
      simp only [tail]
      simp [Nat.add_mul]; omega

private theorem length_flatMap_cons (S : List (List Bool)) : ∀ l : List Bool,
    (l.flatMap (fun x => S.map (x :: ·))).length = l.length * S.length
  | [] => by simp
  | b :: l => by
    rw [List.flatMap_cons, List.length_append, List.length_map, length_flatMap_cons S l,
      List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_seqs (pool : List Bool) : ∀ m, (seqs pool m).length = pool.length ^ m
  | 0 => rfl
  | m + 1 => by rw [seqs, length_flatMap_cons, length_seqs pool m, Nat.pow_succ, Nat.mul_comm]

/-- **Sampling with replacement, closed form.** The `m`-draw sequences with at least `t`
adversarial draws number `binTail A B m t`. -/
theorem tail_seqs (pool : List Bool) : ∀ m t,
    tail (seqs pool m) t = binTail (pool.count true) (pool.count false) m t
  | 0, t => by cases t <;> simp [tail, seqs, binTail]
  | m + 1, t => by
    rw [seqs, tail, countP_flatMap_cons, tail_seqs pool m, tail_seqs pool m, binTail]

/-! ## Monotonicity in the adversary's share -/

private theorem binTail_le_succ (A B : Nat) :
    ∀ m t, binTail A B m (t + 1) ≤ binTail A B m t
  | 0, t => by simp [binTail]
  | m + 1, t => by
    simp only [binTail, Nat.add_sub_cancel]
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_left
      cases t with
      | zero => exact Nat.le_refl _
      | succ t => exact binTail_le_succ A B m t
    · exact Nat.mul_le_mul_left _ (binTail_le_succ A B m t)

private theorem binTail_step (A B : Nat) :
    ∀ m t, binTail A (B + 1) m t ≤ binTail (A + 1) B m t
  | 0, _ => Nat.le_refl _
  | m + 1, t => by
    have i0 := binTail_step A B m (t - 1)
    have i1 := binTail_step A B m t
    have a := binTail_le_succ A (B + 1) m (t - 1)
    have e : binTail A (B + 1) m t ≤ binTail A (B + 1) m (t - 1) := by
      cases t with
      | zero => exact Nat.le_refl _
      | succ t => simpa using a
    simp only [binTail, Nat.add_mul, Nat.one_mul]
    have m0 := Nat.mul_le_mul_left A i0
    have m1 := Nat.mul_le_mul_left B i1
    omega

private theorem binTail_mono (m t : Nat) :
    ∀ d A B, binTail A (B + d) m t ≤ binTail (A + d) B m t
  | 0, _, _ => Nat.le_refl _
  | d + 1, A, B => by
    have h1 := binTail_mono m t d A (B + 1)
    have h2 := binTail_step (A + d) B m t
    rw [show B + 1 + d = B + (d + 1) by omega] at h1
    rw [show A + (d + 1) = A + d + 1 by omega]
    exact Nat.le_trans h1 h2

private theorem binTail_scale (k A B : Nat) :
    ∀ m t, binTail (k * A) (k * B) m t = k ^ m * binTail A B m t
  | 0, t => by simp [binTail]
  | m + 1, t => by
    simp only [binTail, binTail_scale k A B m, Nat.pow_succ, Nat.mul_add]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-! ## Factorials, falling factorials, and two general bounds

Two arguments that bound exact sampling for every pool size:
- **union bound** (`tail_union`): an `m`-subset with at least `t` adversaries contains a
  `t`-subset of adversaries, so `P ≤ C(m,t)·C(A,t)/C(N,t) ≤ C(m,t)·(A/N)^t`;
- **inclusion** (`tail_inclusion`): the `m!` orderings of each `m`-subset are distinct sequences
  with replacement, so `m!·tail(choices) ≤ tail(seqs)`, and the exact tail is at most the
  binomial one times `N^m/(N)_m`, a factor that falls to 1 as `N` grows (`fall_mono`). -/

/-- `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- The falling factorial `(N)_k = N·(N−1)⋯(N−k+1)`: ordered draws of `k` distinct seats. -/
def fall (N : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => fall N k * (N - k)

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- `m!·C(N,m) = (N)_m`. -/
theorem fact_mul_choose (N : Nat) : ∀ m, fact m * choose N m = fall N m
  | 0 => by simp [fact, fall]
  | m + 1 => by
    rw [fact, fall, ← fact_mul_choose N m, Nat.mul_assoc, Nat.mul_assoc, choose_mul_sub,
      Nat.mul_comm (choose N (m + 1)) (m + 1), Nat.mul_left_comm]

private theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [choose_succ_succ, choose_self n]
    have := choose_above n 0
    simp only [Nat.add_zero] at this
    rw [this]

private theorem choose_le_succ : ∀ n k, choose n k ≤ choose (n + 1) k
  | _, 0 => by simp
  | n, k + 1 => by rw [choose_succ_succ]; exact Nat.le_add_left _ _

private theorem choose_le_add (n k : Nat) : ∀ d, choose n k ≤ choose (n + d) k
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (choose_le_add n k d) (choose_le_succ (n + d) k)

/-- `(N)_m · (N+d)^m ≤ (N+d)_m · N^m`: the factor `N^m/(N)_m` falls as `N` grows. -/
theorem fall_mono (N d : Nat) : ∀ m, fall N m * (N + d) ^ m ≤ fall (N + d) m * N ^ m
  | 0 => Nat.le_refl _
  | m + 1 => by
    have ih := fall_mono N d m
    have step : (N - m) * (N + d) ≤ (N + d - m) * N := by
      by_cases h : m ≤ N
      · obtain ⟨e, rfl⟩ : ∃ e, N = m + e := ⟨N - m, by omega⟩
        rw [show m + e - m = e by omega, show m + e + d - m = e + d by omega]
        simp only [Nat.mul_add, Nat.add_mul]
        have : 0 ≤ d * m := Nat.zero_le _
        rw [Nat.mul_comm e d]; omega
      · rw [show N - m = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _
    calc fall N (m + 1) * (N + d) ^ (m + 1)
        = (fall N m * (N + d) ^ m) * ((N - m) * (N + d)) := by
          rw [fall, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (fall (N + d) m * N ^ m) * ((N + d - m) * N) := Nat.mul_le_mul ih step
      _ = fall (N + d) (m + 1) * N ^ (m + 1) := by
          rw [fall, Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

private theorem fall_add (N t : Nat) : ∀ k, fall N (t + k) = fall N t * fall (N - t) k
  | 0 => by simp [fall]
  | k + 1 => by
    rw [← Nat.add_assoc, fall, fall_add N t k, fall, Nat.mul_assoc,
      show N - (t + k) = N - t - k by omega]

private theorem fall_self_eq_fact (n : Nat) : fall n n = fact n := by
  rw [← fact_mul_choose, choose_self, Nat.mul_one]

/-- `C(N, t+k)·C(t+k, t) = C(N, t)·C(N−t, k)`. -/
private theorem choose_mul_choose (N t k : Nat) :
    choose N (t + k) * choose (t + k) t = choose N t * choose (N - t) k := by
  have hpos : 0 < fact t * fact k := Nat.mul_pos (fact_pos t) (fact_pos k)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : choose (t + k) t * (fact t * fact k) = fact (t + k) := by
    calc choose (t + k) t * (fact t * fact k) = (fact t * choose (t + k) t) * fact k := by
          simp only [Nat.mul_assoc, Nat.mul_comm]
      _ = fall (t + k) t * fall k k := by rw [fact_mul_choose, fall_self_eq_fact]
      _ = fall (t + k) (t + k) := by rw [fall_add (t + k) t k, show t + k - t = k by omega]
      _ = fact (t + k) := fall_self_eq_fact _
  calc choose N (t + k) * choose (t + k) t * (fact t * fact k)
      = fact (t + k) * choose N (t + k) := by rw [Nat.mul_assoc, h1, Nat.mul_comm]
    _ = fall N t * fall (N - t) k := by rw [fact_mul_choose, fall_add]
    _ = choose N t * choose (N - t) k * (fact t * fact k) := by
      rw [← fact_mul_choose N t, ← fact_mul_choose (N - t) k]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

private theorem tail_zero (outs : List (List Bool)) : tail outs 0 = outs.length := by
  unfold tail
  induction outs with
  | nil => rfl
  | cons s outs ih => rw [List.countP_cons, ih, decide_eq_true (Nat.zero_le _)]; rfl

/-- No `m`-seat outcome has more than `m` adversarial seats. -/
private theorem tail_choices_above (pool : List Bool) (m d : Nat) :
    tail (choices pool m) (m + 1 + d) = 0 := by
  refine Nat.le_zero.mp (Nat.le_trans (List.countP_mono_left ?_) (Nat.le_of_eq (countP_false _)))
  intro s hs h
  have h1 := of_decide_eq_true (List.all_eq_true.mp (choices_length pool m) s hs)
  have h2 := List.count_le_length (a := true) (l := s)
  have h3 := of_decide_eq_true h
  exact absurd h3 (by omega)

/-- The first draw splits the `m+1`-subsets of `x :: xs`: those holding `x` (an `m`-subset of
`xs`, threshold shifted by `x`) and those not. -/
private theorem tail_choices_cons (x : Bool) (xs : List Bool) (m t : Nat) :
    tail (choices (x :: xs) (m + 1)) t =
      tail (choices xs m) (if x then t - 1 else t) + tail (choices xs (m + 1)) t := by
  simp only [choices, tail, List.countP_append, List.countP_map]
  congr 1
  apply List.countP_congr
  intro s _
  cases x <;> simp only [Function.comp, List.count_cons_self, decide_eq_true_eq] <;>
    simp <;> omega

/-- The union-bound count: `#{m-subsets with ≥ t adversaries} ≤ C(A,t)·C(N−t, m−t)`. -/
private theorem tail_choices_le_union : ∀ (pool : List Bool) (m t : Nat),
    tail (choices pool m) t ≤
      choose (pool.count true) t * choose (pool.length - t) (m - t)
  | pool, m, 0 => by
    rw [tail_zero, length_choices, choose_zero_right, Nat.one_mul, Nat.sub_zero, Nat.sub_zero]
    exact Nat.le_refl _
  | _, 0, t + 1 => by
    rw [show t + 1 = 0 + 1 + t by omega, tail_choices_above]; exact Nat.zero_le _
  | [], m + 1, t + 1 => by simp [choices, tail]
  | x :: xs, m + 1, t + 1 => by
    rw [tail_choices_cons]
    have ih1 := tail_choices_le_union xs (m + 1) (t + 1)
    have hA : xs.count true ≤ xs.length := List.count_le_length
    cases x with
    | true =>
      have ih0 := tail_choices_le_union xs m t
      simp only [ite_true, Nat.add_sub_cancel] at ih0 ⊢
      have c1 : (true :: xs).count true = xs.count true + 1 := by simp
      rw [c1, List.length_cons, choose_succ_succ, Nat.add_mul,
        show xs.length + 1 - (t + 1) = xs.length - t by omega,
        show m + 1 - (t + 1) = m - t by omega]
      rw [show m + 1 - (t + 1) = m - t by omega] at ih1
      have mono : choose (xs.length - (t + 1)) (m - t) ≤ choose (xs.length - t) (m - t) := by
        by_cases h : t + 1 ≤ xs.length
        · rw [show xs.length - t = xs.length - (t + 1) + 1 by omega]
          exact choose_le_succ _ _
        · rw [show xs.length - t = xs.length - (t + 1) + (xs.length - t - (xs.length - (t + 1)))
            by omega]
          exact choose_le_add _ _ _
      exact Nat.add_le_add ih0 (Nat.le_trans ih1 (Nat.mul_le_mul_left _ mono))
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have c1 : (false :: xs).count true = xs.count true := by simp
      rw [c1, List.length_cons]
      by_cases hm : t + 1 ≤ m
      · have ih0 := tail_choices_le_union xs m (t + 1)
        by_cases hN : t + 1 ≤ xs.length
        · rw [show xs.length + 1 - (t + 1) = (xs.length - (t + 1)) + 1 by omega,
            show m + 1 - (t + 1) = (m - (t + 1)) + 1 by omega, choose_succ_succ, Nat.mul_add]
          rw [show m + 1 - (t + 1) = (m - (t + 1)) + 1 by omega] at ih1
          exact Nat.add_le_add ih0 ih1
        · have : choose (xs.count true) (t + 1) = 0 := by
            rw [show t + 1 = xs.count true + (t - xs.count true) + 1 by omega]
            exact choose_above _ _
          rw [this] at ih0 ih1 ⊢
          simp only [Nat.zero_mul] at ih0 ih1 ⊢
          omega
      · have z : tail (choices xs m) (t + 1) = 0 := by
          rw [show t + 1 = m + 1 + (t - m) by omega]; exact tail_choices_above xs m (t - m)
        rw [z, Nat.zero_add]
        refine Nat.le_trans ih1 (Nat.mul_le_mul_left _ ?_)
        rw [show xs.length + 1 - (t + 1) = xs.length - (t + 1) + (xs.length + 1 - (t + 1) -
          (xs.length - (t + 1))) by omega]
        exact choose_le_add _ _ _

/-- **Union bound (all pool sizes).** In a pool whose adversarial share is at most `pa/pd`,
the `m`-seat panels with at least `t` adversarial seats are at most `C(m,t)·(pa/pd)^t` of all
panels: `pd^t·#bad ≤ C(m,t)·pa^t·#panels`. -/
theorem tail_union (pool : List Bool) (m t pa pd : Nat)
    (hshare : pd * pool.count true ≤ pa * pool.length) :
    pd ^ t * tail (choices pool m) t ≤ choose m t * pa ^ t * (choices pool m).length := by
  by_cases htm : t ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k, m = t + k := ⟨m - t, by omega⟩
    have hu := tail_choices_le_union pool (t + k) t
    rw [show t + k - t = k by omega] at hu
    rw [length_choices, Nat.mul_assoc, Nat.mul_comm (pa ^ t), ← Nat.mul_assoc,
      Nat.mul_comm (choose (t + k) t), choose_mul_choose]
    generalize hA : pool.count true = A at hu hshare
    generalize hN : pool.length = N at hu hshare
    have hAN : A ≤ N := by rw [← hA, ← hN]; exact List.count_le_length
    -- `pd^t·C(A,t) ≤ pa^t·C(N,t)`
    have key : pd ^ t * choose A t ≤ pa ^ t * choose N t := by
      obtain ⟨d, rfl⟩ : ∃ d, N = A + d := ⟨N - A, by omega⟩
      rcases Nat.eq_zero_or_pos (A + d) with h0 | hpos
      · have hA0 : A = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hA0 hd0
        cases t with
        | zero => simp
        | succ t => rw [show (0 + 0 : Nat) = 0 by rfl, choose_zero_succ]; simp
      · have hNt : 0 < (A + d) ^ t * fact t := Nat.mul_pos (Nat.pow_pos hpos) (fact_pos t)
        apply Nat.le_of_mul_le_mul_right _ hNt
        have fm := fall_mono A d t
        have sh : (pd * A) ^ t ≤ (pa * (A + d)) ^ t := Nat.pow_le_pow_left hshare t
        rw [Nat.mul_pow, Nat.mul_pow] at sh
        calc pd ^ t * choose A t * ((A + d) ^ t * fact t)
            = pd ^ t * (fall A t * (A + d) ^ t) := by
              rw [← fact_mul_choose]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ ≤ pd ^ t * (fall (A + d) t * A ^ t) := Nat.mul_le_mul_left _ fm
          _ = (pd ^ t * A ^ t) * fall (A + d) t := by
              simp only [Nat.mul_assoc, Nat.mul_comm]
          _ ≤ (pa ^ t * (A + d) ^ t) * fall (A + d) t := Nat.mul_le_mul_right _ sh
          _ = pa ^ t * choose (A + d) t * ((A + d) ^ t * fact t) := by
              rw [← fact_mul_choose]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    calc pd ^ t * tail (choices pool (t + k)) t
        ≤ pd ^ t * (choose A t * choose (N - t) k) := Nat.mul_le_mul_left _ hu
      _ = (pd ^ t * choose A t) * choose (N - t) k := by rw [Nat.mul_assoc]
      _ ≤ (pa ^ t * choose N t) * choose (N - t) k := Nat.mul_le_mul_right _ key
      _ = pa ^ t * (choose N t * choose (N - t) k) := by rw [Nat.mul_assoc]
      _ = choose N t * choose (N - t) k * pa ^ t := Nat.mul_comm _ _
  · rw [show t = m + 1 + (t - m - 1) by omega, tail_choices_above, Nat.mul_zero]
    exact Nat.zero_le _

/-- One extra adversarial identity: sequences that use it exactly once (at one of `m+1`
places) plus those that never use it are at most all sequences over the bigger pool. -/
private theorem binTail_add_adv (A B : Nat) : ∀ m t,
    (m + 1) * binTail A B m (t - 1) + binTail A B (m + 1) t ≤ binTail (A + 1) B (m + 1) t
  | 0, t => by simp only [binTail]; simp only [Nat.add_mul, Nat.one_mul, Nat.zero_add]; omega
  | m + 1, t => by
    have i1 := binTail_add_adv A B m (t - 1)
    have i2 := binTail_add_adv A B m t
    have e1 : binTail A B (m + 1) (t - 1) =
        A * binTail A B m (t - 1 - 1) + B * binTail A B m (t - 1) := rfl
    have e2 : binTail A B (m + 2) t =
        A * binTail A B (m + 1) (t - 1) + B * binTail A B (m + 1) t := rfl
    have e3 : binTail (A + 1) B (m + 2) t =
        (A + 1) * binTail (A + 1) B (m + 1) (t - 1) + B * binTail (A + 1) B (m + 1) t := rfl
    rw [e2, e3]
    have m1 := Nat.mul_le_mul_left (A + 1) i1
    have m2 := Nat.mul_le_mul_left B i2
    generalize binTail A B m (t - 1 - 1) = x0 at *
    generalize binTail A B m (t - 1) = x1 at *
    generalize binTail A B m t = x2 at *
    generalize binTail A B (m + 1) (t - 1) = y1 at *
    generalize binTail A B (m + 1) t = y2 at *
    generalize binTail (A + 1) B (m + 1) (t - 1) = z1 at *
    generalize binTail (A + 1) B (m + 1) t = z2 at *
    subst e1
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at m1 m2 ⊢
    simp only [Nat.mul_left_comm] at m1 m2 ⊢
    omega

/-- One extra honest identity, the same way. -/
private theorem binTail_add_hon (A B : Nat) : ∀ m t,
    (m + 1) * binTail A B m t + binTail A B (m + 1) t ≤ binTail A (B + 1) (m + 1) t
  | 0, t => by simp only [binTail]; simp only [Nat.add_mul, Nat.one_mul, Nat.zero_add]; omega
  | m + 1, t => by
    have i1 := binTail_add_hon A B m (t - 1)
    have i2 := binTail_add_hon A B m t
    have e1 : binTail A B (m + 1) t =
        A * binTail A B m (t - 1) + B * binTail A B m t := rfl
    have e2 : binTail A B (m + 2) t =
        A * binTail A B (m + 1) (t - 1) + B * binTail A B (m + 1) t := rfl
    have e3 : binTail A (B + 1) (m + 2) t =
        A * binTail A (B + 1) (m + 1) (t - 1) + (B + 1) * binTail A (B + 1) (m + 1) t := rfl
    rw [e2, e3]
    have m1 := Nat.mul_le_mul_left A i1
    have m2 := Nat.mul_le_mul_left (B + 1) i2
    generalize binTail A B m (t - 1) = x1 at *
    generalize binTail A B m t = x2 at *
    generalize binTail A B (m + 1) (t - 1) = y1 at *
    generalize binTail A B (m + 1) t = y2 at *
    generalize binTail A (B + 1) (m + 1) (t - 1) = z1 at *
    generalize binTail A (B + 1) (m + 1) t = z2 at *
    subst e1
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at m1 m2 ⊢
    simp only [Nat.mul_left_comm] at m1 m2 ⊢
    omega

/-- **Inclusion.** Each `m`-subset gives `m!` distinct draw sequences, so
`m!·#{subsets with ≥ t adversaries} ≤ #{sequences with ≥ t adversarial draws}`. -/
theorem tail_inclusion : ∀ (pool : List Bool) (m t : Nat),
    fact m * tail (choices pool m) t ≤ tail (seqs pool m) t
  | pool, 0, t => by
    rw [tail_seqs]; simp only [fact, Nat.one_mul, choices, tail, binTail]
    cases t <;> simp
  | [], m + 1, t => by simp [choices, tail]
  | x :: xs, m + 1, t => by
    rw [tail_choices_cons, tail_seqs, Nat.mul_add, fact, Nat.mul_assoc]
    have ih1 := tail_inclusion xs (m + 1) t
    rw [tail_seqs, fact] at ih1
    cases x with
    | true =>
      have ih0 := tail_inclusion xs m (t - 1)
      rw [tail_seqs] at ih0
      have c1 : (true :: xs).count true = xs.count true + 1 := by simp
      have c2 : (true :: xs).count false = xs.count false := by simp
      rw [c1, c2]
      simp only [ite_true]
      exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ ih0) ih1)
        (binTail_add_adv _ _ m t)
    | false =>
      have ih0 := tail_inclusion xs m t
      rw [tail_seqs] at ih0
      have c1 : (false :: xs).count true = xs.count true := by simp
      have c2 : (false :: xs).count false = xs.count false + 1 := by simp
      rw [c1, c2]
      simp only [Bool.false_eq_true, ite_false]
      exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ ih0) ih1)
        (binTail_add_hon _ _ m t)

/-! ## The share bound for sampling with replacement -/

private theorem count_false_eq (pool : List Bool) :
    pool.count false = pool.length - pool.count true := by
  have := count_bool pool; omega

/-- **Share scaling (binomial).** If the adversary's share of the pool is at most
`pa/(pa+q)`, the pool's binomial tail is at most the tail at exactly that share:
`(pa+q)^m · binTail(A, B) ≤ N^m · binTail(pa, q)`. -/
theorem binTail_share (pool : List Bool) (pa q m t : Nat)
    (hshare : (pa + q) * pool.count true ≤ pa * pool.length) :
    (pa + q) ^ m * binTail (pool.count true) (pool.count false) m t ≤
      pool.length ^ m * binTail pa q m t := by
  rw [count_false_eq]
  generalize hN : pool.length = N at hshare ⊢
  generalize hA : pool.count true = A at hshare ⊢
  have hAN : A ≤ N := by rw [← hN, ← hA]; exact List.count_le_length
  have s1 := binTail_scale (pa + q) A (N - A) m t
  have s2 := binTail_scale N pa q m t
  have mono := binTail_mono m t (pa * N - (pa + q) * A) ((pa + q) * A) (q * N)
  have e1 : q * N + (pa * N - (pa + q) * A) = (pa + q) * (N - A) := by
    have h1 : (pa + q) * A ≤ (pa + q) * N := Nat.mul_le_mul_left _ hAN
    rw [Nat.mul_sub]
    simp only [Nat.add_mul] at h1 hshare ⊢
    omega
  have e2 : (pa + q) * A + (pa * N - (pa + q) * A) = N * pa := by
    rw [Nat.mul_comm N]; omega
  rw [e1, e2, s1, Nat.mul_comm q N, s2] at mono
  exact mono

/-- **Seated subsets of a larger draw.** Suppose `k` distinct identities are drawn and the seated
panel is some sublist of them, chosen by any function `seat` (which may depend on who was drawn,
adversarially). Then the outcomes in which the seated panel holds at least `t` adversaries are at
most those in which the `k` drawn identities do. So every tail bound at `k` draws (`tail_union`
and `tail_inclusion` take any draw size) also bounds the seated panel.

What this does not claim:
- that the seated panel is itself a uniform subset: in general it is not, since `seat` may favour
  the adversary; only the drawn set is uniform;
- that the drawn set is a uniform `k`-subset of the pool: that is a modelling assumption, not a
  property of a concrete sampling procedure.

For example, a 4-seat panel chosen from 6 drawn identities is bounded by the 6-identity tail. -/
theorem tail_sublist (pool : List Bool) (k t : Nat) (seat : List Bool → List Bool)
    (hseat : ∀ s, (seat s).Sublist s) :
    (choices pool k).countP (fun s => decide (t ≤ (seat s).count true)) ≤
      tail (choices pool k) t := by
  apply List.countP_mono_left
  intro s _ h
  have h1 := of_decide_eq_true h
  have h2 := (hseat s).count_le true
  exact decide_eq_true (Nat.le_trans h1 h2)

/-! ## The drawn history

If every identity drawn for a panel is distinct, the history of `k` draws is one `k`-subset of
the pool, which is what lets `tail_sublist` count it: `tail_history` states that step. Without
distinctness an identity drawn twice would count twice, and no `k`-subset matches the history. -/

/-- An element of a list, moved to the front (without `Classical.choice`, unlike core's
`List.perm_cons_erase`). -/
theorem perm_cons_erase_of_mem {α : Type} [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ l →
    l.Perm (a :: l.erase a)
  | x :: xs, h => by
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using hx)]
      have h' : a ∈ xs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      exact ((perm_cons_erase_of_mem h').cons x).trans (List.Perm.swap a x _)

/-- In a list of distinct elements, erasing `a` leaves only elements other than `a` (core's
`List.Nodup.mem_erase_iff` uses `Classical.choice`). -/
theorem mem_erase_of_nodup {α : Type} [DecidableEq α] {a y : α} : ∀ {l : List α}, l.Nodup →
    y ∈ l.erase a → y ≠ a ∧ y ∈ l
  | x :: xs, hnd, hy => by
    have hxs := (List.nodup_cons.mp hnd)
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head] at hy
      exact ⟨fun e => hxs.1 (e ▸ hy), .tail _ hy⟩
    · rw [List.erase_cons_tail (by simpa using hx)] at hy
      rcases List.mem_cons.mp hy with h | h
      · exact ⟨h ▸ hx, h ▸ .head _⟩
      · obtain ⟨h1, h2⟩ := mem_erase_of_nodup hxs.2 h
        exact ⟨h1, .tail _ h2⟩

/-- A list of distinct members of `pool` is a reordering of a sublist of `pool`. -/
theorem exists_sublist_perm {α : Type} [DecidableEq α] : ∀ {pool hist : List α},
    hist.Nodup → (∀ x ∈ hist, x ∈ pool) → ∃ s : List α, s.Sublist pool ∧ s.Perm hist
  | [], hist, _, hin => by
    cases hist with
    | nil => exact ⟨[], .slnil, .nil⟩
    | cons x _ => exact absurd (hin x (.head _)) (fun h => nomatch h)
  | x :: xs, hist, hnd, hin => by
    by_cases hx : x ∈ hist
    · have hp := perm_cons_erase_of_mem hx
      have hin' : ∀ y ∈ hist.erase x, y ∈ xs := by
        intro y hy
        obtain ⟨hne, hy'⟩ := mem_erase_of_nodup hnd hy
        rcases List.mem_cons.mp (hin y hy') with h | h
        · exact absurd h hne
        · exact h
      obtain ⟨s, hs, hps⟩ := exists_sublist_perm (List.Nodup.erase x hnd) hin'
      exact ⟨x :: s, hs.cons_cons x, (hps.cons x).trans hp.symm⟩
    · have hin' : ∀ y ∈ hist, y ∈ xs := fun y hy => by
        rcases List.mem_cons.mp (hin y hy) with h | h
        · exact absurd (h ▸ hy) hx
        · exact h
      obtain ⟨s, hs, hps⟩ := exists_sublist_perm hnd hin'
      exact ⟨s, hs.cons x, hps⟩

/-- Every sublist of the pool is an outcome of the exact draw of its length. -/
theorem mem_choices_of_sublist {α : Type} : ∀ {s pool : List α}, s.Sublist pool →
    s ∈ choices pool s.length
  | _, _, .slnil => .head _
  | s, _ :: l, .cons _ h => by
    cases s with
    | nil => cases l <;> exact .head _
    | cons y ys =>
      exact List.mem_append_right _ (mem_choices_of_sublist h)
  | _, _, .cons_cons _ h => List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_choices_of_sublist h, rfl⟩)

/-- **The drawn history.** With identities `α` (adversarial when `adv`), a
history `hist` of distinct identities drawn from `pool`, and a seated panel kept from it (a
sublist chosen by any function of the draw), the history is an outcome of the exact
`|hist|`-seat draw from the pool: some outcome `s` is a reordering of the history's adversary
marks (`s.Perm (hist.map adv)`, so it has the history's adversaries exactly), and so it has at
least as many adversarial seats as the seated panel. So the seated panel's tail is bounded by
the `|hist|`-draw tail (`tail_sublist`). -/
theorem tail_history {α : Type} [DecidableEq α] (adv : α → Bool) (pool hist seated : List α)
    (hnd : hist.Nodup) (hin : ∀ x ∈ hist, x ∈ pool) (hseat : seated.Sublist hist) :
    ∃ s ∈ choices (pool.map adv) hist.length,
      s.Perm (hist.map adv) ∧ (seated.map adv).count true ≤ s.count true := by
  obtain ⟨s, hs, hps⟩ := exists_sublist_perm hnd hin
  refine ⟨s.map adv, ?_, hps.map adv, ?_⟩
  · have := mem_choices_of_sublist (hs.map adv)
    rw [List.length_map, hps.length_eq] at this
    exact this
  · rw [(hps.map adv).count_eq]
    exact (hseat.map adv).count_le true

end OpenEngine.Tails
