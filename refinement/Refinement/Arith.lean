import Refinement.Extracted.Funs
import OpenEngine.Gate

/-!
# Refinement: the `arith` helpers

`cap_at` equals `OpenEngine.capAt`; `div_floor` is Lean's
`/` on `Int` (Euclidean: the floor for a positive divisor) for every divisor `d ≥ 0`; `log2` is
`Nat.log2`. None needs a bound: Rust's truncating `/` and `%` on `i128` can't overflow for `d > 0`,
and the floor correction `q − 1` happens only when `d ≥ 2`.

Also the narrowing-cast lemmas the other refinement files use.
-/

open Aeneas Aeneas.Std Result open_engine

set_option linter.unusedSimpArgs false

namespace Refinement.Arith

open OpenEngine

@[step]
theorem cap_at_spec (c x : U64) : arith.cap_at c x ⦃ r => r.val = capAt c.val x.val ⦄ := by
  unfold arith.cap_at capAt
  split
  · next h => have : x.val ≤ c.val := h; simp [this]
  · next h => have : ¬ x.val ≤ c.val := h; simp [this]


/-- **`div_floor` is Lean's `Int` division** for every `d ≥ 0` (the floor for `d > 0`, 0 for
`d = 0`), with no bound on `a`. -/
@[step]
theorem div_floor_spec (a d : I128) (hd : 0 ≤ d.val) :
    arith.div_floor a d ⦃ r => r.val = a.val / d.val ⦄ := by
  unfold arith.div_floor
  split
  · next h =>
    have h0 : d.val = 0 := by have : d.val ≤ 0 := h; omega
    simp [h0]
  · next h =>
    have hpos : 0 < d.val := by have : ¬ d.val ≤ 0 := h; omega
    have hne : d.val ≠ 0 := by omega
    step as ⟨q, hq⟩
    step as ⟨r, hr⟩
    have hdec := Int.mul_tdiv_add_tmod a.val d.val
    have hlt := Int.tmod_lt_of_pos a.val hpos
    have hgt := Int.lt_tmod_of_pos a.val hpos
    split
    · next hr0 =>
      have hr0' : r.val < 0 := hr0
      rw [hr] at hr0'
      -- `q − 1` can't overflow: `q = tdiv a d` with `d ≥ 2` here
      have hd2 : 2 ≤ d.val := by
        by_contra hc
        have : d.val = 1 := by omega
        rw [this, Int.tmod_one] at hr0'; omega
      have hqb : -2 ^ 126 ≤ q.val := by
        have ha : -2 ^ 127 ≤ a.val := by have := a.hBounds; simp at this; omega
        rw [hq]
        have h1 : (Int.tdiv a.val d.val) * d.val ≥ a.val - d.val + 1 := by linarith
        by_contra hc
        have hc' : Int.tdiv a.val d.val ≤ -2 ^ 126 - 1 := by omega
        have h2 : (Int.tdiv a.val d.val) * d.val ≤ (-2 ^ 126 - 1) * d.val :=
          Int.mul_le_mul_of_nonneg_right hc' (by omega)
        nlinarith
      step as ⟨q1, hq1⟩
      rw [hq1, hq]
      symm
      refine ((Int.ediv_emod_unique (r := a.val.tmod d.val + d.val) (q := a.val.tdiv d.val - 1)
        hpos).mpr ⟨by linarith, by omega, by omega⟩).1
    · next hr0 =>
      have hr0' : ¬ r.val < 0 := hr0
      rw [hr] at hr0'
      simp only [WP.spec_ok]
      rw [hq]
      symm
      refine ((Int.ediv_emod_unique (r := a.val.tmod d.val) (q := a.val.tdiv d.val)
        hpos).mpr ⟨by linarith, by omega, by omega⟩).1

theorem log2_loop_spec (v r : U64) (hr : r.val + Nat.log2 v.val ≤ U64.max) :
    arith.log2_loop v r ⦃ x => x.val = r.val + Nat.log2 v.val ⦄ := by
  unfold arith.log2_loop
  apply loop.spec_decr_nat (measure := fun (x : U64 × U64) => x.1.val)
    (inv := fun (x : U64 × U64) => x.2.val + Nat.log2 x.1.val = r.val + Nat.log2 v.val)
  · rintro ⟨w, s⟩ heq
    unfold arith.log2_loop.body
    simp only at heq ⊢
    split
    · next h =>
      have h2 : 2 ≤ w.val := h
      rw [Nat.log2_def] at heq; simp only [h2, ↓reduceIte] at heq
      step as ⟨w1, hw1⟩
      step as ⟨s1, hs1⟩
      refine ⟨?_, ?_⟩
      · rw [hw1, hs1]; omega
      · rw [hw1]; omega
    · next h =>
      have h2 : ¬ 2 ≤ w.val := h
      rw [Nat.log2_def] at heq; simp only [h2, ↓reduceIte] at heq
      simp only [WP.spec_ok]
      omega
  · rfl

/-- **`log2` is `Nat.log2`**, with no hypothesis. -/
@[step]
theorem log2_spec (x : U64) : arith.log2 x ⦃ r => r.val = Nat.log2 x.val ⦄ := by
  unfold arith.log2
  have hx : Nat.log2 x.val < 64 := by
    rcases Nat.eq_zero_or_pos x.val with h | h
    · rw [h]; decide
    · exact (Nat.log2_lt (by omega)).mpr (by have := x.hBounds; simpa [U64.size] using this)
  have := log2_loop_spec x 0#u64 (by simp; scalar_tac)
  simpa using this

/-! ## Narrowing casts -/

theorem cast_i64_val (x : I128) (h : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63) :
    (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]
  apply Int.bmod_eq_of_le <;> simp <;> omega

theorem cast_u64_val (x : U128) (h : x.val < 2 ^ 64) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa using h)

end Refinement.Arith
