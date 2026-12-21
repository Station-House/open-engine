import Refinement.Extracted.Funs
import OpenEngine.Monotone

/-!
# Refinement: `rank` equals `OpenEngine.ahead`

`ahead_of` is one term of `OpenEngine.ahead`, and `ahead` counts the keys ahead of `(p, tb)` in
the `(−P, tie-break)` order. The count is at most the number of keys, so the only bound is that
the slice length fits `u64`.
-/

open Aeneas Aeneas.Std Result open_engine

set_option linter.unusedSimpArgs false

namespace Refinement.RankR

/-- A Rust ranking key as the specification's `(P, tie-break)` pair. -/
def toKey (k : rank.Key) : Int × Nat := (k.p.val, k.tb.val)

/-- The specification view of the suffix of `ks` from index `i`. -/
def sfxK (ks : Slice rank.Key) (i : Nat) : List (Int × Nat) := ((ks.val).drop i).map toKey

theorem sfxK_cons (ks : Slice rank.Key) {i : Nat} (h : i < ks.length) :
    sfxK ks i = toKey ks.val[i] :: sfxK ks (i + 1) := by
  simp only [sfxK]
  rw [List.drop_eq_getElem_cons (by simpa using h), List.map_cons]

theorem sfxK_end (ks : Slice rank.Key) {i : Nat} (h : ks.length ≤ i) : sfxK ks i = [] := by
  simp only [sfxK] at *
  rw [List.drop_eq_nil_of_le (by simpa using h), List.map_nil]

theorem ahead_le_length (P : Int) (tb : Nat) :
    ∀ l : List (Int × Nat), OpenEngine.ahead P tb l ≤ l.length
  | [] => Nat.le_refl _
  | (q, t) :: l => by
    have := ahead_le_length P tb l
    simp only [OpenEngine.ahead, List.length_cons]
    split
    · omega
    · split
      · split <;> omega
      · omega

/-- `ahead_of` is one term of `OpenEngine.ahead`. -/
theorem ahead_of_spec (p : I64) (tb : U64) (k : rank.Key) :
    rank.ahead_of p tb k ⦃ r => r.val = OpenEngine.ahead p.val tb.val [toKey k] ⦄ := by
  unfold rank.ahead_of
  simp only [OpenEngine.ahead, toKey, Nat.add_zero]
  split
  · next h =>
    have h' : p.val < k.p.val := by simpa only [IScalar.lt_equiv] using h
    simp [h']
  · next h =>
    have h' : ¬ p.val < k.p.val := by simpa only [IScalar.lt_equiv] using h
    split
    · next he =>
      have he' : p.val = k.p.val := by rw [he]
      split
      · next ht =>
        have ht' : k.tb.val < tb.val := by simpa only [UScalar.lt_equiv] using ht
        simp [h', he', ht']
      · next ht =>
        have ht' : ¬ k.tb.val < tb.val := by simpa only [UScalar.lt_equiv] using ht
        simp [h', he', ht']
    · next he =>
      have he' : p.val ≠ k.p.val := fun e => he (by scalar_tac)
      simp [h', he']

/-- The counting loop: from index `i` with accumulator `acc`, it returns
`acc + ahead (suffix)`. -/
theorem ahead_loop_spec (p : I64) (tb : U64) (ks : Slice rank.Key) (acc : U64) (i : Usize)
    (hi : i.val ≤ ks.length)
    (hb : acc.val + OpenEngine.ahead p.val tb.val (sfxK ks i.val) ≤ U64.max) :
    rank.ahead_loop p tb ks acc i ⦃ r =>
      r.val = acc.val + OpenEngine.ahead p.val tb.val (sfxK ks i.val) ⦄ := by
  unfold rank.ahead_loop
  apply loop.spec_decr_nat (measure := fun (x : U64 × Usize) => ks.length - x.2.val)
    (inv := fun (x : U64 × Usize) => x.2.val ≤ ks.length ∧
      x.1.val + OpenEngine.ahead p.val tb.val (sfxK ks x.2.val) =
        acc.val + OpenEngine.ahead p.val tb.val (sfxK ks i.val))
  · rintro ⟨a, j⟩ ⟨hj, heq⟩
    unfold rank.ahead_loop.body
    simp only at hj heq ⊢
    split
    · next hlt =>
      have hlt' : j.val < ks.length := by
        simpa only [UScalar.lt_equiv, Slice.len_val] using hlt
      have hc := sfxK_cons ks hlt'
      rw [hc] at heq
      step as ⟨k, hk⟩
      step with ahead_of_spec p tb k as ⟨v, hv⟩
      have hsplit : OpenEngine.ahead p.val tb.val (toKey ks.val[j.val] :: sfxK ks (j.val + 1)) =
          OpenEngine.ahead p.val tb.val [toKey ks.val[j.val]] +
            OpenEngine.ahead p.val tb.val (sfxK ks (j.val + 1)) := by
        simp only [OpenEngine.ahead, toKey, Nat.add_zero]
      rw [hsplit] at heq
      have hv' : v.val = OpenEngine.ahead p.val tb.val [toKey ks.val[j.val]] := by
        rw [hv, hk]
      step as ⟨a1, ha1⟩
      step as ⟨j1, hj1⟩
      rw [hj1]
      refine ⟨by omega, by omega, by omega⟩
    · next hge =>
      have hge' : ks.length ≤ j.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using hge
      rw [sfxK_end ks hge'] at heq
      simp only [OpenEngine.ahead] at heq
      simp only [WP.spec_ok]
      omega
  · exact ⟨hi, rfl⟩

/-- **`ahead` refines `OpenEngine.ahead`** when the number of keys fits `u64`. -/
theorem ahead_refines (p : I64) (tb : U64) (ks : Slice rank.Key)
    (hl : ks.length ≤ U64.max) :
    rank.ahead p tb ks ⦃ r =>
      r.val = OpenEngine.ahead p.val tb.val ((ks.val).map toKey) ⦄ := by
  unfold rank.ahead
  have h0 : sfxK ks 0 = (ks.val).map toKey := by simp [sfxK]
  have hle := ahead_le_length p.val tb.val (sfxK ks 0)
  have hlen : (sfxK ks 0).length = ks.length := by simp [sfxK]
  have := ahead_loop_spec p tb ks 0#u64 0#usize (by simp) (by simp; omega)
  simpa [h0] using this

end Refinement.RankR
