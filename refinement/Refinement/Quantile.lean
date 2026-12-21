import Refinement.Extracted.Funs
import OpenEngine.Quantile

/-!
# Refinement: `quantile` equals `OpenEngine.quantile`
-/

open Aeneas Aeneas.Std Result open_engine

namespace Refinement

/-- A Rust ballot as a specification ballot. -/
def toSpec (b : open_engine.Ballot) : OpenEngine.Ballot := ⟨b.key.val, b.w.val, b.s.val⟩

/-- The specification view of the suffix of `bs` from index `i`. -/
def sfx (bs : Slice open_engine.Ballot) (i : Nat) : List OpenEngine.Ballot :=
  ((bs.val).drop i).map toSpec

theorem sfx_cons (bs : Slice open_engine.Ballot) {i : Nat} (h : i < bs.length) :
    sfx bs i = toSpec bs.val[i] :: sfx bs (i + 1) := by
  simp only [sfx] at *
  rw [List.drop_eq_getElem_cons h, List.map_cons]

theorem sfx_end (bs : Slice open_engine.Ballot) {i : Nat} (h : bs.length ≤ i) : sfx bs i = [] := by
  simp only [sfx] at *
  rw [List.drop_eq_nil_of_le h, List.map_nil]

/-- The total weight loop: from index `i` with accumulator `acc`, it returns `acc + W(suffix)`. -/
theorem total_weight_loop_spec (bs : Slice open_engine.Ballot) (acc : U64) (i : Usize)
    (hi : i.val ≤ bs.length)
    (hb : acc.val + OpenEngine.W (sfx bs i.val) ≤ U64.max) :
    total_weight_loop bs acc i ⦃ r => r.val = acc.val + OpenEngine.W (sfx bs i.val) ⦄ := by
  unfold total_weight_loop
  apply loop.spec_decr_nat (measure := fun (x : U64 × Usize) => bs.length - x.2.val)
    (inv := fun (x : U64 × Usize) => x.2.val ≤ bs.length ∧
      x.1.val + OpenEngine.W (sfx bs x.2.val) =
        acc.val + OpenEngine.W (sfx bs i.val))
  · rintro ⟨a, j⟩ ⟨hj, heq⟩
    unfold total_weight_loop.body
    simp only at hj heq ⊢
    split
    · next hlt =>
      have hlt' : j.val < bs.length := by
        simpa only [UScalar.lt_equiv, Slice.len_val] using hlt
      rw [sfx_cons bs hlt'] at heq
      simp only [OpenEngine.W, toSpec] at heq
      step as ⟨b, hbv⟩
      step as ⟨a1, ha1⟩
      step as ⟨j1, hj1⟩
      subst hbv
      rw [hj1]
      refine ⟨by omega, by omega, by omega⟩
    · next hge =>
      have hge' : bs.length ≤ j.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using hge
      rw [sfx_end bs hge'] at heq
      simp only [OpenEngine.W] at heq
      simp only [WP.spec_ok]
      omega
  · exact ⟨hi, rfl⟩

/-- The `wLe` loop: from index `i` with accumulator `acc`, it returns `acc + wLe t (suffix)`. -/
theorem weight_le_loop_spec (bs : Slice open_engine.Ballot) (t : I64) (acc : U64) (i : Usize)
    (hi : i.val ≤ bs.length)
    (hb : acc.val + OpenEngine.wLe t.val (sfx bs i.val) ≤ U64.max) :
    weight_le_loop bs t acc i ⦃ r =>
      r.val = acc.val + OpenEngine.wLe t.val (sfx bs i.val) ⦄ := by
  unfold weight_le_loop
  apply loop.spec_decr_nat (measure := fun (x : U64 × Usize) => bs.length - x.2.val)
    (inv := fun (x : U64 × Usize) => x.2.val ≤ bs.length ∧
      x.1.val + OpenEngine.wLe t.val (sfx bs x.2.val) =
        acc.val + OpenEngine.wLe t.val (sfx bs i.val))
  · rintro ⟨a, j⟩ ⟨hj, heq⟩
    unfold weight_le_loop.body
    simp only at hj heq ⊢
    split
    · next hlt =>
      have hlt' : j.val < bs.length := by
        simpa only [UScalar.lt_equiv, Slice.len_val] using hlt
      rw [sfx_cons bs hlt'] at heq
      simp only [OpenEngine.wLe, toSpec] at heq
      step as ⟨b, hbv⟩
      subst hbv
      split
      · next hle =>
        have hle' : ((↑bs : List Ballot)[j.val]).s.val ≤ t.val := by
          simpa only [IScalar.le_equiv] using hle
        simp only [hle', ↓reduceIte] at heq
        step as ⟨a1, ha1⟩
        step as ⟨j1, hj1⟩
        rw [hj1]
        refine ⟨by omega, by omega, by omega⟩
      · next hle =>
        have hle' : ¬ ((↑bs : List Ballot)[j.val]).s.val ≤ t.val := by
          simpa only [IScalar.le_equiv] using hle
        simp only [hle', ↓reduceIte] at heq
        simp only [bind_ok]
        step as ⟨j1, hj1⟩
        rw [hj1]
        refine ⟨by omega, by omega, by omega⟩
    · next hge =>
      have hge' : bs.length ≤ j.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using hge
      rw [sfx_end bs hge'] at heq
      simp only [OpenEngine.wLe] at heq
      simp only [WP.spec_ok]
      omega
  · exact ⟨hi, rfl⟩

theorem sfx_zero (bs : Slice open_engine.Ballot) : sfx bs 0 = (bs.val).map toSpec := by
  simp only [sfx, List.drop_zero]

/-- `total_weight` computes `OpenEngine.W`, without overflow, when the total fits `u64`. -/
theorem total_weight_spec (bs : Slice open_engine.Ballot)
    (hW : OpenEngine.W (sfx bs 0) ≤ U64.max) :
    total_weight bs ⦃ r => r.val = OpenEngine.W (sfx bs 0) ⦄ := by
  unfold total_weight
  have := total_weight_loop_spec bs 0#u64 0#usize (by simp) (by simpa using hW)
  simpa using this

/-- `weight_le` computes `OpenEngine.wLe`, without overflow, when the total fits `u64`. -/
@[step]
theorem weight_le_spec (bs : Slice open_engine.Ballot) (t : I64)
    (hW : OpenEngine.W (sfx bs 0) ≤ U64.max) :
    weight_le bs t ⦃ r => r.val = OpenEngine.wLe t.val (sfx bs 0) ⦄ := by
  unfold weight_le
  have hle := OpenEngine.wLe_le_W t.val (sfx bs 0)
  have := weight_le_loop_spec bs t 0#u64 0#usize (by simp) (by simp; omega)
  simpa using this

/-! ## The quantile loop -/

/-- One step of the running minimum. -/
def stepBest (best : Option Int) (c : Int) : Option Int :=
  match best with
  | none => some c
  | some b => some (if c < b then c else b)

/-- The running minimum folded over a list. -/
def accMin (best : Option Int) : List Int → Option Int
  | [] => best
  | c :: l => accMin (stepBest best c) l

theorem accMin_some (b : Int) (l : List Int) : accMin (some b) l = some (l.foldl min b) := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih =>
    have e : (if c < b then c else b) = min b c := by
      rw [Int.min_def]; split <;> split <;> omega
    simp only [accMin, stepBest, List.foldl_cons, e]
    exact ih _

/-- Folding the running minimum from nothing is `List.min?`. -/
theorem accMin_none (l : List Int) : accMin none l = l.min? := by
  cases l with
  | nil => rfl
  | cons c l => simp only [accMin, stepBest, accMin_some]; rfl

/-- The candidate scores in a list, under the specification's quantile test against the whole list
`L`. -/
def cands (num den : Nat) (L l : List OpenEngine.Ballot) : List Int :=
  (l.map OpenEngine.Ballot.s).filter
    (fun c => decide (num * OpenEngine.W L ≤ den * OpenEngine.wLe c L))

theorem cands_cons (num den : Nat) (L : List OpenEngine.Ballot)
    (x : OpenEngine.Ballot) (l : List OpenEngine.Ballot) :
    cands num den L (x :: l) =
      if num * OpenEngine.W L ≤ den * OpenEngine.wLe x.s L
      then x.s :: cands num den L l else cands num den L l := by
  simp only [cands, List.map_cons, List.filter_cons, decide_eq_true_eq]

theorem u64_mul_le (x y : U64) : x.val * y.val ≤ U128.max := by
  have hx : x.val ≤ U64.max := by scalar_tac
  have hy : y.val ≤ U64.max := by scalar_tac
  have := Nat.mul_le_mul hx hy
  rw [U64.max_eq] at this
  rw [U128.max_eq]
  omega

/-- The quantile loop folds the running minimum over the remaining candidates. -/
theorem quantile_loop_spec (num den : U64) (bs : Slice open_engine.Ballot) (total : U64)
    (htot : total.val = OpenEngine.W (sfx bs 0))
    (hW : OpenEngine.W (sfx bs 0) ≤ U64.max) (best : Option I64) (i : Usize)
    (hi : i.val ≤ bs.length) :
    quantile_loop num den bs total best i ⦃ r =>
      r.map (·.val) =
          accMin (best.map (·.val)) (cands num.val den.val (sfx bs 0) (sfx bs i.val)) ⦄ := by
  unfold quantile_loop
  apply loop.spec_decr_nat (measure := fun (x : Option I64 × Usize) => bs.length - x.2.val)
    (inv := fun (x : Option I64 × Usize) => x.2.val ≤ bs.length ∧
      accMin (x.1.map (·.val)) (cands num.val den.val (sfx bs 0) (sfx bs x.2.val)) =
        accMin (best.map (·.val)) (cands num.val den.val (sfx bs 0) (sfx bs i.val)))
  · rintro ⟨b', j⟩ ⟨hj, heq⟩
    unfold quantile_loop.body
    simp only at hj heq ⊢
    split
    · next hlt =>
      have hlt' : j.val < bs.length := by
        simpa only [UScalar.lt_equiv, Slice.len_val] using hlt
      rw [sfx_cons bs hlt', cands_cons] at heq
      step as ⟨b, hbv⟩
      subst hbv
      step as ⟨mass, hmass⟩
      have hm1 := u64_mul_le num total
      have hm2 := u64_mul_le den mass
      step with UScalar.cast_inBounds_spec as ⟨i2, hi2⟩
      step with UScalar.cast_inBounds_spec as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step with UScalar.cast_inBounds_spec as ⟨i5, hi5⟩
      step with UScalar.cast_inBounds_spec as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      -- the Rust test is exactly the specification's candidate predicate
      have hpred : (i4 ≤ i7) ↔ (↑num * OpenEngine.W (sfx bs 0) ≤
          ↑den * OpenEngine.wLe (toSpec (↑bs : List Ballot)[j.val]).s (sfx bs 0)) := by
        rw [UScalar.le_equiv, hi4, hi7, hi2, hi3, hi5, hi6, hmass, htot]; rfl
      split
      · next hp =>
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hpred.mp hp))] at heq
        simp only [accMin] at heq
        cases b' with
        | none =>
          simp only [Option.map_none, stepBest] at heq
          simp only [bind_ok]
          step as ⟨j1, hj1⟩
          rw [hj1]
          exact ⟨by omega, by simpa [toSpec] using heq, by omega⟩
        | some b1 =>
          simp only [Option.map_some, stepBest] at heq
          dsimp only
          split
          · next hlt2 =>
            have hlt2' : ((↑bs : List Ballot)[j.val]).s.val < b1.val := by
              simpa only [IScalar.lt_equiv] using hlt2
            simp only [toSpec, hlt2', ↓reduceIte] at heq
            simp only [bind_ok]
            step as ⟨j1, hj1⟩
            rw [hj1]
            exact ⟨by omega, by simpa using heq, by omega⟩
          · next hlt2 =>
            have hlt2' : ¬ ((↑bs : List Ballot)[j.val]).s.val < b1.val := by
              simpa only [IScalar.lt_equiv] using hlt2
            simp only [toSpec, hlt2', ↓reduceIte] at heq
            simp only [bind_ok]
            step as ⟨j1, hj1⟩
            rw [hj1]
            exact ⟨by omega, by simpa using heq, by omega⟩
      · next hp =>
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hp (hpred.mpr h)))] at heq
        simp only [bind_ok]
        step as ⟨j1, hj1⟩
        rw [hj1]
        exact ⟨by omega, heq, by omega⟩
    · next hge =>
      have hge' : bs.length ≤ j.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using hge
      rw [sfx_end bs hge'] at heq
      simp only [cands, List.map_nil, List.filter_nil, accMin] at heq
      simp only [WP.spec_ok]
      exact heq
  · exact ⟨hi, rfl⟩

/-! ## The refinement theorem -/

theorem cands_eq_qcands (num den : Nat) (L : List OpenEngine.Ballot) :
    cands num den L L = OpenEngine.qcands num den L := rfl

/-- **`quantile` refines `OpenEngine.quantile`.** When the total weight fits in `u64` (every
product is taken in `u128`), `quantile` terminates without failure and returns exactly
`OpenEngine.quantile` on the same ballots. -/
theorem quantile_refines (num den : U64) (bs : Slice open_engine.Ballot)
    (hW : OpenEngine.W ((bs.val).map toSpec) ≤ U64.max) :
    quantile num den bs ⦃ r =>
      r.map (·.val) = OpenEngine.quantile num.val den.val ((bs.val).map toSpec) ⦄ := by
  rw [← sfx_zero] at hW ⊢
  unfold quantile
  step with total_weight_spec as ⟨total, htot⟩
  refine WP.spec_mono (quantile_loop_spec num den bs total htot hW none 0#usize (by simp)) ?_
  intro r hr
  rw [hr]
  simp only [Option.map_none, accMin_none]
  rfl

end Refinement
