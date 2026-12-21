import Refinement.Arith
import Refinement.Quantile
import OpenEngine.Monotone

/-!
# Refinement: `aggregate`

- `quantile_counted` is `OpenEngine.quantile num den (counted l)`: zero-weight ballots filtered;
  `median` is `OpenEngine.med (counted l)`;
- `base` is `OpenEngine.base S` (`⌊Σ α_c · M_c / S⌋`).

The bounds: the total weight fits `u64`; for `base`, `AggBounds` (`Σ α ≤ S`, `Σ α ≤ 2^62`,
scores within `±2^62`).
-/

open Aeneas Aeneas.Std Result open_engine

set_option linter.unusedSimpArgs false

namespace Refinement.Aggregate

open OpenEngine Refinement.Arith
open Refinement (toSpec sfx sfx_cons sfx_end sfx_zero accMin stepBest accMin_none u64_mul_le
  total_weight_spec weight_le_spec)

/-! ## The counted quantile -/

/-- The candidates of `quantile num den (counted L)` in a suffix `l` of `L`: the scores of `l`'s
ballots with nonzero weight that pass the test against the whole list (whose `W` and `wLe` equal
the counted list's: `W_counted`, `wLe_counted`). -/
def candsC (num den : Nat) (L l : List OpenEngine.Ballot) : List Int :=
  ((l.filter (fun b => decide (0 < b.w))).map OpenEngine.Ballot.s).filter
    (fun c => decide (num * W L ≤ den * wLe c L))

theorem candsC_cons (num den : Nat) (L : List OpenEngine.Ballot) (x : OpenEngine.Ballot) (l : List OpenEngine.Ballot) :
    candsC num den L (x :: l) =
      if 0 < x.w then
        (if num * W L ≤ den * wLe x.s L then x.s :: candsC num den L l else candsC num den L l)
      else candsC num den L l := by
  unfold candsC
  by_cases hw : 0 < x.w
  · simp only [List.filter_cons, hw, decide_true, ↓reduceIte, List.map_cons]
    by_cases hp : num * W L ≤ den * wLe x.s L <;> simp [hp]
  · simp [List.filter_cons, hw]

theorem candsC_eq (num den : Nat) (L : List OpenEngine.Ballot) :
    candsC num den L L = qcands num den (counted L) := by
  unfold candsC qcands scores
  rw [W_counted]
  simp only [wLe_counted]
  rfl

theorem quantile_counted_loop_spec (num den : U64) (bs : Slice open_engine.Ballot) (total : U64)
    (htot : total.val = W (sfx bs 0)) (hW : W (sfx bs 0) ≤ U64.max) (best : Option I64) (i : Usize)
    (hi : i.val ≤ bs.length) :
    aggregate.quantile_counted_loop num den bs total best i ⦃ r =>
      r.map (·.val) =
          accMin (best.map (·.val)) (candsC num.val den.val (sfx bs 0) (sfx bs i.val)) ⦄ := by
  unfold aggregate.quantile_counted_loop
  apply loop.spec_decr_nat (measure := fun (x : Option I64 × Usize) => bs.length - x.2.val)
    (inv := fun (x : Option I64 × Usize) => x.2.val ≤ bs.length ∧
      accMin (x.1.map (·.val)) (candsC num.val den.val (sfx bs 0) (sfx bs x.2.val)) =
        accMin (best.map (·.val)) (candsC num.val den.val (sfx bs 0) (sfx bs i.val)))
  · rintro ⟨b', j⟩ ⟨hj, heq⟩
    unfold aggregate.quantile_counted_loop.body
    simp only at hj heq ⊢
    split
    · next hlt =>
      have hlt' : j.val < bs.length := by
        simpa only [UScalar.lt_equiv, Slice.len_val] using hlt
      rw [sfx_cons bs hlt', candsC_cons] at heq
      step as ⟨b, hbv⟩
      subst hbv
      by_cases hw0 : ((↑bs : List open_engine.Ballot)[j.val]).w = 0#u64
      · have hw' : ¬ 0 < (toSpec (↑bs : List open_engine.Ballot)[j.val]).w := by
          simp only [toSpec, hw0]; simp
        simp only [hw', ↓reduceIte] at heq
        simp only [hw0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨j1, hj1⟩
        rw [hj1]
        exact ⟨by omega, heq, by omega⟩
      · have hw' : 0 < (toSpec (↑bs : List open_engine.Ballot)[j.val]).w := by
          simp only [toSpec]
          have : ((↑bs : List open_engine.Ballot)[j.val]).w.val ≠ 0 := fun h =>
            hw0 (UScalar.eq_of_val_eq (by simpa using h))
          omega
        simp only [hw', ↓reduceIte] at heq
        have hne : (((↑bs : List open_engine.Ballot)[j.val]).w != 0#u64) = true := by
          simpa using hw0
        simp only [hne, ↓reduceIte]
        step as ⟨mass, hmass⟩
        have hm1 := u64_mul_le num total
        have hm2 := u64_mul_le den mass
        step with UScalar.cast_inBounds_spec as ⟨i2, hi2⟩
        step with UScalar.cast_inBounds_spec as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step with UScalar.cast_inBounds_spec as ⟨i5, hi5⟩
        step with UScalar.cast_inBounds_spec as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        have hpred : (i4 ≤ i7) ↔ (↑num * W (sfx bs 0) ≤
            ↑den * wLe (toSpec (↑bs : List open_engine.Ballot)[j.val]).s (sfx bs 0)) := by
          rw [UScalar.le_equiv, hi4, hi7, hi2, hi3, hi5, hi6, hmass, htot]; rfl
        split
        · next hp =>
          simp only [hpred.mp hp, ↓reduceIte] at heq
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
              have hlt2' : ((↑bs : List open_engine.Ballot)[j.val]).s.val < b1.val := by
                simpa only [IScalar.lt_equiv] using hlt2
              simp only [toSpec, hlt2', ↓reduceIte] at heq
              simp only [bind_ok]
              step as ⟨j1, hj1⟩
              rw [hj1]
              exact ⟨by omega, by simpa using heq, by omega⟩
            · next hlt2 =>
              have hlt2' : ¬ ((↑bs : List open_engine.Ballot)[j.val]).s.val < b1.val := by
                simpa only [IScalar.lt_equiv] using hlt2
              simp only [toSpec, hlt2', ↓reduceIte] at heq
              simp only [bind_ok]
              step as ⟨j1, hj1⟩
              rw [hj1]
              exact ⟨by omega, by simpa using heq, by omega⟩
        · next hp =>
          have hnp : ¬ (↑num * W (sfx bs 0) ≤
              ↑den * wLe (toSpec (↑bs : List open_engine.Ballot)[j.val]).s (sfx bs 0)) :=
            fun h => hp (hpred.mpr h)
          simp only [hnp, ↓reduceIte] at heq
          simp only [bind_ok]
          step as ⟨j1, hj1⟩
          rw [hj1]
          exact ⟨by omega, heq, by omega⟩
    · next hge =>
      have hge' : bs.length ≤ j.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using hge
      rw [sfx_end bs hge'] at heq
      simp only [candsC, List.filter_nil, List.map_nil, accMin] at heq
      simp only [WP.spec_ok]
      exact heq
  · exact ⟨hi, rfl⟩

/-- **`quantile_counted` refines `OpenEngine.quantile` on the counted ballots** when the total
weight fits `u64` (every product is taken in `u128`). -/
@[step]
theorem quantile_counted_refines (num den : U64) (bs : Slice open_engine.Ballot)
    (hW : W ((bs.val).map toSpec) ≤ U64.max) :
    aggregate.quantile_counted num den bs ⦃ r =>
      r.map (·.val) = quantile num.val den.val (counted ((bs.val).map toSpec)) ⦄ := by
  rw [← sfx_zero] at hW ⊢
  unfold aggregate.quantile_counted
  step with total_weight_spec as ⟨total, htot⟩
  refine WP.spec_mono (quantile_counted_loop_spec num den bs total htot hW none 0#usize (by simp)) ?_
  intro r hr
  rw [hr]
  simp only [Option.map_none, accMin_none]
  unfold OpenEngine.quantile
  have h0 : (↑(0#usize) : Nat) = 0 := rfl
  rw [h0, candsC_eq]

/-- **The median**: `median` is `OpenEngine.med` on the counted ballots. -/
@[step]
theorem median_refines (bs : Slice open_engine.Ballot) (hW : W ((bs.val).map toSpec) ≤ U64.max) :
    aggregate.median bs ⦃ r => r.map (·.val) = med (counted ((bs.val).map toSpec)) ⦄ := by
  unfold aggregate.median med
  exact quantile_counted_refines 1#u64 2#u64 bs hW

def toCrit (c : aggregate.Crit) : Nat × Int := (c.alpha.val, c.m.val)

/-- `Σ α_c`. -/
def sumA : List aggregate.Crit → Nat
  | [] => 0
  | c :: l => c.alpha.val + sumA l

/-- **`Base`'s bounds**: `Σ α_c ≤ S` and `≤ 2^62`, and every `|M_c| ≤ 2^62`. -/
structure AggBounds (s : U64) (cs : List aggregate.Crit) : Prop where
  alpha_le_s : sumA cs ≤ s.val
  alpha_le : sumA cs ≤ 2 ^ 62
  m_le : ∀ c ∈ cs, -2 ^ 62 ≤ c.m.val ∧ c.m.val ≤ 2 ^ 62

theorem baseSum_bounds (cs : List aggregate.Crit) (h : ∀ c ∈ cs, -2 ^ 62 ≤ c.m.val ∧ c.m.val ≤
    2 ^ 62) :
    -((sumA cs : Int) * 2 ^ 62) ≤ baseSum (cs.map toCrit) ∧
      baseSum (cs.map toCrit) ≤ (sumA cs : Int) * 2 ^ 62 := by
  induction cs with
  | nil => simp [baseSum, sumA]
  | cons c l ih =>
    have hc := h c (List.mem_cons_self ..)
    have ih' := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    simp only [List.map_cons, baseSum, toCrit, sumA] at *
    have ha : (0 : Int) ≤ c.alpha.val := by omega
    constructor <;> push_cast <;> nlinarith

theorem sumA_cons_drop (l : List aggregate.Crit) {j : Nat} (h : j < l.length) :
    sumA (l.drop j) = l[j].alpha.val + sumA (l.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem sumA_drop_le (l : List aggregate.Crit) (j : Nat) : sumA (l.drop j) ≤ sumA l := by
  induction l generalizing j with
  | nil => simp [sumA]
  | cons f l ih => cases j with
    | zero => simp
    | succ j => simp only [List.drop_succ_cons, sumA]; have := ih j; omega

theorem baseSum_cons_drop (l : List aggregate.Crit) {j : Nat} (h : j < l.length) :
    baseSum ((l.drop j).map toCrit) =
      (l[j].alpha.val : Int) * l[j].m.val + baseSum ((l.drop (j + 1)).map toCrit) := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem base_sum_loop_spec (cs : Slice aggregate.Crit) (acc : I128) (i : Usize)
    (hi : i.val ≤ cs.length) (hwb : sumA cs.val ≤ 2 ^ 62)
    (hm : ∀ c ∈ cs.val, -2 ^ 62 ≤ c.m.val ∧ c.m.val ≤ 2 ^ 62)
    (hacc : -(((sumA cs.val - sumA (cs.val.drop i.val) : Nat) : Int) * 2 ^ 62) ≤ acc.val ∧
      acc.val ≤ ((sumA cs.val - sumA (cs.val.drop i.val) : Nat) : Int) * 2 ^ 62) :
    aggregate.base_sum_loop cs acc i ⦃ r =>
      r.val = acc.val + baseSum ((cs.val.drop i.val).map toCrit) ⦄ := by
  unfold aggregate.base_sum_loop
  apply loop.spec_decr_nat (measure := fun (x : I128 × Usize) => cs.length - x.2.val)
    (inv := fun (x : I128 × Usize) => x.2.val ≤ cs.length ∧
      (-(((sumA cs.val - sumA (cs.val.drop x.2.val) : Nat) : Int) * 2 ^ 62) ≤ x.1.val ∧
        x.1.val ≤ ((sumA cs.val - sumA (cs.val.drop x.2.val) : Nat) : Int) * 2 ^ 62) ∧
      x.1.val + baseSum ((cs.val.drop x.2.val).map toCrit) =
        acc.val + baseSum ((cs.val.drop i.val).map toCrit))
  · rintro ⟨a, j⟩ ⟨hj, hab, heq⟩
    unfold aggregate.base_sum_loop.body
    simp only at hj hab heq ⊢
    split
    · next hlt =>
      have hlt' : j.val < cs.length := by simpa only [UScalar.lt_equiv, Slice.len_val] using hlt
      rw [baseSum_cons_drop _ hlt'] at heq
      have hd1 := sumA_cons_drop cs.val hlt'
      have hd2 := sumA_drop_le cs.val j.val
      have hd3 := sumA_drop_le cs.val (j.val + 1)
      rw [hd1] at hab hd2
      step as ⟨c, hc⟩
      subst hc
      have hcm := hm _ (List.getElem_mem hlt')
      step with UScalar.hcast_inBounds_spec as ⟨i2, hi2⟩
      step with IScalar.cast_inBounds_spec as ⟨i3, hi3⟩
      set A := ((cs.val)[j.val]).alpha.val with hA
      set M := ((cs.val)[j.val]).m.val with hM
      have hAM : -((A : Int) * 2 ^ 62) ≤ (A : Int) * M ∧ (A : Int) * M ≤ (A : Int) * 2 ^ 62 := by
        constructor <;> nlinarith
      have hsub : ((sumA cs.val - (A + sumA (cs.val.drop (j.val + 1))) : Nat) : Int) + A =
          ((sumA cs.val - sumA (cs.val.drop (j.val + 1)) : Nat) : Int) := by omega
      have hcap : ((sumA cs.val - sumA (cs.val.drop (j.val + 1)) : Nat) : Int) ≤ 2 ^ 62 := by omega
      have hprod : -2 ^ 124 ≤ (A : Int) * M ∧ (A : Int) * M ≤ 2 ^ 124 := by
        have : (A : Int) ≤ 2 ^ 62 := by omega
        constructor <;> nlinarith
      step as ⟨i4, hi4⟩
      have hlo : -((((sumA cs.val - sumA (cs.val.drop (j.val + 1)) : Nat) : Int)) * 2 ^ 62) ≤
          a.val + i4.val := by
        rw [hi4, hi2, hi3]; nlinarith
      have hhi : a.val + i4.val ≤ (((sumA cs.val - sumA (cs.val.drop (j.val +
          1)) : Nat) : Int)) * 2 ^ 62 := by
        rw [hi4, hi2, hi3]; nlinarith
      have hrange : ((((sumA cs.val - sumA (cs.val.drop (j.val + 1)) : Nat) : Int)) * 2 ^ 62) ≤
          2 ^ 124 := by
        nlinarith
      step as ⟨a1, ha1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, ?_, ?_, by omega⟩
      · rw [hj1, ha1]; linarith
      · rw [hj1, ha1]; linarith
      · rw [hj1, ha1, hi4, hi2, hi3, ← heq]; ring
    · next hge =>
      have hge' : cs.length ≤ j.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using hge
      rw [List.drop_eq_nil_of_le hge', List.map_nil] at heq
      simp only [baseSum, Int.add_zero] at heq
      simp only [WP.spec_ok]
      rw [heq]
  · exact ⟨hi, hacc, rfl⟩

@[step]
theorem base_sum_spec (cs : Slice aggregate.Crit) (hwb : sumA cs.val ≤ 2 ^ 62)
    (hm : ∀ c ∈ cs.val, -2 ^ 62 ≤ c.m.val ∧ c.m.val ≤ 2 ^ 62) :
    aggregate.base_sum cs ⦃ r => r.val = baseSum (cs.val.map toCrit) ⦄ := by
  unfold aggregate.base_sum
  have := base_sum_loop_spec cs 0#i128 0#usize (by simp) hwb hm (by simp)
  simpa using this

/-- The floor of `x / S` stays within `±B` when `|x| ≤ S·B` (`S > 0`). -/
theorem ediv_bounds {x : Int} {S B : Int} (hS : 0 < S) (h1 : -(S * B) ≤ x) (h2 : x ≤ S * B) :
    -B ≤ x / S ∧ x / S ≤ B := by
  constructor
  · rw [Int.le_ediv_iff_mul_le hS]; linarith
  · exact Int.ediv_le_of_le_mul hS (by linarith)

/-- **`base` refines `OpenEngine.base`** under `AggBounds`. -/
theorem base_refines (s : U64) (cs : Slice aggregate.Crit) (hwb : AggBounds s cs.val) :
    aggregate.base s cs ⦃ r => r.val = base s.val (cs.val.map toCrit) ⦄ := by
  obtain ⟨has, ha, hm⟩ := hwb
  unfold aggregate.base base
  step with base_sum_spec as ⟨x, hx⟩
  have hsb : s.val ≤ U64.max := by scalar_tac
  step with UScalar.hcast_inBounds_spec as ⟨d, hd⟩
  step with div_floor_spec as ⟨q, hq⟩
  have hb := baseSum_bounds cs.val hm
  have hq' : -2 ^ 62 ≤ q.val ∧ q.val ≤ 2 ^ 62 := by
    rcases Nat.eq_zero_or_pos s.val with h0 | hpos
    · rw [hq, hd, h0]; simp
    · rw [hq, hd, hx]
      apply ediv_bounds (by exact_mod_cast hpos)
      · have : (sumA cs.val : Int) * 2 ^ 62 ≤ (s.val : Int) * 2 ^ 62 := by
          have : (sumA cs.val : Int) ≤ s.val := by exact_mod_cast has
          nlinarith
        linarith
      · have : (sumA cs.val : Int) * 2 ^ 62 ≤ (s.val : Int) * 2 ^ 62 := by
          have : (sumA cs.val : Int) ≤ s.val := by exact_mod_cast has
          nlinarith
        linarith
  rw [cast_i64_val _ (by omega), hq, hx, hd]

end Refinement.Aggregate
