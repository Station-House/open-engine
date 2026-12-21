import Refinement.Arith
import Refinement.Quantile
import OpenEngine.Priority

/-!
# Refinement: `priority` equals `OpenEngine.priority`

`clip`, `ciMag`, `CI`, `Feature.term`, `featSum`, `aging` and `priority`. The bounds are collected
in `PrioBounds`: the base and the sum of every clip and the aging cap stay within `2^62`.
-/

open Aeneas Aeneas.Std Result open_engine

set_option linter.unusedSimpArgs false

namespace Refinement.Priority

open OpenEngine Refinement.Arith

/-! ## The abstraction and the bounds -/

def toFeat (f : priority.Feature) : Feature := ⟨f.beta.val, f.b.val, f.value.val⟩

def toPP (pp : priority.PrioParams) : PrioParams :=
  ⟨pp.s.val, pp.bci.val, pp.kappa_ci.val, pp.gamma.val, pp.a_max.val⟩

/-- `Σ B_k` over the features. -/
def sumB : List priority.Feature → Nat
  | [] => 0
  | f :: l => f.b.val + sumB l

/-- **The priority's bounds**: `|Base| ≤ 2^62`, and the signal clips and the aging cap well
inside that range: `B_ci + Σ B_k + A_max < 2^62`. -/
structure PrioBounds (pp : priority.PrioParams) (base : I64) (fs : List priority.Feature) : Prop where
  base_lo : -2 ^ 62 ≤ base.val
  base_hi : base.val ≤ 2 ^ 62
  signals : pp.bci.val + sumB fs + pp.a_max.val < 2 ^ 62

/-! ## The terms -/

@[step]
theorem clip_spec (b : U64) (x : I128) (hb : b.val ≤ 2 ^ 62) :
    priority.clip b x ⦃ r => r.val = clip b.val x.val ⦄ := by
  unfold priority.clip clip
  step with UScalar.hcast_inBounds_spec as ⟨bb, hbb⟩
  step as ⟨nb, hnb⟩
  split
  · next h =>
    have h' : x.val < -(b.val : Int) := by have : x.val < nb.val := h; omega
    simp only [bind_ok, WP.spec_ok]
    rw [cast_i64_val _ (by omega)]
    simp [h', hnb, hbb]
  · next h =>
    have h' : ¬ x.val < -(b.val : Int) := by have : ¬ x.val < nb.val := h; omega
    split
    · next h2 =>
      have h2' : (b.val : Int) < x.val := by have : bb.val < x.val := h2; omega
      simp only [bind_ok, WP.spec_ok]
      rw [cast_i64_val _ (by omega)]
      simp [h', h2', hbb]
    · next h2 =>
      have h2' : ¬ (b.val : Int) < x.val := by have : ¬ bb.val < x.val := h2; omega
      simp only [bind_ok, WP.spec_ok]
      rw [cast_i64_val _ (by have := x.hBounds; simp at this; omega)]
      simp [h', h2']

@[step]
theorem unsigned_abs_spec (x : I64) :
    core.num.I64.unsigned_abs x ⦃ r => r.val = x.val.natAbs ⦄ := by
  have ha : x.val.natAbs ≤ 2 ^ 63 := by have := x.hBounds; simp at this; omega
  simp only [core.num.I64.unsigned_abs, WP.spec_ok]
  have h64 : x.val.natAbs < 18446744073709551616 := by
    have : (2 : Nat) ^ 63 = 9223372036854775808 := by norm_num
    omega
  simp [UScalar.val, Nat.mod_eq_of_lt h64]

@[step]
theorem ci_mag_spec (bci κ : U64) (n : I64) :
    priority.ci_mag bci κ n ⦃ r => r.val = ciMag bci.val κ.val n.val ⦄ := by
  unfold priority.ci_mag ciMag
  have ha : n.val.natAbs ≤ 2 ^ 63 := by have := n.hBounds; simp at this; omega
  step as ⟨a, ha'⟩
  step as ⟨i, hi⟩
  have hi' : i.val = n.val.natAbs + 1 := by rw [hi, ha']
  step as ⟨l, hl⟩
  step with UScalar.cast_inBounds_spec as ⟨i1, hi1⟩
  step with UScalar.cast_inBounds_spec as ⟨i2, hi2⟩
  have hl64 : l.val < 64 := by
    rw [hl]
    rcases Nat.eq_zero_or_pos i.val with h | h
    · rw [h]; decide
    · exact (Nat.log2_lt (by omega)).mpr (by have := i.hBounds; simpa [U64.size] using this)
  have hp : i1.val * i2.val ≤ U128.max := by
    rw [hi1, hi2]; exact Refinement.u64_mul_le κ l
  step as ⟨p, hp'⟩
  step with UScalar.cast_inBounds_spec as ⟨i3, hi3⟩
  have hnat : p.val = κ.val * Nat.log2 (1 + n.val.natAbs) := by
    rw [hp', hi1, hi2, hl, hi', Nat.add_comm]
  split
  · next h =>
    have h' : p.val ≤ bci.val := by have : p.val ≤ i3.val := h; omega
    simp only [WP.spec_ok]
    have hbci : bci.val ≤ U64.max := by scalar_tac
    rw [U64.max_eq] at hbci
    rw [cast_u64_val _ (by omega)]
    unfold capAt; rw [← hnat]; simp [h']
  · next h =>
    have h' : ¬ p.val ≤ bci.val := by have : ¬ p.val ≤ i3.val := h; omega
    simp only [WP.spec_ok]
    unfold capAt; rw [← hnat]; simp [h']

@[step]
theorem ci_spec (bci κ : U64) (n : I64) (hb : bci.val ≤ 2 ^ 62) :
    priority.ci bci κ n ⦃ r => r.val = CI bci.val κ.val n.val ⦄ := by
  unfold priority.ci CI
  step as ⟨m0, hm0⟩
  have hle : m0.val ≤ bci.val := by rw [hm0]; exact capAt_le_cap _ _
  step with UScalar.hcast_inBounds_spec as ⟨m, hm⟩
  split
  · next h =>
    have h' : 0 ≤ n.val := h
    simp [h', hm, hm0]
  · next h =>
    have h' : ¬ 0 ≤ n.val := h
    step as ⟨nm, hnm⟩
    simp [h', hnm, hm, hm0]

@[step]
theorem feature_term_spec (s : U64) (f : priority.Feature) (hb : f.b.val ≤ 2 ^ 62) :
    priority.feature_term s f ⦃ r => r.val = (toFeat f).term s.val ⦄ := by
  unfold priority.feature_term Feature.term toFeat
  step with IScalar.cast_inBounds_spec as ⟨i, hi⟩
  step with IScalar.cast_inBounds_spec as ⟨i1, hi1⟩
  have hb1 := f.beta.hBounds
  have hb2 := f.value.hBounds
  simp at hb1 hb2
  have hm : -2 ^ 127 ≤ i.val * i1.val ∧ i.val * i1.val ≤ 2 ^ 127 - 1 := by
    rw [hi, hi1]; constructor <;> nlinarith
  step as ⟨i2, hi2⟩
  step with UScalar.hcast_inBounds_spec as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨r, hr⟩
  rw [hr, hi4, hi2, hi, hi1, hi3]

theorem featSum_bounds (S : Nat) (l : List priority.Feature) :
    -(sumB l : Int) ≤ featSum S (l.map toFeat) ∧ featSum S (l.map toFeat) ≤ sumB l := by
  induction l with
  | nil => simp [featSum, sumB]
  | cons f l ih =>
    have := clip_bounds f.b.val (f.beta.val * f.value.val / (S : Int))
    simp only [List.map_cons, featSum, sumB, Feature.term, toFeat] at *
    constructor <;> push_cast <;> omega

theorem sumB_cons_drop (l : List priority.Feature) {j : Nat} (h : j < l.length) :
    sumB (l.drop j) = l[j].b.val + sumB (l.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem featSum_cons_drop (S : Nat) (l : List priority.Feature) {j : Nat} (h : j < l.length) :
    featSum S ((l.drop j).map toFeat) = (toFeat l[j]).term S + featSum S ((l.drop (j +
        1)).map toFeat) := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem sumB_le_of_mem (l : List priority.Feature) {j : Nat} (h : j < l.length) :
    l[j].b.val ≤ sumB l := by
  induction l generalizing j with
  | nil => simp at h
  | cons f l ih =>
    cases j with
    | zero => simp [sumB]
    | succ j => simp only [List.getElem_cons_succ, sumB]; have := ih (by simpa using h); omega

theorem sumB_drop_le (l : List priority.Feature) (j : Nat) : sumB (l.drop j) ≤ sumB l := by
  induction l generalizing j with
  | nil => simp [sumB]
  | cons f l ih => cases j with
    | zero => simp
    | succ j => simp only [List.drop_succ_cons, sumB]; have := ih j; omega

theorem feat_sum_loop_spec (s : U64) (fs : Slice priority.Feature) (acc : I64) (i : Usize)
    (hi : i.val ≤ fs.length) (hB : sumB fs.val ≤ 2 ^ 62)
    (hacc_lo : -((sumB fs.val - sumB (fs.val.drop i.val) : Nat) : Int) ≤ acc.val)
    (hacc_hi : acc.val ≤ ((sumB fs.val - sumB (fs.val.drop i.val) : Nat) : Int)) :
    priority.feat_sum_loop s fs acc i ⦃ r =>
      r.val = acc.val + featSum s.val ((fs.val.drop i.val).map toFeat) ⦄ := by
  unfold priority.feat_sum_loop
  apply loop.spec_decr_nat (measure := fun (x : I64 × Usize) => fs.length - x.2.val)
    (inv := fun (x : I64 × Usize) => x.2.val ≤ fs.length ∧
      (-((sumB fs.val - sumB (fs.val.drop x.2.val) : Nat) : Int) ≤ x.1.val ∧
        x.1.val ≤ ((sumB fs.val - sumB (fs.val.drop x.2.val) : Nat) : Int)) ∧
      x.1.val + featSum s.val ((fs.val.drop x.2.val).map toFeat) =
        acc.val + featSum s.val ((fs.val.drop i.val).map toFeat))
  · rintro ⟨a, j⟩ ⟨hj, hab, heq⟩
    unfold priority.feat_sum_loop.body
    simp only at hj hab heq ⊢
    split
    · next hlt =>
      have hlt' : j.val < fs.length := by simpa only [UScalar.lt_equiv, Slice.len_val] using hlt
      rw [featSum_cons_drop _ _ hlt'] at heq
      have hd1 := sumB_cons_drop fs.val hlt'
      have hd2 := sumB_drop_le fs.val j.val
      rw [hd1] at hd2
      rw [hd1] at hab
      step as ⟨f, hf⟩
      subst hf
      have hbj : (fs.val[j.val]).b.val ≤ 2 ^ 62 := by
        have := sumB_le_of_mem fs.val hlt'; omega
      step as ⟨t, ht⟩
      have htb := clip_bounds (fs.val[j.val]).b.val
        ((toFeat fs.val[j.val]).β * (toFeat fs.val[j.val]).value / (s.val : Int))
      simp only [Feature.term, toFeat] at ht
      simp only [toFeat] at htb
      have hsum : sumB fs.val - ((fs.val[j.val]).b.val + sumB (List.drop (j.val + 1) fs.val)) +
          (fs.val[j.val]).b.val = sumB fs.val - sumB (List.drop (j.val + 1) fs.val) := by omega
      have hlo : -2 ^ 63 ≤ a.val + t.val := by rw [ht]; omega
      have hhi : a.val + t.val ≤ 2 ^ 63 - 1 := by rw [ht]; omega
      step as ⟨a1, ha1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, ?_, ?_, by omega⟩
      · rw [hj1, ha1, ht]; omega
      · rw [hj1, ha1, ht]; omega
      · rw [hj1, ha1, ht, ← heq]; simp only [Feature.term, toFeat]; ring
    · next hge =>
      have hge' : fs.length ≤ j.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using hge
      rw [List.drop_eq_nil_of_le hge', List.map_nil] at heq
      simp only [featSum, Int.add_zero] at heq
      simp only [WP.spec_ok]
      rw [heq]
  · exact ⟨hi, ⟨hacc_lo, hacc_hi⟩, rfl⟩

@[step]
theorem feat_sum_spec (s : U64) (fs : Slice priority.Feature) (hB : sumB fs.val ≤ 2 ^ 62) :
    priority.feat_sum s fs ⦃ r => r.val = featSum s.val (fs.val.map toFeat) ⦄ := by
  unfold priority.feat_sum
  have := feat_sum_loop_spec s fs 0#i64 0#usize (by simp) hB (by simp) (by simp)
  simpa using this

@[step]
theorem aging_spec (γ amax age : U64) :
    priority.aging γ amax age ⦃ r => r.val = capAt amax.val (γ.val * age.val) ⦄ := by
  unfold priority.aging capAt
  step with UScalar.cast_inBounds_spec as ⟨i, hi⟩
  step with UScalar.cast_inBounds_spec as ⟨i1, hi1⟩
  have hp : i.val * i1.val ≤ U128.max := by
    rw [hi, hi1]; exact Refinement.u64_mul_le γ age
  step as ⟨p, hp'⟩
  step with UScalar.cast_inBounds_spec as ⟨i2, hi2⟩
  split
  · next h =>
    have h' : γ.val * age.val ≤ amax.val := by
      have : p.val ≤ i2.val := h; rw [hp', hi, hi1, hi2] at this; exact this
    simp only [WP.spec_ok]
    have hamax : amax.val ≤ U64.max := by scalar_tac
    rw [U64.max_eq] at hamax
    rw [cast_u64_val _ (by rw [hp', hi, hi1]; omega)]
    simp [h', hp', hi, hi1]
  · next h =>
    have h' : ¬ γ.val * age.val ≤ amax.val := by
      have : ¬ p.val ≤ i2.val := h; rw [hp', hi, hi1, hi2] at this; exact this
    simp [h']

/-- **`priority` refines `OpenEngine.priority`** under `PrioBounds`. -/
theorem priority_refines (pp : priority.PrioParams) (base votes : I64) (fs : Slice priority.Feature)
    (age : U64) (hwb : PrioBounds pp base fs.val) :
    priority.priority pp base votes fs age ⦃ r =>
      r.val = priority (toPP pp) base.val votes.val (fs.val.map toFeat) age.val ⦄ := by
  obtain ⟨hb0, hb1, hsig⟩ := hwb
  unfold priority.priority priority
  step with ci_spec as ⟨c, hc⟩
  have hcb := CI_bounds pp.bci.val pp.kappa_ci.val votes.val
  step with feat_sum_spec as ⟨f, hf⟩
  have hfb := featSum_bounds pp.s.val fs.val
  step as ⟨a0, ha0⟩
  have hab : a0.val ≤ pp.a_max.val := by rw [ha0]; exact capAt_le_cap _ _
  step with UScalar.hcast_inBounds_spec as ⟨a, ha⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  rw [hi3, hi2, hi1, hc, hf, ha, ha0]
  simp [toPP, aging]

end Refinement.Priority
