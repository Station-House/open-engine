import OpenEngine.MinMax
import OpenEngine.Ballot

/-!
# Weighted lower quantile and median

`quantile num den l` is the smallest ballot score `c` with at least a `num/den` fraction of the
weight at or below `c`; the median is `quantile 1 2`. A panel's score on a criterion is the median
of its counted ballots, `med (counted l)`, and the gate's floor is a lower quantile `Q_ρ`.

The proofs avoid `Classical.choice`: they use the constructive `min?`/max facts in
`OpenEngine.MinMax` and decidable case splits.

Theorems (see `docs/design.md`):
- Honest bounds on the median: `med_box`, `med_le_honest_quantile`, `honest_quantile_le_med`
- Honest bounds on any quantile: `quantile_le_honest_quantile`, `honest_quantile_le_quantile`
- Monotonicity: `med_mono_raise`, `quantile_mono_raise`
- Order independence: `quantile_perm`, `med_perm`
-/

namespace OpenEngine

/-- Candidates for the `num/den` weighted lower quantile: ballot scores `c` with at least a
`num/den` fraction of the weight at or below `c`. -/
def qcands (num den : Nat) (l : List Ballot) : List Int :=
  (scores l).filter (fun c => num * W l ≤ den * wLe c l)

/-- Weighted lower quantile at `num/den`: the smallest candidate. -/
def quantile (num den : Nat) (l : List Ballot) : Option Int :=
  (qcands num den l).min?

/-- Weighted lower median. -/
def med (l : List Ballot) : Option Int := quantile 1 2 l

/-! ## The quantile's specification -/

theorem quantile_eq_some_iff {num den : Nat} {l : List Ballot} {q : Int} :
    quantile num den l = some q ↔
      (q ∈ scores l ∧ num * W l ≤ den * wLe q l) ∧
      ∀ c ∈ scores l, num * W l ≤ den * wLe c l → q ≤ c := by
  simp only [quantile, qcands, OpenEngine.min?_eq_some_iff, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, fun c hc hc' => h2 c ⟨hc, hc'⟩⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, fun c ⟨hc, hc'⟩ => h2 c hc hc'⟩

/-- The quantile is itself a candidate. -/
theorem quantile_cand {num den : Nat} {l : List Ballot} {q : Int}
    (hq : quantile num den l = some q) : num * W l ≤ den * wLe q l :=
  (quantile_eq_some_iff.mp hq).1.2

/-- The quantile is some ballot's score. -/
theorem quantile_mem {num den : Nat} {l : List Ballot} {q : Int}
    (hq : quantile num den l = some q) : q ∈ scores l :=
  (quantile_eq_some_iff.mp hq).1.1

/-- The quantile is at most every candidate score. -/
theorem quantile_le {num den : Nat} {l : List Ballot} {q c : Int}
    (hq : quantile num den l = some q) (hc : c ∈ scores l)
    (hcand : num * W l ≤ den * wLe c l) : q ≤ c :=
  (quantile_eq_some_iff.mp hq).2 c hc hcand

/-- Strictly below the quantile, the mass is short of the target (given a positive target). -/
theorem lt_of_lt_quantile {num den : Nat} {l : List Ballot} {q t : Int}
    (hq : quantile num den l = some q) (hpos : 0 < num * W l) (ht : t < q) :
    den * wLe t l < num * W l := by
  refine Nat.lt_of_not_le (fun hcand => ?_)
  -- Some ballot scores at or below `t`.
  have hwpos : 0 < wLe t l := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, Nat.mul_zero] at hcand; omega
  obtain ⟨b0, hb0, hb0t⟩ := exists_le_of_wLe_pos hwpos
  -- `c` = the largest score at or below `t`.
  let L := (scores l).filter (fun x => decide (x ≤ t))
  have hb0L : b0.s ∈ L :=
    List.mem_filter.mpr ⟨mem_scores.mpr ⟨b0, hb0, rfl⟩, decide_eq_true hb0t⟩
  obtain ⟨c, hcL, hcmax⟩ := exists_max hb0L
  have ⟨hcs, hct⟩ := List.mem_filter.mp hcL
  have hct : c ≤ t := of_decide_eq_true hct
  have hgap : wLe t l = wLe c l := wLe_eq_of_gap hct (fun b hb hbt =>
    hcmax b.s (List.mem_filter.mpr ⟨mem_scores.mpr ⟨b, hb, rfl⟩, decide_eq_true hbt⟩))
  have hqc : q ≤ c := quantile_le hq hcs (hgap ▸ hcand)
  omega

/-- The quantile exists for any nonempty list and any fraction `num/den ≤ 1`. -/
theorem quantile_isSome {num den : Nat} {l : List Ballot} (hl : l ≠ []) (hnd : num ≤ den) :
    (quantile num den l).isSome := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l hl
  -- the largest score is a candidate
  obtain ⟨M, hMs, hMmax⟩ := exists_max (mem_scores.mpr ⟨b, hb, rfl⟩)
  have hall : wLe M l = W l := wLe_eq_W_of_all_le (fun b hb =>
    hMmax b.s (mem_scores.mpr ⟨b, hb, rfl⟩))
  have hcand : M ∈ qcands num den l := List.mem_filter.mpr
    ⟨hMs, by rw [hall]; exact decide_eq_true (Nat.mul_le_mul_right _ hnd)⟩
  unfold quantile
  cases h : (qcands num den l).min? with
  | none => rw [min?_eq_none_iff.mp h] at hcand; exact nomatch hcand
  | some _ => rfl

theorem med_isSome {l : List Ballot} (hl : l ≠ []) : (med l).isSome :=
  quantile_isSome hl (by decide)

/-- On counted ballots the quantile is the score of a ballot with positive weight. -/
theorem quantile_counted_mem {num den : Nat} {l : List Ballot} {q : Int}
    (hq : quantile num den (counted l) = some q) : ∃ b ∈ l, 0 < b.w ∧ b.s = q := by
  obtain ⟨b, hb, hbs⟩ := mem_scores.mp (quantile_mem hq)
  exact ⟨b, (List.mem_filter.mp hb).1, pos_of_mem_counted hb, hbs⟩

/-! ## Box validity: the median lies within the honest range -/

/-- If the adversary holds less weight than the honest reviewers, the median lies within the
honest range: some honest score is ≤ it, and some honest score is ≥ it. -/
theorem med_box (honest : Nat → Bool) (all : List Ballot) {m : Int}
    (hA : W (A honest all) < W (H honest all)) (hm : med all = some m) :
    (∃ b ∈ H honest all, b.s ≤ m) ∧ (∃ b ∈ H honest all, m ≤ b.s) := by
  have hsplit := W_split honest all
  have hc := quantile_cand hm
  constructor
  · -- otherwise all honest mass is above `m`, so only the adversary sits at or below it
    refine Decidable.byContradiction (fun hne => ?_)
    have hgt : ∀ b ∈ H honest all, m < b.s := fun b hb =>
      Int.not_le.mp (fun hle => hne ⟨b, hb, hle⟩)
    have h0 := wLe_eq_zero_of_all_gt hgt
    have hsp := wLe_split m honest all
    have hAle := wLe_le_W m (A honest all)
    omega
  · -- otherwise the largest honest score is a candidate strictly below `m`
    refine Decidable.byContradiction (fun hne => ?_)
    have hlt : ∀ b ∈ H honest all, b.s < m := fun b hb =>
      Int.not_le.mp (fun hle => hne ⟨b, hb, hle⟩)
    have hHne : H honest all ≠ [] := by
      intro h; rw [h] at hA; exact Nat.not_lt_zero _ hA
    obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil _ hHne
    obtain ⟨M, hMs, hMmax⟩ := exists_max (mem_scores.mpr ⟨b0, hb0, rfl⟩)
    have hall : wLe M (H honest all) = W (H honest all) := wLe_eq_W_of_all_le (fun b hb =>
      hMmax b.s (mem_scores.mpr ⟨b, hb, rfl⟩))
    have hsp := wLe_split M honest all
    have hmM : m ≤ M := quantile_le hm (scores_H_sub hMs) (by omega)
    obtain ⟨b, hb, rfl⟩ := mem_scores.mp hMs
    have := hlt b hb
    omega

/-! ## Honest bounds on the median (integer-scaled fractions) -/

/-- Upper bound, pointwise form: any honest score `t` with at least half of the *total* weight
in honest ballots at or below it bounds the median from above. -/
theorem med_le_of_honest_mass (honest : Nat → Bool) (all : List Ballot) {m t : Int}
    (hm : med all = some m) (ht : t ∈ scores (H honest all))
    (hmass : W all ≤ 2 * wLe t (H honest all)) : m ≤ t := by
  have hsp := wLe_split t honest all
  exact quantile_le hm (scores_H_sub ht) (by omega)

/-- Lower bound, pointwise form: if honest mass at or below `t`, plus all adversarial weight,
is less than half the total, then the median is strictly above `t`. -/
theorem lt_med_of_honest_mass (honest : Nat → Bool) (all : List Ballot) {m t : Int}
    (hm : med all = some m)
    (hmass : 2 * (wLe t (H honest all) + W (A honest all)) < W all) : t < m := by
  refine Int.not_le.mp (fun hmt => ?_)
  have hc := quantile_cand hm
  have hmono := wLe_mono hmt all
  have hsp := wLe_split t honest all
  have hA := wLe_le_W t (A honest all)
  omega

/-- **Honest bound (upper).** `med(all) ≤ Q_H(num/den)` whenever `num/den ≥ W / (2·W_H)`,
i.e. `num/den ≥ 1 / (2(1 − f))`. -/
theorem med_le_honest_quantile (honest : Nat → Bool) (all : List Ballot) {num den : Nat}
    {m q : Int} (hden : 0 < den) (hm : med all = some m)
    (hq : quantile num den (H honest all) = some q)
    (hfrac : den * W all ≤ 2 * (num * W (H honest all))) : m ≤ q := by
  have hqc := quantile_cand hq
  have hqs := quantile_mem hq
  refine med_le_of_honest_mass honest all hm hqs ?_
  have h2 : den * W all ≤ den * (2 * wLe q (H honest all)) := by
    rw [Nat.mul_left_comm]; omega
  exact Nat.le_of_mul_le_mul_left h2 hden

/-- **Honest bound (lower).** `Q_H(num/den) ≤ med(all)` whenever `num/den ≤ (W/2 − W_A) / W_H`,
i.e. `num/den ≤ (1/2 − f) / (1 − f)` (stated multiplied out). -/
theorem honest_quantile_le_med (honest : Nat → Bool) (all : List Ballot) {num den : Nat}
    {m q : Int} (hm : med all = some m)
    (hq : quantile num den (H honest all) = some q)
    (hpos : 0 < num * W (H honest all))
    (hfrac : 2 * (num * W (H honest all)) + 2 * (den * W (A honest all)) ≤ den * W all) :
    q ≤ m := by
  refine Int.not_lt.mp (fun hmq => ?_)
  have hshort := lt_of_lt_quantile hq hpos hmq
  have hc := quantile_cand hm
  have hsp := wLe_split m honest all
  have hA := wLe_le_W m (A honest all)
  have h1 : den * W all ≤ den * (2 * wLe m all) := Nat.mul_le_mul_left den (by omega)
  have h2 : den * wLe m all ≤ den * wLe m (H honest all) + den * W (A honest all) := by
    rw [hsp, Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_le_mul_left den hA) _
  rw [Nat.mul_left_comm] at h1
  omega

/-! ## Honest bounds on any quantile -/

/-- **Quantile bound (upper).** `Q_{a/b}(all) ≤ Q_H(num/den)` when `num/den ≥ (a/b)·W/W_H =
ρ/(1−f)`. -/
theorem quantile_le_honest_quantile (honest : Nat → Bool) (all : List Ballot) {a b num den : Nat}
    {m q : Int} (hden : 0 < den) (hm : quantile a b all = some m)
    (hq : quantile num den (H honest all) = some q)
    (hfrac : a * (den * W all) ≤ b * (num * W (H honest all))) : m ≤ q := by
  have hqc := quantile_cand hq
  have hqs := quantile_mem hq
  have hsp := wLe_split q honest all
  refine quantile_le hm (scores_H_sub hqs) ?_
  have h1 : b * (num * W (H honest all)) ≤ b * (den * wLe q (H honest all)) :=
    Nat.mul_le_mul_left b hqc
  have h2 : b * (den * wLe q (H honest all)) ≤ b * (den * wLe q all) :=
    Nat.mul_le_mul_left b (Nat.mul_le_mul_left den (by omega))
  have h3 : den * (a * W all) ≤ den * (b * wLe q all) := by
    have e1 : den * (a * W all) = a * (den * W all) := Nat.mul_left_comm ..
    have e2 : den * (b * wLe q all) = b * (den * wLe q all) := Nat.mul_left_comm ..
    rw [e1, e2]; exact Nat.le_trans hfrac (Nat.le_trans h1 h2)
  exact Nat.le_of_mul_le_mul_left h3 hden

/-- **Quantile bound (lower).** `Q_H(num/den) ≤ Q_{a/b}(all)` when `num/den ≤ (ρ − f)/(1 − f)`
(non-vacuous only for `f < ρ`). -/
theorem honest_quantile_le_quantile (honest : Nat → Bool) (all : List Ballot) {a b num den : Nat}
    {m q : Int} (hb : 0 < b) (hm : quantile a b all = some m)
    (hq : quantile num den (H honest all) = some q)
    (hpos : 0 < num * W (H honest all))
    (hfrac : b * (num * W (H honest all)) + b * (den * W (A honest all)) ≤ a * (den * W all)) :
    q ≤ m := by
  refine Int.not_lt.mp (fun hmq => ?_)
  have hshort := lt_of_lt_quantile hq hpos hmq
  have hc := quantile_cand hm
  have hsp := wLe_split m honest all
  have hA := wLe_le_W m (A honest all)
  have h1 : den * (a * W all) ≤ den * (b * wLe m all) := Nat.mul_le_mul_left den hc
  have h2 : b * (den * wLe m (H honest all)) < b * (num * W (H honest all)) :=
    Nat.mul_lt_mul_of_pos_left hshort hb
  have h3 : den * (b * wLe m all) =
      b * (den * wLe m (H honest all)) + b * (den * wLe m (A honest all)) := by
    rw [hsp, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm, Nat.mul_left_comm den b]
  have h4 : b * (den * wLe m (A honest all)) ≤ b * (den * W (A honest all)) :=
    Nat.mul_le_mul_left b (Nat.mul_le_mul_left den hA)
  have e1 : den * (a * W all) = a * (den * W all) := Nat.mul_left_comm ..
  omega

/-! ## Monotonicity -/

/-- **Monotonicity (quantile).** Raising one ballot's score never lowers the `a/b` quantile. No `0 <
a·W` is assumed: if `m' < m`, either some score of the original list is at most `m'` (then the
largest such score is a candidate below `m`), or none is, and then `m'` can't be a score of the
raised list either. -/
theorem quantile_mono_raise {a b : Nat} (l₁ l₂ : List Ballot) (bl : Ballot) {s' : Int}
    (hs : bl.s ≤ s') {m m' : Int}
    (hm : quantile a b (l₁ ++ bl :: l₂) = some m)
    (hm' : quantile a b (l₁ ++ { bl with s := s' } :: l₂) = some m') : m ≤ m' := by
  refine Int.not_lt.mp (fun hlt => ?_)
  have hc' := quantile_cand hm'
  rw [W_raise] at hc'
  have hc : a * W (l₁ ++ bl :: l₂) ≤ b * wLe m' (l₁ ++ bl :: l₂) :=
    Nat.le_trans hc' (Nat.mul_le_mul_left b (wLe_raise m' l₁ l₂ bl hs))
  by_cases hex : ∃ x ∈ l₁ ++ bl :: l₂, x.s ≤ m'
  · obtain ⟨b0, hb0, hb0t⟩ := hex
    let L := (scores (l₁ ++ bl :: l₂)).filter (fun x => decide (x ≤ m'))
    have hb0L : b0.s ∈ L :=
      List.mem_filter.mpr ⟨mem_scores.mpr ⟨b0, hb0, rfl⟩, decide_eq_true hb0t⟩
    obtain ⟨c, hcL, hcmax⟩ := exists_max hb0L
    have ⟨hcs, hct⟩ := List.mem_filter.mp hcL
    have hct : c ≤ m' := of_decide_eq_true hct
    have hgap : wLe m' (l₁ ++ bl :: l₂) = wLe c (l₁ ++ bl :: l₂) := wLe_eq_of_gap hct
      (fun x hx hxt =>
        hcmax x.s (List.mem_filter.mpr ⟨mem_scores.mpr ⟨x, hx, rfl⟩, decide_eq_true hxt⟩))
    have := quantile_le hm hcs (hgap ▸ hc)
    omega
  · obtain ⟨x, hx, hxs⟩ := mem_scores.mp (quantile_mem hm')
    rcases List.mem_append.mp hx with h1 | h2
    · exact hex ⟨x, List.mem_append_left _ h1, Int.le_of_eq hxs⟩
    · rcases List.mem_cons.mp h2 with e | h2
      · subst e
        exact hex ⟨bl, List.mem_append_right _ List.mem_cons_self,
          Int.le_trans hs (Int.le_of_eq hxs)⟩
      · exact hex ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ h2), Int.le_of_eq hxs⟩

/-- **Monotonicity (median).** Raising one ballot's score never lowers the median. -/
theorem med_mono_raise (l₁ l₂ : List Ballot) (b : Ballot) {s' : Int} (hs : b.s ≤ s')
    {m m' : Int}
    (hm : med (l₁ ++ b :: l₂) = some m) (hm' : med (l₁ ++ { b with s := s' } :: l₂) = some m') :
    m ≤ m' :=
  quantile_mono_raise l₁ l₂ b hs hm hm'

/-! ## Order independence: the quantile ignores ballot order -/

theorem quantile_perm (num den : Nat) {l l' : List Ballot} (h : l.Perm l') :
    quantile num den l = quantile num den l' := by
  have hspec : ∀ q, quantile num den l = some q ↔ quantile num den l' = some q := by
    intro q
    simp only [quantile_eq_some_iff, mem_scores_perm h, W_perm h, wLe_perm _ h]
  cases h1 : quantile num den l with
  | some q => exact ((hspec q).mp h1).symm
  | none =>
    cases h2 : quantile num den l' with
    | none => rfl
    | some q => rw [← hspec q, h1] at h2; exact nomatch h2

theorem med_perm {l l' : List Ballot} (h : l.Perm l') : med l = med l' := quantile_perm 1 2 h

end OpenEngine
