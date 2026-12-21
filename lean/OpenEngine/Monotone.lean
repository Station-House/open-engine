import OpenEngine.Priority

/-!
# Monotonicity

With the side signals fixed, raising an honest score never lowers `M_c`, `G_c`, `Base`, `P`,
rank or `Gate`. Between two evaluations, where community votes and side features may change,
the loss is at most `2·(B_ci + Σ B_k)`.

Scores are raised in the **counted** ballot list (zero weights filtered): raising a zero-weight
ballot changes nothing.

Theorems:
- `aggQuantile_mono_raise`, `aggMed_mono_raise`: `M_c` and `G_c`
- `base_mono_raise`: `Base = ⌊Σ_c α_c · M_c / S⌋`
- `priority_mono_base`: `P`
- `ahead_mono`: rank (the number of sessions ahead in the `(−P, tiebreak)` order)
- `gate_mono_raise`: `Gate`, through the impact floor
- `priority_loss_bound`: between evaluations
-/

namespace OpenEngine

/-! ## `M_c` and `G_c` -/

theorem counted_append (l₁ l₂ : List Ballot) : counted (l₁ ++ l₂) = counted l₁ ++ counted l₂ :=
  List.filter_append ..

theorem counted_raise_pos (l₁ l₂ : List Ballot) (b : Ballot) (s' : Int) (hw : 0 < b.w) :
    counted (l₁ ++ { b with s := s' } :: l₂) = counted l₁ ++ { b with s := s' } :: counted l₂ ∧
    counted (l₁ ++ b :: l₂) = counted l₁ ++ b :: counted l₂ := by
  simp only [counted_append]
  constructor
  · exact congrArg _ (List.filter_cons_of_pos (decide_eq_true (show 0 < ({ b with s :=
      s' } : Ballot).w from hw)))
  · exact congrArg _ (List.filter_cons_of_pos (decide_eq_true hw))

theorem counted_raise_zero (l₁ l₂ : List Ballot) (b : Ballot) (s' : Int) (hw : b.w = 0) :
    counted (l₁ ++ { b with s := s' } :: l₂) = counted (l₁ ++ b :: l₂) := by
  simp only [counted, List.filter_append, List.filter, hw, Nat.lt_irrefl, decide_false]

theorem le_W_of_mem {b : Ballot} {l : List Ballot} (h : b ∈ l) : b.w ≤ W l := by
  induction l with
  | nil => exact nomatch h
  | cons a l ih =>
    cases h with
    | head => simp only [W]; omega
    | tail _ h => simp only [W]; have := ih h; omega

theorem W_pos_of_counted_ne_nil {l : List Ballot} (h : counted l ≠ []) : 0 < W (counted l) := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
  have := pos_of_mem_counted hb
  have := le_W_of_mem hb
  omega

/-- **Monotonicity (`M_c`, `G_c`).** Raising one ballot's score never lowers the weighted `a/b`
quantile of the counted ballots (any `a`, as `quantile_mono_raise`). -/
theorem aggQuantile_mono_raise {a b : Nat} (l₁ l₂ : List Ballot) (bl : Ballot)
    {s' : Int} (hs : bl.s ≤ s') {m m' : Int}
    (hm : quantile a b (counted (l₁ ++ bl :: l₂)) = some m)
    (hm' : quantile a b (counted (l₁ ++ { bl with s := s' } :: l₂)) = some m') : m ≤ m' := by
  rcases Nat.eq_zero_or_pos bl.w with h0 | hw
  · rw [counted_raise_zero l₁ l₂ bl s' h0, hm] at hm'
    cases hm'; exact Int.le_refl _
  · obtain ⟨e1, e2⟩ := counted_raise_pos l₁ l₂ bl s' hw
    rw [e1] at hm'
    rw [e2] at hm
    exact quantile_mono_raise (counted l₁) (counted l₂) bl hs hm hm'

theorem aggMed_mono_raise (l₁ l₂ : List Ballot) (bl : Ballot) {s' : Int} (hs : bl.s ≤ s')
    {m m' : Int} (hm : med (counted (l₁ ++ bl :: l₂)) = some m)
    (hm' : med (counted (l₁ ++ { bl with s := s' } :: l₂)) = some m') : m ≤ m' :=
  aggQuantile_mono_raise l₁ l₂ bl hs hm hm'

/-! ## `Base` and `P` -/

def baseSum : List (Nat × Int) → Int
  | [] => 0
  | (α, M) :: l => (α : Int) * M + baseSum l

/-- `Base = ⌊Σ_c α_c · M_c / S⌋` over the criteria `(α_c, M_c)`. -/
def base (S : Nat) (crit : List (Nat × Int)) : Int := baseSum crit / (S : Int)

theorem baseSum_append (l₁ l₂ : List (Nat × Int)) :
    baseSum (l₁ ++ l₂) = baseSum l₁ + baseSum l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, baseSum, Int.zero_add]
  | cons x l ih => obtain ⟨α, M⟩ := x; simp only [List.cons_append, baseSum, ih]; omega

/-- **Monotonicity (`Base`).** Raising one criterion's median never lowers `Base` (`α ≥ 0`). -/
theorem base_mono_raise (S : Nat) (l₁ l₂ : List (Nat × Int)) (α : Nat) {M M' : Int}
    (h : M ≤ M') : base S (l₁ ++ (α, M) :: l₂) ≤ base S (l₁ ++ (α, M') :: l₂) := by
  unfold base
  rcases Nat.eq_zero_or_pos S with h0 | hS
  · simp only [h0, Int.natCast_zero, Int.ediv_zero, Int.le_refl]
  · refine Int.ediv_le_ediv (by omega) ?_
    simp only [baseSum_append, baseSum]
    have := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg α)
    omega

/-- **Monotonicity (`P`).** With votes, features and age fixed, `P` never falls when `Base` rises.
-/
theorem priority_mono_base (pp : PrioParams) {b b' : Int} (h : b ≤ b') (n : Int)
    (feats : List Feature) (age : Nat) :
    priority pp b n feats age ≤ priority pp b' n feats age := by
  unfold priority; omega

/-! ## Rank -/

/-- The number of other sessions ahead of `(P, tb)` in the `(−P, tiebreak)` order: a higher
`P`, or an equal `P` with a smaller tiebreak. -/
def ahead (P : Int) (tb : Nat) : List (Int × Nat) → Nat
  | [] => 0
  | (q, t) :: l =>
    (if P < q then 1 else if P = q then (if t < tb then 1 else 0) else 0) + ahead P tb l

/-- **Monotonicity (rank).** Raising `P` never moves a session back. -/
theorem ahead_mono {P P' : Int} (h : P ≤ P') (tb : Nat) (others : List (Int × Nat)) :
    ahead P' tb others ≤ ahead P tb others := by
  induction others with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    obtain ⟨q, t⟩ := x
    simp only [ahead]
    repeat' split
    all_goals omega

/-! ## Gate -/

/-- **Monotonicity (`Gate`).** Raising one impact score never turns a passing gate into a failing
one. No `0 < ρ ≤ 1` is assumed: if the floor `Q_ρ` exists before the raise, some score is a
candidate, so `ρn·W ≤ ρd·W`; the raised list's largest score then has all the weight at or below it
and is a candidate too, so the floor still exists, and it did not fall. -/
theorem gate_mono_raise {tier : Option Tier} {S : Nat} {valid : Bool} {n : Nat}
    {cs : List ClassTally}
    (l₁ l₂ : List Ballot) (b : Ballot) {s' : Int} (hs : b.s ≤ s')
    (hg : gate tier S valid n (l₁ ++ b :: l₂) cs = true) :
    gate tier S valid n (l₁ ++ { b with s := s' } :: l₂) cs = true := by
  cases tier with
  | none => exact hg
  | some t =>
    simp only [gate, Bool.and_eq_true] at hg ⊢
    obtain ⟨⟨⟨⟨hv, hn⟩, hi⟩, hq⟩, hh⟩ := hg
    refine ⟨⟨⟨⟨hv, hn⟩, ?_⟩, hq⟩, hh⟩
    unfold impactMet at hi ⊢
    split at hi
    · next g hgq =>
      rcases Nat.eq_zero_or_pos b.w with h0 | hw
      · rw [counted_raise_zero l₁ l₂ b s' h0, hgq]; exact hi
      · obtain ⟨e1, e2⟩ := counted_raise_pos l₁ l₂ b s' hw
        rw [e2] at hgq
        rw [e1]
        -- the floor still exists after the raise: the raised list's largest score is a candidate
        have hsome : ∃ g', quantile t.ρn t.ρd (counted l₁ ++ { b with s := s' } :: counted l₂) =
            some g' := by
          have hc := quantile_cand hgq
          have hle := wLe_le_W g (counted l₁ ++ b :: counted l₂)
          have hs' : s' ∈ scores (counted l₁ ++ { b with s := s' } :: counted l₂) :=
            mem_scores.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, rfl⟩
          obtain ⟨M, hM, hMmax⟩ := exists_max hs'
          have hall := wLe_eq_W_of_all_le (fun x hx => hMmax x.s (mem_scores.mpr ⟨x, hx, rfl⟩))
          have hcand : t.ρn * W (counted l₁ ++ { b with s := s' } :: counted l₂) ≤
              t.ρd * wLe M (counted l₁ ++ { b with s := s' } :: counted l₂) := by
            rw [hall, W_raise]
            exact Nat.le_trans hc (Nat.mul_le_mul_left _ hle)
          have hmem : M ∈ qcands t.ρn t.ρd (counted l₁ ++ { b with s := s' } :: counted l₂) :=
            List.mem_filter.mpr ⟨hM, decide_eq_true hcand⟩
          unfold quantile
          cases h : (qcands t.ρn t.ρd (counted l₁ ++ { b with s := s' } :: counted l₂)).min? with
          | none => rw [min?_eq_none_iff.mp h] at hmem; exact nomatch hmem
          | some q => exact ⟨q, rfl⟩
        obtain ⟨g', hg'⟩ := hsome
        rw [hg']
        exact decide_eq_true (Int.le_trans (of_decide_eq_true hi)
          (quantile_mono_raise (counted l₁) (counted l₂) b hs hgq hg'))
    · exact nomatch hi

/-! ## Between evaluations -/

def sumB : List Feature → Nat
  | [] => 0
  | f :: l => f.B + sumB l

theorem featSum_bounds (S : Nat) (l : List Feature) :
    -(sumB l : Int) ≤ featSum S l ∧ featSum S l ≤ sumB l := by
  induction l with
  | nil => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | cons f l ih =>
    have := clip_bounds f.B (f.β * f.value / (S : Int))
    simp only [featSum, sumB, Feature.term]
    constructor <;> omega

/-- **Monotonicity (between evaluations).** If `Base` does not fall and the age does not fall, then
whatever the community votes and side features do, `P` falls by at most `2·(B_ci + Σ B_k)` (the
clips of the clipped signals). -/
theorem priority_loss_bound (pp : PrioParams) {b b' : Int} (hb : b ≤ b') (n n' : Int)
    (feats feats' : List Feature) (hB : sumB feats' = sumB feats) {age age' : Nat}
    (hage : age ≤ age') :
    priority pp b n feats age ≤
      priority pp b' n' feats' age' + 2 * ((pp.Bci : Int) + (sumB feats : Int)) := by
  have h1 := CI_bounds pp.Bci pp.κci n
  have h2 := CI_bounds pp.Bci pp.κci n'
  have h3 := featSum_bounds pp.S feats
  have h4 := featSum_bounds pp.S feats'
  have h5 : aging pp age ≤ aging pp age' := capAt_mono (Nat.mul_le_mul_left _ hage)
  rw [hB] at h4
  unfold priority
  omega

end OpenEngine
