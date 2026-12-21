/-!
# Ballots and weights

One reviewer's ballot on one criterion: the reviewer's pseudonymous key, the ballot's
aggregation weight, and its fixed-point score. Every median and theorem applies per criterion.

Weights are `Nat`, scores are `Int`. **Zero-weight ballots are filtered** (`counted`) before
aggregation: a zero-weight ballot adds no mass, but its score could otherwise become a
quantile candidate that no weighted ballot holds.

Honest/adversarial split: an arbitrary ballot list `all` (any order or interleaving) plus a
predicate `honest` on reviewer keys. `H = all.filter honest`, `A = all.filter (!honest)`.
-/

namespace OpenEngine

structure Ballot where
  /-- pseudonymous reviewer key -/
  key : Nat
  /-- aggregation weight -/
  w : Nat
  /-- fixed-point score on scale S -/
  s : Int
deriving Repr, DecidableEq

/-- Total weight. -/
def W : List Ballot → Nat
  | [] => 0
  | b :: l => b.w + W l

/-- Weight of ballots scoring at most `t`. -/
def wLe (t : Int) : List Ballot → Nat
  | [] => 0
  | b :: l => (if b.s ≤ t then b.w else 0) + wLe t l

def scores (l : List Ballot) : List Int := l.map Ballot.s

/-- The counted ballots: zero weights filtered. -/
def counted (l : List Ballot) : List Ballot := l.filter (fun b => 0 < b.w)


def H (honest : Nat → Bool) (all : List Ballot) : List Ballot := all.filter (fun b => honest b.key)
def A (honest : Nat → Bool) (all : List Ballot) : List Ballot := all.filter (fun b => !honest b.key)

/-! ## Basic sums -/

theorem wLe_le_W (t : Int) (l : List Ballot) : wLe t l ≤ W l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b l ih => simp only [wLe, W]; split <;> omega

theorem wLe_mono {t t' : Int} (h : t ≤ t') (l : List Ballot) : wLe t l ≤ wLe t' l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b l ih =>
    simp only [wLe]
    split
    · next h1 => simp only [Int.le_trans h1 h, ↓reduceIte]; omega
    · split <;> omega

theorem wLe_eq_W_of_all_le {t : Int} {l : List Ballot} (h : ∀ b ∈ l, b.s ≤ t) :
    wLe t l = W l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : b.s ≤ t := h b (List.mem_cons_self ..)
    simp only [wLe, W, hb, ↓reduceIte]
    rw [ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))]

theorem wLe_eq_zero_of_all_gt {t : Int} {l : List Ballot} (h : ∀ b ∈ l, t < b.s) :
    wLe t l = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : ¬ b.s ≤ t := Int.not_le.mpr (h b (List.mem_cons_self ..))
    simp only [wLe, hb, ↓reduceIte]
    rw [ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))]

/-- No ballot scores in `(c, t]` ⇒ the mass at or below `t` equals the mass at or below `c`. -/
theorem wLe_eq_of_gap {c t : Int} {l : List Ballot} (hct : c ≤ t)
    (h : ∀ b ∈ l, b.s ≤ t → b.s ≤ c) : wLe t l = wLe c l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have ih' := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    have hb := h b (List.mem_cons_self ..)
    simp only [wLe]
    if h1 : b.s ≤ t then
      have h2 : b.s ≤ c := hb h1
      simp only [h1, h2, ↓reduceIte, ih']
    else
      have h2 : ¬ b.s ≤ c := fun h2 => h1 (Int.le_trans h2 hct)
      simp only [h1, h2, ↓reduceIte, ih']

theorem exists_le_of_wLe_pos {t : Int} {l : List Ballot} (h : 0 < wLe t l) :
    ∃ b ∈ l, b.s ≤ t := by
  induction l with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons b l ih =>
    simp only [wLe] at h
    if hb : b.s ≤ t then
      exact ⟨b, List.mem_cons_self .., hb⟩
    else
      simp only [hb, ↓reduceIte] at h
      obtain ⟨b', hb', h'⟩ := ih (by omega)
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

theorem W_split (honest : Nat → Bool) (all : List Ballot) :
    W all = W (H honest all) + W (A honest all) := by
  induction all with
  | nil => rfl
  | cons b l ih =>
    simp only [H, A] at ih ⊢
    cases hb : honest b.key <;> simp [hb, W] <;> omega

theorem wLe_split (t : Int) (honest : Nat → Bool) (all : List Ballot) :
    wLe t all = wLe t (H honest all) + wLe t (A honest all) := by
  induction all with
  | nil => rfl
  | cons b l ih =>
    simp only [H, A] at ih ⊢
    cases hb : honest b.key <;> simp [hb, wLe] <;> omega

theorem mem_scores {c : Int} {l : List Ballot} : c ∈ scores l ↔ ∃ b ∈ l, b.s = c := by
  simp only [scores, List.mem_map]

theorem scores_H_sub {honest : Nat → Bool} {all : List Ballot} {c : Int}
    (h : c ∈ scores (H honest all)) : c ∈ scores all := by
  obtain ⟨b, hb, rfl⟩ := mem_scores.mp h
  exact mem_scores.mpr ⟨b, (List.mem_filter.mp hb).1, rfl⟩

/-! ## Zero-weight filtering -/

theorem W_counted (l : List Ballot) : W (counted l) = W l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [counted] at ih ⊢
    if hb : 0 < b.w then
      simp only [List.filter, hb, decide_true, W, ih]
    else
      simp only [List.filter, hb, decide_false, W, ih]; omega

theorem wLe_counted (t : Int) (l : List Ballot) : wLe t (counted l) = wLe t l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [counted] at ih ⊢
    if hb : 0 < b.w then
      simp only [List.filter, hb, decide_true, wLe, ih]
    else
      simp only [List.filter, hb, decide_false, wLe, ih]; split <;> omega

theorem pos_of_mem_counted {b : Ballot} {l : List Ballot} (h : b ∈ counted l) : 0 < b.w := by
  have := (List.mem_filter.mp h).2
  exact of_decide_eq_true this

/-! ## Order independence -/

theorem W_perm {l l' : List Ballot} (h : l.Perm l') : W l = W l' := by
  induction h with
  | nil => rfl
  | cons b _ ih => simp only [W, ih]
  | swap a b l => simp only [W]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem wLe_perm (t : Int) {l l' : List Ballot} (h : l.Perm l') : wLe t l = wLe t l' := by
  induction h with
  | nil => rfl
  | cons b _ ih => simp only [wLe, ih]
  | swap a b l => simp only [wLe]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem mem_scores_perm {l l' : List Ballot} (h : l.Perm l') {c : Int} :
    c ∈ scores l ↔ c ∈ scores l' :=
  (h.map Ballot.s).mem_iff

/-! ## Raising one score (for monotonicity) -/

theorem W_raise (l₁ l₂ : List Ballot) (b : Ballot) (s' : Int) :
    W (l₁ ++ { b with s := s' } :: l₂) = W (l₁ ++ b :: l₂) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, W, ih]

theorem wLe_raise (t : Int) (l₁ l₂ : List Ballot) (b : Ballot) {s' : Int} (hs : b.s ≤ s') :
    wLe t (l₁ ++ { b with s := s' } :: l₂) ≤ wLe t (l₁ ++ b :: l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, wLe]
    if h : s' ≤ t then
      have h' : b.s ≤ t := Int.le_trans hs h
      simp only [h, h', ↓reduceIte]; exact Nat.le_refl _
    else
      simp only [h, ↓reduceIte]; omega
  | cons a l ih => simp only [List.cons_append, wLe]; omega

end OpenEngine
