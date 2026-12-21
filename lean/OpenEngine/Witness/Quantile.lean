import OpenEngine.Quantile
import OpenEngine.Witness.Weaken

/-!
# Witnesses: robust aggregation (honest bounds, quantile bounds, monotonicity)

Five unit-weight ballots, four honest (keys 0–3, scores 10–40) and one adversarial (key 4) that
scores high (`bs`) or low (`bsLo`). The `drop_hfrac` counterexamples have an adversarial
majority, so the honest-mass hypothesis is what the bounds rest on.
-/

namespace OpenEngine.Witness
open OpenEngine

namespace Fx
def bs : List Ballot := [⟨0, 1, 10⟩, ⟨1, 1, 20⟩, ⟨2, 1, 30⟩, ⟨3, 1, 40⟩, ⟨4, 1, 100⟩]
def bsLo : List Ballot := [⟨0, 1, 10⟩, ⟨1, 1, 20⟩, ⟨2, 1, 30⟩, ⟨3, 1, 40⟩, ⟨4, 1, 0⟩]
def hon (k : Nat) : Bool := decide (k < 4)
/-- One honest ballot against two adversarial ones, high or low. -/
def advHi : List Ballot := [⟨0, 1, 10⟩, ⟨1, 1, 100⟩, ⟨2, 1, 100⟩]
def advLo : List Ballot := [⟨0, 1, 100⟩, ⟨1, 1, 0⟩, ⟨2, 1, 0⟩]
def hon0 (k : Nat) : Bool := k == 0
end Fx
open Fx

/-! ## Honest bounds on the median -/

theorem med_le_honest_quantile.wit : (30 : Int) ≤ 30 :=
  med_le_honest_quantile hon bs (num := 5) (den :=
      8) (by decide) (by decide) (by decide) (by decide)

/-- With an adversarial majority the median exceeds every honest quantile. -/
theorem med_le_honest_quantile.drop_hfrac :
    ¬ ∀ (honest : Nat → Bool) (all : List Ballot) {num den : Nat} {m q : Int},
      0 < den → med all = some m → quantile num den (H honest all) = some q → m ≤ q := by
  intro h
  have := h hon0 advHi (num := 1) (den := 2) (m := 100) (q :=
      10) (by decide) (by decide) (by decide)
  revert this; decide

theorem honest_quantile_le_med.wit : (20 : Int) ≤ 20 :=
  honest_quantile_le_med hon bsLo (num := 3) (den :=
      8) (by decide) (by decide) (by decide) (by decide)

theorem honest_quantile_le_med.drop_hfrac :
    ¬ ∀ (honest : Nat → Bool) (all : List Ballot) {num den : Nat} {m q : Int},
      med all = some m → quantile num den (H honest all) = some q →
      0 < num * W (H honest all) → q ≤ m := by
  intro h
  have := h hon0 advLo (num := 1) (den := 2) (m := 0) (q := 100) (by decide) (by decide) (by decide)
  revert this; decide

/-! ## Honest bounds on a quantile (illustrative ρ = 1/4) -/

theorem quantile_le_honest_quantile.wit : (20 : Int) ≤ 20 :=
  quantile_le_honest_quantile hon bs (a := 1) (b := 4) (num := 3) (den := 8)
    (by decide) (by decide) (by decide) (by decide)

theorem quantile_le_honest_quantile.drop_hfrac :
    ¬ ∀ (honest : Nat → Bool) (all : List Ballot) {a b num den : Nat} {m q : Int},
      0 < den → quantile a b all = some m → quantile num den (H honest all) = some q → m ≤ q := by
  intro h
  have := h hon0 advHi (a := 1) (b := 2) (num := 1) (den := 2) (m := 100) (q := 10)
    (by decide) (by decide) (by decide)
  revert this; decide

theorem honest_quantile_le_quantile.wit : (10 : Int) ≤ 10 :=
  honest_quantile_le_quantile hon bsLo (a := 1) (b := 4) (num := 1) (den := 16)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem honest_quantile_le_quantile.drop_hfrac :
    ¬ ∀ (honest : Nat → Bool) (all : List Ballot) {a b num den : Nat} {m q : Int},
      0 < b → quantile a b all = some m → quantile num den (H honest all) = some q →
      0 < num * W (H honest all) → q ≤ m := by
  intro h
  have := h hon0 advLo (a := 1) (b := 4) (num := 1) (den := 2) (m := 0) (q := 100)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-! ## Monotonicity (raising one score) -/

theorem quantile_mono_raise.wit : (20 : Int) ≤ 30 :=
  quantile_mono_raise (a := 1) (b := 2) [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50)
    (by decide) (by decide) (by decide)

theorem med_mono_raise.wit : (20 : Int) ≤ 30 :=
  med_mono_raise [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50)
    (by decide) (by decide) (by decide)

/-- Lowering a score can lower the median: the median does depend on each score. -/
theorem med_mono_raise.drop_hs :
    ¬ ∀ (l₁ l₂ : List Ballot) (b : Ballot) {s' : Int} {m m' : Int},
      med (l₁ ++ b :: l₂) = some m →
      med (l₁ ++ { key := b.key, w := b.w, s := s' } :: l₂) = some m' → m ≤ m' := by
  intro h
  have := h [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 5) (m := 20) (m' := 10)
    (by decide) (by decide)
  revert this; decide

/-! ## Quantile lemmas

On `bs` the median is 30. `bsZ` adds a zero-weight ballot at score 0, which `counted` drops.
-/

namespace Fx
def bsZ : List Ballot := bs ++ [⟨5, 0, 0⟩]
end Fx

theorem quantile_cand.wit : 1 * W bs ≤ 2 * wLe 30 bs :=
  quantile_cand (num := 1) (den := 2) (l := bs) (q := 30) (by decide)

theorem quantile_mem.wit : (30 : Int) ∈ scores bs :=
  quantile_mem (num := 1) (den := 2) (l := bs) (q := 30) (by decide)

theorem quantile_le.wit : (30 : Int) ≤ 40 :=
  quantile_le (num := 1) (den := 2) (l := bs) (q := 30) (c := 40) (by decide)
    (show (40 : Int) ∈ [10, 20, 30, 40, 100] from .tail _ (.tail _ (.tail _ (.head _)))) (by decide)

/-- A score that is not a candidate (10) lies below the quantile. -/
theorem quantile_le.drop_hcand :
    ¬ ∀ {num den : Nat} {l : List Ballot} {q c : Int}, quantile num den l = some q → c ∈ scores l →
        q ≤ c := by
  intro h
  have := h (num := 1) (den := 2) (l := bs) (q := 30) (c := 10) (by decide)
    (show (10 : Int) ∈ [10, 20, 30, 40, 100] from .head _)
  revert this; decide

theorem lt_of_lt_quantile.wit : 2 * wLe 25 bs < 1 * W bs :=
  lt_of_lt_quantile (num := 1) (den := 2) (l := bs) (q := 30) (t := 25) (by decide) (by decide)
    (by decide)

/-- At `num = 0` the target is 0: the quantile is the least score, and nothing is short of it. -/
theorem lt_of_lt_quantile.drop_hpos :
    ¬ ∀ {num den : Nat} {l : List Ballot} {q t : Int}, quantile num den l = some q → t < q →
      den * wLe t l < num * W l := by
  intro h
  have := h (num := 0) (den := 2) (l := bs) (q := 10) (t := 5) (by decide) (by decide)
  revert this; decide

theorem quantile_isSome.wit : (quantile 1 2 bs).isSome = true :=
  quantile_isSome (num := 1) (den := 2) (l := bs) (List.cons_ne_nil _ _) (by decide)

/-- Above 1 (`3/2`) no score is a candidate. -/
theorem quantile_isSome.drop_hnd :
    ¬ ∀ {num den : Nat} {l : List Ballot}, l ≠ [] → (quantile num den l).isSome = true := by
  intro h
  have := h (num := 3) (den := 2) (l := bs) (List.cons_ne_nil _ _)
  revert this; decide

theorem quantile_isSome.drop_hl :
    ¬ ∀ {num den : Nat} {l : List Ballot}, num ≤ den → (quantile num den l).isSome = true := by
  intro h
  have := h (num := 1) (den := 2) (l := []) (by decide)
  revert this; decide

theorem med_isSome.wit : (med bs).isSome = true :=
  med_isSome (l := bs) (List.cons_ne_nil _ _)

theorem quantile_counted_mem.wit : ∃ b ∈ bsZ, 0 < b.w ∧ b.s = 30 :=
  quantile_counted_mem (num := 1) (den := 2) (l := bsZ) (q := 30) (by decide)

theorem med_box.wit :
    (∃ b ∈ H hon bs, b.s ≤ 30) ∧ (∃ b ∈ H hon bs, 30 ≤ b.s) :=
  med_box hon bs (m := 30) (by decide) (by decide)

/-- An adversarial majority at 100 puts the median above every honest score. -/
theorem med_box.drop_hA :
    ¬ ∀ (honest : Nat → Bool) (all : List Ballot) {m : Int}, med all = some m →
      (∃ b ∈ H honest all, b.s ≤ m) ∧ (∃ b ∈ H honest all, m ≤ b.s) := by
  intro h
  obtain ⟨b, hb, hle⟩ := (h hon0 advHi (m := 100) (by decide)).2
  have e : H hon0 advHi = [⟨0, 1, 10⟩] := by decide
  rw [e] at hb
  cases hb with
  | head => revert hle; decide
  | tail _ h => cases h

theorem med_le_of_honest_mass.wit : (30 : Int) ≤ 30 :=
  med_le_of_honest_mass hon bs (m := 30) (t := 30) (by decide)
    (show (30 : Int) ∈ [10, 20, 30, 40] from .tail _ (.tail _ (.head _))) (by decide)

theorem lt_med_of_honest_mass.wit : (10 : Int) < 30 :=
  lt_med_of_honest_mass hon bs (m := 30) (t := 10) (by decide) (by decide)

theorem quantile_perm.wit :
    quantile 1 2 [⟨0, 1, 10⟩, ⟨1, 1, 20⟩] = quantile 1 2 [⟨1, 1, 20⟩, ⟨0, 1, 10⟩] :=
  quantile_perm 1 2 (.swap _ _ [])

theorem med_perm.wit : med [⟨0, 1, 10⟩, ⟨1, 1, 20⟩] = med [⟨1, 1, 20⟩, ⟨0, 1, 10⟩] :=
  med_perm (.swap _ _ [])

/-! ## Every other hypothesis: needed (`drop_`)

Output bindings (`hm`, `hq`) are dropped by naming a wrong value. The degenerate fractions
(`num = 0` or `den = 0`, where every score is a candidate and the quantile is the least score)
are what the positivity side conditions exclude.
-/

/-! ### Monotonicity -/

/-- Lowering a score can lower the quantile. -/
theorem quantile_mono_raise.drop_hs : ¬ weaken% quantile_mono_raise hs := fun H => by
  have := H (a := 1) (b := 2) [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 5) (m := 20) (m' := 10)
    (by decide) (by decide)
  revert this; decide

theorem quantile_mono_raise.drop_hm : ¬ weaken% quantile_mono_raise hm := fun H => by
  have := H (a := 1) (b := 2) [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50) (m := 100) (m' := 30)
    (by decide) (by decide)
  revert this; decide

theorem quantile_mono_raise.drop_hm' : ¬ weaken% quantile_mono_raise hm' := fun H => by
  have := H (a := 1) (b := 2) [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50) (m := 20) (m' := 0)
    (by decide) (by decide)
  revert this; decide

theorem med_mono_raise.drop_hm : ¬ weaken% med_mono_raise hm := fun H => by
  have := H [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50) (m := 100) (m' := 30)
    (by decide) (by decide)
  revert this; decide

theorem med_mono_raise.drop_hm' : ¬ weaken% med_mono_raise hm' := fun H => by
  have := H [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50) (m := 20) (m' := 0)
    (by decide) (by decide)
  revert this; decide

/-! ### Honest and quantile bounds -/

/-- At `num = den = 0` the honest "quantile" is the least honest score (10), below the median. -/
theorem med_le_honest_quantile.drop_hden : ¬ weaken% med_le_honest_quantile hden := fun H => by
  have := H hon bs (num := 0) (den := 0) (m := 30) (q := 10) (by decide) (by decide) (by decide)
  revert this; decide

theorem med_le_honest_quantile.drop_hm : ¬ weaken% med_le_honest_quantile hm := fun H => by
  have := H hon bs (num := 5) (den := 8) (m := 100) (q := 30) (by decide) (by decide) (by decide)
  revert this; decide

theorem med_le_honest_quantile.drop_hq : ¬ weaken% med_le_honest_quantile hq := fun H => by
  have := H hon bs (num := 5) (den := 8) (m := 30) (q := 0) (by decide) (by decide) (by decide)
  revert this; decide

theorem honest_quantile_le_med.drop_hm : ¬ weaken% honest_quantile_le_med hm := fun H => by
  have := H hon bsLo (num := 3) (den := 8) (m := 0) (q := 20) (by decide) (by decide) (by decide)
  revert this; decide

theorem honest_quantile_le_med.drop_hq : ¬ weaken% honest_quantile_le_med hq := fun H => by
  have := H hon bsLo (num := 3) (den := 8) (m := 20) (q := 100) (by decide) (by decide) (by decide)
  revert this; decide

/-- At `num = den = 0` the honest "quantile" is the honest score 100, above a median the
adversary set at 0; `hfrac` holds trivially. -/
theorem honest_quantile_le_med.drop_hpos : ¬ weaken% honest_quantile_le_med hpos := fun H => by
  have := H hon0 advLo (num := 0) (den := 0) (m := 0) (q := 100) (by decide) (by decide) (by decide)
  revert this; decide

theorem quantile_le_honest_quantile.drop_hden :
    ¬ weaken% quantile_le_honest_quantile hden := fun H => by
  have := H hon bs (a := 1) (b := 2) (num := 0) (den := 0) (m := 30) (q := 10)
    (by decide) (by decide) (by decide)
  revert this; decide

theorem quantile_le_honest_quantile.drop_hm : ¬ weaken% quantile_le_honest_quantile hm :=
    fun H => by
  have := H hon bs (a := 1) (b := 4) (num := 3) (den := 8) (m := 100) (q := 20)
    (by decide) (by decide) (by decide)
  revert this; decide

theorem quantile_le_honest_quantile.drop_hq : ¬ weaken% quantile_le_honest_quantile hq :=
    fun H => by
  have := H hon bs (a := 1) (b := 4) (num := 3) (den := 8) (m := 20) (q := 0)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- At `a = b = 0` the "quantile" of all ballots is the least score, the adversary's 0. -/
theorem honest_quantile_le_quantile.drop_hb : ¬ weaken% honest_quantile_le_quantile hb :=
    fun H => by
  have := H hon0 advLo (a := 0) (b := 0) (num := 1) (den := 2) (m := 0) (q := 100)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem honest_quantile_le_quantile.drop_hm : ¬ weaken% honest_quantile_le_quantile hm :=
    fun H => by
  have := H hon bsLo (a := 1) (b := 4) (num := 1) (den := 16) (m := -5) (q := 10)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem honest_quantile_le_quantile.drop_hq : ¬ weaken% honest_quantile_le_quantile hq :=
    fun H => by
  have := H hon bsLo (a := 1) (b := 4) (num := 1) (den := 16) (m := 10) (q := 100)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem honest_quantile_le_quantile.drop_hpos :
    ¬ weaken% honest_quantile_le_quantile hpos := fun H => by
  have := H hon0 advLo (a := 1) (b := 2) (num := 0) (den := 0) (m := 0) (q := 100)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-! ### Quantile lemmas -/

theorem quantile_cand.drop_hq : ¬ weaken% quantile_cand hq := fun H => by
  have := H (num := 1) (den := 2) (l := bs) (q := -5)
  revert this; decide

theorem quantile_mem.drop_hq : ¬ weaken% quantile_mem hq := fun H => by
  have := H (num := 1) (den := 2) (l := bs) (q := 7)
  simp [scores, bs] at this

theorem quantile_le.drop_hq : ¬ weaken% quantile_le hq := fun H => by
  have := H (num := 1) (den := 2) (l := bs) (q := 100) (c := 30)
    (show (30 : Int) ∈ [10, 20, 30, 40, 100] from .tail _ (.tail _ (.head _))) (by decide)
  revert this; decide

/-- At `num = 0` a value that is no score (−100) is a candidate below the quantile (10). -/
theorem quantile_le.drop_hc : ¬ weaken% quantile_le hc := fun H => by
  have := H (num := 0) (den := 2) (l := bs) (q := 10) (c := -100) (by decide) (by decide)
  revert this; decide

theorem lt_of_lt_quantile.drop_hq : ¬ weaken% lt_of_lt_quantile hq := fun H => by
  have := H (num := 1) (den := 2) (l := bs) (q := 100) (t := 50) (by decide) (by decide)
  revert this; decide

theorem lt_of_lt_quantile.drop_ht : ¬ weaken% lt_of_lt_quantile ht := fun H => by
  have := H (num := 1) (den := 2) (l := bs) (q := 30) (t := 30) (by decide) (by decide)
  revert this; decide

theorem med_isSome.drop_hl : ¬ weaken% med_isSome hl := fun H => by
  have := H (l := [])
  revert this; decide

theorem quantile_counted_mem.drop_hq : ¬ weaken% quantile_counted_mem hq := fun H => by
  have := H (num := 1) (den := 2) (l := bsZ) (q := 7)
  revert this; decide

theorem med_box.drop_hm : ¬ weaken% med_box hm := fun H => by
  have := (H hon bs (m := 1000) (by decide)).2
  revert this; decide

theorem med_le_of_honest_mass.drop_hm : ¬ weaken% med_le_of_honest_mass hm := fun H => by
  have := H hon bs (m := 1000) (t := 30)
    (show (30 : Int) ∈ [10, 20, 30, 40] from .tail _ (.tail _ (.head _))) (by decide)
  revert this; decide

/-- With zero total weight, a threshold (5) below every score carries "half the mass". -/
theorem med_le_of_honest_mass.drop_ht : ¬ weaken% med_le_of_honest_mass ht := fun H => by
  have := H (fun _ => true) [⟨0, 0, 10⟩] (m := 10) (t := 5) (by decide) (by decide)
  revert this; decide

theorem med_le_of_honest_mass.drop_hmass : ¬ weaken% med_le_of_honest_mass hmass := fun H => by
  have := H hon bs (m := 30) (t := 10) (by decide) (show (10 : Int) ∈ [10, 20, 30, 40] from .head _)
  revert this; decide

theorem lt_med_of_honest_mass.drop_hm : ¬ weaken% lt_med_of_honest_mass hm := fun H => by
  have := H hon bs (m := 0) (t := 10) (by decide)
  revert this; decide

theorem lt_med_of_honest_mass.drop_hmass : ¬ weaken% lt_med_of_honest_mass hmass := fun H => by
  have := H hon bs (m := 30) (t := 40) (by decide)
  revert this; decide

theorem quantile_perm.drop_h : ¬ weaken% quantile_perm h := fun H => by
  have := H 1 2 (l := [⟨0, 1, 10⟩]) (l' := [⟨0, 1, 20⟩])
  revert this; decide

theorem med_perm.drop_h : ¬ weaken% med_perm h := fun H => by
  have := H (l := [⟨0, 1, 10⟩]) (l' := [⟨0, 1, 20⟩])
  revert this; decide

end OpenEngine.Witness
