import OpenEngine.Monotone
import OpenEngine.Witness.Weaken
import OpenEngine.Witness.Gate
import OpenEngine.Witness.Quantile

/-!
# Witnesses: monotonicity

Each `drop_` lowers the raised input instead, and the output falls: the function really
depends on that input, so its monotonicity is not a statement about a constant.
-/

namespace OpenEngine.Witness
open OpenEngine

namespace Fx
/-- Illustrative priority parameters on a 0–10 scale. -/
def pp : PrioParams := ⟨10, 3, 1, 2, 7⟩
/-- No community-interest clip, so only aging moves `P`. -/
def ppNoCI : PrioParams := ⟨10, 0, 1, 2, 7⟩
end Fx
open Fx

theorem aggQuantile_mono_raise.wit : (20 : Int) ≤ 30 :=
  aggQuantile_mono_raise (a := 1) (b := 2) [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩
    (s' := 50) (by decide) (by decide) (by decide)

theorem base_mono_raise.wit :
    base 10 ([(1, 6), (2, 7)] ++ (3, 5) :: [(4, 8)]) ≤
      base 10 ([(1, 6), (2, 7)] ++ (3, 9) :: [(4, 8)]) :=
  base_mono_raise 10 [(1, 6), (2, 7)] [(4, 8)] 3 (by decide)

theorem base_mono_raise.drop_h :
    ¬ ∀ (S : Nat) (l₁ l₂ : List (Nat × Int)) (α : Nat) {M M' : Int},
      base S (l₁ ++ (α, M) :: l₂) ≤ base S (l₁ ++ (α, M') :: l₂) := by
  intro h
  have := h 10 [(1, 6), (2, 7)] [(4, 8)] 3 (M := 9) (M' := 5)
  revert this; decide

theorem priority_mono_base.wit : priority pp 50 10 [] 4 ≤ priority pp 60 10 [] 4 :=
  priority_mono_base pp (by decide) 10 [] 4

theorem priority_mono_base.drop_h :
    ¬ ∀ (pp : PrioParams) {b b' : Int} (n : Int) (feats : List Feature) (age : Nat),
      priority pp b n feats age ≤ priority pp b' n feats age := by
  intro h
  have := h pp (b := 60) (b' := 50) 10 [] 4
  revert this; decide

theorem ahead_mono.wit : ahead 30 0 [(20, 1), (5, 2)] ≤ ahead 10 0 [(20, 1), (5, 2)] :=
  ahead_mono (by decide) 0 [(20, 1), (5, 2)]

theorem ahead_mono.drop_h :
    ¬ ∀ {P P' : Int} (tb : Nat) (others : List (Int × Nat)), ahead P' tb others ≤
        ahead P tb others := by
  intro h
  have := h (P := 30) (P' := 10) 0 [(20, 1), (5, 2)]
  revert this; decide

theorem priority_loss_bound.wit :
    priority pp 50 3 [] 2 ≤ priority pp 50 (-3) [] 2 + 2 * ((pp.Bci : Int) + (sumB [] : Nat)) :=
  priority_loss_bound pp (b := 50) (b' := 50) (by decide) 3 (-3) [] [] (by decide) (by decide)

/-- One feature of bound 5 whose value moves from 3 to −3 (`sumB` unchanged), the base rising
from 50 to 60 and the age from 2 to 4: the feature term is in play. -/
theorem priority_loss_bound.wit_feats :
    type_of% (priority_loss_bound pp (b := 50) (b' := 60) (by decide) 3 (-3)
      [⟨10, 5, 3⟩] [⟨10, 5, -3⟩] rfl (age := 2) (age' := 4) (by decide)) :=
  priority_loss_bound pp (b := 50) (b' := 60) (by decide) 3 (-3)
    [⟨10, 5, 3⟩] [⟨10, 5, -3⟩] rfl (age := 2) (age' := 4) (by decide)

/-- A feature whose clip grew (`B` 0 → 20) can pull `P` down by more than the bound allows. -/
theorem priority_loss_bound.drop_hB :
    ¬ ∀ (pp : PrioParams) {b b' : Int}, b ≤ b' → ∀ (n n' : Int) (feats feats' : List Feature)
        {age age' : Nat}, age ≤ age' →
      priority pp b n feats age ≤ priority pp b' n' feats' age' + 2 * ((pp.Bci : Int) +
          (sumB feats : Nat)) := by
  intro h
  have := h pp (b := 50) (b' := 50) (by decide) 0 0 [] [⟨-10, 20, 30⟩] (age := 0) (age' := 0)
    (by decide)
  revert this; decide

/-- A session whose age went back (the aging term fell) loses more than the bound. -/
theorem priority_loss_bound.drop_hage :
    ¬ ∀ (pp : PrioParams) {b b' : Int}, b ≤ b' → ∀ (n n' : Int) (feats feats' : List Feature),
      sumB feats' = sumB feats → ∀ {age age' : Nat},
      priority pp b n feats age ≤ priority pp b' n' feats' age' + 2 * ((pp.Bci : Int) +
          (sumB feats : Nat)) := by
  intro h
  have := h ppNoCI (b := 50) (b' := 50) (by decide) 0 0 [] [] (by decide) (age := 5) (age' := 0)
  revert this; decide

theorem gate_mono_raise.wit :
    gate (some exampleTier) S true 8 ([] ++ { key := 0, w := 1, s := 80 } :: (impact 70).tail)
      (panel 4 0) = true :=
  gate_mono_raise (tier := some exampleTier) (S := S) (valid := true) (n := 8) (cs := panel 4 0)
    [] (impact 70).tail ⟨0, 1, 70⟩ (s' := 80) (by decide)
    (by decide)

/-- Lowering every impact score below `τ = 60` fails the floor: the gate depends on them. -/
theorem gate_mono_raise.drop_hs :
    ¬ ∀ {tier : Option Tier} {S : Nat} {valid : Bool} {n : Nat} {cs : List ClassTally},
      ∀ (l₁ l₂ : List Ballot) (b : Ballot) {s' : Int},
      gate tier S valid n (l₁ ++ b :: l₂) cs = true →
      gate tier S valid n (l₁ ++ { key := b.key, w := b.w, s := s' } :: l₂) cs = true := by
  intro h
  have := h (tier := some exampleTier) (S := S) (valid := true) (n := 8) (cs := panel 4 0)
    [] [⟨1, 1, 70⟩] ⟨0, 1, 70⟩ (s' := 0) (by decide)
  revert this; decide

/-! ## Counted ballots -/

theorem counted_raise_pos.wit :
    counted ([⟨0, 0, 5⟩] ++ { (⟨1, 1, 20⟩ : Ballot) with s := 50 } :: [⟨2, 1, 30⟩]) =
        counted [⟨0, 0, 5⟩] ++ { (⟨1, 1, 20⟩ : Ballot) with s := 50 } :: counted [⟨2, 1, 30⟩] ∧
      counted ([⟨0, 0, 5⟩] ++ ⟨1, 1, 20⟩ :: [⟨2, 1, 30⟩]) =
        counted [⟨0, 0, 5⟩] ++ ⟨1, 1, 20⟩ :: counted [⟨2, 1, 30⟩] :=
  counted_raise_pos [⟨0, 0, 5⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ 50 (by decide)

theorem counted_raise_zero.wit :
    counted ([⟨0, 1, 10⟩] ++ { (⟨1, 0, 20⟩ : Ballot) with s := 50 } :: []) =
      counted ([⟨0, 1, 10⟩] ++ ⟨1, 0, 20⟩ :: []) :=
  counted_raise_zero [⟨0, 1, 10⟩] [] ⟨1, 0, 20⟩ 50 rfl

/-- A counted ballot's score change shows. -/
theorem counted_raise_zero.drop_hw :
    ¬ ∀ (l₁ l₂ : List Ballot) (b : Ballot) (s' : Int),
      counted (l₁ ++ { b with s := s' } :: l₂) = counted (l₁ ++ b :: l₂) := by
  intro h
  have := h [] [] ⟨1, 1, 20⟩ 50
  revert this; decide

theorem le_W_of_mem.wit : (⟨1, 2, 20⟩ : Ballot).w ≤ W [⟨0, 1, 10⟩, ⟨1, 2, 20⟩] :=
  le_W_of_mem (b := ⟨1, 2, 20⟩) (l := [⟨0, 1, 10⟩, ⟨1, 2, 20⟩]) (.tail _ (.head _))

theorem W_pos_of_counted_ne_nil.wit : 0 < W (counted [⟨0, 0, 5⟩, ⟨1, 2, 20⟩]) :=
  W_pos_of_counted_ne_nil (l := [⟨0, 0, 5⟩, ⟨1, 2, 20⟩]) (by decide)

theorem aggMed_mono_raise.wit : (20 : Int) ≤ 30 :=
  aggMed_mono_raise [⟨0, 1, 10⟩, ⟨9, 0, 0⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50) (by decide)
    (m := 20) (m' := 30) (by decide) (by decide)

theorem aggMed_mono_raise.drop_hs :
    ¬ ∀ (l₁ l₂ : List Ballot) (bl : Ballot) {s' : Int} {m m' : Int},
      med (counted (l₁ ++ bl :: l₂)) = some m →
      med (counted (l₁ ++ { bl with s := s' } :: l₂)) = some m' → m ≤ m' := by
  intro h
  have := h [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 5) (m := 20) (m' :=
      10) (by decide) (by decide)
  revert this; decide

/-! ## Every other hypothesis: needed (`drop_`) -/

/-! ### Monotonicity -/

theorem aggQuantile_mono_raise.drop_hs : ¬ weaken% aggQuantile_mono_raise hs := fun H => by
  have := H (a := 1) (b := 2) [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 5) (m := 20)
    (m' := 10) (by decide) (by decide)
  revert this; decide

theorem aggQuantile_mono_raise.drop_hm : ¬ weaken% aggQuantile_mono_raise hm := fun H => by
  have := H (a := 1) (b := 2) [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50)
    (by decide) (m := 100) (m' := 30) (by decide)
  revert this; decide

theorem aggQuantile_mono_raise.drop_hm' : ¬ weaken% aggQuantile_mono_raise hm' := fun H => by
  have := H (a := 1) (b := 2) [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50)
    (by decide) (m := 20) (m' := 0) (by decide)
  revert this; decide

theorem aggMed_mono_raise.drop_hm : ¬ weaken% aggMed_mono_raise hm := fun H => by
  have := H [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50) (by decide) (m := 100) (m' := 30)
    (by decide)
  revert this; decide

theorem aggMed_mono_raise.drop_hm' : ¬ weaken% aggMed_mono_raise hm' := fun H => by
  have := H [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 1, 20⟩ (s' := 50) (by decide) (m := 20) (m' := 0)
    (by decide)
  revert this; decide

/-- A gate that fails (no supporters) after the raise. -/
theorem gate_mono_raise.drop_hg : ¬ weaken% gate_mono_raise hg := fun H => by
  have := H (tier := some exampleTier) (S := S) (valid := true) (n := 8) (cs := [])
    [] [] ⟨0, 1, 70⟩ (s' := 80) (by decide)
  revert this; decide

/-- A base that fell (100 → 0) loses more than the bound allows. -/
theorem priority_loss_bound.drop_hb : ¬ weaken% priority_loss_bound hb := fun H => by
  have := H pp (b := 100) (b' := 0) 0 0 [] [] (by decide) (age := 0) (age' := 0) (by decide)
  revert this; decide

theorem counted_raise_pos.drop_hw : ¬ weaken% counted_raise_pos hw := fun H => by
  have := (H [] [] ⟨1, 0, 20⟩ 50).1
  revert this; decide

theorem le_W_of_mem.drop_h : ¬ weaken% le_W_of_mem h := fun H => by
  have := H (b := ⟨0, 5, 0⟩) (l := [])
  revert this; decide

theorem W_pos_of_counted_ne_nil.drop_h : ¬ weaken% W_pos_of_counted_ne_nil h := fun H => by
  have := H (l := [])
  revert this; decide

end OpenEngine.Witness
