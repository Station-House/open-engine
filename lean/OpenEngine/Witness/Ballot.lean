import OpenEngine.Ballot
import OpenEngine.Witness.Weaken
import OpenEngine.MinMax

/-!
# Witnesses: ballot weights and constructive min/max

Small ballot lists: `b3` has weights 1, 2, 1 at scores 10, 20, 30.
List membership is given as `.head`/`.tail` paths: `decide` on it pulls in `Classical.choice`.
-/

namespace OpenEngine.Witness
open OpenEngine

namespace Fx
def b3 : List Ballot := [⟨0, 1, 10⟩, ⟨1, 2, 20⟩, ⟨2, 1, 30⟩]
end Fx
open Fx

/-! ## Ballot -/

theorem wLe_mono.wit : wLe 10 b3 ≤ wLe 20 b3 :=
  wLe_mono (t := 10) (t' := 20) (by decide) b3

theorem wLe_mono.drop_h : ¬ ∀ {t t' : Int} (l : List Ballot), wLe t l ≤ wLe t' l := by
  intro h
  have := h (t := 20) (t' := 10) b3
  revert this; decide

theorem wLe_eq_W_of_all_le.wit : wLe 30 b3 = W b3 :=
  wLe_eq_W_of_all_le (t := 30) (l := b3) (by decide)

theorem wLe_eq_W_of_all_le.drop_h : ¬ ∀ {t : Int} {l : List Ballot}, wLe t l = W l := by
  intro h
  have := h (t := 20) (l := b3)
  revert this; decide

theorem wLe_eq_zero_of_all_gt.wit : wLe 5 b3 = 0 :=
  wLe_eq_zero_of_all_gt (t := 5) (l := b3) (by decide)

theorem wLe_eq_zero_of_all_gt.drop_h : ¬ ∀ {t : Int} {l : List Ballot}, wLe t l = 0 := by
  intro h
  have := h (t := 10) (l := b3)
  revert this; decide

/-- No score in `(20, 25]`: the mass at or below 25 is the mass at or below 20 (= 3). -/
theorem wLe_eq_of_gap.wit : wLe 25 b3 = wLe 20 b3 :=
  wLe_eq_of_gap (c := 20) (t := 25) (l := b3) (by decide) (by decide)

/-- A score (20) in the gap `(10, 25]`. -/
theorem wLe_eq_of_gap.drop_h :
    ¬ ∀ {c t : Int} {l : List Ballot}, c ≤ t → wLe t l = wLe c l := by
  intro h
  have := h (c := 10) (t := 25) (l := b3) (by decide)
  revert this; decide

theorem exists_le_of_wLe_pos.wit : ∃ b ∈ b3, b.s ≤ 15 :=
  exists_le_of_wLe_pos (t := 15) (l := b3) (by decide)

theorem scores_H_sub.wit : (20 : Int) ∈ scores b3 :=
  scores_H_sub (honest := fun k => decide (k < 2)) (all := b3) (c := 20)
    (show (20 : Int) ∈ [10, 20] from .tail _ (.head _))

theorem pos_of_mem_counted.wit : 0 < (⟨1, 2, 20⟩ : Ballot).w :=
  pos_of_mem_counted (b := ⟨1, 2, 20⟩) (l := ⟨9, 0, 5⟩ :: b3)
    (show _ ∈ b3 from .tail _ (.head _))

theorem W_perm.wit : W [⟨0, 1, 10⟩, ⟨1, 2, 20⟩] = W [⟨1, 2, 20⟩, ⟨0, 1, 10⟩] :=
  W_perm (.swap _ _ [])

theorem wLe_perm.wit : wLe 15 [⟨0, 1, 10⟩, ⟨1, 2, 20⟩] = wLe 15 [⟨1, 2, 20⟩, ⟨0, 1, 10⟩] :=
  wLe_perm 15 (.swap _ _ [])

theorem mem_scores_perm.wit :
    (10 : Int) ∈ scores [⟨0, 1, 10⟩, ⟨1, 2, 20⟩] ↔ (10 : Int) ∈ scores [⟨1, 2, 20⟩, ⟨0, 1, 10⟩] :=
  mem_scores_perm (.swap _ _ []) (c := 10)

/-- Raising the middle ballot from 20 to 40 drops the mass at or below 25 from 3 to 1. -/
theorem wLe_raise.wit :
    wLe 25 ([⟨0, 1, 10⟩] ++ { (⟨1, 2, 20⟩ : Ballot) with s := 40 } :: [⟨2, 1, 30⟩]) ≤
      wLe 25 ([⟨0, 1, 10⟩] ++ ⟨1, 2, 20⟩ :: [⟨2, 1, 30⟩]) :=
  wLe_raise 25 [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 2, 20⟩ (s' := 40) (by decide)

/-- Lowering a score raises the mass below a threshold. -/
theorem wLe_raise.drop_hs :
    ¬ ∀ (t : Int) (l₁ l₂ : List Ballot) (b : Ballot) {s' : Int},
      wLe t (l₁ ++ { b with s := s' } :: l₂) ≤ wLe t (l₁ ++ b :: l₂) := by
  intro h
  have := h 15 [⟨0, 1, 10⟩] [⟨2, 1, 30⟩] ⟨1, 2, 20⟩ (s' := 0)
  revert this; decide

/-! ## MinMax -/

theorem min_eq_left_of_le.wit : min (1 : Int) 2 = 1 :=
  min_eq_left_of_le (a := 1) (b := 2) (by decide)

theorem min_eq_right_of_not_le.wit : min (3 : Int) 2 = 2 :=
  min_eq_right_of_not_le (a := 3) (b := 2) (by decide)

theorem exists_max.wit : ∃ c ∈ ([1, 5, 3] : List Int), ∀ y ∈ ([1, 5, 3] : List Int), y ≤ c :=
  exists_max (L := [1, 5, 3]) (x := 3) (.tail _ (.tail _ (.head _)))

/-! ## Every other hypothesis is needed -/

theorem W_perm.drop_h : ¬ weaken% W_perm h := fun H => by
  have := H (l := [⟨0, 1, 0⟩]) (l' := [])
  revert this; decide

theorem wLe_perm.drop_h : ¬ weaken% wLe_perm h := fun H => by
  have := H 0 (l := [⟨0, 1, 0⟩]) (l' := [])
  revert this; decide

theorem mem_scores_perm.drop_h : ¬ weaken% mem_scores_perm h := fun H => by
  have := (H (l := [⟨0, 1, 10⟩]) (l' := []) (c := 10)).mp (.head _)
  cases this

theorem exists_le_of_wLe_pos.drop_h : ¬ weaken% exists_le_of_wLe_pos h := fun H => by
  obtain ⟨_, hb, _⟩ := H (t := 0) (l := [])
  cases hb

theorem scores_H_sub.drop_h : ¬ weaken% scores_H_sub h := fun H => by
  have := H (honest := fun _ => true) (all := []) (c := 0)
  cases this

theorem pos_of_mem_counted.drop_h : ¬ weaken% pos_of_mem_counted h := fun H => by
  have := H (b := ⟨0, 0, 0⟩) (l := [])
  revert this; decide

/-- With `c > t` the gap condition holds vacuously and a score (30) sits in `(t, c]`. -/
theorem wLe_eq_of_gap.drop_hct : ¬ weaken% wLe_eq_of_gap hct := fun H => by
  have := H (c := 30) (t := 25) (l := b3) (by decide)
  revert this; decide

theorem min_eq_left_of_le.drop_h : ¬ weaken% min_eq_left_of_le h := fun H => by
  have := H (a := 2) (b := 1)
  revert this; decide

theorem min_eq_right_of_not_le.drop_h : ¬ weaken% min_eq_right_of_not_le h := fun H => by
  have := H (a := 1) (b := 2)
  revert this; decide

theorem exists_max.drop_hx : ¬ weaken% exists_max hx := fun H => by
  obtain ⟨_, hc, _⟩ := H (L := []) (x := 0)
  cases hc

end OpenEngine.Witness
