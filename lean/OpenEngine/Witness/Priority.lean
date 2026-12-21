import OpenEngine.Priority
import OpenEngine.Witness.Weaken

/-!
# Witnesses: clipped signals

The clip lemmas have no hypotheses, so there is nothing to drop. The witnesses instead show that
each bound is reached: the clipped terms really move `P` by the full `2·B`, so the bounds are not
loose statements about a term that never moves. Illustrative parameters on a 0–10 scale.
-/

namespace OpenEngine.Witness
open OpenEngine

namespace FxP
/-- Illustrative: `S = 10`, `B_ci = 6`, `κ_ci = 3`, `γ = 2`, `A_max = 4`. -/
def pp : PrioParams := ⟨10, 6, 3, 2, 4⟩
/-- One side feature with coefficient 1 (`β = S`) and clip 5. -/
def f (x : Int) : Feature := ⟨10, 5, x⟩
end FxP
open FxP

theorem clip_bounds.wit : -(5 : Int) ≤ clip 5 9 ∧ clip 5 9 ≤ 5 := clip_bounds 5 9

/-- The clip is attained on both sides. -/
example : clip 5 9 = 5 ∧ clip 5 (-9) = -5 := by decide

theorem CI_bounds.wit : -(6 : Int) ≤ CI 6 3 40 ∧ CI 6 3 40 ≤ 6 := CI_bounds 6 3 40

/-- The community-interest term saturates at `B_ci` in both directions. -/
example : CI 6 3 40 = 6 ∧ CI 6 3 (-40) = -6 := by decide

theorem priority_ci_bound.wit :
    priority pp 50 (-40) [] 0 ≤ priority pp 50 40 [] 0 + 2 * (pp.Bci : Int) ∧
    priority pp 50 40 [] 0 ≤ priority pp 50 (-40) [] 0 + 2 * (pp.Bci : Int) :=
  priority_ci_bound pp 50 40 (-40) [] 0

/-- Two opposite vote profiles move `P` by exactly `2·B_ci`. -/
example : priority pp 50 40 [] 0 - priority pp 50 (-40) [] 0 = 2 * (pp.Bci : Int) := by decide

theorem priority_feature_bound.wit :
    priority pp 50 0 ([] ++ { f 9 with value := -9 } :: []) 0 ≤
        priority pp 50 0 ([] ++ f 9 :: []) 0 + 2 * ((f 9).B : Int) ∧
    priority pp 50 0 ([] ++ f 9 :: []) 0 ≤
        priority pp 50 0 ([] ++ { f 9 with value := -9 } :: []) 0 + 2 * ((f 9).B : Int) :=
  priority_feature_bound pp 50 0 [] [] (f 9) (-9) 0

/-- Two opposite feature values move `P` by exactly `2·B`. -/
example : priority pp 50 0 [f 9] 0 - priority pp 50 0 [f (-9)] 0 = 2 * ((f 9).B : Int) := by decide

end OpenEngine.Witness
