import OpenEngine.Margins

/-!
# A worked example

One proposal, five reviewers, scores on a 0–100 scale (`S = 100`). Every number here is
arbitrary, chosen for illustration, and every claim is checked by `decide` when this file builds.
The same example is walked through in `README.md`.
-/

namespace OpenEngine.Example

open OpenEngine

/-- Impact ballots `⟨key, weight, score⟩`. Reviewer 3 has weight 2; reviewer 5 scores low. -/
def impact : List Ballot := [⟨1, 1, 70⟩, ⟨2, 1, 80⟩, ⟨3, 2, 65⟩, ⟨4, 1, 90⟩, ⟨5, 1, 20⟩]

/-- Treat reviewer 5 as the adversary. -/
def honest (k : Nat) : Bool := k != 5

/-- The panel's median is 65. Half the weight (3 of 6) is at or below 65. -/
example : med (counted impact) = some 65 := by decide

/-- Without reviewer 5 the median would be 70. The adversary moved it by 5, but only within
the honest scores, as `med_box` guarantees. -/
example : med (counted (H honest impact)) = some 70 := by decide

/-- A clarity criterion's median. -/
def clarity : List Ballot := [⟨1, 1, 50⟩, ⟨2, 1, 40⟩, ⟨3, 2, 55⟩, ⟨4, 1, 45⟩, ⟨5, 1, 90⟩]

example : med (counted clarity) = some 50 := by decide

/-- `Base = ⌊(60·65 + 40·50) / 100⌋ = 59`, with criterion weights 60 and 40. -/
example : base 100 [(60, 65), (40, 50)] = 59 := by decide

/-- Priority parameters: `B_ci = 10`, `κ_ci = 2`, `γ = 1`, `A_max = 5`. -/
def pp : PrioParams := ⟨100, 10, 2, 1, 5⟩

/-- `P = 59 + CI(7) + aging(3) = 59 + min(10, 2·log2 8) + min(3, 5) = 59 + 6 + 3 = 68`. -/
example : priority pp 59 7 [] 3 = 68 := by decide

/-- However many votes arrive, community interest adds at most `B_ci = 10`. -/
example : priority pp 59 1000000 [] 3 = 72 := by decide

/-- Two other proposals in the ranking: one is ahead (priority 70), one behind (priority 50). -/
example : ahead 68 0 [(70, 1), (50, 2)] = 1 := by decide

/-- Three classes on a 5-seat panel: humans 1 and 2 together, human 3 alone, and reviewers 4
and 5 in one non-human class. Reviewers 1–4 support the proposal; reviewer 5 does not. -/
def classes : List ClassTally := [⟨2, 200, 2, true⟩, ⟨1, 100, 1, true⟩, ⟨2, 200, 1, false⟩]

/-- At the illustrative tier, the impact floor `Q_{1/4} = 65` clears `τ = 60`. The capped quorum
and the human term are met, so the gate passes. -/
example : impactMet exampleTier impact = true := by decide
example :
    quorumMet exampleTier 100 5 classes = true ∧ humanMet exampleTier 100 5 classes = true := by
  decide
example : gate (some exampleTier) 100 true 5 impact classes = true := by decide

/-- One class alone can't pass, even with every seat supporting: it is capped at `c·n`. -/
example : gate (some exampleTier) 100 true 5 impact [⟨5, 5 * 100, 5, true⟩] = false := by decide

end OpenEngine.Example
