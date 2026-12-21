/-!
# Gate tiers

A tier sets the gate's thresholds: a quorum `q`, a per-class cap `c`, a human-support term `h`,
an impact floor `τ` and the floor's quantile `ρ`. Fractions are kept as `num/den` pairs and every
comparison is cross-multiplied, so nothing divides by a parameter.

The theorems hold for every tier that meets `Tier.WF`. The one concrete tier here,
`exampleTier`, is **illustrative only**: it exists so that examples and witnesses have something
to evaluate.
-/

namespace OpenEngine

/-- One gate tier. -/
structure Tier where
  /-- quorum `q = qn/qd`, in seats -/
  qn : Nat
  qd : Nat
  /-- per-class cap `c = cn/cd`, in seats -/
  cn : Nat
  cd : Nat
  /-- human-support term `h = hn/hd` -/
  hn : Nat
  hd : Nat
  /-- impact floor `τ` on the score scale -/
  τ : Int
  /-- gate-floor quantile `ρ = ρn/ρd` -/
  ρn : Nat
  ρd : Nat
deriving Repr, DecidableEq

/-- A well-formed tier: positive denominators, `c < q` (no single class can meet the quorum
alone) and `h ≤ q`. -/
def Tier.WF (t : Tier) : Prop :=
  0 < t.qd ∧ 0 < t.cd ∧ 0 < t.hd ∧ t.cn * t.qd < t.qn * t.cd ∧ t.hn * t.qd ≤ t.qn * t.hd

instance (t : Tier) : Decidable t.WF := by unfold Tier.WF; infer_instance

/-- **Illustrative only.** q = 1/2, c = 1/4, h = 1/8, τ = 60 on a 0–100 scale, ρ = 1/4. -/
def exampleTier : Tier := ⟨1, 2, 1, 4, 1, 8, 60, 1, 4⟩

example : exampleTier.WF := by decide

end OpenEngine
