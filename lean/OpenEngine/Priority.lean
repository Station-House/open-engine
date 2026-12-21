import OpenEngine.Gate

/-!
# Priority

```
P(s) = Base(s)
     + CI(s)                                              -- community interest, clipped
     + Σ_k clip( ⌊β_k · feature_k(s) / S⌋, −B_k, +B_k )   -- side features, each clipped
     + min(γ · age(s), A_max)                             -- age, capped
CI(s) = sign(n) · min(B_ci, κ_ci · Nat.log2(1 + |n|)),  n = ups − downs
```

**Rounding.** `⌊x / S⌋` on `Int` is Lean's `/`, which is Euclidean: floor for a positive divisor
(`-7 / 2 = -4`). Rust's `i64 /` truncates toward zero (`-3`), so the reference implementation
uses its own floor division here.

Theorems (see `docs/design.md`):
- Clipped signals: `priority_ci_bound`, `priority_feature_bound`
-/

namespace OpenEngine

/-- `clip(x, −B, +B)`, as an explicit `if`. -/
def clip (B : Nat) (x : Int) : Int :=
  if x < -(B : Int) then -(B : Int) else if (B : Int) < x then (B : Int) else x

theorem clip_bounds (B : Nat) (x : Int) : -(B : Int) ≤ clip B x ∧ clip B x ≤ B := by
  unfold clip; split
  · constructor <;> omega
  · split <;> constructor <;> omega

/-- `min(B_ci, κ_ci · log2(1 + |n|))`. -/
def ciMag (Bci κ : Nat) (n : Int) : Nat := capAt Bci (κ * Nat.log2 (1 + n.natAbs))

/-- Community interest `CI = sign(n) · min(B_ci, κ_ci · log2(1 + |n|))`. -/
def CI (Bci κ : Nat) (n : Int) : Int :=
  if 0 ≤ n then (ciMag Bci κ n : Int) else -(ciMag Bci κ n : Int)

theorem CI_bounds (Bci κ : Nat) (n : Int) : -(Bci : Int) ≤ CI Bci κ n ∧ CI Bci κ n ≤ Bci := by
  have := capAt_le_cap Bci (κ * Nat.log2 (1 + n.natAbs))
  unfold CI ciMag; split <;> constructor <;> omega

/-- One side feature: coefficient `β` (on scale S), clip `B`, and its value. -/
structure Feature where
  β : Int
  B : Nat
  value : Int
deriving Repr, DecidableEq

def Feature.term (S : Nat) (f : Feature) : Int := clip f.B (f.β * f.value / (S : Int))

def featSum (S : Nat) : List Feature → Int
  | [] => 0
  | f :: l => f.term S + featSum S l

/-- Priority parameters. -/
structure PrioParams where
  S : Nat
  Bci : Nat
  κci : Nat
  γ : Nat
  Amax : Nat
deriving Repr, DecidableEq

/-- The aging term `min(γ · age, A_max)`. -/
def aging (pp : PrioParams) (age : Nat) : Nat := capAt pp.Amax (pp.γ * age)

/-- `P(s)`, given `Base(s)`, the net vote count, the side features and the age. -/
def priority (pp : PrioParams) (base : Int) (votes : Int) (feats : List Feature) (age : Nat) :
    Int :=
  base + CI pp.Bci pp.κci votes + featSum pp.S feats + (aging pp age : Int)

/-! ## Clipped signals move `P` by at most `2·B` -/

/-- **Clipped signal (community interest).** For fixed other inputs, any two vote profiles change
`P` by at most `2·B_ci`. -/
theorem priority_ci_bound (pp : PrioParams) (base : Int) (n n' : Int) (feats : List Feature)
    (age : Nat) :
    priority pp base n' feats age ≤ priority pp base n feats age + 2 * (pp.Bci : Int) ∧
    priority pp base n feats age ≤ priority pp base n' feats age + 2 * (pp.Bci : Int) := by
  have h := CI_bounds pp.Bci pp.κci n
  have h' := CI_bounds pp.Bci pp.κci n'
  unfold priority
  constructor <;> omega

theorem featSum_append (S : Nat) (l₁ l₂ : List Feature) :
    featSum S (l₁ ++ l₂) = featSum S l₁ + featSum S l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, featSum, Int.zero_add]
  | cons f l ih => simp only [List.cons_append, featSum, ih]; omega

/-- **Clipped signal (feature k).** For fixed other inputs, any two values of one clipped feature
change `P` by at most `2·B_k`. -/
theorem priority_feature_bound (pp : PrioParams) (base n : Int) (l₁ l₂ : List Feature)
    (f : Feature) (x : Int) (age : Nat) :
    priority pp base n (l₁ ++ { f with value := x } :: l₂) age ≤
        priority pp base n (l₁ ++ f :: l₂) age + 2 * (f.B : Int) ∧
    priority pp base n (l₁ ++ f :: l₂) age ≤
        priority pp base n (l₁ ++ { f with value := x } :: l₂) age + 2 * (f.B : Int) := by
  have h := clip_bounds f.B (f.β * f.value / (pp.S : Int))
  have h' := clip_bounds f.B (f.β * x / (pp.S : Int))
  unfold priority
  simp only [featSum_append, featSum, Feature.term] at h h' ⊢
  constructor <;> omega

end OpenEngine
