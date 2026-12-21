import OpenEngine.Gate
import OpenEngine.Witness.Weaken

/-!
# Witnesses: the gate (class cap, honest support)

Illustrative panels at the illustrative `exampleTier` (q = 1/2, c = 1/4, h = 1/8, τ = 60,
ρ = 1/4), `n_panel = 8`, `S = 100`. Classes of every kind come in several sizes: the main panel
has human classes of 2, 1, 2 and 1 seats and two single-seat non-human classes; a second panel
has a two-seat non-human class. The gate theorems hold for any panel, any grouping into classes
and any well-formed tier.
-/

namespace OpenEngine.Witness
open OpenEngine

namespace Fx
def S : Nat := 100
/-- A class of `k` seats with `sup` supporters and effective size `k·S`. -/
def cls (k sup : Nat) (human : Bool) : ClassTally := ⟨k, k * S, sup, human⟩
/-- A class of `k` seats with `hs` honest and `as` adversarial supporters. -/
def scls (k hs as : Nat) (human : Bool) : SplitTally := ⟨k, k * S, hs, as, human⟩
/-- Of the first `h` seats, how many fall in the class of `k` seats starting at seat `o`. -/
def seatsIn (o k h : Nat) : Nat := min k (h - o)
/-- Of the seats `h … h + a − 1`, how many fall in the class of `k` seats starting at seat `o`. -/
def advIn (o k h a : Nat) : Nat := min (o + k) (h + a) - max o h
def impact (s : Int) : List Ballot := (List.range 8).map (fun i => ⟨i, 1, s⟩)
/-- The main panel: human classes of 2, 1, 2 and 1 seats whose first `hsup` seats support, then
two single-seat non-human classes whose first `nsup` seats support. -/
def panel (hsup nsup : Nat) : List ClassTally :=
  [cls 2 (seatsIn 0 2 hsup) true, cls 1 (seatsIn 2 1 hsup) true, cls 2 (seatsIn 3 2 hsup) true,
    cls 1 (seatsIn 5 1 hsup) true, cls 1 (seatsIn 0 1 nsup) false, cls 1 (seatsIn 1 1 nsup) false]
/-- The main panel split honest/adversarial: the first `h` human seats are honest supporters, the
next `a` adversarial supporters; the non-human classes are silent. -/
def split (h a : Nat) : List SplitTally :=
  [scls 2 (seatsIn 0 2 h) (advIn 0 2 h a) true, scls 1 (seatsIn 2 1 h) (advIn 2 1 h a) true,
    scls 2 (seatsIn 3 2 h) (advIn 3 2 h a) true, scls 1 (seatsIn 5 1 h) (advIn 5 1 h a) true,
    scls 1 0 0 false, scls 1 0 0 false]
/-- A second panel of eight seats: human classes of 1, 2 and 1 seats (two supporting) and two
non-human classes of two seats (the first fully supporting). -/
def panelB : List ClassTally :=
  [cls 1 1 true, cls 2 1 true, cls 1 0 true, cls 2 2 false, cls 2 0 false]
/-- `panelB` split honest/adversarial: the supporter in the two-seat human class is adversarial. -/
def splitB : List SplitTally :=
  [scls 1 1 0 true, scls 2 0 1 true, scls 1 0 0 true, scls 2 2 0 false, scls 2 0 0 false]
/-- A tier with `c = q = 1`: it is not well formed (`c < q` fails). -/
def noWF : Tier := ⟨1, 1, 1, 1, 0, 1, 0, 1, 4⟩
end Fx
open Fx

/-! ## Class cap -/

/-- One human class holding every seat, all supporting, and no other class: the quorum fails. -/
theorem quorum_fails_single_class.wit :
    quorumMet exampleTier S 8 ([] ++ cls 8 8 true :: []) = false :=
  quorum_fails_single_class (t := exampleTier) (by decide) (by decide) (by decide) [] [] _
    (by simp) (by simp)

/-- Silent classes around a fully supporting two-seat class (a non-human class before it, a human
class after it): the hypotheses on `l₁` and `l₂` are met by classes that are there. -/
theorem quorum_fails_single_class.wit_silent :
    quorumMet exampleTier S 8 ([cls 1 0 false] ++ cls 2 2 true :: [cls 5 0 true]) = false :=
  quorum_fails_single_class (t := exampleTier) (by decide) (by decide) (by decide) [cls 1 0 false]
    [cls 5 0 true] _ (by simp [cls]) (by simp [cls])

/-- Without a well-formed tier (`c = q`), one class meets the quorum alone. -/
theorem quorum_fails_single_class.drop_hWF :
    ¬ ∀ {t : Tier} {S n : Nat}, 0 < n → 0 < S → ∀ (l₁ l₂ : List ClassTally) (K : ClassTally),
      (∀ K' ∈ l₁, K'.sup = 0) → (∀ K' ∈ l₂, K'.sup = 0) → quorumMet t S n (l₁ ++ K :: l₂) =
          false := by
  intro h
  have := h (t := noWF) (S := 1) (n := 1) (by decide) (by decide) [] [] ⟨1, 1, 1, true⟩
    (by simp) (by simp)
  revert this; decide

/-- With `n_panel = 0` the requirement is 0: a silent panel "meets" the quorum. -/
theorem quorum_fails_single_class.drop_hn :
    ¬ ∀ {t : Tier}, t.WF → ∀ {S n : Nat}, 0 < S → ∀ (l₁ l₂ : List ClassTally) (K : ClassTally),
      (∀ K' ∈ l₁, K'.sup = 0) → (∀ K' ∈ l₂, K'.sup = 0) → quorumMet t S n (l₁ ++ K :: l₂) =
          false := by
  intro h
  have := h (t := exampleTier) (by decide) (S := S) (n :=
      0) (by decide) [] [] (cls 1 0 true) (by simp) (by simp)
  revert this; decide

/-- The same with `S = 0`. -/
theorem quorum_fails_single_class.drop_hS :
    ¬ ∀ {t : Tier}, t.WF → ∀ {S n : Nat}, 0 < n → ∀ (l₁ l₂ : List ClassTally) (K : ClassTally),
      (∀ K' ∈ l₁, K'.sup = 0) → (∀ K' ∈ l₂, K'.sup = 0) → quorumMet t S n (l₁ ++ K :: l₂) =
          false := by
  intro h
  have := h (t := exampleTier) (by decide) (S := 0) (n :=
      8) (by decide) [] [] (cls 1 0 true) (by simp) (by simp)
  revert this; decide

/-- Four supporting seats in three human classes meet the quorum (4 seats). -/
theorem quorum_le_count.wit :
    quorumReq exampleTier S 8 ≤ classCap exampleTier S 8 * countSupporting (panel 4 0) :=
  quorum_le_count (t := exampleTier) (S := S) (n := 8) (cs := panel 4 0) (by decide)

theorem quorum_two_classes.wit : 2 ≤ countSupporting (panel 4 0) :=
  quorum_two_classes (t := exampleTier) (by decide) (S := S) (n := 8) (by decide) (by decide)
    (cs := panel 4 0) (by decide)

/-- The second panel: a supporting two-seat non-human class and two human classes. -/
theorem quorum_two_classes.wit_b : 2 ≤ countSupporting panelB :=
  quorum_two_classes (t := exampleTier) (by decide) (S := S) (n := 8) (by decide) (by decide)
    (cs := panelB) (by decide)

/-- The second panel passes the gate. -/
theorem gate_quorum.wit_b : quorumReq exampleTier S 8 ≤ quorumSum exampleTier S 8 panelB :=
  gate_quorum (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := panelB) (by decide)

/-- Without a well-formed tier, one class is enough. -/
theorem quorum_two_classes.drop_hWF :
    ¬ ∀ {t : Tier} {S n : Nat}, 0 < n → 0 < S → ∀ {cs : List ClassTally},
      quorumMet t S n cs = true → 2 ≤ countSupporting cs := by
  intro h
  have := h (t := noWF) (S := 1) (n := 1) (by decide) (by decide) (cs :=
      [⟨1, 1, 1, true⟩]) (by decide)
  revert this; decide

/-- With `n_panel = 0` the quorum requirement is 0 and is met with no supporters at all: this is
why the gate itself requires `0 < n` (low turnout fails safe). -/
theorem quorum_two_classes.drop_hn :
    ¬ ∀ {t : Tier}, t.WF → ∀ {S n : Nat}, 0 < S → ∀ {cs : List ClassTally},
      quorumMet t S n cs = true → 2 ≤ countSupporting cs := by
  intro h
  have := h (t := exampleTier) (by decide) (S := S) (n := 0) (by decide) (cs := []) (by decide)
  revert this; decide

theorem quorum_two_classes.drop_hS :
    ¬ ∀ {t : Tier}, t.WF → ∀ {S n : Nat}, 0 < n → ∀ {cs : List ClassTally},
      quorumMet t S n cs = true → 2 ≤ countSupporting cs := by
  intro h
  have := h (t := exampleTier) (by decide) (S := 0) (n := 8) (by decide) (cs := []) (by decide)
  revert this; decide

/-- Raising one class's support keeps a passing gate passing. -/
theorem gate_mono_support.wit :
    gate (some exampleTier) S true 8 (impact 70) (panel 5 0) = true :=
  gate_mono_support (tier := some exampleTier) (S := S) (valid := true) (n := 8) (impact :=
      impact 70)
    (cs := panel 4 0) (cs' := panel 5 0)
    (by simp only [panel]
        repeat' first | exact Pointwise.nil | refine Pointwise.cons ?_ ?_ | (unfold SupLe; decide))
    (by decide)

/-! ## Honest support -/

/-- Three honest and one adversarial supporter pass the gate; at an adversary share
`f = 1/8` the honest capped support makes up the rest of the quorum. -/
theorem gate_honest_support.wit :
    8 * quorumReq exampleTier S 8 ≤
      8 * quorumSum exampleTier S 8 ((split 3 1).map SplitTally.honest) +
          1 * (exampleTier.cd * exampleTier.qd * 8 * S) :=
  gate_honest_support (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := split 3 1) (fn := 1) (fd := 8) (by decide) (by decide)

/-- The second panel, with the adversary's supporter inside a two-seat human class: its capped
seats are at most `f·n` at `f = 1/8`, and the honest capped support makes up the rest. -/
theorem gate_honest_support.wit_b :
    8 * quorumReq exampleTier S 8 ≤
      8 * quorumSum exampleTier S 8 (splitB.map SplitTally.honest) +
          1 * (exampleTier.cd * exampleTier.qd * 8 * S) :=
  gate_honest_support (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := splitB) (fn := 1) (fd := 8) (by decide) (by decide)

theorem gate_honest_support_count.wit :
    8 * quorumReq exampleTier S 8 ≤
      8 * quorumSum exampleTier S 8 ((split 3 1).map SplitTally.honest) +
          1 * (exampleTier.cd * exampleTier.qd * 8 * S) :=
  gate_honest_support_count (t := exampleTier) (S := S) (valid := true) (n := 8) (impact :=
      impact 70)
    (cs := split 3 1) (fn := 1) (fd := 8) (by decide) (by decide) (by decide)

theorem gate_some_honest_support.wit :
    0 < quorumSum exampleTier S 8 ((split 3 1).map SplitTally.honest) :=
  gate_some_honest_support (t := exampleTier) (S := S) (valid := true) (n := 8) (impact :=
      impact 70)
    (cs := split 3 1) (fn := 1) (fd :=
        8) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Without `f < q`: four adversarial supporters pass the gate with no honest support. -/
theorem gate_some_honest_support.drop_hfq :
    ¬ ∀ {t : Tier} {S : Nat} {valid : Bool} {n : Nat} {impact : List Ballot}
        {cs : List SplitTally} {fn fd : Nat},
      gate (some t) S valid n impact (cs.map SplitTally.tally) = true →
      fd * advSum t S n cs ≤ fn * (t.cd * t.qd * n * S) →
      0 < t.cd → 0 < S → 0 < quorumSum t S n (cs.map SplitTally.honest) := by
  intro h
  have := h (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := split 0 4) (fn := 1) (fd := 1) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-- With `S = 0` every requirement is 0: a gate with no support passes. -/
theorem gate_some_honest_support.drop_hS :
    ¬ ∀ {t : Tier} {S : Nat} {valid : Bool} {n : Nat} {impact : List Ballot}
        {cs : List SplitTally} {fn fd : Nat},
      gate (some t) S valid n impact (cs.map SplitTally.tally) = true →
      fd * advSum t S n cs ≤ fn * (t.cd * t.qd * n * S) → fn * t.qd < t.qn * fd →
      0 < t.cd → 0 < quorumSum t S n (cs.map SplitTally.honest) := by
  intro h
  have := h (t := exampleTier) (S := 0) (valid := true) (n := 8) (impact := impact 70)
    (cs := split 0 0) (fn := 1) (fd := 8) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-! ## Gate lemmas -/

theorem gate_quorum.wit : quorumReq exampleTier S 8 ≤ quorumSum exampleTier S 8 (panel 4 0) :=
  gate_quorum (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := panel 4 0) (by decide)

theorem capAt_mono.wit : capAt 5 3 ≤ capAt 5 7 :=
  capAt_mono (c := 5) (x := 3) (y := 7) (by decide)

theorem capAt_mono.drop_h : ¬ ∀ {c x y : Nat}, capAt c x ≤ capAt c y := by
  intro h
  have := h (c := 5) (x := 3) (y := 1)
  revert this; decide

/-- Both parts are capped: `min(8, 5) = 5 ≤ 4 + 4`. -/
theorem capAt_subadd.wit : capAt 5 8 ≤ capAt 5 4 + capAt 5 4 :=
  capAt_subadd (c := 5) (x := 8) (y := 4) (z := 4) (by decide)

theorem capAt_subadd.drop_h : ¬ ∀ {c x y z : Nat}, capAt c x ≤ capAt c y + capAt c z := by
  intro h
  have := h (c := 5) (x := 3) (y := 1) (z := 1)
  revert this; decide

/-- A fully supporting two-seat class: its contribution is capped, short of the quorum. -/
theorem capSeat_lt_quorum.wit :
    capSeat exampleTier S 8 (cls 2 2 false) < quorumReq exampleTier S 8 :=
  capSeat_lt_quorum (t := exampleTier) (by decide) (S := S) (n := 8) (by decide) (by decide)
    (cls 2 2 false)

theorem capSeat_lt_quorum.drop_hWF :
    ¬ ∀ {t : Tier} {S n : Nat}, 0 < n → 0 < S → ∀ (K : ClassTally), capSeat t S n K <
        quorumReq t S n := by
  intro h
  have := h (t := noWF) (S := 1) (n := 1) (by decide) (by decide) ⟨1, 1, 1, true⟩
  revert this; decide

theorem capSeat_lt_quorum.drop_hn :
    ¬ ∀ {t : Tier}, t.WF → ∀ {S n : Nat}, 0 < S → ∀ (K : ClassTally), capSeat t S n K <
        quorumReq t S n := by
  intro h
  have := h (t := exampleTier) (by decide) (S := S) (n := 0) (by decide) (cls 1 0 true)
  revert this; decide

theorem capSeat_lt_quorum.drop_hS :
    ¬ ∀ {t : Tier}, t.WF → ∀ {S n : Nat}, 0 < n → ∀ (K : ClassTally), capSeat t S n K <
        quorumReq t S n := by
  intro h
  have := h (t := exampleTier) (by decide) (S := 0) (n := 8) (by decide) (cls 1 0 true)
  revert this; decide

theorem capSeat_of_sup_zero.wit : capSeat exampleTier S 8 (cls 2 0 false) = 0 :=
  capSeat_of_sup_zero exampleTier S 8 (K := cls 2 0 false) rfl

theorem quorumSum_of_sup_zero.wit : quorumSum exampleTier S 8 (panel 0 0) = 0 :=
  quorumSum_of_sup_zero exampleTier S 8 (l := panel 0 0) (by decide)

theorem seats_mono.wit : seats (cls 2 1 true) ≤ seats (cls 2 2 true) :=
  seats_mono (K := cls 2 1 true) (K' := cls 2 2 true) (by unfold SupLe; decide)

theorem quorumSum_mono.wit : quorumSum exampleTier S 8 (panel 4 0) ≤
    quorumSum exampleTier S 8 (panel 5 0) :=
  quorumSum_mono exampleTier S 8 (cs := panel 4 0) (cs' := panel 5 0)
    (by simp only [panel]
        repeat' first | exact Pointwise.nil | refine Pointwise.cons ?_ ?_ | (unfold SupLe; decide))

theorem humanSeats_mono.wit : humanSeats (panel 4 0) ≤ humanSeats (panel 5 0) :=
  humanSeats_mono (cs := panel 4 0) (cs' := panel 5 0)
    (by simp only [panel]
        repeat' first | exact Pointwise.nil | refine Pointwise.cons ?_ ?_ | (unfold SupLe; decide))

/-- A human class whose support is withdrawn lowers the human term. -/
theorem humanSeats_mono.drop_h : ¬ ∀ {cs cs' : List ClassTally}, humanSeats cs ≤ humanSeats cs' :=
    by
  intro h
  have := h (cs := [cls 2 2 true]) (cs' := [cls 2 0 true])
  revert this; decide

/-- One adversarial supporter in a two-seat class: `⌈1·2S/2⌉ = S` seats. -/
theorem advSeats_le.wit : (scls 2 0 1 false).advSeats ≤ 1 * S :=
  advSeats_le (scls 2 0 1 false) (S := S) (by decide)

/-- With `n_eff > k·S` the adversary's seats exceed its head count. -/
theorem advSeats_le.drop_h : ¬ ∀ (K : SplitTally) {S : Nat}, K.advSeats ≤ K.asup * S := by
  intro h
  have := h ⟨1, 2 * S, 0, 1, true⟩ (S := S)
  revert this; decide

theorem advSum_le.wit : advSum exampleTier S 8 (split 3 1) ≤
    exampleTier.cd * exampleTier.qd * S * asupSum (split 3 1) :=
  advSum_le exampleTier S 8 (cs := split 3 1) (by decide)

/-! ## Every other hypothesis is needed

A failing gate is the silent panel (`panel 0 0`, `split 0 0`) or no classes at all. -/

namespace Fx
/-- Two adversarial human classes, each with `n_eff = 8·S` (above its one seat): each is
capped at `c·n = 2` seats, and together they meet the quorum with no honest support. -/
def inflated : List SplitTally := List.replicate 2 ⟨1, 8 * S, 0, 1, true⟩ ++ (split 0 0).drop 2
end Fx

/-! ### Class cap and honest support (headline) -/

theorem quorum_fails_single_class.drop_h₁ : ¬ weaken% quorum_fails_single_class h₁ := fun H => by
  have := H (t := exampleTier) (by decide) (S := S) (n := 8) (by decide) (by decide) (panel 4 0) []
    (cls 1 0 true) (by simp)
  revert this; decide

theorem quorum_fails_single_class.drop_h₂ : ¬ weaken% quorum_fails_single_class h₂ := fun H => by
  have := H (t := exampleTier) (by decide) (S := S) (n := 8) (by decide) (by decide) [] (panel 4 0)
    (cls 1 0 true) (by simp)
  revert this; decide

theorem quorum_le_count.drop_h : ¬ weaken% quorum_le_count h := fun H => by
  have := H (t := exampleTier) (S := S) (n := 8) (cs := [])
  revert this; decide

theorem quorum_two_classes.drop_h : ¬ weaken% quorum_two_classes h := fun H => by
  have := H (t := exampleTier) (by decide) (S := S) (n := 8) (by decide) (by decide) (cs := [])
  revert this; decide

theorem gate_mono_support.drop_h : ¬ weaken% gate_mono_support h := fun H => by
  have := H (tier := some exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := panel 4 0) (cs' := []) (by decide)
  revert this; decide

theorem gate_mono_support.drop_hg : ¬ weaken% gate_mono_support hg := fun H => by
  have := H (tier := some exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := []) (cs' := []) .nil
  revert this; decide

theorem gate_honest_support.drop_hg : ¬ weaken% gate_honest_support hg := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := split 0 0) (fn := 0) (fd := 1) (by decide)
  revert this; decide

/-- Four adversarial supporters pass the gate; with `f = 0` claimed, no honest support. -/
theorem gate_honest_support.drop_hadv : ¬ weaken% gate_honest_support hadv := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := split 0 4) (fn := 0) (fd := 1) (by decide)
  revert this; decide

theorem gate_honest_support_count.drop_hg : ¬ weaken% gate_honest_support_count hg := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := split 0 0) (fn := 0) (fd := 1) (by decide) (by decide)
  revert this; decide

/-- Inflated `n_eff`: two adversarial heads (`f = 2/8`) carry the whole quorum. -/
theorem gate_honest_support_count.drop_hneff : ¬ weaken% gate_honest_support_count hneff :=
    fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := inflated) (fn := 1) (fd := 4) (by decide) (by decide)
  revert this; decide

theorem gate_honest_support_count.drop_hcount :
    ¬ weaken% gate_honest_support_count hcount := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := split 0 4) (fn := 0) (fd := 1) (by decide) (by decide)
  revert this; decide

theorem gate_some_honest_support.drop_hg : ¬ weaken% gate_some_honest_support hg := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := split 0 0) (fn := 0) (fd := 1) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem gate_some_honest_support.drop_hadv : ¬ weaken% gate_some_honest_support hadv := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70)
    (cs := split 0 4) (fn := 0) (fd := 1) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-- With `cd = 0` the quorum target is 0, and four adversarial supporters pass on the human term. -/
theorem gate_some_honest_support.drop_hcd : ¬ weaken% gate_some_honest_support hcd := fun H => by
  have := H (t := { exampleTier with cd := 0 }) (S := S) (valid := true) (n := 8)
    (impact := impact 70) (cs := split 0 4) (fn := 1) (fd := 8) (by decide) (by decide)
    (by decide) (by decide)
  revert this; decide

/-! ### Gate lemmas -/

theorem gate_quorum.drop_hg : ¬ weaken% gate_quorum hg := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) (impact := impact 70) (cs := [])
  revert this; decide

theorem capSeat_of_sup_zero.drop_h : ¬ weaken% capSeat_of_sup_zero h := fun H => by
  have := H exampleTier S 8 (K := cls 1 1 false)
  revert this; decide

theorem quorumSum_of_sup_zero.drop_h : ¬ weaken% quorumSum_of_sup_zero h := fun H => by
  have := H exampleTier S 8 (l := panel 4 0)
  revert this; decide

theorem seats_mono.drop_h : ¬ weaken% seats_mono h := fun H => by
  have := H (K := cls 2 2 false) (K' := cls 2 0 false)
  revert this; decide

theorem quorumSum_mono.drop_h : ¬ weaken% quorumSum_mono h := fun H => by
  have := H exampleTier S 8 (cs := panel 4 0) (cs' := [])
  revert this; decide

theorem advSum_le.drop_h : ¬ weaken% advSum_le h := fun H => by
  have := H exampleTier S 8 (cs := [⟨1, 2 * S, 0, 1, true⟩])
  revert this; decide

end OpenEngine.Witness
