import OpenEngine.Params
import OpenEngine.Quantile

/-!
# The gate

```
no tier:  Gate(s) = Valid(s)
tier t:   Gate(s) = Valid(s) ∧ n_panel > 0
                 ∧ G_impact(s) ≥ τ                                  -- Q_ρ floor over the panel
                 ∧ Σ_K min(seats_K, c·n_panel·S) ≥ q·n_panel·S      -- capped class quorum
                 ∧ seats_human ≥ h·n_panel·S                        -- human-support term
seats_K = ⌊supporters_K · n_eff_K / k_K⌋                            -- on scale S
```

`Valid(s)` is an input: whatever a deployment requires of a session before it can be gated.

**Units.** The fractions `q = qn/qd` and `c = cn/cd` are cross-multiplied: every capped class
contribution is kept in units of `1/(cd·qd·S)` of a seat, so `min(seats_K, c·n·S)` becomes
`min(cd·qd·seats_K, qd·cn·n·S)` and the quorum target `q·n·S` becomes `cd·qn·n·S`. Nothing is
divided by a parameter.

`min` is written as an explicit `if` (`capAt`), the form the reference implementation computes.

Theorems (see `docs/design.md`):
- Class cap, by construction: `capSeat_le_cap`, `capSeat_lt_quorum`, `quorum_fails_single_class`,
  `gate_mono_support`
- Honest support: `quorumSum_split`, `gate_honest_support`, `gate_some_honest_support`
-/

namespace OpenEngine

/-- One class's tally on a session's panel. -/
structure ClassTally where
  /-- seated panelists in the class, abstainers included -/
  k : Nat
  /-- the class's effective size `n_eff_K` on scale S -/
  neff : Nat
  /-- seated panelists who support the session -/
  sup : Nat
  /-- a human class -/
  human : Bool
deriving Repr, DecidableEq

/-- `seats_K = ⌊sup · n_eff / k⌋`, on scale S (0 when `k = 0`). -/
def seats (K : ClassTally) : Nat := K.sup * K.neff / K.k

/-- `min x c`, as an explicit `if`. -/
def capAt (c x : Nat) : Nat := if x ≤ c then x else c

/-- The per-class cap `c·n·S`, in cross-multiplied units. -/
def classCap (t : Tier) (S n : Nat) : Nat := t.qd * t.cn * n * S

/-- The quorum target `q·n·S`, in cross-multiplied units. -/
def quorumReq (t : Tier) (S n : Nat) : Nat := t.cd * t.qn * n * S

/-- A class's capped contribution `min(seats_K, c·n·S)`, in cross-multiplied units. -/
def capSeat (t : Tier) (S n : Nat) (K : ClassTally) : Nat :=
  capAt (classCap t S n) (t.cd * t.qd * seats K)

def quorumSum (t : Tier) (S n : Nat) : List ClassTally → Nat
  | [] => 0
  | K :: l => capSeat t S n K + quorumSum t S n l

/-- Seat support from human classes (uncapped). -/
def humanSeats : List ClassTally → Nat
  | [] => 0
  | K :: l => (if K.human then seats K else 0) + humanSeats l

/-- The gate floor `G_impact = Q_ρ` over the counted impact ballots clears `τ`. A missing floor
fails. -/
def impactMet (t : Tier) (impact : List Ballot) : Bool :=
  match quantile t.ρn t.ρd (counted impact) with
  | some g => decide (t.τ ≤ g)
  | none => false

def quorumMet (t : Tier) (S n : Nat) (cs : List ClassTally) : Bool :=
  decide (quorumReq t S n ≤ quorumSum t S n cs)

def humanMet (t : Tier) (S n : Nat) (cs : List ClassTally) : Bool :=
  decide (t.hn * n * S ≤ t.hd * humanSeats cs)

/-- The gate. `tier = none` checks validity only. `n` is `n_panel`, the seat count with
abstainers included, so low turnout fails safe. -/
def gate (tier : Option Tier) (S : Nat) (valid : Bool) (n : Nat) (impact : List Ballot)
    (cs : List ClassTally) : Bool :=
  match tier with
  | none => valid
  | some t => valid && decide (0 < n) && impactMet t impact && quorumMet t S n cs &&
      humanMet t S n cs

theorem gate_quorum {t : Tier} {S : Nat} {valid : Bool} {n : Nat} {impact : List Ballot}
    {cs : List ClassTally} (hg : gate (some t) S valid n impact cs = true) :
    quorumReq t S n ≤ quorumSum t S n cs := by
  simp only [gate, Bool.and_eq_true] at hg
  exact of_decide_eq_true hg.1.2

/-! ## `capAt` arithmetic -/

theorem capAt_le_cap (c x : Nat) : capAt c x ≤ c := by
  unfold capAt; split <;> omega

theorem capAt_le_self (c x : Nat) : capAt c x ≤ x := by
  unfold capAt; split <;> omega

theorem capAt_mono {c x y : Nat} (h : x ≤ y) : capAt c x ≤ capAt c y := by
  unfold capAt; split <;> split <;> omega

/-- `min` is subadditive under a common cap. -/
theorem capAt_subadd {c x y z : Nat} (h : x ≤ y + z) : capAt c x ≤ capAt c y + capAt c z := by
  unfold capAt; split <;> split <;> split <;> omega

/-! ## Per-class cap, no single class, monotone in support -/

/-- **Class cap.** No class contributes more than `c·n_panel` seats to gate support. -/
theorem capSeat_le_cap (t : Tier) (S n : Nat) (K : ClassTally) :
    capSeat t S n K ≤ classCap t S n :=
  capAt_le_cap ..

/-- For a well-formed tier (`c < q`), one class's capped contribution is short of the quorum. -/
theorem capSeat_lt_quorum {t : Tier} (hWF : t.WF) {S n : Nat} (hn : 0 < n) (hS : 0 < S)
    (K : ClassTally) : capSeat t S n K < quorumReq t S n := by
  have hcq : t.qd * t.cn < t.cd * t.qn := by
    have := hWF.2.2.2.1; rw [Nat.mul_comm t.qd, Nat.mul_comm t.cd]; exact this
  have hlt : classCap t S n < quorumReq t S n := by
    unfold classCap quorumReq
    rw [Nat.mul_assoc (t.qd * t.cn), Nat.mul_assoc (t.cd * t.qn)]
    exact Nat.mul_lt_mul_of_pos_right hcq (Nat.mul_pos hn hS)
  exact Nat.lt_of_le_of_lt (capSeat_le_cap t S n K) hlt

theorem capSeat_of_sup_zero (t : Tier) (S n : Nat) {K : ClassTally} (h : K.sup = 0) :
    capSeat t S n K = 0 := by
  unfold capSeat seats capAt
  rw [h, Nat.zero_mul, Nat.zero_div, Nat.mul_zero]
  split <;> omega

theorem quorumSum_append (t : Tier) (S n : Nat) (l₁ l₂ : List ClassTally) :
    quorumSum t S n (l₁ ++ l₂) = quorumSum t S n l₁ + quorumSum t S n l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, quorumSum, Nat.zero_add]
  | cons K l ih => simp only [List.cons_append, quorumSum, ih]; omega

theorem quorumSum_of_sup_zero (t : Tier) (S n : Nat) {l : List ClassTally}
    (h : ∀ K ∈ l, K.sup = 0) : quorumSum t S n l = 0 := by
  induction l with
  | nil => rfl
  | cons K l ih =>
    simp only [quorumSum]
    rw [capSeat_of_sup_zero t S n (h K (List.mem_cons_self ..)),
      ih (fun K' hK' => h K' (List.mem_cons_of_mem _ hK'))]

/-- **No single class.** For a well-formed tier, if every other class has no supporters, the quorum
fails: no single class, whatever its effective size, can meet the quorum alone. -/
theorem quorum_fails_single_class {t : Tier} (hWF : t.WF) {S n : Nat} (hn : 0 < n) (hS : 0 < S)
    (l₁ l₂ : List ClassTally) (K : ClassTally)
    (h₁ : ∀ K' ∈ l₁, K'.sup = 0) (h₂ : ∀ K' ∈ l₂, K'.sup = 0) :
    quorumMet t S n (l₁ ++ K :: l₂) = false := by
  have hsum : quorumSum t S n (l₁ ++ K :: l₂) = capSeat t S n K := by
    rw [quorumSum_append, quorumSum_of_sup_zero t S n h₁]
    simp only [quorumSum, quorumSum_of_sup_zero t S n h₂]; omega
  have := capSeat_lt_quorum hWF hn hS K
  unfold quorumMet
  rw [hsum]
  exact decide_eq_false (Nat.not_le.mpr this)

/-- The number of classes with at least one supporter. -/
def countSupporting : List ClassTally → Nat
  | [] => 0
  | K :: l => (if 0 < K.sup then 1 else 0) + countSupporting l

theorem quorumSum_le_count (t : Tier) (S n : Nat) (cs : List ClassTally) :
    quorumSum t S n cs ≤ classCap t S n * countSupporting cs := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons K l ih =>
    simp only [quorumSum, countSupporting, Nat.mul_add]
    split
    · have := capSeat_le_cap t S n K; rw [Nat.mul_one]; omega
    · next h => rw [capSeat_of_sup_zero t S n (by omega), Nat.mul_zero]; omega

/-- **Class count.** A met quorum needs `q·n ≤ c·n · #{classes with support}`. -/
theorem quorum_le_count {t : Tier} {S n : Nat} {cs : List ClassTally}
    (h : quorumMet t S n cs = true) :
    quorumReq t S n ≤ classCap t S n * countSupporting cs :=
  Nat.le_trans (of_decide_eq_true h) (quorumSum_le_count t S n cs)

/-- **No single class.** For a well-formed tier (`c < q`) and `n_panel > 0`, a met quorum has
support from at least two classes. -/
theorem quorum_two_classes {t : Tier} (hWF : t.WF) {S n : Nat} (hn : 0 < n) (hS : 0 < S)
    {cs : List ClassTally} (h : quorumMet t S n cs = true) : 2 ≤ countSupporting cs := by
  have hq := quorum_le_count h
  have hlt : classCap t S n < quorumReq t S n := by
    have hcq : t.qd * t.cn < t.cd * t.qn := by
      have := hWF.2.2.2.1; rw [Nat.mul_comm t.qd, Nat.mul_comm t.cd]; exact this
    unfold classCap quorumReq
    rw [Nat.mul_assoc (t.qd * t.cn), Nat.mul_assoc (t.cd * t.qn)]
    exact Nat.mul_lt_mul_of_pos_right hcq (Nat.mul_pos hn hS)
  refine Nat.le_of_not_lt (fun h2 => ?_)
  have : classCap t S n * countSupporting cs ≤ classCap t S n * 1 :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- Two lists related elementwise (core has no `List.Forall₂`; that one is Mathlib's). -/
inductive Pointwise {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pointwise R [] []
  | cons {a b l l'} : R a b → Pointwise R l l' → Pointwise R (a :: l) (b :: l')

/-- Same class, at least as much support. -/
def SupLe (K K' : ClassTally) : Prop :=
  K'.k = K.k ∧ K'.neff = K.neff ∧ K'.human = K.human ∧ K.sup ≤ K'.sup

theorem seats_mono {K K' : ClassTally} (h : SupLe K K') : seats K ≤ seats K' := by
  obtain ⟨hk, hne, _, hs⟩ := h
  unfold seats; rw [hk, hne]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hs)

theorem quorumSum_mono (t : Tier) (S n : Nat) {cs cs' : List ClassTally}
    (h : Pointwise SupLe cs cs') : quorumSum t S n cs ≤ quorumSum t S n cs' := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hK _ ih =>
    simp only [quorumSum]
    exact Nat.add_le_add (capAt_mono (Nat.mul_le_mul_left _ (seats_mono hK))) ih

theorem humanSeats_mono {cs cs' : List ClassTally} (h : Pointwise SupLe cs cs') :
    humanSeats cs ≤ humanSeats cs' := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons K K' _ _ hK _ ih =>
    simp only [humanSeats]
    rw [hK.2.2.1]
    split
    · exact Nat.add_le_add (seats_mono hK) ih
    · exact Nat.add_le_add (Nat.le_refl _) ih

/-- **Monotone in support.** More support never turns a passing gate into a failing one. -/
theorem gate_mono_support {tier : Option Tier} {S : Nat} {valid : Bool} {n : Nat}
    {impact : List Ballot} {cs cs' : List ClassTally} (h : Pointwise SupLe cs cs')
    (hg : gate tier S valid n impact cs = true) : gate tier S valid n impact cs' = true := by
  cases tier with
  | none => exact hg
  | some t =>
    simp only [gate, Bool.and_eq_true, quorumMet, humanMet, decide_eq_true_eq] at hg ⊢
    obtain ⟨⟨⟨⟨hv, hn⟩, hi⟩, hq⟩, hh⟩ := hg
    exact ⟨⟨⟨⟨hv, hn⟩, hi⟩, Nat.le_trans hq (quorumSum_mono t S n h)⟩,
      Nat.le_trans hh (Nat.mul_le_mul_left _ (humanSeats_mono h))⟩

/-! ## Honest capped seat support

Any class with more than one seated member can hold both honest and adversarial supporters. Floor is
superadditive, so the honest and adversarial shares of `⌊sup · n_eff / k⌋` need a stated rounding.
The adversary's share is rounded **up** and the honest share down. The split is sound, not exact:
the two shares cover `seats_K`, overcounting by at most one unit per mixed class, `⌊(h + a)·e / k⌋ ≤
⌊h·e / k⌋ + ⌈a·e / k⌉`. The split exists only in the proof; the algorithm never computes it. -/

/-- A class tally with its supporters split into honest and adversarial. -/
structure SplitTally where
  k : Nat
  neff : Nat
  hsup : Nat
  asup : Nat
  human : Bool
deriving Repr, DecidableEq

/-- The tally the gate sees. -/
def SplitTally.tally (K : SplitTally) : ClassTally := ⟨K.k, K.neff, K.hsup + K.asup, K.human⟩

/-- The honest supporters' tally. -/
def SplitTally.honest (K : SplitTally) : ClassTally := ⟨K.k, K.neff, K.hsup, K.human⟩

/-- Adversarial seats, rounded up: `⌈asup · n_eff / k⌉` (0 when `k = 0`). -/
def SplitTally.advSeats (K : SplitTally) : Nat := (K.asup * K.neff + K.k - 1) / K.k

/-- The adversary's capped contribution, in cross-multiplied units. -/
def advCapSeat (t : Tier) (S n : Nat) (K : SplitTally) : Nat :=
  capAt (classCap t S n) (t.cd * t.qd * K.advSeats)

def advSum (t : Tier) (S n : Nat) : List SplitTally → Nat
  | [] => 0
  | K :: l => advCapSeat t S n K + advSum t S n l

/-- `⌊(u + v)/k⌋ ≤ ⌊u/k⌋ + ⌈v/k⌉`. -/
theorem div_add_le_div_add_ceil (u v k : Nat) : (u + v) / k ≤ u / k + (v + k - 1) / k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.div_zero]; exact Nat.le_refl _
  · have hu : u = u % k + k * (u / k) := (Nat.mod_add_div u k).symm
    have e : u + v = (u % k + v) + k * (u / k) := by omega
    rw [e, Nat.add_mul_div_left _ _ hk, Nat.add_comm (u / k)]
    exact Nat.add_le_add_right (Nat.div_le_div_right (by have := Nat.mod_lt u hk; omega)) _

theorem seats_split (K : SplitTally) : seats K.tally ≤ seats K.honest + K.advSeats := by
  unfold seats SplitTally.tally SplitTally.honest SplitTally.advSeats
  simp only
  rw [Nat.add_mul]
  exact div_add_le_div_add_ceil _ _ _

theorem capSeat_split (t : Tier) (S n : Nat) (K : SplitTally) :
    capSeat t S n K.tally ≤ capSeat t S n K.honest + advCapSeat t S n K := by
  unfold capSeat advCapSeat
  apply capAt_subadd
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (seats_split K)

/-- The capped quorum sum splits into honest capped support plus the adversary's capped
seats (rounded up). -/
theorem quorumSum_split (t : Tier) (S n : Nat) (cs : List SplitTally) :
    quorumSum t S n (cs.map SplitTally.tally) ≤
      quorumSum t S n (cs.map SplitTally.honest) + advSum t S n cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons K l ih =>
    simp only [List.map_cons, quorumSum, advSum]
    have := capSeat_split t S n K
    omega

def asupSum : List SplitTally → Nat
  | [] => 0
  | K :: l => K.asup + asupSum l

/-- With `n_eff ≤ k·S`, a class's adversarial seats (rounded up) are at most its adversarial
head count, on scale S. -/
theorem advSeats_le (K : SplitTally) {S : Nat} (h : K.k = 0 ∨ K.neff ≤ K.k * S) :
    K.advSeats ≤ K.asup * S := by
  unfold SplitTally.advSeats
  rcases Nat.eq_zero_or_pos K.k with h0 | hk
  · rw [h0, Nat.div_zero]; exact Nat.zero_le _
  · have h : K.neff ≤ K.k * S := h.resolve_left (by omega)
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr ?_)
    have h1 : K.asup * K.neff ≤ K.asup * (K.k * S) := Nat.mul_le_mul_left _ h
    have h2 : K.asup * (K.k * S) = K.asup * S * K.k := by
      rw [Nat.mul_comm K.k S, Nat.mul_assoc]
    rw [Nat.succ_mul]
    omega

theorem advSum_le (t : Tier) (S n : Nat) {cs : List SplitTally}
    (h : ∀ K ∈ cs, K.k = 0 ∨ K.neff ≤ K.k * S) : advSum t S n cs ≤ t.cd * t.qd * S * asupSum cs :=
        by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons K l ih =>
    simp only [advSum, asupSum, Nat.mul_add]
    have hK := advSeats_le K (h K (List.mem_cons_self ..))
    have h1 : advCapSeat t S n K ≤ t.cd * t.qd * S * K.asup := by
      unfold advCapSeat
      refine Nat.le_trans (capAt_le_self _ _) ?_
      rw [Nat.mul_assoc (t.cd * t.qd), Nat.mul_comm S]
      exact Nat.mul_le_mul_left _ hK
    have := ih (fun K' hK' => h K' (List.mem_cons_of_mem _ hK'))
    omega

/-- **Honest support.** If the gate passes and the adversary's capped seats are at most `f·n_panel`
(`f = fn/fd`, cross-multiplied: `fd · adv ≤ fn · (cd·qd·n·S)`), then honest capped seat support
is at least `(q − f)·n_panel`, stated without subtraction:
`fd · honest + fn·(cd·qd·n·S) ≥ fd · (cd·qn·n·S)`, i.e. `honest + f·n ≥ q·n`. -/
theorem gate_honest_support {t : Tier} {S : Nat} {valid : Bool} {n : Nat}
    {impact : List Ballot} {cs : List SplitTally} {fn fd : Nat}
    (hg : gate (some t) S valid n impact (cs.map SplitTally.tally) = true)
    (hadv : fd * advSum t S n cs ≤ fn * (t.cd * t.qd * n * S)) :
    fd * quorumReq t S n ≤
      fd * quorumSum t S n (cs.map SplitTally.honest) + fn * (t.cd * t.qd * n * S) := by
  have hq := Nat.le_trans (gate_quorum hg) (quorumSum_split t S n cs)
  have := Nat.mul_le_mul_left fd hq
  rw [Nat.mul_add] at this
  omega

/-- **Honest support (head count).** The same conclusion from a count of adversarial supporters, as
a panel-tail bound provides: if at most `f·n_panel` supporters are adversarial and every class has
`n_eff ≤ k·S` (a class with no seat is exempt: it has no seats to cap), honest capped support +
`f·n` ≥ `q·n`. -/
theorem gate_honest_support_count {t : Tier} {S : Nat} {valid : Bool} {n : Nat}
    {impact : List Ballot} {cs : List SplitTally} {fn fd : Nat}
    (hg : gate (some t) S valid n impact (cs.map SplitTally.tally) = true)
    (hneff : ∀ K ∈ cs, K.k = 0 ∨ K.neff ≤ K.k * S) (hcount : fd * asupSum cs ≤ fn * n) :
    fd * quorumReq t S n ≤
      fd * quorumSum t S n (cs.map SplitTally.honest) + fn * (t.cd * t.qd * n * S) := by
  refine gate_honest_support hg ?_
  have h1 := Nat.mul_le_mul_left fd (advSum_le t S n (cs := cs) hneff)
  have h2 := Nat.mul_le_mul_left (t.cd * t.qd * S) hcount
  have e1 : fd * (t.cd * t.qd * S * asupSum cs) = t.cd * t.qd * S * (fd * asupSum cs) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : t.cd * t.qd * S * (fn * n) = fn * (t.cd * t.qd * n * S) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  omega

/-- **Honest support, corollary.** With `f < q`, a passing gate has positive honest capped support.
-/
theorem gate_some_honest_support {t : Tier} {S : Nat} {valid : Bool} {n : Nat}
    {impact : List Ballot} {cs : List SplitTally} {fn fd : Nat}
    (hg : gate (some t) S valid n impact (cs.map SplitTally.tally) = true)
    (hadv : fd * advSum t S n cs ≤ fn * (t.cd * t.qd * n * S))
    (hfq : fn * t.qd < t.qn * fd) (hcd : 0 < t.cd) (hS : 0 < S) :
    0 < quorumSum t S n (cs.map SplitTally.honest) := by
  have hn : 0 < n := by
    simp only [gate, Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.1.1.1.2
  have hsup := gate_honest_support hg hadv
  -- fn·(cd·qd·n·S) < fd·(cd·qn·n·S), since fn·qd < qn·fd and cd·n·S > 0
  have hX : 0 < t.cd * n * S := Nat.mul_pos (Nat.mul_pos hcd hn) hS
  have hlt : fn * (t.cd * t.qd * n * S) < fd * quorumReq t S n := by
    have e1 : fn * (t.cd * t.qd * n * S) = (fn * t.qd) * (t.cd * n * S) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    have e2 : fd * quorumReq t S n = (t.qn * fd) * (t.cd * n * S) := by
      unfold quorumReq; simp only [Nat.mul_comm, Nat.mul_left_comm]
    rw [e1, e2]
    exact Nat.mul_lt_mul_of_pos_right hfq hX
  refine Nat.pos_of_ne_zero (fun h0 => ?_)
  rw [h0, Nat.mul_zero, Nat.zero_add] at hsup
  omega

end OpenEngine
