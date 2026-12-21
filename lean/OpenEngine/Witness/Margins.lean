import OpenEngine.Margins
import OpenEngine.Witness.Weaken
import OpenEngine.Witness.Gate

/-!
# Witnesses: ranking and gate margins

The `wit`s are non-degenerate: the adversary really displaces the session (rank margin) or
flips the gate (gate margin), and the bound is met with equality where the example allows it.
All numbers are illustrative: scores on a 0–100 scale (`S = 100`) for the session fixtures, a
0–10 scale (`S = 10`) for some priority fixtures, and the illustrative `exampleTier`
(q = 1/2, c = 1/4, h = 1/8, τ = 60, ρ = 1/4) and its variants.
-/

namespace OpenEngine.Witness
open OpenEngine

namespace Fx
/-- `S = 100`, no community-interest clip, no aging: only `Base` moves `P`. -/
def mpp : PrioParams := ⟨100, 0, 0, 0, 0⟩
/-- `S = 10`, `B_ci = 4`, `κ_ci = 2`, `γ = 1`, `A_max = 3`. -/
def mppM : PrioParams := ⟨10, 4, 2, 1, 3⟩
/-- Keys below 100 are honest. -/
def mhon (k : Nat) : Bool := decide (k < 100)
/-- Session `p`: one criterion (`α = S`), three honest ballots 50, 60, 70 and one adversarial ballot
0 (`f = 1/4`), with the honest-bound fractions at that share: `lo = 1/3`, `hi = 2/3`. The adversary
pulls the median from 60 to 50, the band's full width. -/
def sp : SessIn :=
  ⟨[⟨100, [⟨0, 1, 50⟩, ⟨1, 1, 60⟩, ⟨2, 1, 70⟩, ⟨100, 1, 0⟩], 1, 3, 2, 3⟩],
    0, 0, [], [], 0, 0, 0⟩
/-- Session `q`: one honest ballot 55. -/
def sq : SessIn := ⟨[⟨100, [⟨3, 1, 55⟩], 1, 2, 1, 2⟩], 0, 0, [], [], 0, 0, 1⟩
/-- `p` with an adversarial majority (two ballots 0 against one honest 60). -/
def spMaj : SessIn := ⟨[⟨100, [⟨0, 1, 60⟩, ⟨100, 1, 0⟩, ⟨101, 1, 0⟩], 1, 2, 1, 2⟩],
    0, 0, [], [], 0, 0, 0⟩
/-- `q` with one honest ballot 30. -/
def sq3 : SessIn := ⟨[⟨100, [⟨3, 1, 30⟩], 1, 2, 1, 2⟩], 0, 0, [], [], 0, 0, 1⟩
/-- No criteria; `p`'s honest features have a clip (5) that the actual ones lack. -/
def spFeat : SessIn := ⟨[], 0, 0, [], [⟨-100, 5, 3⟩], 0, 0, 0⟩
def sZero : SessIn := ⟨[], 0, 0, [], [], 0, 0, 1⟩
end Fx
open Fx

/-! ## Rank margin: the ranking core -/

/-- `p` falls behind `q` (actual 10 < 15) but is ahead honestly (20 > 15): displacement 1, and
`q` is near (`|15 − 20| ≤ 10 + 0`). -/
theorem rank_margin.wit :
    ndist (ahead 10 0 (actualKeys [⟨15, 15, 0, 1⟩])) (ahead 20 0 (honestKeys [⟨15, 15, 0, 1⟩])) ≤
      outCount ⟨10, 20, 10, 0⟩ [⟨15, 15, 0, 1⟩] :=
  rank_margin ⟨10, 20, 10, 0⟩ [⟨15, 15, 0, 1⟩] (by decide)

/-- `q` outside its margin (moved by 10 with `Δ_q = 0`, a captured panel) passes `p`: it
counts once, though it is far from `p` honestly. -/
theorem rank_margin.wit_out :
    ndist (ahead 20 0 (actualKeys [⟨25, 15, 0, 1⟩])) (ahead 20 0 (honestKeys [⟨25, 15, 0, 1⟩])) ≤
      outCount ⟨20, 20, 0, 0⟩ [⟨25, 15, 0, 1⟩] :=
  rank_margin ⟨20, 20, 0, 0⟩ [⟨25, 15, 0, 1⟩] (by decide)

example :
    ndist (ahead 20 0 (actualKeys [⟨25, 15, 0, 1⟩])) (ahead 20 0 (honestKeys [⟨25, 15, 0, 1⟩])) =
      1 ∧
    outCount ⟨20, 20, 0, 0⟩ [⟨25, 15, 0, 1⟩] = 1 ∧ nearCount ⟨20, 20, 0, 0⟩ [⟨25, 15, 0, 1⟩] = 0 :=
        by
  decide

/-- `p` moves by 10 with `Δ_p = 0`: displaced by one, nobody near. -/
theorem rank_margin.drop_hp : ¬ weaken% rank_margin hp := fun H => by
  have := H ⟨10, 20, 0, 0⟩ [⟨15, 15, 0, 1⟩]
  revert this; decide

theorem outCount_eq.wit : outCount ⟨10, 20, 10, 0⟩ [⟨15, 15, 0, 1⟩] =
    nearCount ⟨10, 20, 10, 0⟩ [⟨15, 15, 0, 1⟩] :=
  outCount_eq ⟨10, 20, 10, 0⟩ [⟨15, 15, 0, 1⟩] (by decide)

/-- `q` outside its margin and far: it counts in `outCount`, not in `nearCount`. -/
theorem outCount_eq.drop_hq : ¬ weaken% outCount_eq hq := fun H => by
  have := H ⟨20, 20, 0, 0⟩ [⟨25, 15, 0, 1⟩]
  revert this; decide

/-! ## Rank margin: the margin `Δ_s` -/

/-- Tight: one criterion (`α = 60`, `S = 100`) whose median moves from 1 to 2 inside the
band `[1, 2]` moves `Base` from 0 to 1, and `Δ_s = ⌊60·1/100⌋ + 1 = 1`. -/
theorem priority_margin.wit :
    idist (priority mpp (base mpp.S ([⟨60, 2, 1, 1, 2⟩].map CritBand.actual)) 0 [] 0)
        (priority mpp (base mpp.S ([⟨60, 2, 1, 1, 2⟩].map CritBand.honest)) 0 [] 0) ≤
      marginP mpp.S [⟨60, 2, 1, 1, 2⟩] 0 [] mpp.Amax :=
  priority_margin mpp [⟨60, 2, 1, 1, 2⟩] (by decide) (by decide) 0 0
    [] [] (by decide) 0 0

example : idist (priority mpp (base mpp.S ([⟨60, 2, 1, 1, 2⟩].map CritBand.actual)) 0 [] 0)
    (priority mpp (base mpp.S ([⟨60, 2, 1, 1, 2⟩].map CritBand.honest)) 0 [] 0) = 1 := by decide

/-- Two criteria with illustrative weights 3 and 7 on a 0–10 scale: the first one's panel
median 6 and honest median 5 in the band `[4, 7]`, the other fixed; the vote swing uses the whole
clip. Distance 8, margin 12. -/
theorem priority_margin.wit_multi :
    idist (priority mppM (base mppM.S ([⟨3, 6, 5, 4, 7⟩, ⟨7, 8, 8, 8, 8⟩].map CritBand.actual)) 3
        [] 5)
      (priority mppM (base mppM.S ([⟨3, 6, 5, 4, 7⟩, ⟨7, 8, 8, 8, 8⟩].map CritBand.honest)) (-3)
        [] 5) ≤
      marginP mppM.S [⟨3, 6, 5, 4, 7⟩, ⟨7, 8, 8, 8, 8⟩] mppM.Bci [] mppM.Amax :=
  priority_margin mppM [⟨3, 6, 5, 4, 7⟩, ⟨7, 8, 8, 8, 8⟩] (by decide) (by decide) 3 (-3) [] []
    (by decide) 5 5

example :
    idist (priority mppM (base mppM.S ([⟨3, 6, 5, 4, 7⟩, ⟨7, 8, 8, 8, 8⟩].map CritBand.actual))
      3 [] 5)
    (priority mppM (base mppM.S ([⟨3, 6, 5, 4, 7⟩, ⟨7, 8, 8, 8, 8⟩].map CritBand.honest)) (-3) [] 5)
    = 8 ∧ marginP mppM.S [⟨3, 6, 5, 4, 7⟩, ⟨7, 8, 8, 8, 8⟩] mppM.Bci [] mppM.Amax = 12 := by
  decide

/-- **Aging.** Actual age 0 against honest age 5 (`S = 10`, `γ = 1`, `A_max = 3`): `P = 0`
against `P_H = 3`, within `Δ_s = 1 + A_max = 4` (`agingGap_false` shows the margin fails without
`A_max`). -/
theorem priority_margin.wit_aging :
    idist (priority ⟨10, 0, 2, 1, 3⟩ (base 10 (([] : List CritBand).map CritBand.actual))
        0 [] 0)
      (priority ⟨10, 0, 2, 1, 3⟩ (base 10 (([] : List CritBand).map CritBand.honest))
        0 [] 5) ≤
      marginP 10 [] 0 [] 3 :=
  priority_margin ⟨10, 0, 2, 1, 3⟩ [] (by decide) (by decide)
    0 0 [] [] rfl 0 5

/-- A feature of bound 5 whose actual and honest values differ (3 against −3, `sumB`
equal): the margin's feature term is in play. -/
theorem priority_margin.wit_feats :
    type_of% (priority_margin mpp [⟨60, 2, 1, 1, 2⟩] (by decide)
      (by decide) 0 0 [⟨100, 5, 3⟩] [⟨100, 5, -3⟩] rfl 0 0) :=
  priority_margin mpp [⟨60, 2, 1, 1, 2⟩] (by decide) (by decide) 0 0
    [⟨100, 5, 3⟩] [⟨100, 5, -3⟩] rfl 0 0

/-- A panel median far outside its band. -/
theorem priority_margin.drop_hM : ¬ weaken% priority_margin hM := by
  intro h
  have := h mpp [⟨100, 1000, 0, 0, 0⟩] (by decide) 0 0 [] []
    (by decide) 0 0
  revert this; decide

/-- An honest median far outside its band. -/
theorem priority_margin.drop_hMH : ¬ weaken% priority_margin hMH := by
  intro h
  have := h mpp [⟨100, 0, 1000, 0, 0⟩] (by decide) 0 0 [] []
    (by decide) 0 0
  revert this; decide

/-- An honest feature value under a clip (5) the actual features don't have. -/
theorem priority_margin.drop_hF : ¬ weaken% priority_margin hF := by
  intro h
  have := h mpp [] (by decide) (by decide) 0 0 []
    [⟨-100, 5, 3⟩] 0 0
  revert this; decide

/-- **Counterexample (per-criterion flooring).** Flooring each criterion's term separately
undercounts: with illustrative weights 3 and 7 on a 0–10 scale, medians that move by 3 and 1
units (within bands of width 3 and 1) move `Base` by 2, but `Σ_c ⌊α_c·band_c/S⌋ + 1 = 1`. -/
theorem perCritFloor_false :
    ¬ idist (base 10 [(3, 2), (7, 2)]) (base 10 [(3, -1), (7, 1)]) ≤
      (3 * 3 / 10 + 7 * 1 / 10 : Int) + 1 := by
  decide

/-- **Counterexample (omitting `A_max`).** Without an aging term (the margin's `A_max` argument
0), a session with actual age 0 where its honest twin has age 5 (`S = 10`, `γ = 1`,
`A_max = 3`): `P = 0` against `P_H = 3`, with `Δ_s = 1`. With `A_max` in `Δ_s` the case is within
the margin (`priority_margin.wit_aging`). -/
theorem agingGap_false :
    ¬ idist (priority ⟨10, 0, 2, 1, 3⟩ 0 0 [] 0) (priority ⟨10, 0, 2, 1, 3⟩ 0 0 [] 5) ≤
      marginP 10 [] 0 [] 0 := by
  decide

/-! ## Rank margin end to end -/

/-- The adversary pulls `p`'s median from 60 to 50 (the band's full width), so `q` (55)
passes it: displacement 1, and `q` is near (`|55 − 60| ≤ Δ_p + Δ_q = 11 + 1`). -/
theorem rank_margin_ballots.wit :
    ndist (ahead (sp.P mpp mhon) sp.tb (actualKeys ([sq].map (SessIn.ranked mpp mhon))))
        (ahead (sp.PH mpp mhon) sp.tb (honestKeys ([sq].map (SessIn.ranked mpp mhon)))) ≤
      outCount (sp.ranked mpp mhon) ([sq].map (SessIn.ranked mpp mhon)) :=
  rank_margin_ballots mpp mhon sp [sq] (by decide) (by decide)

/-- The displacement is real: `p` is behind `q` in the actual order and ahead in the honest
one. -/
example : ahead (sp.P mpp mhon) sp.tb (actualKeys ([sq].map (SessIn.ranked mpp mhon))) = 1 ∧
    ahead (sp.PH mpp mhon) sp.tb (honestKeys ([sq].map (SessIn.ranked mpp mhon))) = 0 := by
  decide

/-- An adversarial majority on `p`'s only criterion (the honest bounds fail). -/
theorem rank_margin_ballots.drop_hHB : ¬ weaken% rank_margin_ballots hHB := fun H => by
  have := H mpp mhon spMaj [sq3] (by decide)
  revert this; decide

/-- An honest feature value under a clip the actual features don't have. -/
theorem rank_margin_ballots.drop_hF : ¬ weaken% rank_margin_ballots hF := fun H => by
  have := H mpp mhon spFeat [sZero] (by decide)
  revert this; decide

theorem SessIn.within.wit :
    idist (sp.ranked mpp mhon).P (sp.ranked mpp mhon).PH ≤ (sp.ranked mpp mhon).Δ :=
  SessIn.within mpp mhon sp (by decide) (by decide)

theorem SessIn.within.drop_hHB : ¬ weaken% SessIn.within hHB := fun H => by
  have := H mpp mhon spMaj (by decide)
  revert this; decide

theorem SessIn.within.drop_hF : ¬ weaken% SessIn.within hF := fun H => by
  have := H mpp mhon spFeat (by decide)
  revert this; decide

/-! ## The margin lemmas: witnesses and every hypothesis classified -/

namespace Fx
/-- Session `p`'s impact ballots: honest 50, 60, 70, adversarial 0 (`f = 1/4`). -/
def bP4 : List Ballot := [⟨0, 1, 50⟩, ⟨1, 1, 60⟩, ⟨2, 1, 70⟩, ⟨100, 1, 0⟩]
/-- Two honest ballots at 60, two adversarial at 0 (`f = 1/2`). -/
def bHalf4 : List Ballot := [⟨0, 1, 60⟩, ⟨1, 1, 60⟩, ⟨100, 1, 0⟩, ⟨101, 1, 0⟩]
/-- Three honest ballots 10, 20, 30. -/
def bHon3 : List Ballot := [⟨0, 1, 10⟩, ⟨1, 1, 20⟩, ⟨2, 1, 30⟩]
def critP : CritIn := ⟨100, bP4, 1, 3, 2, 3⟩
def critMaj : CritIn := ⟨100, [⟨0, 1, 60⟩, ⟨100, 1, 0⟩, ⟨101, 1, 0⟩], 1, 2, 1, 2⟩
def cbs : List CritBand := [⟨3, 6, 5, 4, 7⟩, ⟨7, 8, 8, 8, 8⟩]
end Fx

/-! ### Rank-margin lemmas -/

/-- `p` and `q` for `ahead_one`. -/
def pR : Ranked := ⟨10, 20, 10, 0⟩
def qR : Ranked := ⟨15, 15, 0, 1⟩

theorem ahead_one.wit :
    ahead pR.P pR.tb [(qR.P, qR.tb)] ≤
        ahead pR.PH pR.tb [(qR.PH, qR.tb)] + (if idist qR.PH pR.PH ≤ pR.Δ + qR.Δ then 1 else 0) ∧
    ahead pR.PH pR.tb [(qR.PH, qR.tb)] ≤
        ahead pR.P pR.tb [(qR.P, qR.tb)] + (if idist qR.PH pR.PH ≤ pR.Δ + qR.Δ then 1 else 0) :=
  ahead_one pR qR (by decide) (by decide)

theorem ahead_one.drop_hp : ¬ weaken% ahead_one hp := fun H => by
  have := H ⟨10, 20, 0, 0⟩ ⟨15, 15, 0, 1⟩ (by decide)
  revert this; decide

theorem ahead_one.drop_hq : ¬ weaken% ahead_one hq := fun H => by
  have := H ⟨20, 20, 0, 0⟩ ⟨25, 15, 0, 1⟩ (by decide)
  revert this; decide

/-- `S = 10`, `x = 20`, `y = 9`, `x − y = D = 11`: the floors differ by `2 = ⌊D/S⌋ + 1`, with
equality. -/
theorem ediv_sub_ediv_le.wit :
    (20 : Int) / ((10 : Nat) : Int) - (9 : Int) / ((10 : Nat) : Int) ≤
      (11 : Int) / ((10 : Nat) : Int) + 1 :=
  ediv_sub_ediv_le 10 (x := 20) (y := 9) (D := 11) (by decide)

theorem ediv_sub_ediv_le.drop_h : ¬ weaken% ediv_sub_ediv_le h := fun H => by
  have := H 1 (x := 10) (y := 0) (D := 0)
  revert this; decide

theorem baseSum_diff.wit :
    baseSum (cbs.map CritBand.actual) - baseSum (cbs.map CritBand.honest) ≤
        baseSum (cbs.map CritBand.width) ∧
      baseSum (cbs.map CritBand.honest) - baseSum (cbs.map CritBand.actual) ≤
        baseSum (cbs.map CritBand.width) :=
  baseSum_diff cbs (by decide) (by decide)

theorem baseSum_diff.drop_hM : ¬ weaken% baseSum_diff hM := fun H => by
  have := H [⟨1, 10, 0, 0, 0⟩] (by decide)
  revert this; decide

theorem baseSum_diff.drop_hMH : ¬ weaken% baseSum_diff hMH := fun H => by
  have := H [⟨1, 0, 10, 0, 0⟩] (by decide)
  revert this; decide

theorem ne_nil_of_W_pos.wit : [(⟨0, 1, 10⟩ : Ballot)] ≠ [] :=
  ne_nil_of_W_pos (l := [⟨0, 1, 10⟩]) (by decide)

theorem ne_nil_of_W_pos.drop_h : ¬ weaken% ne_nil_of_W_pos h := fun H => by
  have := H (l := [])
  revert this; decide

/-- `f = 1/4`, `lo = 1/3`: the honest bounds' lower condition met with equality. -/
theorem lower_frac.wit : 2 * (1 * W (H mhon bP4)) ≤ 3 * W (H mhon bP4) :=
  lower_frac mhon bP4 (ln := 1) (ld := 3) (by decide)

theorem lower_frac.drop_hfl : ¬ weaken% lower_frac hfl := fun H => by
  have := H mhon [⟨0, 1, 10⟩] (ln := 1) (ld := 1)
  revert this; decide

/-- The adversary's 0 pulls the median from 60 to 50, the bottom of the band `[50, 60]`. -/
theorem med_band.wit : ((50 : Int) ≤ 50 ∧ (50 : Int) ≤ 60) ∧ ((50 : Int) ≤ 60 ∧ (60 : Int) ≤ 60) :=
  med_band mhon bP4 (ln := 1) (ld := 3) (hn := 2) (hd := 3) (M := 50) (MH := 60) (lo := 50)
    (hi := 60) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

theorem med_band.drop_hm : ¬ weaken% med_band hm := fun H => by
  have := H mhon bP4 (ln := 1) (ld := 3) (hn := 2) (hd := 3) (M := 1000) (MH := 60) (lo := 50)
    (hi := 60) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem med_band.drop_hmh : ¬ weaken% med_band hmh := fun H => by
  have := H mhon bP4 (ln := 1) (ld := 3) (hn := 2) (hd := 3) (M := 50) (MH := 1000) (lo := 50)
    (hi := 60) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem med_band.drop_hlo : ¬ weaken% med_band hlo := fun H => by
  have := H mhon bP4 (ln := 1) (ld := 3) (hn := 2) (hd := 3) (M := 50) (MH := 60) (lo := 1000)
    (hi := 60) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem med_band.drop_hhi : ¬ weaken% med_band hhi := fun H => by
  have := H mhon bP4 (ln := 1) (ld := 3) (hn := 2) (hd := 3) (M := 50) (MH := 60) (lo := 50)
    (hi := -1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-- `hpos` is the strictness of `f < 1/2`: at `f = 1/2` exactly, `lo = 0/1` meets the lower
condition with equality (`4 ≤ 4`), and the median falls to 0, under the band `[60, 60]`. -/
theorem med_band.drop_hpos : ¬ weaken% med_band hpos := fun H => by
  have := H mhon bHalf4 (ln := 0) (ld := 1) (hn := 1) (hd := 1) (M := 0) (MH := 60) (lo := 60)
    (hi := 60) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-- `f = 1/2`: the median falls to 0, under the band. -/
theorem med_band.drop_hfl : ¬ weaken% med_band hfl := fun H => by
  have := H mhon bHalf4 (ln := 1) (ld := 2) (hn := 1) (hd := 1) (M := 0) (MH := 60) (lo := 60)
    (hi := 60) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-- `hi = 0/0` is the honest minimum, under the median. -/
theorem med_band.drop_hhd : ¬ weaken% med_band hhd := fun H => by
  have := H mhon bHon3 (ln := 1) (ld := 2) (hn := 0) (hd := 0) (M := 20) (MH := 20) (lo := 20)
    (hi := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-- `hi = 1/3`, under `1/(2(1 − f)) = 1/2`. -/
theorem med_band.drop_hfh : ¬ weaken% med_band hfh := fun H => by
  have := H mhon bHon3 (ln := 1) (ld := 2) (hn := 1) (hd := 3) (M := 20) (MH := 20) (lo := 20)
    (hi := 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem eq_some_qv.wit : some (5 : Int) = some (qv (some 5)) := eq_some_qv (o := some 5) rfl

theorem eq_some_qv.drop_h : ¬ weaken% eq_some_qv h := fun H => by
  have := H (o := none)
  revert this; decide

theorem CritIn.band_ok.wit :
    ((critP.band mhon).lo ≤ (critP.band mhon).M ∧
        (critP.band mhon).M ≤ (critP.band mhon).hi) ∧
      ((critP.band mhon).lo ≤ (critP.band mhon).MH ∧
        (critP.band mhon).MH ≤ (critP.band mhon).hi) :=
  CritIn.band_ok mhon critP (by decide)

/-- An adversarial majority: the median 0 is under the band `[60, 60]`. -/
theorem CritIn.band_ok.drop_h : ¬ weaken% CritIn.band_ok h := fun H => by
  have := H mhon critMaj
  revert this; decide

/-! ## Gate margin -/

namespace Fx
/-- Eight honest impact ballots (keys 0–7) and two adversarial ones at 100 (`f = 1/5`). -/
def impW : List Ballot :=
  [⟨0, 1, 30⟩, ⟨1, 1, 50⟩, ⟨2, 1, 65⟩, ⟨3, 1, 70⟩, ⟨4, 1, 70⟩, ⟨5, 1, 70⟩, ⟨6, 1, 70⟩,
    ⟨7, 1, 70⟩, ⟨100, 1, 100⟩, ⟨101, 1, 100⟩]
/-- Six honest ballots at 70 and two adversarial at 0: `f = ρ = 1/4` exactly. -/
def impEq : List Ballot :=
  [⟨0, 1, 70⟩, ⟨1, 1, 70⟩, ⟨2, 1, 70⟩, ⟨3, 1, 70⟩, ⟨4, 1, 70⟩, ⟨5, 1, 70⟩, ⟨100, 1, 0⟩,
    ⟨101, 1, 0⟩]
/-- One honest ballot at 70 against two adversarial ones at 0 (`f = 2/3`). -/
def impMaj : List Ballot := [⟨0, 1, 70⟩, ⟨100, 1, 0⟩, ⟨101, 1, 0⟩]
/-- One honest ballot at 70 against four adversarial ones at 0 (`f = 4/5 > 1 − ρ`). -/
def impMaj4 : List Ballot := [⟨0, 1, 70⟩, ⟨100, 1, 0⟩, ⟨101, 1, 0⟩, ⟨102, 1, 0⟩, ⟨103, 1, 0⟩]
/-- One honest ballot at 61, one adversarial at 0. -/
def impLo : List Ballot := [⟨0, 1, 61⟩, ⟨100, 1, 0⟩]
/-- Two honest ballots at 40, eight adversarial at 100 (`f = 4/5`). -/
def impHi : List Ballot :=
  [⟨0, 1, 40⟩, ⟨1, 1, 40⟩, ⟨100, 1, 100⟩, ⟨101, 1, 100⟩, ⟨102, 1, 100⟩,
    ⟨103, 1, 100⟩, ⟨104, 1, 100⟩, ⟨105, 1, 100⟩, ⟨106, 1, 100⟩, ⟨107, 1, 100⟩]
/-- The illustrative tier with `ρ = 0/0`. -/
def tierρ0 : Tier := { exampleTier with ρn := 0, ρd := 0 }
/-- The illustrative tier with `ρ = 1/1`. -/
def tierρ1 : Tier := { exampleTier with ρn := 1, ρd := 1 }
/-- The illustrative tier with `ρ = 9/10 > 1/2`. -/
def tierρ9 : Tier := { exampleTier with ρn := 9, ρd := 10 }
/-- The illustrative tier with `c = 0/0`: not well formed; the quorum requirement is 0. -/
def tierNoCd : Tier := { exampleTier with cn := 0, cd := 0 }
/-- The illustrative tier with `h = 1/2`: well formed, but `h ≤ q − N·c` fails at `N = 1`. -/
def tierH : Tier := { exampleTier with hn := 1, hd := 2 }
/-- The illustrative tier with `c = 1/8`: then `h = 1/8 ≤ q − 2·c = 1/4` (and `≤ q − 3·c`). -/
def tier2NH : Tier := { exampleTier with cn := 1, cd := 8 }
/-- A fully supporting, honest non-human class of two seats. -/
def full2 : SplitTally := scls 2 2 0 false
/-- Human classes of 1, 2, 2 and 1 seats (the first `h` seats honest supporters, the next `a`
adversarial ones) and `full2`: one non-human class. -/
def csA (h a : Nat) : List SplitTally :=
  [scls 1 (seatsIn 0 1 h) (advIn 0 1 h a) true, scls 2 (seatsIn 1 2 h) (advIn 1 2 h a) true,
    scls 2 (seatsIn 3 2 h) (advIn 3 2 h a) true, scls 1 (seatsIn 5 1 h) (advIn 5 1 h a) true, full2]
/-- Two fully supporting non-human classes, of 2 and 3 seats. -/
def csNN : List SplitTally := [full2, scls 3 3 0 false]
/-- `csNN` and one adversarial supporter in a single-seat human class. -/
def csNNadv : List SplitTally := csNN ++ [scls 1 0 1 true]
end Fx

/-! ### `impact_band`, `impact_flip` -/

theorem impact_band.wit :
    (qH mhon 1 16 impW ≤ qv (quantile exampleTier.ρn exampleTier.ρd (counted impW)) ∧
      qv (quantile exampleTier.ρn exampleTier.ρd (counted impW)) ≤ qH mhon 5 16 impW) ∧
    (qH mhon 1 16 impW ≤ qH mhon exampleTier.ρn exampleTier.ρd impW ∧
      qH mhon exampleTier.ρn exampleTier.ρd impW ≤ qH mhon 5 16 impW) :=
  impact_band exampleTier mhon impW (ln := 1) (ld := 16) (hn := 5) (hd :=
      16) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- `ρ = 0/0` leaves the fractions unconstrained: the band `[61, 61]` misses the panel's
floor 0. -/
theorem impact_band.drop_hρd : ¬ weaken% impact_band hρd := fun H => by
  have := H tierρ0 mhon impLo (ln := 1) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- `hpos` is the strictness of `f < ρ`: at `f = ρ` exactly, `lo = 0/1` meets the lower condition
with equality, and the panel's floor 0 is under the band `[70, 70]`. -/
theorem impact_band.drop_hpos : ¬ weaken% impact_band hpos := fun H => by
  have := H exampleTier mhon impEq (ln := 0) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

theorem impact_band.drop_hfl : ¬ weaken% impact_band hfl := fun H => by
  have := H exampleTier mhon impMaj (ln := 1) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- `hi = 0/0` is the honest minimum, under the panel's floor. -/
theorem impact_band.drop_hhd : ¬ weaken% impact_band hhd := fun H => by
  have := H exampleTier mhon impW (ln := 1) (ld := 16) (hn := 0) (hd := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- `hi = 2/1`: the band's top doesn't exist and `qH` reads `qv`'s default 0. `hhn` is needed
only for the top to exist. -/
theorem impact_band.drop_hhn : ¬ weaken% impact_band hhn := fun H => by
  have := H exampleTier mhon impW (ln := 1) (ld := 16) (hn := 2) (hd := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- `hi = 1/16`, under `ρ/(1 − f) = 5/16`. -/
theorem impact_band.drop_hfh : ¬ weaken% impact_band hfh := fun H => by
  have := H exampleTier mhon impW (ln := 1) (ld := 16) (hn := 1) (hd := 16) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- The adversary lifts the floor from 50 to 65 across `τ = 60`, and
`Q_H(1/16) = 30 < 60 ≤ 65 = Q_H(5/16)`. -/
theorem impact_flip.wit : qH mhon 1 16 impW < exampleTier.τ ∧ exampleTier.τ ≤ qH mhon 5 16 impW :=
  impact_flip exampleTier mhon impW (ln := 1) (ld := 16) (hn := 5) (hd :=
      16) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem impact_flip.drop_hρd : ¬ weaken% impact_flip hρd := fun H => by
  have := H tierρ0 mhon impLo (ln := 1) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-- At `f = ρ` exactly (`lo = 0/1`) two adversarial zeros sink the floor; `τ` is outside the
band `[70, 70]`. -/
theorem impact_flip.drop_hpos : ¬ weaken% impact_flip hpos := fun H => by
  have := H exampleTier mhon impEq (ln := 0) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem impact_flip.drop_hfl : ¬ weaken% impact_flip hfl := fun H => by
  have := H exampleTier mhon impMaj (ln := 1) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem impact_flip.drop_hhd : ¬ weaken% impact_flip hhd := fun H => by
  have := H exampleTier mhon impW (ln := 1) (ld := 16) (hn := 0) (hd := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-- Wins on `qv`'s default: with `hi = 2/1` the band's top is absent and reads 0. -/
theorem impact_flip.drop_hhn : ¬ weaken% impact_flip hhn := fun H => by
  have := H exampleTier mhon impW (ln := 1) (ld := 16) (hn := 2) (hd := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem impact_flip.drop_hfh : ¬ weaken% impact_flip hfh := fun H => by
  have := H exampleTier mhon impW (ln := 1) (ld := 16) (hn := 1) (hd := 16) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem impact_flip.drop_h : ¬ weaken% impact_flip h := fun H => by
  have := H exampleTier mhon [⟨0, 1, 70⟩] (ln := 1) (ld := 4) (hn := 1) (hd := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-! ### `quorum_flip`, `human_flip` -/

/-- Three honest supporters miss the quorum (3 of 4 seats); the adversary's fourth meets it. -/
theorem quorum_flip.wit :
    quorumSum exampleTier S 8 ((split 3 1).map SplitTally.honest) < quorumReq exampleTier S 8 ∧
      quorumReq exampleTier S 8 ≤ quorumSum exampleTier S 8 ((split 3 1).map SplitTally.honest) +
        advSum exampleTier S 8 (split 3 1) :=
  quorum_flip exampleTier S 8 (split 3 1) (by decide)

theorem quorum_flip.drop_h : ¬ weaken% quorum_flip h := fun H => by
  have := H exampleTier S 8 (split 6 0)
  revert this; decide

/-- No honest supporter in a human class: the human classes miss `h·n = 1` seat; the adversary's
one meets it. (The gate itself fails on both sides here, on the quorum: `gate_margin.wit_human` is
a gate-level flip by the human term.) -/
theorem human_flip.wit :
    exampleTier.hd * humanSeats ((split 0 1).map SplitTally.honest) < exampleTier.hn * 8 * S ∧
      exampleTier.hn * 8 * S ≤ exampleTier.hd * (humanSeats ((split 0 1).map SplitTally.honest) +
        advHuman (split 0 1)) :=
  human_flip exampleTier S 8 (split 0 1) (by decide)

theorem human_flip.drop_h : ¬ weaken% human_flip h := fun H => by
  have := H exampleTier S 8 (split 6 0)
  revert this; decide

/-! ### `gate_margin` -/

/-- The illustrative gate with `f = 1/5` and the quantile fractions at that share
(`lo = 1/16 = (ρ − f)/(1 − f)`, `hi = 5/16 = ρ/(1 − f)`, both conditions met with equality). The
adversary's two high impact scores lift the floor from 50 to 65, across `τ = 60`: the gate passes,
the honest gate fails, and `Q_H(lo) = 30 < 60 ≤ 65 = Q_H(hi)`. Clause 1 is the operative one. -/
theorem gate_margin.wit :
    (qH mhon 1 16 impW < exampleTier.τ ∧ exampleTier.τ ≤ qH mhon 5 16 impW) ∨
    (quorumSum exampleTier S 8 ((split 6 0).map SplitTally.honest) < quorumReq exampleTier S 8 ∧
      quorumReq exampleTier S 8 ≤ quorumSum exampleTier S 8 ((split 6 0).map SplitTally.honest) +
        advSum exampleTier S 8 (split 6 0)) ∨
    (exampleTier.hd * humanSeats ((split 6 0).map SplitTally.honest) < exampleTier.hn * 8 * S ∧
      exampleTier.hn * 8 * S ≤ exampleTier.hd * (humanSeats ((split 6 0).map SplitTally.honest) +
        advHuman (split 6 0))) :=
  gate_margin (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impW (split 6 0)
    (ln := 1) (ld := 16) (hn := 5) (hd := 16) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Only clause 1 holds in `gate_margin.wit`, and the gate really flips. -/
example : gate (some exampleTier) S true 8 impW ((split 6 0).map SplitTally.tally) = true ∧
    gate (some exampleTier) S true 8 (H mhon impW) ((split 6 0).map SplitTally.honest) = false ∧
    ¬ (quorumSum exampleTier S 8 ((split 6 0).map SplitTally.honest) < quorumReq exampleTier S 8) ∧
    ¬ (exampleTier.hd * humanSeats ((split 6 0).map SplitTally.honest) < exampleTier.hn * 8 * S) :=
        by
  decide

/-- Clause 2 operative: an all-honest impact panel at 70, three honest supporters short of the
quorum, and the adversary's fourth supporter meets it. -/
theorem gate_margin.wit_quorum :
    (qH mhon 1 4 (impact 70) < exampleTier.τ ∧ exampleTier.τ ≤ qH mhon 1 4 (impact 70)) ∨
    (quorumSum exampleTier S 8 ((split 3 1).map SplitTally.honest) < quorumReq exampleTier S 8 ∧
      quorumReq exampleTier S 8 ≤ quorumSum exampleTier S 8 ((split 3 1).map SplitTally.honest) +
        advSum exampleTier S 8 (split 3 1)) ∨
    (exampleTier.hd * humanSeats ((split 3 1).map SplitTally.honest) < exampleTier.hn * 8 * S ∧
      exampleTier.hn * 8 * S ≤ exampleTier.hd * (humanSeats ((split 3 1).map SplitTally.honest) +
        advHuman (split 3 1))) :=
  gate_margin (t := exampleTier) (S := S) (valid := true) (n := 8) mhon (impact 70) (split 3 1)
    (ln := 1) (ld := 4) (hn := 1) (hd := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example : gate (some exampleTier) S true 8 (impact 70) ((split 3 1).map SplitTally.tally) = true ∧
    gate (some exampleTier) S true 8 (H mhon (impact 70)) ((split 3 1).map SplitTally.honest) =
        false ∧
    ¬ (qH mhon 1 4 (impact 70) < exampleTier.τ) ∧
    ¬ (exampleTier.hd * humanSeats ((split 3 1).map SplitTally.honest) < exampleTier.hn * 8 * S) :=
        by
  decide

/-- Clause 3 operative, at a well-formed tier with `h > q − N·c` for every `N ≥ 1`. At a tier with
`h ≤ q − N·c` and at most `N` non-human classes, clause 3 never fires alone
(`human_clause_subsumed`). Two honest supporters in human classes and a fully supporting
non-human class meet the quorum; the human term needs 4 seats, and the adversary's two
supporters bring the human classes to 4. -/
theorem gate_margin.wit_human :
    (qH mhon 1 4 (impact 70) < tierH.τ ∧ tierH.τ ≤ qH mhon 1 4 (impact 70)) ∨
    (quorumSum tierH S 8 ((csA 2 2).map SplitTally.honest) < quorumReq tierH S 8 ∧
      quorumReq tierH S 8 ≤ quorumSum tierH S 8 ((csA 2 2).map SplitTally.honest) +
        advSum tierH S 8 (csA 2 2)) ∨
    (tierH.hd * humanSeats ((csA 2 2).map SplitTally.honest) < tierH.hn * 8 * S ∧
      tierH.hn * 8 * S ≤ tierH.hd * (humanSeats ((csA 2 2).map SplitTally.honest) +
        advHuman (csA 2 2))) :=
  gate_margin (t := tierH) (S := S) (valid := true) (n := 8) mhon (impact 70) (csA 2 2)
    (ln := 1) (ld := 4) (hn := 1) (hd := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

example : tierH.WF ∧ ¬ tierH.HumanSub 1 ∧
    gate (some tierH) S true 8 (impact 70) ((csA 2 2).map SplitTally.tally) = true ∧
    gate (some tierH) S true 8 (H mhon (impact 70)) ((csA 2 2).map SplitTally.honest) = false ∧
    ¬ (qH mhon 1 4 (impact 70) < tierH.τ) ∧
    ¬ (quorumSum tierH S 8 ((csA 2 2).map SplitTally.honest) < quorumReq tierH S 8) := by
  decide

theorem gate_margin.drop_hρd : ¬ weaken% gate_margin hρd := fun H => by
  have := H (t := tierρ0) (S := S) (valid := true) (n := 8) mhon impLo (split 6 0)
    (ln := 1) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- `hpos` is the strictness of `f < ρ`: at `f = ρ = 1/4` exactly (`lo = 0/1`, the lower
condition met with equality) two adversarial zeros flip the gate, and `τ` is outside the band
`[70, 70]`. -/
theorem gate_margin.drop_hpos : ¬ weaken% gate_margin hpos := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impEq (split 6 0)
    (ln := 0) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- An adversarial majority (`f = 2/3 > ρ`). -/
theorem gate_margin.drop_hfl : ¬ weaken% gate_margin hfl := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impMaj (split 6 0)
    (ln := 1) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- `hi = 0/0` is the honest minimum 30, under `τ`. -/
theorem gate_margin.drop_hhd : ¬ weaken% gate_margin hhd := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impW (split 6 0)
    (ln := 1) (ld := 16) (hn := 0) (hd := 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- Wins on `qv`'s default: with `hi = 2/1` the band's top is absent and reads 0. -/
theorem gate_margin.drop_hhn : ¬ weaken% gate_margin hhn := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impW (split 6 0)
    (ln := 1) (ld := 16) (hn := 2) (hd := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- `hi = 1/16`, under `ρ/(1 − f) = 5/16`: the top 30 is under `τ`. -/
theorem gate_margin.drop_hfh : ¬ weaken% gate_margin hfh := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impW (split 6 0)
    (ln := 1) (ld := 16) (hn := 1) (hd := 16) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- Without a flip: an all-honest panel passes both gates. -/
theorem gate_margin.drop_hflip : ¬ weaken% gate_margin hflip := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon [⟨0, 1, 70⟩] (split 6 0)
    (ln := 1) (ld := 4) (hn := 1) (hd := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-! ### `gate_margin_dist` (the distance form) -/

theorem gate_margin_dist.wit :
    idist (qH mhon exampleTier.ρn exampleTier.ρd impW) exampleTier.τ ≤
        qH mhon 5 16 impW - qH mhon 1 16 impW ∨
    (quorumSum exampleTier S 8 ((split 6 0).map SplitTally.honest) < quorumReq exampleTier S 8 ∧
      quorumReq exampleTier S 8 ≤ quorumSum exampleTier S 8 ((split 6 0).map SplitTally.honest) +
        advSum exampleTier S 8 (split 6 0)) ∨
    (exampleTier.hd * humanSeats ((split 6 0).map SplitTally.honest) < exampleTier.hn * 8 * S ∧
      exampleTier.hn * 8 * S ≤ exampleTier.hd * (humanSeats ((split 6 0).map SplitTally.honest) +
        advHuman (split 6 0))) :=
  gate_margin_dist (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impW (split 6 0)
    (ln := 1) (ld := 16) (hn := 5) (hd := 16) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem gate_margin_dist.drop_hρd : ¬ weaken% gate_margin_dist hρd := fun H => by
  have := H (t := tierρ0) (S := S) (valid := true) (n := 8) mhon impLo (split 6 0)
    (ln := 1) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

theorem gate_margin_dist.drop_hpos : ¬ weaken% gate_margin_dist hpos := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impEq (split 6 0)
    (ln := 0) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

theorem gate_margin_dist.drop_hfl : ¬ weaken% gate_margin_dist hfl := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impMaj (split 6 0)
    (ln := 1) (ld := 1) (hn := 1) (hd := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

theorem gate_margin_dist.drop_hhd : ¬ weaken% gate_margin_dist hhd := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impW (split 6 0)
    (ln := 1) (ld := 16) (hn := 0) (hd := 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-- Wins on `qv`'s default: with `hi = 2/1` the band's top is absent and reads 0. -/
theorem gate_margin_dist.drop_hhn : ¬ weaken% gate_margin_dist hhn := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impW (split 6 0)
    (ln := 1) (ld := 16) (hn := 2) (hd := 1) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

theorem gate_margin_dist.drop_hfh : ¬ weaken% gate_margin_dist hfh := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impW (split 6 0)
    (ln := 1) (ld := 16) (hn := 1) (hd := 16) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

theorem gate_margin_dist.drop_hflip : ¬ weaken% gate_margin_dist hflip := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon [⟨0, 1, 70⟩] (split 6 0)
    (ln := 1) (ld := 4) (hn := 1) (hd := 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this; decide

/-! ### `ρ ≤ 1/2`: `upper_of_lower`, `gate_margin_half` -/

/-- `f = 1/5`, `lo = 1/16`: `ρ·W = 2.5 ≤ W_H = 8`. -/
theorem upper_of_lower.wit :
    exampleTier.ρn * (1 * W (counted impW)) ≤ exampleTier.ρd * (1 * W (H mhon (counted impW))) :=
  upper_of_lower (t := exampleTier) mhon impW (ln := 1) (ld :=
      16) (by decide) (by decide) (by decide)

/-- `ρ = 1`: the lower condition holds (`ln/ld = 1/1`), the upper fails with any adversary. -/
theorem upper_of_lower.drop_h2 : ¬ weaken% upper_of_lower h2 := fun H => by
  have := H (t := tierρ1) mhon impW (ln := 1) (ld := 1) (by decide) (by decide)
  revert this; decide

/-- `ld = 0` makes the lower condition vacuous (with `ln = 0`): four adversaries in five. -/
theorem upper_of_lower.drop_hld : ¬ weaken% upper_of_lower hld := fun H => by
  have := H (t := exampleTier) mhon impMaj4 (ln := 0) (ld := 0) (by decide) (by decide)
  revert this; decide

theorem upper_of_lower.drop_hfl : ¬ weaken% upper_of_lower hfl := fun H => by
  have := H (t := exampleTier) mhon impMaj4 (ln := 1) (ld := 1) (by decide) (by decide)
  revert this; decide

/-- `gate_margin.wit`'s flip, with only the lower condition: `30 < 60 ≤ 70 = Q_H(1)`. -/
theorem gate_margin_half.wit :
    (qH mhon 1 16 impW < exampleTier.τ ∧ exampleTier.τ ≤ qH mhon 1 1 impW) ∨
    (quorumSum exampleTier S 8 ((split 6 0).map SplitTally.honest) < quorumReq exampleTier S 8 ∧
      quorumReq exampleTier S 8 ≤ quorumSum exampleTier S 8 ((split 6 0).map SplitTally.honest) +
        advSum exampleTier S 8 (split 6 0)) ∨
    (exampleTier.hd * humanSeats ((split 6 0).map SplitTally.honest) < exampleTier.hn * 8 * S ∧
      exampleTier.hn * 8 * S ≤ exampleTier.hd * (humanSeats ((split 6 0).map SplitTally.honest) +
        advHuman (split 6 0))) :=
  gate_margin_half (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impW (split 6 0)
    (ln := 1) (ld := 16) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- At `ρ = 9/10 > 1/2` the upper condition is independent: with `f = 4/5 < ρ` eight
adversarial ballots lift the floor to 100 while every honest score (40) is under `τ`. -/
theorem gate_margin_half.drop_h2 : ¬ weaken% gate_margin_half h2 := fun H => by
  have := H (t := tierρ9) (S := S) (valid := true) (n := 8) mhon impHi (split 6 0)
    (ln := 1) (ld := 2) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem gate_margin_half.drop_hρd : ¬ weaken% gate_margin_half hρd := fun H => by
  have := H (t := tierρ0) (S := S) (valid := true) (n := 8) mhon impLo (split 6 0)
    (ln := 1) (ld := 1) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem gate_margin_half.drop_hpos : ¬ weaken% gate_margin_half hpos := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impEq (split 6 0)
    (ln := 0) (ld := 1) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem gate_margin_half.drop_hfl : ¬ weaken% gate_margin_half hfl := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon impMaj (split 6 0)
    (ln := 1) (ld := 1) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

theorem gate_margin_half.drop_hflip : ¬ weaken% gate_margin_half hflip := fun H => by
  have := H (t := exampleTier) (S := S) (valid := true) (n := 8) mhon [⟨0, 1, 70⟩] (split 6 0)
    (ln := 1) (ld := 4) (by decide) (by decide) (by decide) (by decide)
  revert this; decide

/-! ### `h ≤ q − N·c`: the human clause is subsumed -/

/-- Two non-human classes (`N = 2`) at a tier meeting `h ≤ q − 2·c`: the honest quorum brings the
human term with it. -/
theorem humanMet_of_quorumMet.wit :
    humanMet tier2NH S 8 ((split 6 0).map SplitTally.honest) = true :=
  humanMet_of_quorumMet (t := tier2NH) (N := 2) (by decide) (by decide) (S := S) (n := 8)
    (cs := split 6 0) (by decide) (by decide)

example : tier2NH.WF ∧ tier2NH.HumanSub 2 ∧ tier2NH.HumanSub 3 ∧ ¬ tier2NH.HumanSub 4 ∧
    nonHumanCount (split 6 0) = 2 ∧
    quorumMet tier2NH S 8 ((split 6 0).map SplitTally.honest) = true := by
  decide

/-- One non-human class (`N = 1`) at `exampleTier`, which meets `h ≤ q − c`. -/
theorem humanMet_of_quorumMet.wit_one :
    humanMet exampleTier S 8 ((csA 6 0).map SplitTally.honest) = true :=
  humanMet_of_quorumMet (t := exampleTier) (N := 1) (by decide) (by decide) (S := S) (n := 8)
    (cs := csA 6 0) (by decide) (by decide)

/-- `c = 0/0`: the quorum requirement is 0 and is met with no supporters at all. -/
theorem humanMet_of_quorumMet.drop_hWF : ¬ weaken% humanMet_of_quorumMet hWF := fun H => by
  have := H (t := tierNoCd) (N := 2) (by decide) (S := S) (n := 8) (cs := split 0 0) (by decide)
    (by decide)
  revert this; decide

/-- `h > q − N·c` (here `N = 3`): two human supporters and a non-human class meet the quorum, not
the human term. -/
theorem humanMet_of_quorumMet.drop_hsub : ¬ weaken% humanMet_of_quorumMet hsub := fun H => by
  have := H (t := tierH) (N := 3) (by decide) (S := S) (n := 8) (cs := csA 2 0) (by decide)
    (by decide)
  revert this; decide

/-- Two non-human classes, more than `N = 1`, meet the quorum with no human support. -/
theorem humanMet_of_quorumMet.drop_hnh : ¬ weaken% humanMet_of_quorumMet hnh := fun H => by
  have := H (t := exampleTier) (N := 1) (by decide) (by decide) (S := S) (n := 8) (cs := csNN)
    (by decide)
  revert this; decide

theorem humanMet_of_quorumMet.drop_hq : ¬ weaken% humanMet_of_quorumMet hq := fun H => by
  have := H (t := tier2NH) (N := 2) (by decide) (by decide) (S := S) (n := 8) (cs := split 0 0)
    (by decide)
  revert this; decide

/-- `N = 2`: an adversarial supporter brings the capped quorum to its target, and the quorum
flips with it. -/
theorem human_clause_subsumed.wit :
    impactMet tier2NH (impact 70) ≠ impactMet tier2NH (H mhon (impact 70)) ∨
      quorumMet tier2NH S 8 ((split 5 1).map SplitTally.tally) ≠
        quorumMet tier2NH S 8 ((split 5 1).map SplitTally.honest) :=
  human_clause_subsumed (t := tier2NH) (N := 2) (by decide) (by decide) (S := S) (valid := true)
    (n := 8) mhon (impact 70) (split 5 1) (by decide) (by decide)

/-- `N = 1`: the same with one non-human class, at `exampleTier`. -/
theorem human_clause_subsumed.wit_one :
    impactMet exampleTier (impact 70) ≠ impactMet exampleTier (H mhon (impact 70)) ∨
      quorumMet exampleTier S 8 ((csA 1 1).map SplitTally.tally) ≠
        quorumMet exampleTier S 8 ((csA 1 1).map SplitTally.honest) :=
  human_clause_subsumed (t := exampleTier) (N := 1) (by decide) (by decide) (S := S)
    (valid := true) (n := 8) mhon (impact 70) (csA 1 1) (by decide) (by decide)

/-- `c = 0/0`: the quorum is met on both sides and one adversarial supporter flips the human term
alone. -/
theorem human_clause_subsumed.drop_hWF : ¬ weaken% human_clause_subsumed hWF := fun H => by
  have := H (t := tierNoCd) (N := 2) (by decide) (S := S) (valid := true) (n := 8) mhon (impact 70)
    (split 0 1) (by decide) (by decide)
  revert this; decide

/-- `gate_margin.wit_human`: at `h > q − N·c` (here `N = 3`) the human term flips alone. -/
theorem human_clause_subsumed.drop_hsub : ¬ weaken% human_clause_subsumed hsub := fun H => by
  have := H (t := tierH) (N := 3) (by decide) (S := S) (valid := true) (n := 8) mhon (impact 70)
    (csA 2 2) (by decide) (by decide)
  revert this; decide

/-- Two non-human classes, more than `N = 1`, meet the quorum on both sides; one adversarial
supporter flips the human term alone. -/
theorem human_clause_subsumed.drop_hnh : ¬ weaken% human_clause_subsumed hnh := fun H => by
  have := H (t := exampleTier) (N := 1) (by decide) (by decide) (S := S) (valid := true) (n := 8)
    mhon (impact 70) csNNadv (by decide)
  revert this; decide

theorem human_clause_subsumed.drop_hflip : ¬ weaken% human_clause_subsumed hflip := fun H => by
  have := H (t := tier2NH) (N := 2) (by decide) (by decide) (S := S) (valid := true) (n := 8)
    mhon (impact 70) (split 6 0) (by decide)
  revert this; decide

end OpenEngine.Witness
