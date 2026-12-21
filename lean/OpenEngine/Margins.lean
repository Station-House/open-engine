import OpenEngine.Monotone

/-!
# Ranking and gate margins

The rank margin and the gate margin say how far an adversary can move a session's rank and its
gate, relative to the **honest** outcome: the same session with the adversarial ballots and
supporters **removed** (`H honest`, `SplitTally.honest`; `n_panel` unchanged) and the votes and
feature values replaced by honest ones.

Theorems (see `docs/design.md`):
- Rank margin, core: `rank_margin`. If every session's priority is within `Δ_s` of its honest
  priority, `p`'s displacement is at most the number of other sessions whose honest priority is
  within `Δ_p + Δ_q` of `p`'s.
- Rank margin, the margin itself: `priority_margin`.
  `Δ_s = ⌊Σ_c α_c·band_c / S⌋ + 1 + 2·(B_ci + Σ_k B_k) + A_max` bounds `dist(P(s), P_H(s))`
  when each criterion's panel median and honest median lie in the band `[lo_c, hi_c]`, whatever
  the actual and honest ages.
- Rank margin, end to end: `rank_margin_ballots`. From the ballots: the band is the honest-quantile
  band, and `P_H` uses the honest medians, honest votes and honest feature values.
- Gate margin: `gate_margin`. The gate flips relative to the honest gate only if `τ` lies in the
  quantile band `(Q_H(lo), Q_H(hi)]`, or honest capped seat support is within the adversary's
  capped seats of the quorum, or honest human seats are within the adversary's human seats of
  `h·n_panel`. `gate_margin_dist` is the distance form; `gate_margin_half` needs only `f < ρ`
  for `ρ ≤ 1/2`; `human_clause_subsumed`: with at most `N` non-human classes and `h ≤ q − N·c`,
  the third clause never fires alone.

Notes on the statements:
- The margin floors `Σ_c α_c·(band)/S` once over the whole sum: flooring each criterion's term
  separately would understate how far `Base` can move.
- "Displacement" is `|#ahead(actual) − #ahead(honest)|` in the `(−P, tie-break)` order.
- **Aging.** The actual age and the honest age of a session may differ, so
  `P_H(s)` takes the honest age (`SessIn.ageH`), not the actual one, and `Δ_s` carries `A_max`.
- "The same clips" is formalized as `sumB featsH = sumB feats` (`hF`): the honest feature list
  may differ in length and `β`, as long as the clips sum to the same `Σ_k B_k`.
- The honest-bound conditions (`CritIn.HonestBounds`) take the fractions as parameters and include
  `hi ≤ 1`, so that the band's top exists; fractions that meet them exist exactly when
  `f_p < 1/2`.
- The gate margin needs `f < ρ` (at `f = ρ` exactly the gate can flip outside the band) and
  `ρd > 0`. The upper quantile condition `f ≤ 1 − ρ` is implied when `ρ ≤ 1/2`
  (`upper_of_lower`). `n_panel > 0` is not needed: with `n = 0` the gate fails on both sides, so
  it can't flip.
- The quorum and human-seat terms can only flip one way (the adversary adds support), so
  "within reach" is `honest < target ≤ honest + adversarial`. Because adversarial supporters are
  removed, not replaced, the gate margin does not cover denial by abstention: an adversary holding
  most seats and abstaining makes both gates fail, which is no flip.
- **The human clause is subsumed when `h ≤ q − N·c`**, for at most `N` non-human classes: an
  honest quorum then implies the honest human term (`humanMet_of_quorumMet`), so a flip always
  flips the impact floor or the quorum as well (`human_clause_subsumed`).
- `gate_margin` takes two honest/adversarial splits: `honest` on the impact ballots and each
  `SplitTally`'s on the supporters. Each clause uses its own; nothing ties them to one adversary,
  and the theorem holds for any pair.
-/

namespace OpenEngine

/-- `|x − y|` on `Int`. -/
def idist (x y : Int) : Int := if x ≤ y then y - x else x - y

/-- `|a − b|` on `Nat`. -/
def ndist (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-! ## Rank margin: the ranking core -/

/-- A session in the ranking: its priority `P`, its honest priority `P_H`, its margin `Δ` and its
tie-break (fixed per session). -/
structure Ranked where
  P : Int
  PH : Int
  Δ : Int
  tb : Nat
deriving Repr, DecidableEq

/-- The `(P, tie-break)` keys the ranking reads, actual and honest. -/
def actualKeys (l : List Ranked) : List (Int × Nat) := l.map (fun q => (q.P, q.tb))
def honestKeys (l : List Ranked) : List (Int × Nat) := l.map (fun q => (q.PH, q.tb))

/-- `#{q ∈ others : dist(P_H(q), P_H(p)) ≤ Δ_p + Δ_q}`. -/
def nearCount (p : Ranked) : List Ranked → Nat
  | [] => 0
  | q :: l => (if idist q.PH p.PH ≤ p.Δ + q.Δ then 1 else 0) + nearCount p l

/-- One other session `q`: whether it is ahead of `p` can differ between the actual and the
honest order only if `q` is near `p`. -/
theorem ahead_one (p q : Ranked) (hp : idist p.P p.PH ≤ p.Δ)
    (hq : idist q.P q.PH ≤ q.Δ) :
    ahead p.P p.tb [(q.P, q.tb)] ≤
        ahead p.PH p.tb [(q.PH, q.tb)] + (if idist q.PH p.PH ≤ p.Δ + q.Δ then 1 else 0) ∧
    ahead p.PH p.tb [(q.PH, q.tb)] ≤
        ahead p.P p.tb [(q.P, q.tb)] + (if idist q.PH p.PH ≤ p.Δ + q.Δ then 1 else 0) := by
  unfold idist at hp hq
  simp only [ahead]
  refine ⟨?_, ?_⟩ <;> (unfold idist; repeat' split) <;> omega

/-- `#{q ∈ others within their margin : dist(P_H(q), P_H(p)) ≤ Δ_p + Δ_q} + #{q ∈ others outside
their margin}`: a session outside its margin (`dist(P(q), P_H(q)) > Δ_q`, a captured panel)
counts once, whatever its distance to `p`. -/
def outCount (p : Ranked) : List Ranked → Nat
  | [] => 0
  | q :: l =>
    (if idist q.P q.PH ≤ q.Δ then (if idist q.PH p.PH ≤ p.Δ + q.Δ then 1 else 0) else 1) +
      outCount p l

/-- With every other session within its margin, the count is `nearCount`. -/
theorem outCount_eq (p : Ranked) (others : List Ranked) (hq : ∀ q ∈ others, idist q.P q.PH ≤ q.Δ) :
    outCount p others = nearCount p others := by
  induction others with
  | nil => rfl
  | cons q l ih =>
    simp only [outCount, nearCount, hq q List.mem_cons_self, ↓reduceIte]
    rw [ih (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq'))]

/-- **Rank margin (ranking core).** If `p`'s priority is within `Δ_p` of its honest priority,
`dist(P(p), P_H(p)) ≤ Δ_p`, then `p`'s displacement (the difference between the number of
sessions ahead of it in the actual and in the honest `(−P, tie-break)` order) is at most
`#{q ≠ p within its margin : dist(P_H(q), P_H(p)) ≤ Δ_p + Δ_q} + #{q ≠ p outside its margin}`
(`outCount`). No hypothesis on the other sessions: one outside its margin (a captured
panel) moves `p` by at most one place. With every session within its margin the bound is
`nearCount` (`outCount_eq`). -/
theorem rank_margin (p : Ranked) (others : List Ranked) (hp : idist p.P p.PH ≤ p.Δ) :
    ndist (ahead p.P p.tb (actualKeys others)) (ahead p.PH p.tb (honestKeys others)) ≤
      outCount p others := by
  have key : ahead p.P p.tb (actualKeys others) ≤
        ahead p.PH p.tb (honestKeys others) + outCount p others ∧
      ahead p.PH p.tb (honestKeys others) ≤
        ahead p.P p.tb (actualKeys others) + outCount p others := by
    induction others with
    | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | cons q l ih =>
      simp only [actualKeys, honestKeys, List.map_cons, ahead, outCount] at ih ⊢
      by_cases hq : idist q.P q.PH ≤ q.Δ
      · have h1 := ahead_one p q hp hq
        simp only [ahead] at h1
        simp only [hq, ↓reduceIte]
        refine ⟨?_, ?_⟩ <;> omega
      · simp only [hq, ↓reduceIte]
        refine ⟨?_, ?_⟩ <;> (repeat' split) <;> omega
  unfold ndist
  split <;> omega

/-! ## Rank margin: the margin `Δ_s` bounds `dist(P, P_H)` (honest bounds, clipped signals) -/

/-- `⌊x/S⌋ − ⌊y/S⌋ ≤ ⌊D/S⌋ + 1` when `x − y ≤ D` (and 0 for `S = 0`). -/
theorem ediv_sub_ediv_le (S : Nat) {x y D : Int} (h : x - y ≤ D) :
    x / (S : Int) - y / (S : Int) ≤ D / (S : Int) + 1 := by
  rcases Nat.eq_zero_or_pos S with h0 | hS
  · subst h0; simp
  · have hS' : (0 : Int) < S := by omega
    have hS0 : (S : Int) ≠ 0 := by omega
    have ex := Int.mul_ediv_add_emod x S
    have ey := Int.mul_ediv_add_emod y S
    have eD := Int.mul_ediv_add_emod D S
    have h1 := Int.emod_nonneg x hS0
    have h2 := Int.emod_lt_of_pos x hS'
    have h3 := Int.emod_nonneg y hS0
    have h4 := Int.emod_lt_of_pos y hS'
    have h5 := Int.emod_nonneg D hS0
    have h6 := Int.emod_lt_of_pos D hS'
    have hlt : (S : Int) * (x / S - y / S) < S * (D / S + 2) := by
      rw [Int.mul_sub, Int.mul_add]; omega
    have := Int.lt_of_mul_lt_mul_left hlt (by omega)
    omega

/-- One criterion's values for the rank margin: its weight `α_c`, the panel median `M_c`, the honest
median `M_H,c`, and the band `[lo_c, hi_c]` that the honest bounds put both in. -/
structure CritBand where
  α : Nat
  M : Int
  MH : Int
  lo : Int
  hi : Int
deriving Repr, DecidableEq

def CritBand.actual (c : CritBand) : Nat × Int := (c.α, c.M)
def CritBand.honest (c : CritBand) : Nat × Int := (c.α, c.MH)
/-- `(α_c, band_c)`, `band_c = hi_c − lo_c`. -/
def CritBand.width (c : CritBand) : Nat × Int := (c.α, c.hi - c.lo)

theorem baseSum_diff (cs : List CritBand) (hM : ∀ c ∈ cs, c.lo ≤ c.M ∧ c.M ≤ c.hi)
    (hMH : ∀ c ∈ cs, c.lo ≤ c.MH ∧ c.MH ≤ c.hi) :
    baseSum (cs.map CritBand.actual) - baseSum (cs.map CritBand.honest) ≤
        baseSum (cs.map CritBand.width) ∧
      baseSum (cs.map CritBand.honest) - baseSum (cs.map CritBand.actual) ≤
        baseSum (cs.map CritBand.width) := by
  induction cs with
  | nil => simp only [List.map_nil, baseSum]; constructor <;> omega
  | cons c l ih =>
    have ih' := ih (fun c' h => hM c' (List.mem_cons_of_mem _ h))
      (fun c' h => hMH c' (List.mem_cons_of_mem _ h))
    obtain ⟨h1, h2⟩ := hM c (List.mem_cons_self ..)
    obtain ⟨h3, h4⟩ := hMH c (List.mem_cons_self ..)
    have hα : (0 : Int) ≤ c.α := Int.natCast_nonneg _
    have e1 : (c.α : Int) * (c.M - c.MH) ≤ c.α * (c.hi - c.lo) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hα
    have e2 : (c.α : Int) * (c.MH - c.M) ≤ c.α * (c.hi - c.lo) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hα
    rw [Int.mul_sub] at e1 e2
    simp only [List.map_cons, baseSum, CritBand.actual, CritBand.honest, CritBand.width] at ih' ⊢
    constructor <;> omega

/-- The rank margin `Δ_s = ⌊Σ_c α_c · band_c / S⌋ + 1 + 2·(B_ci + Σ_k B_k) + A_max`: one floor
over the whole sum, and `A_max` for aging. -/
def marginP (S : Nat) (cs : List CritBand) (Bci : Nat) (feats : List Feature) (Amax : Nat) :
    Int :=
  baseSum (cs.map CritBand.width) / (S : Int) + 1 + 2 * ((Bci : Int) + (sumB feats : Int)) +
    (Amax : Int)

/-- **Rank margin (the margin `Δ_s`).** If each criterion's panel median and honest median lie in
its band `[lo_c, hi_c]`, and the honest feature values have the same total clip (`sumB featsH = sumB
feats`, a looser reading of "the same clips": the lists may differ in length and `β`), then
`dist(P(s), P_H(s)) ≤ Δ_s`. `P` uses the panel medians, the actual votes, features and age; `P_H`
the honest medians, honest votes, honest feature values and the honest age (the two ages may differ;
`A_max` in `Δ_s` covers that). -/
theorem priority_margin (pp : PrioParams)
    (cs : List CritBand) (hM : ∀ c ∈ cs, c.lo ≤ c.M ∧ c.M ≤ c.hi)
    (hMH : ∀ c ∈ cs, c.lo ≤ c.MH ∧ c.MH ≤ c.hi) (n nH : Int) (feats featsH : List Feature)
    (hF : sumB featsH = sumB feats) (age ageH : Nat) :
    idist (priority pp (base pp.S (cs.map CritBand.actual)) n feats age)
        (priority pp (base pp.S (cs.map CritBand.honest)) nH featsH ageH) ≤
      marginP pp.S cs pp.Bci feats pp.Amax := by
  obtain ⟨d1, d2⟩ := baseSum_diff cs hM hMH
  have b1 := ediv_sub_ediv_le pp.S d1
  have b2 := ediv_sub_ediv_le pp.S d2
  have c1 := CI_bounds pp.Bci pp.κci n
  have c2 := CI_bounds pp.Bci pp.κci nH
  have f1 := featSum_bounds pp.S feats
  have f2 := featSum_bounds pp.S featsH
  rw [hF] at f2
  have a1 : aging pp age ≤ pp.Amax := capAt_le_cap _ _
  have a2 : aging pp ageH ≤ pp.Amax := capAt_le_cap _ _
  unfold idist priority marginP base
  split <;> omega

/-! ## The honest bounds put the panel median and the honest median in one band -/

theorem H_H (honest : Nat → Bool) (l : List Ballot) : H honest (H honest l) = H honest l := by
  simp [H, List.filter_filter]

theorem A_H (honest : Nat → Bool) (l : List Ballot) : A honest (H honest l) = [] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [A, H] at ih ⊢
    cases hb : honest b.key
    · simp only [List.filter, hb]; exact ih
    · simp only [List.filter, hb, Bool.not_true]; exact ih

theorem counted_H (honest : Nat → Bool) (l : List Ballot) :
    counted (H honest l) = H honest (counted l) := by
  simp only [counted, H, List.filter_filter, Bool.and_comm]

theorem ne_nil_of_W_pos {l : List Ballot} (h : 0 < W l) : l ≠ [] := by
  intro he; rw [he] at h; exact Nat.lt_irrefl 0 h

private theorem W_H_le (honest : Nat → Bool) (l : List Ballot) : W (H honest l) ≤ W l := by
  have := W_split honest l; omega

/-- The honest bounds' lower fraction `ln/ld` is at most `1/2`, so it is a fraction and the honest
list meets the honest bounds' lower condition on its own. -/
theorem lower_frac (honest : Nat → Bool) (l : List Ballot) {ln ld : Nat}
    (hfl : 2 * (ln * W (H honest l)) + 2 * (ld * W (A honest l)) ≤ ld * W l) :
    2 * (ln * W (H honest l)) ≤ ld * W (H honest l) := by
  have hs := W_split honest l
  rw [hs, Nat.mul_add] at hfl
  omega

/-- The honest band for one criterion. With the honest-bound conditions (`f_p < 1/2` through the
fractions `lo = ln/ld ≤ (1/2 − f)/(1 − f)` and `hi = hn/hd ≥ 1/(2(1 − f))`), the panel median and
the honest median both lie in `[Q_H(lo), Q_H(hi)]`. -/
theorem med_band (honest : Nat → Bool) (l : List Ballot) {ln ld hn hd : Nat}
    {M MH lo hi : Int} (hm : med l = some M) (hmh : med (H honest l) = some MH)
    (hlo : quantile ln ld (H honest l) = some lo) (hhi : quantile hn hd (H honest l) = some hi)
    (hpos : 0 < ln * W (H honest l))
    (hfl : 2 * (ln * W (H honest l)) + 2 * (ld * W (A honest l)) ≤ ld * W l)
    (hhd : 0 < hd) (hfh : hd * W l ≤ 2 * (hn * W (H honest l))) :
    (lo ≤ M ∧ M ≤ hi) ∧ (lo ≤ MH ∧ MH ≤ hi) := by
  have hl := lower_frac honest l hfl
  have hWH := Nat.mul_le_mul_left hd (W_H_le honest l)
  refine ⟨⟨honest_quantile_le_med honest l hm hlo hpos hfl,
    med_le_honest_quantile honest l hhd hm hhi hfh⟩, ⟨?_, ?_⟩⟩
  · refine honest_quantile_le_med honest (H honest l) hmh (by rw [H_H]; exact hlo)
      (by rw [H_H]; exact hpos) ?_
    rw [H_H, A_H]; simp only [W, Nat.mul_zero, Nat.add_zero]; exact hl
  · refine med_le_honest_quantile honest (H honest l) hhd hmh (by rw [H_H]; exact hhi) ?_
    rw [H_H]; omega

/-! ## Rank margin, end to end -/

/-- One criterion of a session, as the algorithm sees it: its weight `α_c` and the panel's ballots
`B_c(s)`, plus the honest-bound fractions `lo = ln/ld` and `hi = hn/hd` for the analysis. -/
structure CritIn where
  α : Nat
  all : List Ballot
  ln : Nat
  ld : Nat
  hn : Nat
  hd : Nat
deriving Repr, DecidableEq

/-- A quantile's value, `0` if absent (never, under `CritIn.HonestBounds`). -/
def qv (o : Option Int) : Int := o.getD 0

/-- `M_c = med(counted B_c)`. -/
def CritIn.M (c : CritIn) : Int := qv (med (counted c.all))
/-- The honest median `M_H,c = med(H(counted B_c))`. -/
def CritIn.MH (honest : Nat → Bool) (c : CritIn) : Int := qv (med (H honest (counted c.all)))
/-- `Q_H(lo)` -/
def CritIn.lo (honest : Nat → Bool) (c : CritIn) : Int :=
  qv (quantile c.ln c.ld (H honest (counted c.all)))
/-- `Q_H(hi)` -/
def CritIn.hi (honest : Nat → Bool) (c : CritIn) : Int :=
  qv (quantile c.hn c.hd (H honest (counted c.all)))

def CritIn.band (honest : Nat → Bool) (c : CritIn) : CritBand :=
  ⟨c.α, c.M, c.MH honest, c.lo honest, c.hi honest⟩

/-- The honest-bound conditions on one criterion, over the counted weight: honest mass is
positive, `lo = ln/ld ≤ (1/2 − f)/(1 − f)`, and `1/(2(1 − f)) ≤ hi = hn/hd ≤ 1`. Fractions
that meet them exist exactly when `f_p < 1/2`. -/
def CritIn.HonestBounds (honest : Nat → Bool) (c : CritIn) : Prop :=
  0 < c.hd ∧ c.hn ≤ c.hd ∧ 0 < c.ln * W (H honest (counted c.all)) ∧
    2 * (c.ln * W (H honest (counted c.all))) + 2 * (c.ld * W (A honest (counted c.all))) ≤
      c.ld * W (counted c.all) ∧
    c.hd * W (counted c.all) ≤ 2 * (c.hn * W (H honest (counted c.all)))

instance (honest : Nat → Bool) (c : CritIn) : Decidable (c.HonestBounds honest) := by
  unfold CritIn.HonestBounds; infer_instance

theorem eq_some_qv {o : Option Int} (h : o.isSome) : o = some (qv o) := by
  cases o with
  | none => exact nomatch h
  | some v => rfl

theorem CritIn.band_ok (honest : Nat → Bool) (c : CritIn) (h : c.HonestBounds honest) :
    ((c.band honest).lo ≤ (c.band honest).M ∧ (c.band honest).M ≤ (c.band honest).hi) ∧
    ((c.band honest).lo ≤ (c.band honest).MH ∧ (c.band honest).MH ≤ (c.band honest).hi) := by
  obtain ⟨hhd, hhn, hpos, hfl, hfh⟩ := h
  have hl := lower_frac honest _ hfl
  have hWH : 0 < W (H honest (counted c.all)) := Nat.pos_of_mul_pos_left hpos
  have hne := ne_nil_of_W_pos hWH
  have hne' : counted c.all ≠ [] :=
    ne_nil_of_W_pos (Nat.lt_of_lt_of_le hWH (W_H_le honest _))
  have hlnd : c.ln ≤ c.ld := by
    have h2 : c.ln * W (H honest (counted c.all)) ≤ c.ld * W (H honest (counted c.all)) := by
      omega
    exact Nat.le_of_mul_le_mul_right h2 hWH
  exact med_band honest (counted c.all) (eq_some_qv (med_isSome hne'))
    (eq_some_qv (med_isSome hne)) (eq_some_qv (quantile_isSome hne hlnd))
    (eq_some_qv (quantile_isSome hne hhn)) hpos hfl hhd hfh

/-- A session, for the rank margin: its criteria, its net votes (actual and honest), its side
features (actual and honest values, the same clips), its age (actual and honest, which may differ)
and its tie-break. -/
structure SessIn where
  crits : List CritIn
  votes : Int
  votesH : Int
  feats : List Feature
  featsH : List Feature
  age : Nat
  ageH : Nat
  tb : Nat
deriving Repr

/-- `P(s)`: the panel medians, the actual votes and features. -/
def SessIn.P (pp : PrioParams) (honest : Nat → Bool) (s : SessIn) : Int :=
  priority pp (base pp.S ((s.crits.map (CritIn.band honest)).map CritBand.actual)) s.votes
    s.feats s.age

/-- `P_H(s)`: the honest medians, the honest votes and feature values, the honest age. -/
def SessIn.PH (pp : PrioParams) (honest : Nat → Bool) (s : SessIn) : Int :=
  priority pp (base pp.S ((s.crits.map (CritIn.band honest)).map CritBand.honest)) s.votesH
    s.featsH s.ageH

/-- `Δ_s = ⌊Σ_c α_c · (Q_H(hi_c) − Q_H(lo_c)) / S⌋ + 1 + 2·(B_ci + Σ_k B_k) + A_max`. -/
def SessIn.Δ (pp : PrioParams) (honest : Nat → Bool) (s : SessIn) : Int :=
  marginP pp.S (s.crits.map (CritIn.band honest)) pp.Bci s.feats pp.Amax

def SessIn.ranked (pp : PrioParams) (honest : Nat → Bool) (s : SessIn) : Ranked :=
  ⟨s.P pp honest, s.PH pp honest, s.Δ pp honest, s.tb⟩

/-- A session meeting the honest-bound conditions on every criterion, with honest feature values
under the same clips, is within its margin: `dist(P(s), P_H(s)) ≤ Δ_s`. -/
theorem SessIn.within (pp : PrioParams) (honest : Nat → Bool)
    (s : SessIn) (hHB : ∀ c ∈ s.crits, c.HonestBounds honest) (hF : sumB s.featsH = sumB s.feats) :
    idist (s.ranked pp honest).P (s.ranked pp honest).PH ≤
      (s.ranked pp honest).Δ := by
  have hb : ∀ c ∈ s.crits.map (CritIn.band honest),
      (c.lo ≤ c.M ∧ c.M ≤ c.hi) ∧ (c.lo ≤ c.MH ∧ c.MH ≤ c.hi) := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact CritIn.band_ok honest c' (hHB c' hc')
  exact priority_margin pp _ (fun c hc => (hb c hc).1) (fun c hc => (hb c hc).2) _ _ _ _ hF _ _

/-- **Rank margin, end to end.** With the honest-bound conditions on every criterion of `p`
(`f_p < 1/2`) and `p`'s honest feature values under
the same clips, `p`'s displacement between the actual ranking (by `P`) and the honest ranking (by
`P_H`) is at most
`#{q ≠ p within its margin : dist(P_H(q), P_H(p)) ≤ Δ_p + Δ_q} + #{q ≠ p outside its margin}`
(`outCount`), where
`Δ_s = ⌊Σ_c α_c · (Q_H(hi_c) − Q_H(lo_c)) / S⌋ + 1 + 2·(B_ci + Σ_k B_k) + A_max`, whatever
each session's actual and honest ages. A session `q` meeting the same conditions is within its
margin (`SessIn.within`), so it counts only when near `p`; one that doesn't (a captured panel)
counts once: there is no hypothesis on the other sessions. -/
theorem rank_margin_ballots (pp : PrioParams) (honest : Nat → Bool)
    (p : SessIn) (others : List SessIn)
    (hHB : ∀ c ∈ p.crits, c.HonestBounds honest)
    (hF : sumB p.featsH = sumB p.feats) :
    ndist (ahead (p.P pp honest) p.tb (actualKeys (others.map (SessIn.ranked pp honest))))
        (ahead (p.PH pp honest) p.tb (honestKeys (others.map (SessIn.ranked pp honest)))) ≤
      outCount (p.ranked pp honest) (others.map (SessIn.ranked pp honest)) :=
  rank_margin (p.ranked pp honest) _ (SessIn.within pp honest p hHB hF)

/-! ## The gate margin (quantile bounds, honest-support split) -/

/-- The honest gate floor `G_impact,H = Q_ρ` over the honest counted impact ballots, and the honest
quantiles `Q_H(num/den)` that bound the panel's floor (the quantile bounds); `0` if absent (never,
under `gate_margin`'s hypotheses). -/
def qH (honest : Nat → Bool) (num den : Nat) (impact : List Ballot) : Int :=
  qv (quantile num den (H honest (counted impact)))

/-- The adversary's seats in human classes, rounded up as the honest-support split counts them
(uncapped, as the human-support term is). -/
def advHuman : List SplitTally → Nat
  | [] => 0
  | K :: l => (if K.human then K.advSeats else 0) + advHuman l

private theorem pointwise_honest (cs : List SplitTally) :
    Pointwise SupLe (cs.map SplitTally.honest) (cs.map SplitTally.tally) := by
  induction cs with
  | nil => exact Pointwise.nil
  | cons K l ih =>
    exact Pointwise.cons ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩ ih

private theorem humanSeats_split (cs : List SplitTally) :
    humanSeats (cs.map SplitTally.tally) ≤ humanSeats (cs.map SplitTally.honest) + advHuman cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons K l ih =>
    have := seats_split K
    simp only [List.map_cons, humanSeats, advHuman] at ih ⊢
    have e1 : K.tally.human = K.human := rfl
    have e2 : K.honest.human = K.human := rfl
    rw [e1, e2]
    split <;> omega

theorem quorum_flip (t : Tier) (S n : Nat) (cs : List SplitTally)
    (h : quorumMet t S n (cs.map SplitTally.tally) ≠ quorumMet t S n (cs.map SplitTally.honest)) :
    quorumSum t S n (cs.map SplitTally.honest) < quorumReq t S n ∧
      quorumReq t S n ≤ quorumSum t S n (cs.map SplitTally.honest) + advSum t S n cs := by
  have hm := quorumSum_mono t S n (pointwise_honest cs)
  have hs := quorumSum_split t S n cs
  unfold quorumMet at h
  if h1 : quorumReq t S n ≤ quorumSum t S n (cs.map SplitTally.honest) then
    have h2 : quorumReq t S n ≤ quorumSum t S n (cs.map SplitTally.tally) := Nat.le_trans h1 hm
    exact absurd (by rw [decide_eq_true h1, decide_eq_true h2]) h
  else
    if h2 : quorumReq t S n ≤ quorumSum t S n (cs.map SplitTally.tally) then
      exact ⟨Nat.lt_of_not_le h1, Nat.le_trans h2 hs⟩
    else
      exact absurd (by rw [decide_eq_false h1, decide_eq_false h2]) h

theorem human_flip (t : Tier) (S n : Nat) (cs : List SplitTally)
    (h : humanMet t S n (cs.map SplitTally.tally) ≠ humanMet t S n (cs.map SplitTally.honest)) :
    t.hd * humanSeats (cs.map SplitTally.honest) < t.hn * n * S ∧
      t.hn * n * S ≤ t.hd * (humanSeats (cs.map SplitTally.honest) + advHuman cs) := by
  have hm := Nat.mul_le_mul_left t.hd (humanSeats_mono (pointwise_honest cs))
  have hs := Nat.mul_le_mul_left t.hd (humanSeats_split cs)
  unfold humanMet at h
  if h1 : t.hn * n * S ≤ t.hd * humanSeats (cs.map SplitTally.honest) then
    have h2 : t.hn * n * S ≤ t.hd * humanSeats (cs.map SplitTally.tally) := Nat.le_trans h1 hm
    exact absurd (by rw [decide_eq_true h1, decide_eq_true h2]) h
  else
    if h2 : t.hn * n * S ≤ t.hd * humanSeats (cs.map SplitTally.tally) then
      exact ⟨Nat.lt_of_not_le h1, Nat.le_trans h2 hs⟩
    else
      exact absurd (by rw [decide_eq_false h1, decide_eq_false h2]) h

/-- The quantile bounds put the panel's impact floor `Q_ρ(all)` and the honest floor `G_impact,H =
Q_ρ(H)` in one band `[Q_H(lo), Q_H(hi)]`, for fractions `lo = ln/ld ≤ (ρ − f)/(1 − f)` (`hpos`,
`hfl`) and `ρ/(1 − f) ≤ hi = hn/hd ≤ 1` (`hhd`, `hhn`, `hfh`). `ρ ≤ 1` follows from the upper
conditions. `hpos` is the strictness of `f < ρ`; `hhn` makes the band's top exist (without it `qH`
reads `qv`'s default 0). -/
theorem impact_band (t : Tier) (honest : Nat → Bool) (impact : List Ballot)
    {ln ld hn hd : Nat} (hρd : 0 < t.ρd)
    (hpos : 0 < ln * W (H honest (counted impact)))
    (hfl : t.ρd * (ln * W (H honest (counted impact))) +
        t.ρd * (ld * W (A honest (counted impact))) ≤ t.ρn * (ld * W (counted impact)))
    (hhd : 0 < hd) (hhn : hn ≤ hd)
    (hfh : t.ρn * (hd * W (counted impact)) ≤ t.ρd * (hn * W (H honest (counted impact)))) :
    (qH honest ln ld impact ≤ qv (quantile t.ρn t.ρd (counted impact)) ∧
      qv (quantile t.ρn t.ρd (counted impact)) ≤ qH honest hn hd impact) ∧
    (qH honest ln ld impact ≤ qH honest t.ρn t.ρd impact ∧
      qH honest t.ρn t.ρd impact ≤ qH honest hn hd impact) := by
  have hsp := W_split honest (counted impact)
  have hWH : 0 < W (H honest (counted impact)) := Nat.pos_of_mul_pos_left hpos
  have hWle := W_H_le honest (counted impact)
  have hne := ne_nil_of_W_pos hWH
  have hne' : counted impact ≠ [] := ne_nil_of_W_pos (Nat.lt_of_lt_of_le hWH hWle)
  -- `ρ ≤ 1`: `ρn·hd·W ≤ ρd·hn·W_H ≤ ρd·hd·W`
  have hρ : t.ρn ≤ t.ρd := by
    have h1 : hn * W (H honest (counted impact)) ≤ hd * W (counted impact) :=
      Nat.mul_le_mul hhn hWle
    have h2 := Nat.le_trans hfh (Nat.mul_le_mul_left t.ρd h1)
    exact Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hhd (Nat.lt_of_lt_of_le hWH hWle))
  -- the honest list meets the quantile bounds's lower condition on its own, and `ln ≤ ld`
  have hA : t.ρn * (ld * W (A honest (counted impact))) ≤
      t.ρd * (ld * W (A honest (counted impact))) := Nat.mul_le_mul_right _ hρ
  have hl1 : t.ρd * (ln * W (H honest (counted impact))) ≤
      t.ρn * (ld * W (H honest (counted impact))) := by
    rw [hsp, Nat.mul_add, Nat.mul_add] at hfl; omega
  have hl2 : t.ρn * (ld * W (H honest (counted impact))) ≤
      t.ρd * (ld * W (H honest (counted impact))) := Nat.mul_le_mul_right _ hρ
  have hlnd : ln ≤ ld := by
    have : ln * W (H honest (counted impact)) ≤ ld * W (H honest (counted impact)) :=
      Nat.le_of_mul_le_mul_left (Nat.le_trans hl1 hl2) hρd
    exact Nat.le_of_mul_le_mul_right this hWH
  -- the four quantiles exist
  have hg := eq_some_qv (quantile_isSome (num := t.ρn) (den := t.ρd) hne' hρ)
  have hgH := eq_some_qv (quantile_isSome (num := t.ρn) (den := t.ρd) hne hρ)
  have hlo := eq_some_qv (quantile_isSome hne hlnd)
  have hhi := eq_some_qv (quantile_isSome hne hhn)
  -- the quantile bounds for the panel's floor and for the honest floor
  refine ⟨⟨honest_quantile_le_quantile honest _ hρd hg hlo hpos hfl,
    quantile_le_honest_quantile honest _ hhd hg hhi hfh⟩, ⟨?_, ?_⟩⟩
  · exact honest_quantile_le_quantile honest (H honest (counted impact)) hρd hgH
      (by rw [H_H]; exact hlo) (by rw [H_H]; exact hpos)
      (by rw [H_H, A_H]; simp only [W, Nat.mul_zero, Nat.add_zero]; exact hl1)
  · exact quantile_le_honest_quantile honest (H honest (counted impact)) hhd hgH
      (by rw [H_H]; exact hhi)
      (by rw [H_H]; exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hWle)) hfh)

/-- The impact floor flips only if `τ` lies in the quantile band: `Q_H(lo) < τ ≤ Q_H(hi)`. -/
theorem impact_flip (t : Tier) (honest : Nat → Bool) (impact : List Ballot)
    {ln ld hn hd : Nat} (hρd : 0 < t.ρd)
    (hpos : 0 < ln * W (H honest (counted impact)))
    (hfl : t.ρd * (ln * W (H honest (counted impact))) +
        t.ρd * (ld * W (A honest (counted impact))) ≤ t.ρn * (ld * W (counted impact)))
    (hhd : 0 < hd) (hhn : hn ≤ hd)
    (hfh : t.ρn * (hd * W (counted impact)) ≤ t.ρd * (hn * W (H honest (counted impact))))
    (h : impactMet t impact ≠ impactMet t (H honest impact)) :
    qH honest ln ld impact < t.τ ∧ t.τ ≤ qH honest hn hd impact := by
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := impact_band t honest impact hρd hpos hfl hhd hhn hfh
  -- both floors exist, so `impactMet` reads them
  have hWH : 0 < W (H honest (counted impact)) := Nat.pos_of_mul_pos_left hpos
  have hWle := W_H_le honest (counted impact)
  have hne := ne_nil_of_W_pos hWH
  have hne' : counted impact ≠ [] := ne_nil_of_W_pos (Nat.lt_of_lt_of_le hWH hWle)
  have hρ : t.ρn ≤ t.ρd := by
    have h1 : hn * W (H honest (counted impact)) ≤ hd * W (counted impact) :=
      Nat.mul_le_mul hhn hWle
    have h2 := Nat.le_trans hfh (Nat.mul_le_mul_left t.ρd h1)
    exact Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hhd (Nat.lt_of_lt_of_le hWH hWle))
  have hg := eq_some_qv (quantile_isSome (num := t.ρn) (den := t.ρd) hne' hρ)
  have hgH := eq_some_qv (quantile_isSome (num := t.ρn) (den := t.ρd) hne hρ)
  unfold impactMet at h
  rw [counted_H, hg, hgH] at h
  simp only at h
  unfold qH at b1 b2 b3 b4 ⊢
  generalize qv (quantile t.ρn t.ρd (counted impact)) = g at h b1 b2
  generalize qv (quantile t.ρn t.ρd (H honest (counted impact))) = gH at h b3 b4
  generalize qv (quantile ln ld (H honest (counted impact))) = lo at b1 b3 ⊢
  generalize qv (quantile hn hd (H honest (counted impact))) = hi at b2 b4 ⊢
  if h1 : t.τ ≤ g then
    if h2 : t.τ ≤ gH then
      exact absurd (by rw [decide_eq_true h1, decide_eq_true h2]) h
    else exact ⟨by omega, by omega⟩
  else
    if h2 : t.τ ≤ gH then exact ⟨by omega, by omega⟩
    else exact absurd (by rw [decide_eq_false h1, decide_eq_false h2]) h

/-- **Gate margin.** On a gated session (`some t`), the gate differs from the honest gate (the same
panel and `n_panel`, with the adversarial impact ballots and supporters **removed**) only if one of:
1. `τ` lies in the quantile band: `Q_H(lo) < τ ≤ Q_H(hi)`, for fractions `lo = ln/ld ≤ (ρ − f)/(1 −
   f)` and `ρ/(1 − f) ≤ hi = hn/hd ≤ 1` (`gate_margin_dist` gives the distance form);
2. honest capped seat support is short of the quorum by at most the adversary's capped seats
   (the honest-support split): `honest < q·n·S ≤ honest + adv`;
3. honest human seats are short of `h·n_panel` by at most the adversary's human seats.

`honest` splits the impact ballots and `cs` carries its own honest/adversarial split of the
supporters: the theorem holds for any two splits, one per clause, and doesn't tie them to one
adversary. It doesn't assume `n_panel > 0` (with `n = 0` both
gates fail, so neither flips). -/
theorem gate_margin {t : Tier} {S : Nat} {valid : Bool} {n : Nat} (honest : Nat → Bool)
    (impact : List Ballot) (cs : List SplitTally) {ln ld hn hd : Nat}
    (hρd : 0 < t.ρd)
    (hpos : 0 < ln * W (H honest (counted impact)))
    (hfl : t.ρd * (ln * W (H honest (counted impact))) +
        t.ρd * (ld * W (A honest (counted impact))) ≤ t.ρn * (ld * W (counted impact)))
    (hhd : 0 < hd) (hhn : hn ≤ hd)
    (hfh : t.ρn * (hd * W (counted impact)) ≤ t.ρd * (hn * W (H honest (counted impact))))
    (hflip : gate (some t) S valid n impact (cs.map SplitTally.tally) ≠
      gate (some t) S valid n (H honest impact) (cs.map SplitTally.honest)) :
    (qH honest ln ld impact < t.τ ∧ t.τ ≤ qH honest hn hd impact) ∨
    (quorumSum t S n (cs.map SplitTally.honest) < quorumReq t S n ∧
      quorumReq t S n ≤ quorumSum t S n (cs.map SplitTally.honest) + advSum t S n cs) ∨
    (t.hd * humanSeats (cs.map SplitTally.honest) < t.hn * n * S ∧
      t.hn * n * S ≤ t.hd * (humanSeats (cs.map SplitTally.honest) + advHuman cs)) := by
  simp only [gate] at hflip
  if hI : impactMet t impact = impactMet t (H honest impact) then
    if hQ : quorumMet t S n (cs.map SplitTally.tally) =
        quorumMet t S n (cs.map SplitTally.honest) then
      if hH : humanMet t S n (cs.map SplitTally.tally) =
          humanMet t S n (cs.map SplitTally.honest) then
        exact absurd (by rw [hI, hQ, hH]) hflip
      else exact Or.inr (Or.inr (human_flip t S n cs hH))
    else exact Or.inr (Or.inl (quorum_flip t S n cs hQ))
  else exact Or.inl (impact_flip t honest impact hρd hpos hfl hhd hhn hfh hI)

/-- **Gate margin (distance form).** Clause 1 of `gate_margin` in distance form:
`dist(G_impact,H, τ) ≤ Δ_impact` with `Δ_impact = Q_H(hi) − Q_H(lo)`. It follows from the
sharper `Q_H(lo) < τ ≤ Q_H(hi)` and `impact_band`. Like `gate_margin`, it doesn't assume
`n_panel > 0`. -/
theorem gate_margin_dist {t : Tier} {S : Nat} {valid : Bool} {n : Nat} (honest : Nat → Bool)
    (impact : List Ballot) (cs : List SplitTally) {ln ld hn hd : Nat}
    (hρd : 0 < t.ρd)
    (hpos : 0 < ln * W (H honest (counted impact)))
    (hfl : t.ρd * (ln * W (H honest (counted impact))) +
        t.ρd * (ld * W (A honest (counted impact))) ≤ t.ρn * (ld * W (counted impact)))
    (hhd : 0 < hd) (hhn : hn ≤ hd)
    (hfh : t.ρn * (hd * W (counted impact)) ≤ t.ρd * (hn * W (H honest (counted impact))))
    (hflip : gate (some t) S valid n impact (cs.map SplitTally.tally) ≠
      gate (some t) S valid n (H honest impact) (cs.map SplitTally.honest)) :
    idist (qH honest t.ρn t.ρd impact) t.τ ≤ qH honest hn hd impact - qH honest ln ld impact ∨
    (quorumSum t S n (cs.map SplitTally.honest) < quorumReq t S n ∧
      quorumReq t S n ≤ quorumSum t S n (cs.map SplitTally.honest) + advSum t S n cs) ∨
    (t.hd * humanSeats (cs.map SplitTally.honest) < t.hn * n * S ∧
      t.hn * n * S ≤ t.hd * (humanSeats (cs.map SplitTally.honest) + advHuman cs)) := by
  obtain ⟨_, ⟨b3, b4⟩⟩ := impact_band t honest impact hρd hpos hfl hhd hhn hfh
  rcases gate_margin honest impact cs hρd hpos hfl hhd hhn hfh hflip with h | h
  · left
    obtain ⟨h1, h2⟩ := h
    unfold idist
    split <;> omega
  · exact Or.inr h

/-! ### For `ρ ≤ 1/2` the upper quantile condition is implied -/

/-- For `ρ ≤ 1/2`, the lower quantile condition (`hfl`, with `ld > 0`; `f ≤ ρ` is enough) implies
the upper one with `hi = 1/1`: `ρ·W ≤ W_H`, i.e. `f ≤ 1 − ρ`. So for any `ρ ≤ 1/2` the gate margin
rests on `f < ρ` alone (`gate_margin_half`); the upper condition is independent only for `ρ > 1/2`.
-/
theorem upper_of_lower {t : Tier} (honest : Nat → Bool) (impact : List Ballot) {ln ld : Nat}
    (h2 : 2 * t.ρn ≤ t.ρd) (hld : 0 < ld)
    (hfl : t.ρd * (ln * W (H honest (counted impact))) +
        t.ρd * (ld * W (A honest (counted impact))) ≤ t.ρn * (ld * W (counted impact))) :
    t.ρn * (1 * W (counted impact)) ≤ t.ρd * (1 * W (H honest (counted impact))) := by
  have hsp := W_split honest (counted impact)
  rw [hsp] at hfl ⊢
  generalize W (H honest (counted impact)) = WH at hfl ⊢
  generalize W (A honest (counted impact)) = WA at hfl ⊢
  have h1 : t.ρd * (ld * WA) ≤ t.ρn * (ld * (WH + WA)) := by omega
  have e1 : t.ρd * (ld * WA) = ld * (t.ρd * WA) := Nat.mul_left_comm ..
  have e2 : t.ρn * (ld * (WH + WA)) = ld * (t.ρn * (WH + WA)) := Nat.mul_left_comm ..
  rw [e1, e2] at h1
  have h3 := Nat.le_of_mul_le_mul_left h1 hld
  have h4 : 2 * t.ρn * (WH + WA) ≤ t.ρd * (WH + WA) := Nat.mul_le_mul_right _ h2
  rw [Nat.mul_add] at h3 h4
  rw [Nat.mul_add] at h4
  rw [Nat.one_mul, Nat.one_mul, Nat.mul_add]
  have e3 : 2 * t.ρn * WH = 2 * (t.ρn * WH) := Nat.mul_assoc ..
  have e4 : 2 * t.ρn * WA = 2 * (t.ρn * WA) := Nat.mul_assoc ..
  omega

/-- **Gate margin (`ρ ≤ 1/2`).** At `ρ ≤ 1/2` the gate margin needs only the lower quantile
condition `f < ρ`: the band's top is `Q_H(1/1)`, the largest honest impact score. -/
theorem gate_margin_half {t : Tier} {S : Nat} {valid : Bool} {n : Nat} (honest : Nat → Bool)
    (impact : List Ballot) (cs : List SplitTally) {ln ld : Nat}
    (h2 : 2 * t.ρn ≤ t.ρd) (hρd : 0 < t.ρd)
    (hpos : 0 < ln * W (H honest (counted impact)))
    (hfl : t.ρd * (ln * W (H honest (counted impact))) +
        t.ρd * (ld * W (A honest (counted impact))) ≤ t.ρn * (ld * W (counted impact)))
    (hflip : gate (some t) S valid n impact (cs.map SplitTally.tally) ≠
      gate (some t) S valid n (H honest impact) (cs.map SplitTally.honest)) :
    (qH honest ln ld impact < t.τ ∧ t.τ ≤ qH honest 1 1 impact) ∨
    (quorumSum t S n (cs.map SplitTally.honest) < quorumReq t S n ∧
      quorumReq t S n ≤ quorumSum t S n (cs.map SplitTally.honest) + advSum t S n cs) ∨
    (t.hd * humanSeats (cs.map SplitTally.honest) < t.hn * n * S ∧
      t.hn * n * S ≤ t.hd * (humanSeats (cs.map SplitTally.honest) + advHuman cs)) := by
  -- `ld > 0`: with `ld = 0`, `hfl` reads `ρd·ln·W_H ≤ 0`, against `hρd` and `hpos`
  have hld : 0 < ld := by
    rcases Nat.eq_zero_or_pos ld with h0 | h
    · subst h0
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.le_zero_eq] at hfl
      exact absurd hfl (Nat.ne_of_gt (Nat.mul_pos hρd hpos))
    · exact h
  exact gate_margin honest impact cs hρd hpos hfl (by decide) (Nat.le_refl 1)
    (upper_of_lower honest impact h2 hld hfl) hflip

/-! ### When `h ≤ q − N·c`, the human clause is subsumed -/

/-- The number of non-human classes. -/
def nonHumanCount : List SplitTally → Nat
  | [] => 0
  | K :: l => (if K.human then 0 else 1) + nonHumanCount l

/-- `h ≤ q − N·c`, cross-multiplied: the human term is at most the quorum less `N` class caps. -/
def Tier.HumanSub (t : Tier) (N : Nat) : Prop :=
  t.hn * t.qd * t.cd + N * (t.cn * t.hd * t.qd) ≤ t.qn * t.hd * t.cd

instance (t : Tier) (N : Nat) : Decidable (t.HumanSub N) := by unfold Tier.HumanSub; infer_instance

private theorem capSeat_le_seats (t : Tier) (S n : Nat) (K : ClassTally) :
    capSeat t S n K ≤ t.cd * t.qd * seats K := capAt_le_self ..

/-- The capped quorum sum is at most the human seats (scaled) plus one class cap per non-human
class. -/
private theorem quorumSum_le_human (t : Tier) (S n : Nat) (cs : List SplitTally) :
    quorumSum t S n (cs.map SplitTally.honest) ≤
      t.cd * t.qd * humanSeats (cs.map SplitTally.honest) +
        classCap t S n * nonHumanCount cs := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons K l ih =>
    simp only [List.map_cons, quorumSum, humanSeats, nonHumanCount]
    have e : K.honest.human = K.human := rfl
    rw [e]
    have h1 := capSeat_le_seats t S n K.honest
    have h2 := capSeat_le_cap t S n K.honest
    split
    · simp only [Nat.zero_add, Nat.mul_add]; omega
    · simp only [Nat.zero_add, Nat.mul_add, Nat.mul_one]; omega

/-- With at most `N` non-human classes and `h ≤ q − N·c` (WF's denominators positive), an honest
quorum brings enough honest human seats: `quorumMet ⇒ humanMet`. -/
theorem humanMet_of_quorumMet {t : Tier} {N : Nat} (hWF : t.WF) (hsub : t.HumanSub N) {S n : Nat}
    {cs : List SplitTally} (hnh : nonHumanCount cs ≤ N)
    (hq : quorumMet t S n (cs.map SplitTally.honest) = true) :
    humanMet t S n (cs.map SplitTally.honest) = true := by
  obtain ⟨hqd, hcd, hhd, -, -⟩ := hWF
  have hq' := of_decide_eq_true hq
  have hle := quorumSum_le_human t S n cs
  have hcap : classCap t S n * nonHumanCount cs ≤ classCap t S n * N := Nat.mul_le_mul_left _ hnh
  unfold quorumReq at hq'
  unfold classCap at hcap hle
  unfold Tier.HumanSub at hsub
  unfold humanMet
  apply decide_eq_true
  generalize humanSeats (cs.map SplitTally.honest) = HS at hle ⊢
  generalize quorumSum t S n (cs.map SplitTally.honest) = Q at hq' hle
  have eX : ∀ a b : Nat, a * b * n * S = a * b * (n * S) := fun a b => by
    simp only [Nat.mul_assoc]
  rw [eX] at hq'
  rw [eX] at hle hcap
  rw [show t.hn * n * S = t.hn * (n * S) by simp only [Nat.mul_assoc]]
  generalize n * S = X at hq' hle hcap ⊢
  have hQ : t.cd * t.qn * X ≤ t.cd * t.qd * HS + t.qd * t.cn * X * N := by omega
  have a := Nat.mul_le_mul_left t.hd hQ
  have b := Nat.mul_le_mul_right X hsub
  rw [Nat.mul_add] at a
  rw [Nat.add_mul] at b
  have e1 : t.hd * (t.cd * t.qn * X) = t.qn * t.hd * t.cd * X := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e3 : t.hd * (t.qd * t.cn * X * N) = N * (t.cn * t.hd * t.qd) * X := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e4 : t.hn * t.qd * t.cd * X = t.qd * t.cd * (t.hn * X) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : t.hd * (t.cd * t.qd * HS) = t.qd * t.cd * (t.hd * HS) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, e3, e2] at a
  rw [e4] at b
  have c : t.qd * t.cd * (t.hn * X) ≤ t.qd * t.cd * (t.hd * HS) := by omega
  exact Nat.le_of_mul_le_mul_left c (Nat.mul_pos hqd hcd)

/-- **Gate margin (the human clause is subsumed).** At a tier with `h ≤ q − N·c` and at most `N`
non-human classes, a gate flip is never caused by the human-support term alone: the impact floor
or the quorum flips as well, so `gate_margin`'s clause 1 or 2 holds. At a tier with `h > q − N·c` clause 3 can be the only cause
(see `OpenEngine/Witness/Margins.lean`). -/
theorem human_clause_subsumed {t : Tier} {N : Nat} (hWF : t.WF) (hsub : t.HumanSub N) {S : Nat}
    {valid : Bool} {n : Nat} (honest : Nat → Bool) (impact : List Ballot) (cs : List SplitTally)
    (hnh : nonHumanCount cs ≤ N)
    (hflip : gate (some t) S valid n impact (cs.map SplitTally.tally) ≠
      gate (some t) S valid n (H honest impact) (cs.map SplitTally.honest)) :
    impactMet t impact ≠ impactMet t (H honest impact) ∨
      quorumMet t S n (cs.map SplitTally.tally) ≠ quorumMet t S n (cs.map SplitTally.honest) := by
  simp only [gate] at hflip
  if hI : impactMet t impact = impactMet t (H honest impact) then
    if hQ : quorumMet t S n (cs.map SplitTally.tally) =
        quorumMet t S n (cs.map SplitTally.honest) then
      exfalso
      rw [hI, hQ] at hflip
      have hmono : humanMet t S n (cs.map SplitTally.honest) = true →
          humanMet t S n (cs.map SplitTally.tally) = true := fun h =>
        decide_eq_true (Nat.le_trans (of_decide_eq_true h)
          (Nat.mul_le_mul_left _ (humanSeats_mono (pointwise_honest cs))))
      have himp := humanMet_of_quorumMet hWF hsub (S := S) (n := n) hnh
      revert hflip hmono himp
      cases valid <;> cases decide (0 < n) <;> cases impactMet t (H honest impact) <;>
        cases quorumMet t S n (cs.map SplitTally.honest) <;>
        cases humanMet t S n (cs.map SplitTally.honest) <;>
        cases humanMet t S n (cs.map SplitTally.tally) <;> decide
    else exact Or.inr hQ
  else exact Or.inl hI

end OpenEngine


