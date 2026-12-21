import Refinement.Aggregate

/-!
# Refinement: the gate

`rust/src/gate.rs` against `OpenEngine.Gate` (`seats`, `capSeat`, `quorumSum`, `humanSeats`,
`impactMet`, `quorumMet`, `humanMet`, `gate`).

**Sizes.** The Rust gate computes in `u128` and does not check its inputs, so `gate_refines`
assumes `GateBounds`: the tier's fractions, `n` and `S` at most `2^16`, every class's supporters
and effective size at most `2^32`, at most `2^16` classes, and the impact ballots' total weight
within `u64`. Under them no product or sum overflows, and the Rust result is exactly
`OpenEngine.gate`.
-/

open Aeneas Aeneas.Std Result open_engine
open OpenEngine

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Refinement.GateR

/-! ## The abstraction and the bounds -/

/-- A Rust class tally as the specification's. -/
def toTally (c : gate.ClassTally) : ClassTally := ⟨c.k.val, c.neff.val, c.sup.val, c.human⟩

/-- A Rust tier as the specification's. -/
def toTier (t : gate.Tier) : Tier :=
  ⟨t.qn.val, t.qd.val, t.cn.val, t.cd.val, t.hn.val, t.hd.val, t.tau.val, t.rho_n.val, t.rho_d.val⟩

/-- A Rust ballot as the specification's. -/
abbrev toB := Refinement.toSpec

/-- **The gate's size bounds.** -/
structure GateBounds (t : Tier) (S n : Nat) (impact : List OpenEngine.Ballot)
    (cs : List ClassTally) : Prop where
  qn : t.qn ≤ 2 ^ 16
  qd : t.qd ≤ 2 ^ 16
  cn : t.cn ≤ 2 ^ 16
  cd : t.cd ≤ 2 ^ 16
  hn : t.hn ≤ 2 ^ 16
  hd : t.hd ≤ 2 ^ 16
  S : S ≤ 2 ^ 16
  n : n ≤ 2 ^ 16
  len : cs.length ≤ 2 ^ 16
  sup : ∀ K ∈ cs, K.sup ≤ 2 ^ 32
  neff : ∀ K ∈ cs, K.neff ≤ 2 ^ 32
  W : W impact ≤ U64.max

/-! ## Generic loops -/

/-- A fold body read through an abstraction `abs`, under an invariant `Inv` (what keeps its
arithmetic in range): at `(a, i)` it ends at the end, and otherwise steps to `i + 1` with
`abs a' = g (abs a) l[i]`, keeping the invariant. -/
def FoldBodyA {α β γ : Type} (l : List α) (abs : β → γ) (g : γ → α → γ) (Inv : β → Nat → Prop)
    (body : β × Usize → Result (ControlFlow (β × Usize) β)) : Prop :=
  ∀ (a : β) (i : Usize), i.val ≤ l.length → Inv a i.val → body (a, i) ⦃ r => match r with
    | .done a' => a' = a ∧ l.length ≤ i.val
    | .cont (a', j) => j.val = i.val + 1 ∧ ∃ h : i.val < l.length,
        abs a' = g (abs a) (l[i.val]'h) ∧ Inv a' (i.val + 1) ⦄

/-- **A fold** under an invariant is `List.foldl` over the suffix, through the abstraction. -/
theorem foldA_spec {α β γ : Type} (l : List α) (abs : β → γ) (g : γ → α → γ) (Inv : β → Nat → Prop)
    (body : β × Usize → Result (ControlFlow (β × Usize) β)) (hb : FoldBodyA l abs g Inv body)
    (a0 : β) (i0 : Usize) (hi0 : i0.val ≤ l.length) (hinv : Inv a0 i0.val) :
    loop body (a0, i0) ⦃ a => abs a = (l.drop i0.val).foldl g (abs a0) ⦄ := by
  apply loop.spec_decr_nat (measure := fun (x : β × Usize) => l.length - x.2.val)
    (inv := fun (x : β × Usize) => x.2.val ≤ l.length ∧ Inv x.1 x.2.val ∧
      (l.drop i0.val).foldl g (abs a0) = (l.drop x.2.val).foldl g (abs x.1))
  · rintro ⟨a, k⟩ ⟨hk, hI, heq⟩
    simp only at hk hI heq
    refine WP.spec_mono (hb a k hk hI) ?_
    intro r hr
    cases r with
    | done a' =>
      obtain ⟨rfl, hend⟩ := hr
      rw [heq, List.drop_eq_nil_of_le hend]; rfl
    | cont x =>
      obtain ⟨a', j⟩ := x
      obtain ⟨hj, hlt, habs, hI'⟩ := hr
      refine ⟨⟨by simp only; omega, by simp only; rw [hj]; exact hI', ?_⟩, by simp only; omega⟩
      simp only
      rw [heq, List.drop_eq_getElem_cons hlt, List.foldl_cons, hj, habs]
  · exact ⟨hi0, hinv, rfl⟩

theorem foldl_add {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : Nat), l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_add f l]; omega

/-- The invariant of a `u128` sum loop: the rest's sum fits. -/
def SumInv {α : Type} (l : List α) (f : α → Nat) (a : U128) (i : Nat) : Prop :=
  a.val + ((l.drop i).map f).sum ≤ U128.max

/-- **A `u128` sum** adds the suffix's terms, when the total fits. -/
theorem sum128_spec {α : Type} (l : List α) (f : α → Nat)
    (body : U128 × Usize → Result (ControlFlow (U128 × Usize) U128))
    (hb : FoldBodyA l (fun a : U128 => a.val) (fun acc x => acc + f x) (SumInv l f) body)
    (hfit : (l.map f).sum ≤ U128.max) :
    loop body (0#u128, 0#usize) ⦃ a => a.val = (l.map f).sum ⦄ := by
  refine WP.spec_mono (foldA_spec l _ _ _ body hb 0#u128 0#usize (by simp)
    (by simp [SumInv]; exact hfit)) ?_
  intro a ha
  rw [ha, foldl_add]; simp

/-- A sum body's step: the rest's sum fits after adding `l[i]`. -/
theorem sumInv_step {α : Type} {l : List α} {f : α → Nat} {a : U128} {i : Nat}
    (h : i < l.length) (hI : SumInv l f a i) :
    a.val + f l[i] ≤ U128.max ∧
      ∀ a' : U128, a'.val = a.val + f l[i] → SumInv l f a' (i + 1) := by
  unfold SumInv at *
  rw [List.drop_eq_getElem_cons h, List.map_cons, List.sum_cons] at hI
  exact ⟨by omega, fun a' ha' => by rw [ha']; omega⟩

theorem sum_le_len_mul {α : Type} (f : α → Nat) (B : Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := sum_le_len_mul f B l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (List.mem_cons_self ..)
    omega

theorem u128_max_eq : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.rMax, U128.numBits]

/-! ## The specification's sums, as lists -/

theorem quorumSum_eq (t : Tier) (S n : Nat) :
    ∀ cs : List ClassTally, quorumSum t S n cs = (cs.map (capSeat t S n)).sum
  | [] => rfl
  | K :: l => by simp only [quorumSum, List.map_cons, List.sum_cons, quorumSum_eq t S n l]

def humanPart (K : ClassTally) : Nat := if K.human then seats K else 0

theorem humanSeats_eq : ∀ cs : List ClassTally, humanSeats cs = (cs.map humanPart).sum
  | [] => rfl
  | K :: l => by simp only [humanSeats, List.map_cons, List.sum_cons, humanSeats_eq l, humanPart]

theorem seats_le {K : ClassTally} (hs : K.sup ≤ 2 ^ 32) (hn : K.neff ≤ 2 ^ 32) :
    seats K ≤ 2 ^ 64 := by
  unfold seats
  refine Nat.le_trans (Nat.div_le_self _ _) ?_
  calc K.sup * K.neff ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul hs hn
    _ = 2 ^ 64 := by norm_num

/-! ## The arithmetic -/

theorem seats_spec (c : gate.ClassTally) : gate.seats c ⦃ r => r.val = seats (toTally c) ⦄ := by
  unfold gate.seats
  split
  · next h => simp only [WP.spec_ok]; simp [seats, toTally, h]
  · next h =>
    step*
    simp_all [seats, toTally]

theorem cap_at128_spec (c x : U128) :
    gate.cap_at128 c x ⦃ r => r.val = capAt c.val x.val ⦄ := by
  unfold gate.cap_at128 capAt
  split
  · next h => have : x.val ≤ c.val := h; simp [this]
  · next h => have : ¬ x.val ≤ c.val := h; simp [this]

/-- A product of four factors, each at most `2^16`, in `u128`. -/
theorem mul4_spec (a b c d : U64) (ha : a.val ≤ 2 ^ 16) (hb : b.val ≤ 2 ^ 16)
    (hc : c.val ≤ 2 ^ 16) (hd : d.val ≤ 2 ^ 16) :
    (do
      let i ← lift (UScalar.cast .U128 a)
      let i1 ← lift (UScalar.cast .U128 b)
      let i2 ← i * i1
      let i3 ← lift (UScalar.cast .U128 c)
      let i4 ← i2 * i3
      let i5 ← lift (UScalar.cast .U128 d)
      i4 * i5 : Result U128) ⦃ r => r.val = a.val * b.val * c.val * d.val ⦄ := by
  have h1 : a.val * b.val ≤ 2 ^ 32 := by
    calc a.val * b.val ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul ha hb
      _ = 2 ^ 32 := by norm_num
  have h2 : a.val * b.val * c.val ≤ 2 ^ 48 := by
    calc a.val * b.val * c.val ≤ 2 ^ 32 * 2 ^ 16 := Nat.mul_le_mul h1 hc
      _ = 2 ^ 48 := by norm_num
  have h3 : a.val * b.val * c.val * d.val ≤ 2 ^ 64 := by
    calc a.val * b.val * c.val * d.val ≤ 2 ^ 48 * 2 ^ 16 := Nat.mul_le_mul h2 hd
      _ = 2 ^ 64 := by norm_num
  have hm := u128_max_eq
  step*
  all_goals simp_all [U64.cast_U128_val_eq]; omega

theorem class_cap_spec (t : gate.Tier) (s n : U64) (hb : (toTier t).qd ≤ 2 ^ 16)
    (hc : (toTier t).cn ≤ 2 ^ 16) (hn : n.val ≤ 2 ^ 16) (hs : s.val ≤ 2 ^ 16) :
    gate.class_cap t s n ⦃ r => r.val = classCap (toTier t) s.val n.val ⦄ := by
  unfold gate.class_cap classCap
  exact mul4_spec t.qd t.cn n s hb hc hn hs

theorem quorum_req_spec (t : gate.Tier) (s n : U64) (hb : (toTier t).cd ≤ 2 ^ 16)
    (hc : (toTier t).qn ≤ 2 ^ 16) (hn : n.val ≤ 2 ^ 16) (hs : s.val ≤ 2 ^ 16) :
    gate.quorum_req t s n ⦃ r => r.val = quorumReq (toTier t) s.val n.val ⦄ := by
  unfold gate.quorum_req quorumReq
  exact mul4_spec t.cd t.qn n s hb hc hn hs

/-- A class's capped contribution, under the bounds: it is at most `2^96`. -/
theorem cap_seat_spec (t : gate.Tier) (s n : U64) (c : gate.ClassTally)
    (hqd : (toTier t).qd ≤ 2 ^ 16) (hcn : (toTier t).cn ≤ 2 ^ 16) (hcd : (toTier t).cd ≤ 2 ^ 16)
    (hn : n.val ≤ 2 ^ 16) (hs : s.val ≤ 2 ^ 16) (hK : seats (toTally c) ≤ 2 ^ 64) :
    gate.cap_seat t s n c ⦃ r => r.val = capSeat (toTier t) s.val n.val (toTally c) ⦄ := by
  unfold gate.cap_seat capSeat
  have hm := u128_max_eq
  have hcd' := U64.cast_U128_val_eq t.cd
  have hqd' := U64.cast_U128_val_eq t.qd
  step with class_cap_spec t s n hqd hcn hn hs as ⟨cap, hcap⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hcq : t.cd.val * t.qd.val ≤ 2 ^ 32 := by
    calc t.cd.val * t.qd.val ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hcd hqd
      _ = 2 ^ 32 := by norm_num
  step as ⟨i3, hi3⟩
  step with seats_spec c as ⟨i4, hi4⟩
  have hp : i3.val * i4.val ≤ 2 ^ 96 := by
    rw [hi3, hi1, hi2, hcd', hqd', hi4]
    calc t.cd.val * t.qd.val * seats (toTally c) ≤ 2 ^ 32 * 2 ^ 64 := Nat.mul_le_mul hcq hK
      _ = 2 ^ 96 := by norm_num
  step as ⟨i5, hi5⟩
  step with cap_at128_spec cap i5 as ⟨r, hr⟩
  rw [hr, hcap, hi5, hi3, hi1, hi2, hcd', hqd', hi4]
  rfl

/-! ## The sums -/

theorem quorum_sum_body (t : gate.Tier) (s n : U64) (cs : Slice gate.ClassTally)
    (hqd : (toTier t).qd ≤ 2 ^ 16) (hcn : (toTier t).cn ≤ 2 ^ 16) (hcd : (toTier t).cd ≤ 2 ^ 16)
    (hn : n.val ≤ 2 ^ 16) (hs : s.val ≤ 2 ^ 16)
    (hK : ∀ x ∈ cs.val, seats (toTally x) ≤ 2 ^ 64) :
    FoldBodyA cs.val (fun a : U128 => a.val)
      (fun acc x => acc + capSeat (toTier t) s.val n.val (toTally x))
      (SumInv cs.val (fun x => capSeat (toTier t) s.val n.val (toTally x)))
      (fun x => gate.quorum_sum_loop.body t s n cs x.1 x.2) := by
  intro a i hi hI
  unfold gate.quorum_sum_loop.body
  simp only
  split
  · next hlt =>
    have hlt' : i.val < cs.val.length := by scalar_tac
    step as ⟨c, hc⟩
    step with cap_seat_spec t s n c hqd hcn hcd hn hs
      (hK c (by rw [hc]; exact List.getElem_mem hlt')) as ⟨v, hv⟩
    obtain ⟨hfit, hnext⟩ := sumInv_step hlt' hI
    have hfit' : a.val + v.val ≤ U128.max := by rw [hv, hc]; exact hfit
    step as ⟨acc1, hacc⟩
    step as ⟨i2, hi2⟩
    exact ⟨hi2, hlt', by rw [hacc, hv, hc], hnext _ (by rw [hacc, hv, hc])⟩
  · next hge =>
    simp only [WP.spec_ok]
    exact ⟨trivial, by scalar_tac⟩

theorem quorum_sum_spec (t : gate.Tier) (s n : U64) (cs : Slice gate.ClassTally)
    (hqd : (toTier t).qd ≤ 2 ^ 16) (hcn : (toTier t).cn ≤ 2 ^ 16) (hcd : (toTier t).cd ≤ 2 ^ 16)
    (hn : n.val ≤ 2 ^ 16) (hs : s.val ≤ 2 ^ 16)
    (hK : ∀ x ∈ cs.val, seats (toTally x) ≤ 2 ^ 64)
    (hfit : (cs.val.map (fun x => capSeat (toTier t) s.val n.val (toTally x))).sum ≤ U128.max) :
    gate.quorum_sum t s n cs ⦃ r => r.val =
        quorumSum (toTier t) s.val n.val (cs.val.map toTally) ⦄ := by
  unfold gate.quorum_sum gate.quorum_sum_loop
  refine WP.spec_mono (sum128_spec _ _ _ (quorum_sum_body t s n cs hqd hcn hcd hn hs hK) hfit) ?_
  intro r hr; rw [hr, quorumSum_eq, List.map_map]; rfl

theorem human_seats_body (cs : Slice gate.ClassTally) :
    FoldBodyA cs.val (fun a : U128 => a.val) (fun acc x => acc + humanPart (toTally x))
      (SumInv cs.val (fun x => humanPart (toTally x)))
      (fun x => gate.human_seats_loop.body cs x.1 x.2) := by
  intro a i hi hI
  unfold gate.human_seats_loop.body
  simp only
  split
  · next hlt =>
    have hlt' : i.val < cs.val.length := by scalar_tac
    step as ⟨c, hc⟩
    obtain ⟨hfit, hnext⟩ := sumInv_step hlt' hI
    split
    · next hh =>
      step with seats_spec c as ⟨v, hv⟩
      have hpart : humanPart (toTally cs.val[i.val]) = v.val := by
        rw [← hc, hv]; simp [humanPart, toTally, hh]
      have hfit' : a.val + v.val ≤ U128.max := by rw [← hpart]; exact hfit
      step as ⟨acc1, hacc⟩
      step as ⟨i2, hi2⟩
      exact ⟨hi2, hlt', by rw [hacc, hpart], hnext _ (by rw [hacc, hpart])⟩
    · next hh =>
      have hpart : humanPart (toTally cs.val[i.val]) = 0 := by
        rw [← hc]; simp [humanPart, toTally, hh]
      step as ⟨i2, hi2⟩
      exact ⟨hi2, hlt', by rw [hpart]; simp, hnext _ (by rw [hpart]; simp)⟩
  · next hge =>
    simp only [WP.spec_ok]
    exact ⟨trivial, by scalar_tac⟩

theorem human_seats_spec (cs : Slice gate.ClassTally)
    (hfit : (cs.val.map (fun x => humanPart (toTally x))).sum ≤ U128.max) :
    gate.human_seats cs ⦃ r => r.val = humanSeats (cs.val.map toTally) ⦄ := by
  unfold gate.human_seats gate.human_seats_loop
  refine WP.spec_mono (sum128_spec _ _ _ (human_seats_body cs) hfit) ?_
  intro r hr; rw [hr, humanSeats_eq, List.map_map]; rfl

/-! ## The three tests -/

theorem impact_met_spec (t : gate.Tier) (impact : Slice open_engine.Ballot)
    (hW : W (impact.val.map toB) ≤ U64.max) :
    gate.impact_met t impact ⦃ r => r = impactMet (toTier t) (impact.val.map toB) ⦄ := by
  unfold gate.impact_met impactMet
  step with Refinement.Aggregate.quantile_counted_refines t.rho_n t.rho_d impact hW as ⟨o, ho⟩
  simp only [toTier] at ho ⊢
  rw [← ho]
  cases o with
  | none => simp
  | some g => simp only [WP.spec_ok, Option.map_some]; exact decide_eq_decide.mpr (IScalar.le_equiv _ _)

theorem quorum_met_spec (t : gate.Tier) (s n : U64) (cs : Slice gate.ClassTally)
    (hqn : (toTier t).qn ≤ 2 ^ 16) (hqd : (toTier t).qd ≤ 2 ^ 16) (hcn : (toTier t).cn ≤ 2 ^ 16)
    (hcd : (toTier t).cd ≤ 2 ^ 16) (hn : n.val ≤ 2 ^ 16) (hs : s.val ≤ 2 ^ 16)
    (hK : ∀ x ∈ cs.val, seats (toTally x) ≤ 2 ^ 64)
    (hfit : (cs.val.map (fun x => capSeat (toTier t) s.val n.val (toTally x))).sum ≤ U128.max) :
    gate.quorum_met t s n cs ⦃ r => r = quorumMet (toTier t) s.val n.val (cs.val.map toTally) ⦄ :=
        by
  unfold gate.quorum_met quorumMet
  step with quorum_req_spec t s n hcd hqn hn hs as ⟨q, hq⟩
  step with quorum_sum_spec t s n cs hqd hcn hcd hn hs hK hfit as ⟨y, hy⟩
  rw [decide_eq_decide, UScalar.le_equiv, hq, hy]

theorem human_met_spec (t : gate.Tier) (s n : U64) (cs : Slice gate.ClassTally)
    (hhn : (toTier t).hn ≤ 2 ^ 16) (hhd : (toTier t).hd ≤ 2 ^ 16)
    (hn : n.val ≤ 2 ^ 16) (hs : s.val ≤ 2 ^ 16)
    (hH : humanSeats (cs.val.map toTally) ≤ 2 ^ 96) :
    gate.human_met t s n cs ⦃ r => r = humanMet (toTier t) s.val n.val (cs.val.map toTally) ⦄ := by
  unfold gate.human_met humanMet
  have hhn' := U64.cast_U128_val_eq t.hn
  have hn' := U64.cast_U128_val_eq n
  have hs' := U64.cast_U128_val_eq s
  have hhd' := U64.cast_U128_val_eq t.hd
  have hm := u128_max_eq
  have hfit : (cs.val.map (fun x => humanPart (toTally x))).sum ≤ U128.max := by
    have e : cs.val.map (fun x => humanPart (toTally x)) = (cs.val.map toTally).map humanPart := by
      rw [List.map_map]; rfl
    rw [e, ← humanSeats_eq]; omega
  have h1 : t.hn.val * n.val ≤ 2 ^ 32 := by
    calc t.hn.val * n.val ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hhn hn
      _ = 2 ^ 32 := by norm_num
  have h2 : t.hn.val * n.val * s.val ≤ 2 ^ 48 := by
    calc t.hn.val * n.val * s.val ≤ 2 ^ 32 * 2 ^ 16 := Nat.mul_le_mul h1 hs
      _ = 2 ^ 48 := by norm_num
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  · rw [hi2, hi, hi1, hi3, hhn', hn', hs']; omega
  step as ⟨i5, hi5⟩
  step with human_seats_spec cs hfit as ⟨h, hh⟩
  have hb : i5.val * h.val ≤ U128.max := by
    rw [hi5, hhd', hh, hm]
    have : t.hd.val * humanSeats (cs.val.map toTally) ≤ 2 ^ 16 * 2 ^ 96 := Nat.mul_le_mul hhd hH
    omega
  step as ⟨i7, hi7⟩
  have e1 : i4.val = t.hn.val * n.val * s.val := by rw [hi4, hi2, hi, hi1, hi3, hhn', hn', hs']
  have e2 : i7.val = t.hd.val * humanSeats (cs.val.map toTally) := by rw [hi7, hi5, hhd', hh]
  rw [decide_eq_decide, UScalar.le_equiv, e1, e2]
  rfl

/-! ## The gate -/

/-- **`gate` refines `OpenEngine.gate`** under `GateBounds` (with no tier, under no hypothesis). -/
theorem gate_refines (tier : Option gate.Tier) (s : U64) (valid : Bool) (n : U64)
    (impact : Slice open_engine.Ballot) (cs : Slice gate.ClassTally)
    (hb : ∀ t, tier = some t →
      GateBounds (toTier t) s.val n.val (impact.val.map toB) (cs.val.map toTally)) :
    gate.gate tier s valid n impact cs ⦃ r =>
      r = OpenEngine.gate (tier.map toTier) s.val valid n.val (impact.val.map toB)
        (cs.val.map toTally) ⦄ := by
  unfold gate.gate
  cases tier with
  | none => simp [OpenEngine.gate]
  | some t =>
    have B := hb t rfl
    have hl : cs.val.length ≤ 2 ^ 16 := by simpa using B.len
    have hK : ∀ x ∈ cs.val, seats (toTally x) ≤ 2 ^ 64 := fun x hx =>
      seats_le (B.sup _ (List.mem_map_of_mem hx)) (B.neff _ (List.mem_map_of_mem hx))
    simp only [Option.map_some, OpenEngine.gate]
    split
    · next hv =>
      subst hv
      split
      · next h0 =>
        have hn0 : 0 < n.val := by scalar_tac
        step with impact_met_spec t impact B.W as ⟨b, hbm⟩
        split
        · next hi =>
          have hcap : (cs.val.map (fun x => capSeat (toTier t) s.val n.val (toTally x))).sum
              ≤ U128.max := by
            have h1 := sum_le_len_mul (fun x => capSeat (toTier t) s.val n.val (toTally x))
              (2 ^ 96) cs.val (fun x hx => by
                unfold capSeat
                refine Nat.le_trans (capAt_le_self _ _) ?_
                have hcq : (toTier t).cd * (toTier t).qd ≤ 2 ^ 32 := by
                  calc (toTier t).cd * (toTier t).qd ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul B.cd B.qd
                    _ = 2 ^ 32 := by norm_num
                calc (toTier t).cd * (toTier t).qd * seats (toTally x) ≤ 2 ^ 32 * 2 ^ 64 :=
                      Nat.mul_le_mul hcq (hK x hx)
                  _ = 2 ^ 96 := by norm_num)
            have h2 : cs.val.length * 2 ^ 96 ≤ 2 ^ 16 * 2 ^ 96 := Nat.mul_le_mul_right _ hl
            rw [u128_max_eq]; omega
          step with quorum_met_spec t s n cs B.qn B.qd B.cn B.cd B.n B.S hK hcap as ⟨q, hq⟩
          split
          · next hqt =>
            have hH : humanSeats (cs.val.map toTally) ≤ 2 ^ 96 := by
              rw [humanSeats_eq]
              have h1 := sum_le_len_mul humanPart (2 ^ 64) (cs.val.map toTally) (fun K hK0 => by
                unfold humanPart; split
                · exact seats_le (B.sup K hK0) (B.neff K hK0)
                · exact Nat.zero_le _)
              simp only [List.length_map] at h1
              have h2 : cs.val.length * 2 ^ 64 ≤ 2 ^ 16 * 2 ^ 64 := Nat.mul_le_mul_right _ hl
              omega
            step with human_met_spec t s n cs B.hn B.hd B.n B.S hH as ⟨h, hh⟩
            simp_all
          · next hqt => simp_all
        · next hi => simp_all
      · next h0 =>
        have : n.val = 0 := by scalar_tac
        simp [this]
    · next hv => simp_all

end Refinement.GateR
