import OpenEngine.Tails
import OpenEngine.Witness.Weaken

/-!
# Witnesses: panel tails

Small illustrative pools at a fixed adversarial share: 1 adversary in 16 and 3 in 48.
Each hypothesis is shown needed by a counterexample once it is dropped: an all-adversarial pool
against a share bound, a "seated panel" outside the drawn identities, a repeated identity among
the draws.

Large outcome spaces are never enumerated: the witnesses discharge only the hypotheses, by
`decide`, and instantiate the theorems.
-/

namespace OpenEngine.Witness.Tails
open OpenEngine OpenEngine.Tails
open OpenEngine.Witness

/-- 16 identities, one adversarial: a share of exactly 1/16. -/
def pool16 : List Bool := true :: List.replicate 15 false
/-- 48 identities, three adversarial: a share of exactly 1/16. -/
def pool48 : List Bool := List.replicate 3 true ++ List.replicate 45 false

/-! ## The share bound and the general tail arguments -/

/-- A 16-identity pool at exactly its share. -/
theorem binTail_share.wit :
    (1 + 15) ^ 4 * binTail (pool16.count true) (pool16.count false) 4 2 ≤
      pool16.length ^ 4 * binTail 1 15 4 2 :=
  binTail_share pool16 1 15 4 2 (by decide)

/-- One adversary against a share of 0. -/
theorem binTail_share.drop_hshare : ¬ weaken% binTail_share hshare := by
  intro h
  have := h [true] 0 1 1 1
  revert this; decide

theorem tail_union.wit :
    16 ^ 2 * tail (choices pool48 4) 2 ≤ choose 4 2 * 1 ^ 2 * (choices pool48 4).length :=
  tail_union pool48 4 2 1 16 (by decide)

theorem tail_union.drop_hshare : ¬ weaken% tail_union hshare := by
  intro h
  have := h [true] 1 1 0 1
  revert this; decide

/-- `tail_inclusion` has no hypothesis; an instance where it is strict: one adversary in three,
two seats, threshold 1: `2!·2 = 4 ≤ 5` sequences of two draws hold the adversary. -/
theorem tail_inclusion.wit :
    fact 2 * tail (choices [true, false, false] 2) 1 ≤ tail (seqs [true, false, false] 2) 1 :=
  tail_inclusion [true, false, false] 2 1

example : fact 2 * tail (choices [true, false, false] 2) 1 = 4 := by decide
example : tail (seqs [true, false, false] 2) 1 = 5 := by decide

/-- A 4-seat panel seated from 6 distinct draws (here, the first four). -/
theorem tail_sublist.wit :
    (choices pool48 6).countP (fun s => decide (2 ≤ (s.take 4).count true)) ≤
      tail (choices pool48 6) 2 :=
  tail_sublist pool48 6 2 (List.take 4) (fun _ => List.take_sublist _ _)

/-- A "seated panel" that is not among the drawn identities. -/
theorem tail_sublist.drop_hseat : ¬ weaken% tail_sublist hseat := by
  intro h
  have := h [false] 1 1 (fun _ => [true])
  revert this; decide

/-! ## The drawn history -/

namespace Fx
/-- Identities as a structure: `decide` on membership in a list of `Nat` uses
`Classical.choice` in Lean 4.36; on a derived `DecidableEq` structure it doesn't. -/
structure Ident where
  n : Nat
deriving DecidableEq, Repr
def i0 : Ident := ⟨0⟩
def i1 : Ident := ⟨1⟩
def i2 : Ident := ⟨2⟩
def i3 : Ident := ⟨3⟩
/-- Identity 0 is the adversary. -/
def advI (i : Ident) : Bool := i.n == 0
/-- 16 identities, identity 0 adversarial. -/
def pool16I : List Ident := (List.range 16).map Ident.mk
end Fx
open Fx

theorem perm_cons_erase_of_mem.wit : [i1, i2, i3].Perm (i2 :: [i1, i2, i3].erase i2) :=
  perm_cons_erase_of_mem (a := i2) (l := [i1, i2, i3]) (by decide)

/-- `i3 ∉ [i1, i2]`: erasing changes nothing, and `[i1, i2]` is no reordering of
`[i3, i1, i2]`. -/
theorem perm_cons_erase_of_mem.drop_5 : ¬ weaken% perm_cons_erase_of_mem 5 := by
  intro h
  have := (h (a := i3) (l := [i1, i2])).length_eq
  revert this; decide

theorem mem_erase_of_nodup.wit : i1 ≠ i2 ∧ i1 ∈ [i1, i2, i3] :=
  mem_erase_of_nodup (a := i2) (y := i1) (l := [i1, i2, i3]) (by decide) (by decide)

/-- `[i2, i2]`: erasing one `i2` leaves the other. -/
theorem mem_erase_of_nodup.drop_6 : ¬ weaken% mem_erase_of_nodup 6 := by
  intro h
  have := (h (a := i2) (y := i2) (l := [i2, i2]) (by decide)).1
  exact this rfl

theorem mem_erase_of_nodup.drop_7 : ¬ weaken% mem_erase_of_nodup 7 := by
  intro h
  have := (h (a := i2) (y := i2) (l := [i1, i2]) (by decide)).1
  exact this rfl

theorem exists_sublist_perm.wit : ∃ s : List Ident, s.Sublist [i1, i2, i3] ∧ s.Perm [i3, i1] :=
  exists_sublist_perm (pool := [i1, i2, i3]) (hist := [i3, i1]) (by decide) (by decide)

/-- A repeated identity is no reordering of a sublist of a pool that holds it once. -/
theorem exists_sublist_perm.drop_5 : ¬ weaken% exists_sublist_perm 5 := by
  intro h
  obtain ⟨s, hs, hp⟩ := h (pool := [i1]) (hist := [i1, i1]) (by decide)
  have := hs.length_le
  rw [hp.length_eq] at this
  revert this; decide

theorem exists_sublist_perm.drop_6 : ¬ weaken% exists_sublist_perm 6 := by
  intro h
  obtain ⟨s, hs, hp⟩ := h (pool := ([] : List Ident)) (hist := [i1]) (by decide)
  have := hs.length_le
  rw [hp.length_eq] at this
  revert this; decide

theorem mem_choices_of_sublist.wit : [true, false] ∈ choices [true, true, false] 2 :=
  mem_choices_of_sublist (s := [true, false]) (pool := [true, true, false])
    (.cons_cons _ (.cons _ (.cons_cons _ .slnil)))

theorem mem_choices_of_sublist.drop_4 : ¬ weaken% mem_choices_of_sublist 4 := by
  intro h
  have := h (s := [false, true]) (pool := [true, false])
  revert this; decide

/-- Four distinct draws from 16 identities, two of them seated (the adversary among them): an
outcome of the 4-seat exact draw that is the draws' own marks, with as many adversaries. -/
theorem tail_history.wit :
    ∃ s ∈ choices (pool16I.map advI) [i2, i0, i3, i1].length,
      s.Perm ([i2, i0, i3, i1].map advI) ∧ ([i0, i1].map advI).count true ≤ s.count true :=
  tail_history advI pool16I [i2, i0, i3, i1] [i0, i1] (by decide) (by decide)
    (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ .slnil))))

/-- **An identity drawn twice**: the honest `i1` appears twice among the draws.
The history `[i1, i1]` has no adversary, but the one 2-subset of the pool `[i0, i1]` has one: no
outcome of the exact draw is the history, whatever the adversary count (the conclusion ties the
outcome to the history, not only to the seated count). -/
theorem tail_history.drop_hnd : ¬ weaken% tail_history hnd := by
  intro h
  obtain ⟨s, hs, hp, -⟩ :=
      h advI [i0, i1] [i1, i1] [] (by decide) (List.Sublist.slnil.cons _ |>.cons _)
  have e : choices ([i0, i1].map advI) [i1, i1].length = [[true, false]] := rfl
  rw [e] at hs
  cases hs with
  | head =>
    have := hp.count_eq true
    revert this; decide
  | tail _ h => cases h

theorem tail_history.drop_hin : ¬ weaken% tail_history hin := by
  intro h
  obtain ⟨s, hs, -⟩ := h advI [] [i0] [] (by decide) (.cons _ .slnil)
  have e : choices (([] : List Ident).map advI) [i0].length = [] := rfl
  rw [e] at hs
  cases hs

theorem tail_history.drop_hseat : ¬ weaken% tail_history hseat := by
  intro h
  obtain ⟨s, hs, -, hc⟩ := h advI [i0, i1] [] [i0] (by decide) (by decide)
  have e : choices ([i0, i1].map advI) ([] : List Ident).length = [[]] := rfl
  rw [e] at hs
  cases hs with
  | head => revert hc; decide
  | tail _ h => cases h

end OpenEngine.Witness.Tails
