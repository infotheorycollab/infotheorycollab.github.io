import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusGeometry

/-! A short run of consecutive cyclic coordinates has a unique anchor. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

variable {m : ℕ} [NeZero m]

def fadingCyclicRun (n : ℕ) (x : ZMod m) : Set (ZMod m) :=
  Set.range (fun j : Fin n => x + (j.val : ZMod m))

theorem fadingCyclicRun_ncard {n : ℕ} (hn : n ≤ m) (x : ZMod m) : (fadingCyclicRun n x).ncard = n := by
  have h : Function.Injective (fun j : Fin n => x + (j.val : ZMod m)) := by
    intro i j hij
    have h := congrArg ZMod.val (add_left_cancel hij)
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hn), ZMod.val_natCast_of_lt (j.isLt.trans_le hn)] at h
    exact Fin.ext h
  simpa [fadingCyclicRun, Nat.card_eq_fintype_card] using Set.ncard_range_of_injective h

theorem fadingCyclicRun_start_eq {n : ℕ} (hn : 0 < n) (hnm : n < m) {x y : ZMod m}
    (h : fadingCyclicRun n x = fadingCyclicRun n y) : x = y := by
  have hx : x ∈ fadingCyclicRun n x := ⟨⟨0, hn⟩, by simp⟩
  rw [h] at hx
  obtain ⟨j, hj⟩ := hx
  change y + (j.val : ZMod m) = x at hj
  by_cases hz : j.val = 0
  · simpa [hz] using hj.symm
  · have hprev : x-1 ∈ fadingCyclicRun n y := by
      refine ⟨⟨j.val-1, by omega⟩, ?_⟩
      change y + ((j.val-1 : ℕ) : ZMod m) = x-1
      rw [Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one, ← add_sub_assoc, hj]
    rw [← h] at hprev
    obtain ⟨k, hk⟩ := hprev
    change x + (k.val : ZMod m) = x-1 at hk
    have hzero : ((k.val+1 : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination hk
    have hzval := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt (by omega : k.val+1 < m), ZMod.val_zero] at hzval
    omega

open Lean Elab Command in
run_cmd do
  for n in [``fadingCyclicRun_ncard, ``fadingCyclicRun_start_eq] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
