import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TranslationSchedules

/-! The two-hop Manhattan neighborhood and the eight-packet collision bound. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

/-- The nonzero offsets in the radius-two Manhattan ball in the integer lattice.
The first four are the one-hop offsets, followed by the axial and diagonal
distance-two offsets. -/
def twoHopOffset : Fin 12 → ℤ × ℤ :=
  ![(1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (-2, 0),
    (0, 2), (0, -2), (1, 1), (1, -1), (-1, 1), (-1, -1)]

def twoHopStep (m : ℕ) (d : Fin 12) : ZMod m × ZMod m :=
  ((twoHopOffset d).1, (twoHopOffset d).2)

private theorem smallIntCast_inj (m : ℕ) (hm : 5 ≤ m) {a b : ℤ}
    (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2)
    (h : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hc : ((a + 2 : ℤ) : ZMod m) = ((b + 2 : ℤ) : ZMod m) := by
    rw [Int.cast_add, Int.cast_add, h]
  have hmod := (ZMod.intCast_eq_intCast_iff' (a + 2) (b + 2) m).mp hc
  have ha' : (a + 2) % (m : ℤ) = a + 2 := Int.emod_eq_of_lt (by omega) (by omega)
  have hb' : (b + 2) % (m : ℤ) = b + 2 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [ha', hb'] at hmod
  omega

private theorem offset_coordinates (d : Fin 12) :
    (-2 ≤ (twoHopOffset d).1 ∧ (twoHopOffset d).1 ≤ 2) ∧
      (-2 ≤ (twoHopOffset d).2 ∧ (twoHopOffset d).2 ≤ 2) := by
  fin_cases d <;> decide

theorem twoHopStep_injective (m : ℕ) (hm : 5 ≤ m) : Function.Injective (twoHopStep m) := by
  intro d e h
  have hinj : ∀ i j : Fin 12, twoHopOffset i = twoHopOffset j → i = j := by decide
  apply hinj
  exact Prod.ext
    (smallIntCast_inj m hm (offset_coordinates d).1 (offset_coordinates e).1 (congrArg Prod.fst h))
    (smallIntCast_inj m hm (offset_coordinates d).2 (offset_coordinates e).2 (congrArg Prod.snd h))

theorem twoHopOffset_length (d : Fin 12) :
    (twoHopOffset d).1.natAbs + (twoHopOffset d).2.natAbs = if d.val < 4 then 1 else 2 := by
  fin_cases d <;> decide

theorem twoHopStep_ne_zero (m : ℕ) (hm : 5 ≤ m) (d : Fin 12) : twoHopStep m d ≠ 0 := by
  intro hz
  have hx0 : ((twoHopOffset d).1 : ZMod m) = 0 := congrArg Prod.fst hz
  have hy0 : ((twoHopOffset d).2 : ZMod m) = 0 := congrArg Prod.snd hz
  have hzero : -2 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 2 := by decide
  have hx := smallIntCast_inj m hm (b := 0) (offset_coordinates d).1 hzero (by simpa using hx0)
  have hy := smallIntCast_inj m hm (b := 0) (offset_coordinates d).2 hzero (by simpa using hy0)
  have hlen := twoHopOffset_length d
  simp only [hx, hy, Int.natAbs_zero, Nat.zero_add] at hlen
  split at hlen <;> omega

noncomputable def twoHopNeighbors {m : ℕ} [NeZero m] (v : ZMod m × ZMod m) :
    Finset (ZMod m × ZMod m) :=
  Finset.univ.image fun d => v - twoHopStep m d

theorem twoHopNeighbors_card {m : ℕ} [NeZero m] (hm : 5 ≤ m) (v : ZMod m × ZMod m) :
    (twoHopNeighbors v).card = 12 := by
  unfold twoHopNeighbors
  rw [Finset.card_image_of_injective]
  · simp
  · intro d e h
    exact twoHopStep_injective m hm (sub_right_injective h)

theorem twoHop_heard_card_le_eight_of_silent_neighbors {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 12)) (v : ZMod m × ZMod m)
    (silent : Finset (ZMod m × ZMod m)) (hs : silent ⊆ twoHopNeighbors v)
    (hc : 4 ≤ silent.card) (hA : ∀ u ∈ silent, A u = none) :
    (heardTransmitters (twoHopStep m) A v).card ≤ 8 := by
  classical
  have hheard : heardTransmitters (twoHopStep m) A v ⊆ twoHopNeighbors v := by
    intro u hu
    simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨d, hd⟩ := hu.2
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hd)⟩
  have hdisj : Disjoint (heardTransmitters (twoHopStep m) A v) silent := by
    refine Finset.disjoint_left.mpr fun u hu hsil => ?_
    simp [heardTransmitters, hA u hsil] at hu
  have hcard := Finset.card_le_card (Finset.union_subset hheard hs)
  rw [Finset.card_union_of_disjoint hdisj, twoHopNeighbors_card hm] at hcard
  omega

open Lean Elab Command in
run_cmd do
  for name in [``twoHopStep_injective, ``twoHopOffset_length, ``twoHopStep_ne_zero,
      ``twoHopNeighbors_card, ``twoHop_heard_card_le_eight_of_silent_neighbors] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
