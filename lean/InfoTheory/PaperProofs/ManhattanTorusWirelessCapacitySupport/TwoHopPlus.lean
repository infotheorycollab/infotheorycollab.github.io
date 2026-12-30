import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopGeometry

/-! The period-25 plus-sign schedule for the two-hop eight-collision channel. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

/-- The radius-three Manhattan ball, ordered by receiver, axial sender, and
diagonal sender so the three classes are consecutive. -/
def plusBallOffset : Fin 25 → ℤ × ℤ :=
  ![(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1),
    (3, 0), (-3, 0), (0, 3), (0, -3), (2, 0), (-2, 0), (0, 2), (0, -2), (2, 1), (-2, -1),
    (1, 1), (1, -1), (-1, 1), (-1, -1), (2, -1), (-2, 1), (1, 2), (-1, 2), (1, -2), (-1, -2)]

private def castOffset (m : ℕ) : ℤ × ℤ →+ ZMod m × ZMod m where
  toFun a := (a.1, a.2)
  map_zero' := by simp
  map_add' a b := by
    apply Prod.ext <;> simp

def plusBallStep (m : ℕ) (i : Fin 25) : ZMod m × ZMod m := castOffset m (plusBallOffset i)

private def plusOffsetClass (i : Fin 25) : ZMod 25 :=
  4 * (plusBallOffset i).1 + 3 * (plusBallOffset i).2

private theorem plusOffsetClass_bijective : Function.Bijective plusOffsetClass := by
  apply (Fintype.bijective_iff_injective_and_card plusOffsetClass).mpr
  exact ⟨by decide, by simp [ZMod.card]⟩

private noncomputable def plusOffsetEquiv : Fin 25 ≃ ZMod 25 :=
  Equiv.ofBijective plusOffsetClass plusOffsetClass_bijective

def plusResidue {m : ℕ} (hm : 25 ∣ m) : (ZMod m × ZMod m) →+ ZMod 25 where
  toFun u :=
    let f := ZMod.castHom hm (ZMod 25)
    4 * f u.1 + 3 * f u.2
  map_zero' := by simp
  map_add' a b := by
    let f := ZMod.castHom hm (ZMod 25)
    change 4 * f (a.1 + b.1) + 3 * f (a.2 + b.2) =
      (4 * f a.1 + 3 * f a.2) + (4 * f b.1 + 3 * f b.2)
    simp only [map_add]
    ring

private theorem plusResidue_step {m : ℕ} (hm : 25 ∣ m) (i : Fin 25) :
    plusResidue hm (plusBallStep m i) = plusOffsetClass i := by
  change 4 * (ZMod.castHom hm (ZMod 25)) ((plusBallOffset i).1 : ZMod m) +
    3 * (ZMod.castHom hm (ZMod 25)) ((plusBallOffset i).2 : ZMod m) = _
  simp only [map_intCast, plusOffsetClass]

/-- Each point lies in a unique radius-three tile centered on the kernel of
the residue homomorphism. -/
noncomputable def plusTileEquiv {m : ℕ} (hm : 25 ∣ m) :
    {p : ZMod m × ZMod m // plusResidue hm p = 0} × Fin 25 ≃ ZMod m × ZMod m where
  toFun p := p.1.1 + plusBallStep m p.2
  invFun u :=
    let i := plusOffsetEquiv.symm (plusResidue hm u)
    (⟨u - plusBallStep m i, by
      rw [map_sub, plusResidue_step]
      exact sub_eq_zero.mpr (plusOffsetEquiv.apply_symm_apply _).symm⟩, i)
  left_inv p := by
    have hi : plusOffsetEquiv.symm (plusResidue hm (p.1.1 + plusBallStep m p.2)) = p.2 := by
      rw [map_add, p.1.2, zero_add, plusResidue_step]
      exact plusOffsetEquiv.symm_apply_apply _
    apply Prod.ext
    · apply Subtype.ext
      change p.1.1 + plusBallStep m p.2 -
        plusBallStep m (plusOffsetEquiv.symm (plusResidue hm (p.1.1 + plusBallStep m p.2))) = p.1.1
      rw [hi, add_sub_cancel_right]
    · exact hi
  right_inv u := sub_add_cancel _ _

/-- The destination index from the appendix's exact target map.
The entries at the five receiver indices are unused. -/
def plusTarget : Fin 25 → Fin 5 :=
  ![0, 1, 2, 3, 4, 1, 2, 3, 4, 0, 0, 0, 0, 3, 4,
    0, 0, 0, 0, 1, 2, 3, 3, 4, 4]

def plusDirection : Fin 25 → Fin 12 :=
  ![0, 0, 0, 0, 0, 5, 4, 7, 6, 5, 4, 7, 6, 5, 4,
    11, 10, 9, 8, 10, 9, 11, 9, 10, 8]

private def receiverIndex : Fin 5 → Fin 25 := Fin.castLE (by decide)

private theorem plusTarget_displacement (i : Fin 25) (hi : 5 ≤ i.val) :
    plusBallOffset i + twoHopOffset (plusDirection i) = plusBallOffset (receiverIndex (plusTarget i)) := by
  have htable : ∀ j : Fin 25, 5 ≤ j.val →
      plusBallOffset j + twoHopOffset (plusDirection j) = plusBallOffset (receiverIndex (plusTarget j)) := by
    decide
  exact htable i hi

theorem plusDirection_range (i : Fin 25) (hi : 5 ≤ i.val) :
    4 ≤ (plusDirection i).val ∧ ((plusDirection i).val < 8 ↔ i.val < 15) := by
  have htable : ∀ j : Fin 25, 5 ≤ j.val →
      4 ≤ (plusDirection j).val ∧ ((plusDirection j).val < 8 ↔ j.val < 15) := by decide
  exact htable i hi

private theorem plusBallStep_target (m : ℕ) (i : Fin 25) (hi : 5 ≤ i.val) :
    plusBallStep m i + twoHopStep m (plusDirection i) = plusBallStep m (receiverIndex (plusTarget i)) := by
  change castOffset m (plusBallOffset i) + castOffset m (twoHopOffset (plusDirection i)) = _
  rw [← (castOffset m).map_add]
  exact congrArg (castOffset m) (plusTarget_displacement i hi)

noncomputable def plusSlot {m : ℕ} (hm : 25 ∣ m) :
    CompassSlot (ZMod m × ZMod m) (Fin 12) := fun u =>
  let i := ((plusTileEquiv hm).symm u).2
  if i.val < 5 then none else some (plusDirection i)

private theorem plusSlot_in_tile {m : ℕ} (hm : 25 ∣ m)
    (c : {p : ZMod m × ZMod m // plusResidue hm p = 0}) (i : Fin 25) :
    plusSlot hm (c.1 + plusBallStep m i) = if i.val < 5 then none else some (plusDirection i) := by
  change plusSlot hm (plusTileEquiv hm (c, i)) = _
  simp [plusSlot]

private theorem plusOffsets_neighbor (i j : Fin 5) (h : i ≠ j) :
    ∃ d : Fin 12,
      plusBallOffset (receiverIndex i) - twoHopOffset d = plusBallOffset (receiverIndex j) := by
  have htable : ∀ a b : Fin 5, a ≠ b → ∃ d : Fin 12,
      plusBallOffset (receiverIndex a) - twoHopOffset d = plusBallOffset (receiverIndex b) := by decide
  exact htable i j h

theorem plusSlot_heard_le {m : ℕ} [NeZero m] (hm : 25 ∣ m)
    (c : {p : ZMod m × ZMod m // plusResidue hm p = 0}) (i : Fin 5) :
    (heardTransmitters (twoHopStep m) (plusSlot hm)
      (c.1 + plusBallStep m (receiverIndex i))).card ≤ 8 := by
  classical
  have hsize : 5 ≤ m := by
    have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
    exact (by decide : 5 ≤ 25).trans (Nat.le_of_dvd hpos hm)
  let others : Finset (Fin 5) := Finset.univ.erase i
  let locate := fun j : Fin 5 => c.1 + plusBallStep m (receiverIndex j)
  let silent := others.image locate
  refine twoHop_heard_card_le_eight_of_silent_neighbors hsize _ _ silent ?_ ?_ ?_
  · intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    have hij := (Finset.mem_erase.mp hj).1
    obtain ⟨d, hd⟩ := plusOffsets_neighbor i j hij.symm
    refine Finset.mem_image.mpr ⟨d, Finset.mem_univ _, ?_⟩
    have he := congrArg (castOffset m) hd
    rw [map_sub] at he
    change plusBallStep m (receiverIndex i) - twoHopStep m d = plusBallStep m (receiverIndex j) at he
    change c.1 + plusBallStep m (receiverIndex i) - twoHopStep m d =
      c.1 + plusBallStep m (receiverIndex j)
    rw [add_sub_assoc, he]
  · have hinj : Function.Injective locate := by
      intro j k h
      have hp : (c, receiverIndex j) = (c, receiverIndex k) := (plusTileEquiv hm).injective h
      exact Fin.ext (congrArg (fun p => p.2.val) hp)
    rw [show silent.card = others.card from Finset.card_image_of_injective _ hinj]
    simp [others]
  · intro u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    change plusSlot hm (c.1 + plusBallStep m (receiverIndex j)) = none
    rw [plusSlot_in_tile, ite_eq_left (show (receiverIndex j).val < 5 from j.isLt)]

theorem plusSlot_delivers_distance_two {m : ℕ} [NeZero m] (hm : 25 ∣ m)
    (c : {p : ZMod m × ZMod m // plusResidue hm p = 0}) (i : Fin 25) (hi : 5 ≤ i.val) :
    4 ≤ (plusDirection i).val ∧
    collisionLinkSucceeds (twoHopStep m) 8 (plusSlot hm)
      (c.1 + plusBallStep m i, c.1 + plusBallStep m (receiverIndex (plusTarget i))) := by
  refine ⟨(plusDirection_range i hi).1, ⟨?_, ?_, plusSlot_heard_le hm c (plusTarget i)⟩⟩
  · refine ⟨plusDirection i, ?_, ?_⟩
    · rw [plusSlot_in_tile, ite_eq_right (Nat.not_lt.mpr hi)]
    · rw [add_assoc, plusBallStep_target _ _ hi]
  · rw [plusSlot_in_tile, ite_eq_left (show (receiverIndex (plusTarget i)).val < 5 from (plusTarget i).isLt)]

open Lean Elab Command in
run_cmd do
  for name in [``plusDirection_range, ``plusSlot_heard_le, ``plusSlot_delivers_distance_two] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
