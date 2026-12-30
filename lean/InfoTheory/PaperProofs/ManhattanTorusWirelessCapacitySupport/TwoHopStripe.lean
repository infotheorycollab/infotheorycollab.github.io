import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopGeometry

/-! The vertical-stripe schedule at every side length, including the wrap seam. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

def stripeReceiver {m : ℕ} (x : ZMod m) : Prop := x.val % 5 = 0

instance {m : ℕ} : DecidablePred (stripeReceiver (m := m)) :=
  fun x => inferInstanceAs (Decidable (x.val % 5 = 0))

/-- The intended distance-two direction from a transmitter. Test the east
wrap seam together with the nearest-column test. -/
def stripeSlot (m : ℕ) : CompassSlot (ZMod m × ZMod m) (Fin 12) := fun u =>
  let x := u.1.val
  if x % 5 = 0 then none
  else if x % 5 = 1 then some 10
  else if x % 5 = 4 ∨ x + 1 = m then some 8
  else if x % 5 = 2 then some 5
  else some 4

theorem stripeSlot_silent_iff {m : ℕ} (u : ZMod m × ZMod m) :
    stripeSlot m u = none ↔ stripeReceiver u.1 := by
  by_cases hz : u.1.val % 5 = 0
  · simp [stripeSlot, stripeReceiver, hz]
  · simp only [stripeSlot, stripeReceiver, hz, if_false, iff_false]
    split
    · simp
    · split
      · simp
      · split <;> simp

private theorem stripeReceiver_natCast {m : ℕ} [NeZero m] {x : ℕ}
    (hx : x ≤ m) (h : x % 5 = 0) : stripeReceiver (x : ZMod m) := by
  unfold stripeReceiver
  rw [ZMod.val_natCast]
  rcases lt_or_eq_of_le hx with hl | rfl
  · rwa [Nat.mod_eq_of_lt hl]
  · simp

private theorem stripeSlot_target {m : ℕ} [NeZero m] {u : ZMod m × ZMod m}
    {d : Fin 12} (hu : stripeSlot m u = some d) :
    4 ≤ d.val ∧ stripeReceiver (u + twoHopStep m d).1 := by
  have hlt := u.1.val_lt
  simp only [stripeSlot] at hu
  split at hu
  · cases hu
  rename_i hn
  split at hu
  · rename_i hmod
    have hd : d = 10 := (Option.some.inj hu).symm
    subst d
    refine ⟨by decide, ?_⟩
    have he : (u + twoHopStep m 10).1 = ((u.1.val - 1 : ℕ) : ZMod m) := by
      change u.1 + ((-1 : ℤ) : ZMod m) = _
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
      simp [sub_eq_add_neg]
    rw [he]
    exact stripeReceiver_natCast (by omega) (by omega)
  rename_i hnotone
  split at hu
  · rename_i hnear
    have hd : d = 8 := (Option.some.inj hu).symm
    subst d
    refine ⟨by decide, ?_⟩
    have he : (u + twoHopStep m 8).1 = ((u.1.val + 1 : ℕ) : ZMod m) := by
      change u.1 + ((1 : ℤ) : ZMod m) = _
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      simp
    rw [he]
    rcases hnear with hfour | hwrap
    · exact stripeReceiver_natCast (by omega) (by omega)
    · rw [hwrap, ZMod.natCast_self]
      simp [stripeReceiver]
  rename_i hnotnear
  split at hu
  · rename_i htwo
    have hd : d = 5 := (Option.some.inj hu).symm
    subst d
    refine ⟨by decide, ?_⟩
    have he : (u + twoHopStep m 5).1 = ((u.1.val - 2 : ℕ) : ZMod m) := by
      change u.1 + ((-2 : ℤ) : ZMod m) = _
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
      simp [sub_eq_add_neg]
    rw [he]
    exact stripeReceiver_natCast (by omega) (by omega)
  rename_i hnottwo
  have hd : d = 4 := (Option.some.inj hu).symm
  subst d
  refine ⟨by decide, ?_⟩
  have he : (u + twoHopStep m 4).1 = ((u.1.val + 2 : ℕ) : ZMod m) := by
    change u.1 + ((2 : ℤ) : ZMod m) = _
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    simp
  rw [he]
  push Not at hnotnear
  exact stripeReceiver_natCast (by omega) (by omega)

/-- The four vertical neighbors of a stripe receiver also listen, so at most
eight physical neighbors can transmit to it or across it. -/
theorem stripeSlot_heard_le {m : ℕ} [NeZero m] (hm : 5 ≤ m) (v : ZMod m × ZMod m)
    (hv : stripeReceiver v.1) :
    (heardTransmitters (twoHopStep m) (stripeSlot m) v).card ≤ 8 := by
  classical
  let dirs : Finset (Fin 12) := {2, 3, 6, 7}
  let silent := dirs.image fun d => v - twoHopStep m d
  refine twoHop_heard_card_le_eight_of_silent_neighbors hm _ _ silent ?_ ?_ ?_
  · intro u hu
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
  · rw [show silent.card = dirs.card from
      Finset.card_image_of_injective _ (fun d e h =>
        twoHopStep_injective m hm (sub_right_injective h))]
    decide
  · intro u hu
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    rw [stripeSlot_silent_iff]
    have hz : (twoHopOffset d).1 = 0 := by
      have htable : ∀ j : Fin 12, j ∈ dirs → (twoHopOffset j).1 = 0 := by decide
      exact htable d hd
    change stripeReceiver (v.1 - ((twoHopOffset d).1 : ZMod m))
    simpa [hz] using hv

theorem stripeSlot_delivers_distance_two {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    (u : ZMod m × ZMod m) (d : Fin 12) (hu : stripeSlot m u = some d) :
    4 ≤ d.val ∧
      collisionLinkSucceeds (twoHopStep m) 8 (stripeSlot m) (u, u + twoHopStep m d) := by
  obtain ⟨hd, hr⟩ := stripeSlot_target hu
  exact ⟨hd, ⟨⟨d, hu, rfl⟩, (stripeSlot_silent_iff _).mpr hr, stripeSlot_heard_le hm _ hr⟩⟩

private def stripeColumnEquiv (m : ℕ) [NeZero m] :
    Fin ((m + 4) / 5) ≃ {x : ZMod m // stripeReceiver x} where
  toFun i :=
    have hi : 5 * i.val < m := by omega
    ⟨(5 * i.val : ℕ), by
      unfold stripeReceiver
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
      omega⟩
  invFun x := ⟨x.1.val / 5, by have := x.1.val_lt; omega⟩
  left_inv i := by
    apply Fin.ext
    change ((5 * i.val : ℕ) : ZMod m).val / 5 = i.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  right_inv x := by
    apply Subtype.ext
    have hx : x.1.val % 5 = 0 := x.2
    change ((5 * (x.1.val / 5) : ℕ) : ZMod m) = x.1
    rw [show 5 * (x.1.val / 5) = x.1.val by omega, ZMod.natCast_zmod_val]

theorem stripeReceiverColumn_card (m : ℕ) [NeZero m] :
    Fintype.card {x : ZMod m // stripeReceiver x} = (m + 4) / 5 := by
  rw [← Fintype.card_congr (stripeColumnEquiv m), Fintype.card_fin]

private def stripeReceiverEquiv (m : ℕ) [NeZero m] :
    {u : ZMod m × ZMod m // stripeReceiver u.1} ≃ {x : ZMod m // stripeReceiver x} × ZMod m where
  toFun u := (⟨u.1.1, u.2⟩, u.1.2)
  invFun p := ⟨(p.1.1, p.2), p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem stripeTransmitter_card (m : ℕ) [NeZero m] :
    (Finset.univ.filter fun u : ZMod m × ZMod m => ¬ stripeReceiver u.1).card =
      m * (m - (m + 4) / 5) := by
  classical
  have hrec := Fintype.card_congr (stripeReceiverEquiv m)
  rw [Fintype.card_subtype, Fintype.card_prod, stripeReceiverColumn_card, ZMod.card] at hrec
  have hall := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod m × ZMod m))) (fun u => stripeReceiver u.1)
  rw [hrec, Finset.card_univ, Fintype.card_prod, ZMod.card] at hall
  have hk : (m + 4) / 5 ≤ m := by omega
  rw [Nat.mul_sub, Nat.mul_comm m ((m + 4) / 5)]
  omega

open Lean Elab Command in
run_cmd do
  for name in [``stripeSlot_silent_iff, ``stripeSlot_heard_le, ``stripeSlot_delivers_distance_two,
      ``stripeReceiverColumn_card, ``stripeTransmitter_card] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
