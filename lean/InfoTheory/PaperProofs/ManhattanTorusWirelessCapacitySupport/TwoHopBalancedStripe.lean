import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopStripe

/-! Complete five-column blocks give a balanced long-hop schedule.
A short-hop stripe on the same blocks supplies parity repair. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

/-- Silence the incomplete five-column block at the wrap seam. -/
def balancedLongStripe (m : ℕ) : CompassSlot (ZMod m × ZMod m) (Fin 12) := fun u =>
  if u.1.val < 5 * (m / 5) then stripeSlot m u else none

/-- Send from the first transmitting column of each complete block to the
receiver column one hop to its west. -/
def parityRepairStripe (m : ℕ) : CompassSlot (ZMod m × ZMod m) (Fin 12) := fun u =>
  if u.1.val < 5 * (m / 5) ∧ u.1.val % 5 = 1 then some 1 else none

private theorem stripe_heard_le_of_fewer_senders {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 12))
    (hA : ∀ u, (A u).isSome → (stripeSlot m u).isSome)
    (v : ZMod m × ZMod m) (hv : stripeReceiver v.1) :
    (heardTransmitters (twoHopStep m) A v).card ≤ 8 := by
  have hsub : heardTransmitters (twoHopStep m) A v ⊆ heardTransmitters (twoHopStep m) (stripeSlot m) v := by
    intro u hu
    simp only [heardTransmitters, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hA u hu.1, hu.2⟩
  exact (Finset.card_le_card hsub).trans (stripeSlot_heard_le hm v hv)

theorem balancedLongStripe_delivers {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    {u : ZMod m × ZMod m} {d : Fin 12} (hu : balancedLongStripe m u = some d) :
    collisionLinkSucceeds (twoHopStep m) 8 (balancedLongStripe m) (u, u + twoHopStep m d) := by
  have hu' : stripeSlot m u = some d := by
    unfold balancedLongStripe at hu
    split at hu
    · exact hu
    · cases hu
  have hr := (stripeSlot_delivers_distance_two hm u d hu').2.2.1
  refine ⟨⟨d, hu, rfl⟩, ?_, ?_⟩
  · simp [balancedLongStripe, hr]
  · refine stripe_heard_le_of_fewer_senders hm _ ?_ _ ((stripeSlot_silent_iff _).mp hr)
    intro x hx
    by_cases hh : x.1.val < 5 * (m / 5)
    · simpa [balancedLongStripe, hh] using hx
    · simp [balancedLongStripe, hh] at hx

theorem parityRepairStripe_delivers {m : ℕ} [NeZero m] (hm : 5 ≤ m)
    {u : ZMod m × ZMod m} {d : Fin 12} (hu : parityRepairStripe m u = some d) :
    collisionLinkSucceeds (twoHopStep m) 8 (parityRepairStripe m) (u, u + twoHopStep m d) := by
  have hu' : u.1.val < 5 * (m / 5) ∧ u.1.val % 5 = 1 := by
    by_contra hn
    simp [parityRepairStripe, hn] at hu
  have hd : d = 1 := by simpa [parityRepairStripe, hu', eq_comm] using hu
  subst d
  let v := u + twoHopStep m 1
  have hv : stripeReceiver v.1 := by
    have hc : v.1 = ((u.1.val - 1 : ℕ) : ZMod m) := by
      change u.1 + ((-1 : ℤ) : ZMod m) = _
      rw [Nat.cast_sub (by have := hu'.2; omega), ZMod.natCast_zmod_val]
      simp [sub_eq_add_neg]
    have hlt : u.1.val - 1 < m := (Nat.sub_le _ _).trans_lt u.1.val_lt
    rw [stripeReceiver, hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have := hu'.2
    omega
  refine ⟨⟨1, hu, rfl⟩, ?_, stripe_heard_le_of_fewer_senders hm _ ?_ v hv⟩
  · change parityRepairStripe m v = none
    have he : v.1.val % 5 = 0 := hv
    simp [parityRepairStripe, he]
  · intro x hx
    have hh : x.1.val < 5 * (m / 5) ∧ x.1.val % 5 = 1 := by
      by_contra hn
      simp [parityRepairStripe, hn] at hx
    simp [stripeSlot, hh.2]

private def completeStripeColumnEquiv (m : ℕ) [NeZero m] (r : Fin 5) :
    Fin (m / 5) ≃ {x : ZMod m // x.val < 5 * (m / 5) ∧ x.val % 5 = r.val} where
  toFun i :=
    have hlt : 5 * i.val + r.val < 5 * (m / 5) := by omega
    have hlt' : 5 * i.val + r.val < m := by omega
    ⟨(5 * i.val + r.val : ℕ), by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt']
      exact ⟨hlt, by omega⟩⟩
  invFun x := ⟨x.1.val / 5, by have := x.2.1; omega⟩
  left_inv i := by
    apply Fin.ext
    change ((5 * i.val + r.val : ℕ) : ZMod m).val / 5 = i.val
    have hlt : 5 * i.val + r.val < m := by omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    omega
  right_inv x := by
    apply Subtype.ext
    have hx := x.2.2
    change ((5 * (x.1.val / 5) + r.val : ℕ) : ZMod m) = x.1
    rw [show 5 * (x.1.val / 5) + r.val = x.1.val by omega, ZMod.natCast_zmod_val]

theorem completeStripeResidue_card (m : ℕ) [NeZero m] (r : Fin 5) :
    Fintype.card {u : ZMod m × ZMod m // u.1.val < 5 * (m / 5) ∧ u.1.val % 5 = r.val} =
      (m / 5) * m := by
  let e : {u : ZMod m × ZMod m // u.1.val < 5 * (m / 5) ∧ u.1.val % 5 = r.val} ≃
      {x : ZMod m // x.val < 5 * (m / 5) ∧ x.val % 5 = r.val} × ZMod m :=
    { toFun := fun u => (⟨u.1.1, u.2⟩, u.1.2)
      invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, ← Fintype.card_congr (completeStripeColumnEquiv m r),
    Fintype.card_fin, ZMod.card]

theorem balancedLongStripe_heading (m : ℕ) (u : ZMod m × ZMod m) :
    balancedLongStripe m u =
      if u.1.val < 5 * (m / 5) then
        match u.1.val % 5 with
        | 1 => some (10 : Fin 12)
        | 2 => some (5 : Fin 12)
        | 3 => some (4 : Fin 12)
        | 4 => some (8 : Fin 12)
        | _ => none
      else none := by
  unfold balancedLongStripe
  split <;> rename_i h
  · have hmod : u.1.val % 5 < 5 := Nat.mod_lt _ (by decide)
    have hwrap : u.1.val + 1 = m → u.1.val % 5 = 4 := by omega
    have hh : u.1.val % 5 = 0 ∨ u.1.val % 5 = 1 ∨ u.1.val % 5 = 2 ∨
        u.1.val % 5 = 3 ∨ u.1.val % 5 = 4 := by omega
    rcases hh with hr | hr | hr | hr | hr
    · simp [stripeSlot, hr]
    · simp [stripeSlot, hr]
    · have hn : u.1.val + 1 ≠ m := fun h => by have := hwrap h; omega
      simp [stripeSlot, hr, hn]
    · have hn : u.1.val + 1 ≠ m := fun h => by have := hwrap h; omega
      simp [stripeSlot, hr, hn]
    · simp [stripeSlot, hr]
  · rfl

open Lean Elab Command in
run_cmd do
  for name in [``balancedLongStripe_delivers, ``parityRepairStripe_delivers,
      ``completeStripeResidue_card, ``balancedLongStripe_heading] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
