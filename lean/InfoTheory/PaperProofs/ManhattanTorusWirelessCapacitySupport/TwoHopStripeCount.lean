import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopStripe

/-! Transport and direction balance of the vertical-stripe schedule. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable def stripeTransport (m : ℕ) [NeZero m] : ℝ :=
  2 * ((Finset.univ.filter fun u : ZMod m × ZMod m => ¬ stripeReceiver u.1).card : ℝ) /
    (Fintype.card (ZMod m × ZMod m) : ℝ)

theorem stripeTransport_eq (m : ℕ) [NeZero m] :
    stripeTransport m = 2 * ((m - (m + 4) / 5 : ℕ) : ℝ) / m := by
  unfold stripeTransport
  rw [stripeTransmitter_card, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_mul]
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  field_simp

theorem stripeTransport_lower (m : ℕ) [NeZero m] :
    (8 : ℝ) / 5 - 8 / (5 * m) ≤ stripeTransport m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have haux : 5 * ((m + 4) / 5) ≤ m + 4 := by omega
  have hk : (m + 4) / 5 ≤ m := by omega
  have hc : (5 : ℝ) * (((m + 4) / 5 : ℕ) : ℝ) ≤ (m : ℝ) + 4 := by exact_mod_cast haux
  rw [stripeTransport_eq, Nat.cast_sub hk]
  apply (le_div_iff₀ hm).mpr
  field_simp
  linarith

private theorem stripeResidueTy_card (m : ℕ) [NeZero m] (hdiv : 5 ∣ m) (r : Fin 5) :
    Fintype.card {u : ZMod m × ZMod m // u.1.val % 5 = r.val} = (m / 5) * m := by
  let e : Fin (m / 5) × ZMod m ≃ {u : ZMod m × ZMod m // u.1.val % 5 = r.val} :=
    { toFun := fun p =>
        have hp : 5 * p.1.val + r.val < m := by
          have hmeq := Nat.div_mul_cancel hdiv
          have hr := r.isLt
          have hpi := p.1.isLt
          omega
        ⟨((5 * p.1.val + r.val : ℕ), p.2), by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp]
          have hr := r.isLt
          omega⟩
      invFun := fun u => (⟨u.1.1.val / 5, by
        have hu := u.1.1.val_lt
        have hm := Nat.div_mul_cancel hdiv
        omega⟩, u.1.2)
      left_inv := fun p => by
        apply Prod.ext
        · apply Fin.ext
          change ((5 * p.1.val + r.val : ℕ) : ZMod m).val / 5 = p.1.val
          have hr := r.isLt
          have hp := p.1.isLt
          have hm := Nat.div_mul_cancel hdiv
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
        · rfl
      right_inv := fun u => by
        apply Subtype.ext
        apply Prod.ext
        · have hr := u.2
          change ((5 * (u.1.1.val / 5) + r.val : ℕ) : ZMod m) = u.1.1
          rw [show 5 * (u.1.1.val / 5) + r.val = u.1.1.val by omega, ZMod.natCast_zmod_val]
        · rfl }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, ZMod.card]

private theorem stripeSlot_axial_iff {m : ℕ} [NeZero m] (hdiv : 5 ∣ m) (u : ZMod m × ZMod m) :
    (∃ d, stripeSlot m u = some d ∧ d.val < 8) ↔ u.1.val % 5 = 2 ∨ u.1.val % 5 = 3 := by
  have hbound : u.1.val % 5 < 5 := Nat.mod_lt _ (by decide)
  simp only [stripeSlot]
  split <;> rename_i hz
  · simp
    omega
  split <;> rename_i ho
  · simp
    omega
  split <;> rename_i hf
  · simp
    rcases hf with h | h
    · omega
    · have hm := Nat.mod_eq_zero_of_dvd hdiv
      omega
  split <;> rename_i ht
  · simp [ht]
  · have hfour : u.1.val % 5 ≠ 4 := fun h => hf (Or.inl h)
    have hthree : u.1.val % 5 = 3 := by omega
    simp [hthree]

private theorem stripeTwoResidues_card {m : ℕ} [NeZero m] (hdiv : 5 ∣ m)
    (r s : Fin 5) (hrs : r ≠ s) :
    (Finset.univ.filter fun u : ZMod m × ZMod m =>
      u.1.val % 5 = r.val ∨ u.1.val % 5 = s.val).card = 2 * (m / 5) * m := by
  classical
  let a : Finset (ZMod m × ZMod m) := Finset.univ.filter fun u => u.1.val % 5 = r.val
  let b : Finset (ZMod m × ZMod m) := Finset.univ.filter fun u => u.1.val % 5 = s.val
  have hdis : Disjoint a b := by
    refine Finset.disjoint_left.mpr fun u hu hv => hrs (Fin.ext ?_)
    exact ((Finset.mem_filter.mp hu).2).symm.trans (Finset.mem_filter.mp hv).2
  have ha : a.card = (m / 5) * m := by
    rw [← Fintype.card_subtype]
    exact stripeResidueTy_card m hdiv r
  have hb : b.card = (m / 5) * m := by
    rw [← Fintype.card_subtype]
    exact stripeResidueTy_card m hdiv s
  rw [show (Finset.univ.filter fun u : ZMod m × ZMod m =>
    u.1.val % 5 = r.val ∨ u.1.val % 5 = s.val) = a ∪ b by ext u; simp [a, b]]
  rw [Finset.card_union_of_disjoint hdis, ha, hb]
  ring

theorem stripeTransport_periodic (m : ℕ) [NeZero m] (hdiv : 5 ∣ m) :
    stripeTransport m = (8 : ℝ) / 5 := by
  have hmeq := Nat.div_mul_cancel hdiv
  have hceil : (m + 4) / 5 = m / 5 := by omega
  have hk : (m + 4) / 5 ≤ m := by omega
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hcast : (((m / 5 : ℕ) : ℝ) * 5) = (m : ℝ) := by exact_mod_cast hmeq
  rw [stripeTransport_eq, Nat.cast_sub hk, hceil]
  field_simp
  linarith

theorem stripeSlot_axial_diagonal_balance (m : ℕ) [NeZero m] (hdiv : 5 ∣ m) :
    (Finset.univ.filter fun u : ZMod m × ZMod m =>
      ∃ d, stripeSlot m u = some d ∧ d.val < 8).card =
    (Finset.univ.filter fun u : ZMod m × ZMod m =>
      ∃ d, stripeSlot m u = some d ∧ 8 ≤ d.val).card := by
  classical
  have hdiag (u : ZMod m × ZMod m) :
      (∃ d, stripeSlot m u = some d ∧ 8 ≤ d.val) ↔ u.1.val % 5 = 1 ∨ u.1.val % 5 = 4 := by
    have hbound : u.1.val % 5 < 5 := Nat.mod_lt _ (by decide)
    simp only [stripeSlot]
    split <;> rename_i hz
    · simp
      omega
    split <;> rename_i ho
    · simp [ho]
    split <;> rename_i hf
    · have hfour : u.1.val % 5 = 4 := by
        rcases hf with h | h
        · exact h
        · have hm := Nat.mod_eq_zero_of_dvd hdiv
          omega
      simp [hfour]
    split <;> rename_i ht
    · simp
      omega
    · have hfour : u.1.val % 5 ≠ 4 := fun h => hf (Or.inl h)
      simp [ho, hfour]
  simp_rw [stripeSlot_axial_iff hdiv, hdiag]
  exact (stripeTwoResidues_card hdiv 2 3 (by decide)).trans
    (stripeTwoResidues_card hdiv 1 4 (by decide)).symm

open Lean Elab Command in
run_cmd do
  for name in [``stripeTransport_eq, ``stripeTransport_lower, ``stripeTransport_periodic,
      ``stripeSlot_axial_diagonal_balance] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
