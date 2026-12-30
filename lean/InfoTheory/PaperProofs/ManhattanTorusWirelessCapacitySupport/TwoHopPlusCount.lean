import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopPlus

/-! Counts and transport of the period-25 plus-sign schedule. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

private noncomputable def plusTileSubtypeEquiv {m : ℕ} (hm : 25 ∣ m) (p : Fin 25 → Prop) :
    {u : ZMod m × ZMod m // p ((plusTileEquiv hm).symm u).2} ≃
      {c : ZMod m × ZMod m // plusResidue hm c = 0} × {i // p i} where
  toFun u := (((plusTileEquiv hm).symm u.1).1, ⟨((plusTileEquiv hm).symm u.1).2, u.2⟩)
  invFun pair := ⟨plusTileEquiv hm (pair.1, pair.2.1), by simpa using pair.2.2⟩
  left_inv u := by
    apply Subtype.ext
    change plusTileEquiv hm ((plusTileEquiv hm).symm u.1) = u.1
    exact (plusTileEquiv hm).apply_symm_apply u.1
  right_inv pair := by
    have h := (plusTileEquiv hm).symm_apply_apply (pair.1, pair.2.1)
    apply Prod.ext
    · change ((plusTileEquiv hm).symm ((plusTileEquiv hm) (pair.1, pair.2.1))).1 = pair.1
      exact congrArg Prod.fst h
    · apply Subtype.ext
      change ((plusTileEquiv hm).symm ((plusTileEquiv hm) (pair.1, pair.2.1))).2 = pair.2.1
      exact congrArg Prod.snd h

private theorem plusPointCount {m : ℕ} [NeZero m] (hm : 25 ∣ m)
    (p : Fin 25 → Prop) [DecidablePred p] :
    (Finset.univ.filter fun u => p ((plusTileEquiv hm).symm u).2).card =
      Fintype.card {c : ZMod m × ZMod m // plusResidue hm c = 0} *
        Fintype.card {i : Fin 25 // p i} := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_congr (plusTileSubtypeEquiv hm p), Fintype.card_prod]

private theorem plusSlot_transmits {m : ℕ} (hm : 25 ∣ m) (u : ZMod m × ZMod m) :
    (∃ d, plusSlot hm u = some d) ↔ 5 ≤ ((plusTileEquiv hm).symm u).2.val := by
  let i := ((plusTileEquiv hm).symm u).2
  change (∃ d, (if i.val < 5 then none else some (plusDirection i)) = some d) ↔ 5 ≤ i.val
  by_cases hi : i.val < 5
  · simp [hi, Nat.not_le.mpr hi]
  · simp [hi, Nat.le_of_not_lt hi]

private theorem plusSlot_axialClass {m : ℕ} (hm : 25 ∣ m) (u : ZMod m × ZMod m) :
    (∃ d, plusSlot hm u = some d ∧ d.val < 8) ↔
      5 ≤ ((plusTileEquiv hm).symm u).2.val ∧ ((plusTileEquiv hm).symm u).2.val < 15 := by
  let i := ((plusTileEquiv hm).symm u).2
  change (∃ d, (if i.val < 5 then none else some (plusDirection i)) = some d ∧ d.val < 8) ↔
    5 ≤ i.val ∧ i.val < 15
  by_cases hi : i.val < 5
  · simp [hi, Nat.not_le.mpr hi]
  · have hl := Nat.le_of_not_lt hi
    simp [hi, hl, (plusDirection_range i hl).2]

private theorem plusSlot_diagonalClass {m : ℕ} (hm : 25 ∣ m) (u : ZMod m × ZMod m) :
    (∃ d, plusSlot hm u = some d ∧ 8 ≤ d.val) ↔ 15 ≤ ((plusTileEquiv hm).symm u).2.val := by
  let i := ((plusTileEquiv hm).symm u).2
  change (∃ d, (if i.val < 5 then none else some (plusDirection i)) = some d ∧ 8 ≤ d.val) ↔ 15 ≤ i.val
  by_cases hi : i.val < 5
  · simp [hi, show ¬ 15 ≤ i.val by omega]
  · simp only [ite_eq_right hi, Option.some.injEq, exists_eq_left']
    simpa only [not_lt] using (plusDirection_range i (Nat.le_of_not_lt hi)).2.not

theorem plusSlot_axial_diagonal_counts {m : ℕ} [NeZero m] (hm : 25 ∣ m) :
    let centers := Fintype.card {c : ZMod m × ZMod m // plusResidue hm c = 0}
    (Finset.univ.filter fun u => ∃ d, plusSlot hm u = some d ∧ d.val < 8).card = centers * 10 ∧
    (Finset.univ.filter fun u => ∃ d, plusSlot hm u = some d ∧ 8 ≤ d.val).card = centers * 10 := by
  classical
  simp only
  constructor
  · simp_rw [plusSlot_axialClass]
    rw [plusPointCount hm (fun i => 5 ≤ i.val ∧ i.val < 15)]
    congr 1
  · simp_rw [plusSlot_diagonalClass]
    rw [plusPointCount hm (fun i => 15 ≤ i.val)]
    congr 1

theorem plusSlot_transport {m : ℕ} [NeZero m] (hm : 25 ∣ m) :
    2 * ((Finset.univ.filter fun u => ∃ d, plusSlot hm u = some d).card : ℝ) /
      (Fintype.card (ZMod m × ZMod m) : ℝ) = 8 / 5 := by
  classical
  let C := {c : ZMod m × ZMod m // plusResidue hm c = 0}
  have hc : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨⟨0, map_zero _⟩⟩
  have hn : Fintype.card (ZMod m × ZMod m) = Fintype.card C * 25 := by
    rw [← Fintype.card_congr (plusTileEquiv hm), Fintype.card_prod, Fintype.card_fin]
  simp_rw [plusSlot_transmits]
  rw [plusPointCount hm (fun i => 5 ≤ i.val), hn]
  rw [show Fintype.card {i : Fin 25 // 5 ≤ i.val} = 20 by decide]
  push_cast
  have hcr : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp <;> ring

open Lean Elab Command in
run_cmd do
  for name in [``plusSlot_axial_diagonal_counts, ``plusSlot_transport] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
