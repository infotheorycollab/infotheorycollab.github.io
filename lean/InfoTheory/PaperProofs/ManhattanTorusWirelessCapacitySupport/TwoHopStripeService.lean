import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopBalancedStripe
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.TwoHopSymmetrization

/-! Exact direction-class service from the complete-block stripes. -/

open scoped BigOperators

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

private noncomputable def slotCompass {m : ℕ} [NeZero m]
    (A : CompassSlot (ZMod m × ZMod m) (Fin 12)) : Fin 12 → ℝ :=
  compassService (twoHopStep m) (collisionLinkService (twoHopStep m) 8 A)

private theorem slotCompass_class (m : ℕ) [NeZero m] (hm : 5 ≤ m)
    (A : CompassSlot (ZMod m × ZMod m) (Fin 12))
    (hA : ∀ u d, A u = some d →
      collisionLinkSucceeds (twoHopStep m) 8 A (u, u + twoHopStep m d))
    (B : Finset (Fin 12)) :
    (∑ d ∈ B, slotCompass A d) =
      ((Finset.univ.filter fun u => ∃ d ∈ B, A u = some d).card : ℝ) / (m : ℝ) ^ 2 := by
  classical
  have hv (u : ZMod m × ZMod m) (d : Fin 12) :
      collisionLinkService (twoHopStep m) 8 A (u, u + twoHopStep m d) =
        if A u = some d then 1 else 0 := by
    unfold collisionLinkService
    have hiff : collisionLinkSucceeds (twoHopStep m) 8 A (u, u + twoHopStep m d) ↔ A u = some d := by
      constructor
      · rintro ⟨⟨e, he, hstep⟩, _⟩
        have hde : d = e := twoHopStep_injective _ hm (add_left_cancel hstep)
        simpa [hde] using he
      · exact hA u d
    simp [hiff]
  simp only [slotCompass, compassService, hv, Fintype.card_prod, ZMod.card, Nat.cast_mul, pow_two]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hloc (u : ZMod m × ZMod m) :
      (∑ d ∈ B, if A u = some d then (1 : ℝ) else 0) = if ∃ d ∈ B, A u = some d then 1 else 0 := by
    cases ha : A u with
    | none => simp [ha]
    | some d =>
      by_cases hd : d ∈ B
      · rw [Finset.sum_eq_single d]
        · simp [ha, hd]
        · intro k _ hk
          simp [ha, Ne.symm hk]
        · simp [hd]
      · have hz : ∀ e ∈ B, ¬ A u = some e := by
          intro e he heq
          rw [ha, Option.some.injEq] at heq
          exact hd (heq ▸ he)
        rw [Finset.sum_eq_zero (fun e he => by
          have hne : d ≠ e := fun heq => hd (heq ▸ he)
          simp [ha, hne])]
        simp [ha, hd]
  simp_rw [hloc]
  rw [← Finset.sum_filter]
  simp

private theorem completeStripeTwoResidue_count (m : ℕ) [NeZero m] (r s : Fin 5) (hrs : r ≠ s) :
    (Finset.univ.filter fun u : ZMod m × ZMod m =>
      u.1.val < 5 * (m / 5) ∧ (u.1.val % 5 = r.val ∨ u.1.val % 5 = s.val)).card =
      2 * (m / 5) * m := by
  classical
  let C (i : Fin 5) := Finset.univ.filter fun u : ZMod m × ZMod m =>
    u.1.val < 5 * (m / 5) ∧ u.1.val % 5 = i.val
  have hdisj : Disjoint (C r) (C s) := by
    refine Finset.disjoint_left.mpr fun u hu hv => hrs (Fin.ext ?_)
    exact ((Finset.mem_filter.mp hu).2.2).symm.trans (Finset.mem_filter.mp hv).2.2
  have hC (i : Fin 5) : (C i).card = (m / 5) * m := by
    change (Finset.univ.filter fun u : ZMod m × ZMod m =>
      u.1.val < 5 * (m / 5) ∧ u.1.val % 5 = i.val).card = _
    rw [← Fintype.card_subtype]
    exact completeStripeResidue_card m i
  rw [show (Finset.univ.filter fun u : ZMod m × ZMod m =>
      u.1.val < 5 * (m / 5) ∧ (u.1.val % 5 = r.val ∨ u.1.val % 5 = s.val)) = C r ∪ C s by
        ext u
        simp [C, and_or_left]]
  rw [Finset.card_union_of_disjoint hdisj, hC, hC]
  ring

private theorem completeLong_class {m : ℕ} (u : ZMod m × ZMod m) (d : Fin 12) :
    (∃ e ∈ twoHopOrbitClass d, balancedLongStripe m u = some e) ↔
      u.1.val < 5 * (m / 5) ∧
      (if d.val < 4 then False else if d.val < 8 then u.1.val % 5 = 2 ∨ u.1.val % 5 = 3
        else u.1.val % 5 = 1 ∨ u.1.val % 5 = 4) := by
  rw [balancedLongStripe_heading]
  have hd : d.val < 12 := d.isLt
  by_cases hh : u.1.val < 5 * (m / 5)
  · simp only [hh, ite_eq_left, true_and]
    have hr : u.1.val % 5 = 0 ∨ u.1.val % 5 = 1 ∨ u.1.val % 5 = 2 ∨
        u.1.val % 5 = 3 ∨ u.1.val % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr
    all_goals
      by_cases h₀ : d.val < 4
      · simp [hr, h₀, twoHopOrbitClass] <;> omega
      · by_cases h₁ : d.val < 8
        · simp [hr, h₀, h₁, twoHopOrbitClass] <;> omega
        · simp [hr, h₀, h₁, twoHopOrbitClass] <;> omega
  · simp [hh]

private theorem repair_class {m : ℕ} (u : ZMod m × ZMod m) (d : Fin 12) :
    (∃ e ∈ twoHopOrbitClass d, parityRepairStripe m u = some e) ↔
      u.1.val < 5 * (m / 5) ∧ u.1.val % 5 = 1 ∧ d.val < 4 := by
  by_cases hh : u.1.val < 5 * (m / 5) ∧ u.1.val % 5 = 1
  · simp [parityRepairStripe, hh, twoHopOrbitClass]
    omega
  · constructor
    · simp [parityRepairStripe, hh]
    · rintro ⟨hsize, hres, _⟩
      exact (hh ⟨hsize, hres⟩).elim

noncomputable def balancedLongService (m : ℕ) : Fin 12 → ℝ := fun d =>
  if d.val < 4 then 0 else ((m / 5 : ℕ) : ℝ) / (2 * m)

noncomputable def parityRepairService (m : ℕ) : Fin 12 → ℝ := fun d =>
  if d.val < 4 then ((m / 5 : ℕ) : ℝ) / (4 * m) else 0

private theorem slotCompass_mem {m : ℕ} [NeZero m] (A : CompassSlot (ZMod m × ZMod m) (Fin 12)) :
    slotCompass A ∈ compassServiceRegion (twoHopStep m) (collisionScheduleServices (twoHopStep m) 8) :=
  ⟨_, subset_convexHull ℝ _ ⟨A, rfl⟩, rfl⟩

theorem balancedLongService_mem {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    balancedLongService m ∈ compassServiceRegion (twoHopStep m) (collisionScheduleServices (twoHopStep m) 8) := by
  classical
  have heq : twoHopRotationAverage (slotCompass (balancedLongStripe m)) = balancedLongService m := by
    funext d
    rw [twoHopRotationAverage_eq_class_sum, slotCompass_class m hm _ (fun _ _ h =>
      balancedLongStripe_delivers hm h)]
    simp_rw [completeLong_class]
    unfold balancedLongService
    by_cases hd : d.val < 4
    · simp [hd]
    · by_cases ho : d.val < 8
      · simp only [hd, ho, ite_true, ite_false]
        have hc : (Finset.univ.filter fun u : ZMod m × ZMod m =>
            u.1.val < 5 * (m / 5) ∧ (u.1.val % 5 = 2 ∨ u.1.val % 5 = 3)).card = 2 * (m / 5) * m := by
          simpa using completeStripeTwoResidue_count m 2 3 (by decide)
        rw [hc]
        push_cast
        field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast (NeZero.ne m)] <;> ring
      · simp only [hd, ho, ite_false]
        have hc : (Finset.univ.filter fun u : ZMod m × ZMod m =>
            u.1.val < 5 * (m / 5) ∧ (u.1.val % 5 = 1 ∨ u.1.val % 5 = 4)).card = 2 * (m / 5) * m := by
          simpa using completeStripeTwoResidue_count m 1 4 (by decide)
        rw [hc]
        push_cast
        field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast (NeZero.ne m)] <;> ring
  rw [← heq]
  exact twoHopRotationAverage_service (slotCompass_mem _)

theorem parityRepairService_mem {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    parityRepairService m ∈ compassServiceRegion (twoHopStep m) (collisionScheduleServices (twoHopStep m) 8) := by
  classical
  have heq : twoHopRotationAverage (slotCompass (parityRepairStripe m)) = parityRepairService m := by
    funext d
    rw [twoHopRotationAverage_eq_class_sum, slotCompass_class m hm _ (fun _ _ h =>
      parityRepairStripe_delivers hm h)]
    simp_rw [repair_class]
    unfold parityRepairService
    by_cases hd : d.val < 4
    · simp only [hd, and_true, ite_eq_left]
      have hc : Fintype.card {u : ZMod m × ZMod m // u.1.val < 5 * (m / 5) ∧ u.1.val % 5 = 1} =
          (m / 5) * m := by simpa using completeStripeResidue_card m 1
      rw [← Fintype.card_subtype, hc]
      push_cast
      field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast (NeZero.ne m)] <;> ring
    · simp [hd]
  rw [← heq]
  exact twoHopRotationAverage_service (slotCompass_mem _)

open Lean Elab Command in
run_cmd do
  for name in [``balancedLongService_mem, ``parityRepairService_mem] do
    let extra := (← Lean.collectAxioms name).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
