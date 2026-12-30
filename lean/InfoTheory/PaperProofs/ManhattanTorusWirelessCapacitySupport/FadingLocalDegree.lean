import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBondMarginals

/-! The isolated-vertex and excess-leaf moments from actual local bond states. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {E : Type*} [Fintype E] [DecidableEq E]

open Classical in
theorem fadingIsolatedVertex_probability (p : ℝ) (incident : Fin 4 ↪ E) :
    fadingExpectation (fadingBondMass p) (fun ω => if ∀ j, ω (incident j) = false then 1 else 0) =
      (1-p)^4 := by
  simpa [Finset.forall_mem_map] using fadingBondExpectation_cylinder p ∅ (Finset.univ.map incident)
    (Finset.disjoint_empty_left _)

private def leafPattern (j : Fin 4) : Bool := decide (j = 0)

private theorem leafPattern_mass (p : ℝ) : fadingBondMass p leafPattern = fadingLeafProbability p := by
  unfold fadingBondMass fadingLeafProbability
  norm_num [Fin.prod_univ_succ, leafPattern, fadingBitWeight]

/-- Of the four incident bonds at neighbor `i`, label 0 is the bond to
the center. The neighbor is an active leaf exactly in pattern `1000`. -/
def fadingBondLeaf (surrounding : Fin 4 × Fin 4 ↪ E) (ω : E → Bool) (i : Fin 4) : Prop :=
  (fun j => ω (surrounding (i, j))) = leafPattern

open Classical in
private theorem fadingBondLeaf_probability (p : ℝ) (surrounding : Fin 4 × Fin 4 ↪ E) (i : Fin 4) :
    fadingExpectation (fadingBondMass p) (fun ω => if fadingBondLeaf surrounding ω i then 1 else 0) =
      fadingLeafProbability p := by
  let column : Fin 4 ↪ Fin 4 × Fin 4 := ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩
  have h := fadingBondAssignment_probability p (column.trans surrounding) leafPattern
  rw [leafPattern_mass] at h
  convert h using 1
  apply congrArg (fadingExpectation (fadingBondMass p))
  funext ω
  by_cases he : fadingBondLeaf surrounding ω i
  · exact (ite_eq_left he).trans (ite_eq_left he).symm
  · exact (ite_eq_right he).trans (ite_eq_right he).symm

open Classical in
/-- The four possible leaf neighbors test disjoint groups of four bonds.
Their independent failure probability is `(1 - q)^4`. -/
theorem fadingNoLeaf_probability (p : ℝ) (surrounding : Fin 4 × Fin 4 ↪ E) :
    fadingExpectation (fadingBondMass p) (fun ω =>
      if ∀ i, ¬fadingBondLeaf surrounding ω i then 1 else 0) = (1-fadingLeafProbability p)^4 := by
  let ok := fun a : Fin 4 → Bool => if a = leafPattern then (0 : ℝ) else fadingBondMass p a
  have hok : ∑ a : Fin 4 → Bool, ok a = 1-fadingLeafProbability p := by
    have hsub (a : Fin 4 → Bool) : ok a = fadingBondMass p a -
        (if a = leafPattern then fadingBondMass p leafPattern else 0) := by
      by_cases h : a = leafPattern <;> simp [ok, h]
    simp_rw [hsub, Finset.sum_sub_distrib, fadingBondMass_sum]
    simp [leafPattern_mass]
  let f := fun (b : Fin 4 × Fin 4 → Bool) =>
    if ∀ i : Fin 4, (fun j => b (i, j)) ≠ leafPattern then (1 : ℝ) else 0
  have hf (ω : E → Bool) : (if ∀ i, ¬fadingBondLeaf surrounding ω i then 1 else 0 : ℝ) =
      f (ω ∘ surrounding) := by
    unfold f
    by_cases he : ∀ i, ¬fadingBondLeaf surrounding ω i
    · exact (ite_eq_left he).trans (ite_eq_left he).symm
    · exact (ite_eq_right he).trans (ite_eq_right he).symm
  simp_rw [hf]
  rw [fadingBondExpectation_marginal]
  unfold fadingExpectation
  calc
    _ = ∑ g : Fin 4 → Fin 4 → Bool, ∏ i, ok (g i) := by
      refine Fintype.sum_equiv (Equiv.curry (Fin 4) (Fin 4) Bool) _ _ (fun b => ?_)
      have hbits : fadingBondMass p b = ∏ i : Fin 4, fadingBondMass p (fun j : Fin 4 => b (i, j)) := by
        unfold fadingBondMass
        rw [Fintype.prod_prod_type]
      change fadingBondMass p b * f b = ∏ i : Fin 4, ok (fun j => b (i, j))
      by_cases h : ∀ i : Fin 4, (fun j => b (i, j)) ≠ leafPattern
      · rw [show f b = 1 from ite_eq_left h, mul_one, hbits]
        exact Finset.prod_congr rfl (fun i _ => (ite_eq_right (h i)).symm)
      · obtain ⟨i, hi⟩ := not_forall.mp h
        have he : (fun j : Fin 4 => b (i, j)) = leafPattern := not_ne_iff.mp hi
        rw [show f b = 0 from ite_eq_right h, mul_zero]
        exact (Finset.prod_eq_zero (f := fun j : Fin 4 => ok (fun k => b (j,k)))
          (Finset.mem_univ i) (ite_eq_left he)).symm
    _ = ∏ _i : Fin 4, ∑ a : Fin 4 → Bool, ok a := (Fintype.prod_sum (fun _ : Fin 4 => ok)).symm
    _ = _ := by simp [hok]

open Classical in
theorem fadingSomeLeaf_probability (p : ℝ) (surrounding : Fin 4 × Fin 4 ↪ E) :
    fadingExpectation (fadingBondMass p) (fun ω =>
      if ∃ i, fadingBondLeaf surrounding ω i then 1 else 0) = (1-(1-fadingLeafProbability p)^4) := by
  have hpoint (ω : E → Bool) : (if ∃ i, fadingBondLeaf surrounding ω i then 1 else 0 : ℝ) =
      1 - (if ∀ i, ¬fadingBondLeaf surrounding ω i then 1 else 0) := by
    simp only [← not_exists]
    by_cases h : ∃ i, fadingBondLeaf surrounding ω i <;> simp [h]
  calc
    _ = 1 - fadingExpectation (fadingBondMass p) (fun ω =>
        if ∀ i, ¬fadingBondLeaf surrounding ω i then 1 else 0) := by
      simp only [fadingExpectation, hpoint, mul_sub, mul_one, Finset.sum_sub_distrib, fadingBondMass_sum]
    _ = _ := by rw [fadingNoLeaf_probability]

open Classical in
/-- The expectation of the excess leaves at one vertex is `4q` minus the
probability that it has any leaf neighbor. -/
theorem fadingExcessLeaf_expectation (p : ℝ) (surrounding : Fin 4 × Fin 4 ↪ E) :
    fadingExpectation (fadingBondMass p) (fun ω =>
      (↑((Finset.univ.filter (fadingBondLeaf surrounding ω)).card - 1) : ℝ)) =
      4*fadingLeafProbability p - 1 + (1-fadingLeafProbability p)^4 := by
  let L := fun ω => Finset.univ.filter (fadingBondLeaf surrounding ω)
  have hcount : fadingExpectation (fadingBondMass p) (fun ω => ((L ω).card : ℝ)) =
      4*fadingLeafProbability p := by
    unfold L
    rw [fadingExpectation_card_filter]
    simp [fadingBondLeaf_probability]
  have hpoint (ω : E → Bool) : (↑((L ω).card - 1) : ℝ) =
      (L ω).card - (if ∃ i, fadingBondLeaf surrounding ω i then 1 else 0) := by
    by_cases h : ∃ i, fadingBondLeaf surrounding ω i
    · have hz : (L ω).Nonempty := by
        obtain ⟨i, hi⟩ := h
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      rw [ite_eq_left h, Nat.cast_sub (Finset.card_pos.mpr hz), Nat.cast_one]
    · have he : L ω = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun i hi => h ⟨i, (Finset.mem_filter.mp hi).2⟩
      simp [he, h]
  change fadingExpectation (fadingBondMass p) (fun ω => (↑((L ω).card - 1) : ℝ)) = _
  calc
    _ = fadingExpectation (fadingBondMass p) (fun ω => ((L ω).card : ℝ)) -
        fadingExpectation (fadingBondMass p) (fun ω => if ∃ i, fadingBondLeaf surrounding ω i then 1 else 0) := by
      simp only [fadingExpectation, hpoint, mul_sub, Finset.sum_sub_distrib]
    _ = _ := by rw [hcount, fadingSomeLeaf_probability]; ring

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingIsolatedVertex_probability, ``fadingNoLeaf_probability,
      ``fadingSomeLeaf_probability, ``fadingExcessLeaf_expectation] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
