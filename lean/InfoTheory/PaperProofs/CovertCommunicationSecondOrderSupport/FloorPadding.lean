import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveSharp

/-! Theorem 4(1). A deterministic acceptance set can be thinned to the required null mass, with loss at most one null atom and no increase in the alternative-to-null mass ratio. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_padding (N R : ProbDist Z) (U : Finset Z) {p η : ℝ}
    (hp : 0 < p) (hu : p ≤ eventMass N U) (hη : ∀ z, N.pmf z ≤ η) :
    ∃ T ⊆ U, p ≤ eventMass N T ∧
      eventMass R T * eventMass N U ≤ (p+η)*eventMass R U := by
  let good (T : Finset Z) := T ⊆ U ∧ p ≤ eventMass N T ∧
    eventMass R T * eventMass N U ≤ eventMass N T * eventMass R U
  let V := univ.filter good
  have hU : U ∈ V := mem_filter.mpr ⟨mem_univ _,Subset.rfl,hu,(mul_comm _ _).le⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image V Finset.card ⟨U,hU⟩
  obtain ⟨htu,hpt,ht⟩ := (mem_filter.mp hT).2
  refine ⟨T,htu,hpt,ht.trans (mul_le_mul_of_nonneg_right ?_
    (show 0 ≤ eventMass R U from sum_nonneg fun i _ => R.nonneg i))⟩
  by_contra! hlarge
  have ht0 : 0 < eventMass N T := hp.trans_le hpt
  have hne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,eventMass,sum_empty] at ht0
    exact lt_irrefl _ ht0
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ T, N.pmf z * eventMass R T ≤ R.pmf z * eventMass N T := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty hne h
    rw [← sum_mul,← sum_mul] at hs
    change eventMass R T * eventMass N T < eventMass N T * eventMass R T at hs
    exact (mul_comm _ _).not_lt hs
  have he (P : ProbDist Z) : eventMass P (T.erase z) = eventMass P T - P.pmf z :=
    eq_sub_of_add_eq (sum_erase_add _ _ hz)
  have hh : p ≤ eventMass N (T.erase z) := by
    rw [he]
    linarith only [hlarge,hη z]
  have hle : eventMass R (T.erase z) * eventMass N T ≤
      eventMass N (T.erase z) * eventMass R T := by
    rw [he,he]
    linarith only [hz']
  have hsub : T.erase z ∈ V := by
    refine mem_filter.mpr ⟨mem_univ _,(erase_subset _ _).trans htu,hh,?_⟩
    apply (mul_le_mul_iff_right₀ ht0).mp
    linarith only [mul_le_mul_of_nonneg_right hle (hp.trans_le hu).le,
      mul_le_mul_of_nonneg_right ht (hp.trans_le hh).le]
  exact (card_erase_lt_of_mem hz).not_ge (hmin _ hsub)

end
open Lean in
run_cmd do
  for decl in [``floor_padding] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
