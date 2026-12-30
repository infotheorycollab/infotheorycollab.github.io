import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateDual

/-! Exact physical score normalization and word-average identities for the binary warden channel. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def moderateScore (W : DMC Bool Z) (z : Z) :=
  W.trans true z / W.trans false z - 1

theorem moderate_moments (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z) :
    let P := dmcRow W false
    let Q := dmcRow W true
    let χ := chiSqDivergence Q P
    let u := moderateScore W
    (∑ z, P.pmf z*u z = 0) ∧ (∑ z, P.pmf z*(u z)^2 = χ) ∧
      (∑ z, (Q.pmf z-P.pmf z)*u z = χ) := by
  intro P Q χ u
  have hp (z) : 0 < P.pmf z := hw z
  have he (z) : P.pmf z*u z = Q.pmf z-P.pmf z := by
    change P.pmf z*(Q.pmf z/P.pmf z-1) = _
    field_simp [(hp z).ne']
  have hv : ∑ z, P.pmf z*(u z)^2 = χ := by
    unfold χ chiSqDivergence
    refine sum_congr rfl fun z _ => ?_
    rw [ite_eq_right (not_le.mpr (hp z))]
    change P.pmf z*(Q.pmf z/P.pmf z-1)^2 = _
    field_simp [(hp z).ne']
  refine ⟨?_,hv,?_⟩
  · simp_rw [he,sum_sub_distrib,Q.sum_one,P.sum_one,sub_self]
  · simp_rw [← he,mul_assoc,← sq]
    exact hv

theorem moderate_mean (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    {I : Type*} [Fintype I] (prior : ProbDist I) (enc : I → Fin n → Bool) (hn : 0 < n) (t : ℝ) :
    finiteMean (codebookWardenLaw W prior enc) (fun z => ∑ i, t*moderateScore W (z i)) =
      t*averageActiveWeight prior enc*chiSqDivergence (dmcRow W true) (dmcRow W false) := by
  obtain ⟨hm,_,hd⟩ := moderate_moments W hw
  let u := moderateScore W
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  change ∑ z, W.trans false z*u z = 0 at hm
  change ∑ z, (W.trans true z-W.trans false z)*u z = χ at hd
  rw [finiteMean,← coordinateAverage_expectation hn _ (fun z => t*u z)]
  simp only [codebookWarden_marginal,add_mul,mul_left_comm _ t,mul_assoc,
    sum_add_distrib,← mul_sum,hm,hd]
  field_simp
  simp [χ,mul_assoc]

end
open Lean in
run_cmd do
  for decl in [``moderateScore,
      ``moderate_moments,
      ``moderate_mean] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
