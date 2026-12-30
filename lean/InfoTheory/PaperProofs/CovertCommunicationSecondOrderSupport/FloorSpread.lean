import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorCondition

/-! Control of the error in replacing the active score by its mean under a word, with no positivity requirement on the active row. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_spread (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (s : Finset (Fin n)) :
    let P := dmcRow W true
    let χ := chiSqDivergence P (dmcRow W false)
    let u := moderateScore W
    ∑ z, (W.power n).trans (shellInput s) z*|(∑ i ∈ s, u (z i)) - s.card*χ| ≤
      √(s.card*finiteVariance P u) := by
  intro P χ u
  obtain ⟨hm,_,hd⟩ := moderate_moments W hw
  simp only [sub_mul,sum_sub_distrib,hm,sub_zero] at hd
  have hmean : finiteMean P u = χ := hd
  let Q := iidDist P s.card
  let F := fun z : Fin s.card → Z => |(∑ i, u (z i)) - s.card*χ|
  have he (z : Fin n → Z) :
      F (restrictOutput s rfl z) = |(∑ i ∈ s, u (z i)) - s.card*χ| := by
    unfold F
    rw [sum_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    congr 2
    exact Fintype.sum_equiv (Finset.equivFinOfCardEq (rfl : s.card = s.card)).symm _ _
      (fun _ => rfl)
  simp_rw [← he]
  rw [one_active_projection W s rfl F]
  let a := finiteMean Q F
  have hs : ∑ z, Q.pmf z * F z ^ 2 = s.card*finiteVariance P u := by
    rw [← finiteVariance_iid_sum P u s.card,finiteVariance,finiteMean_iid_sum,hmean]
    simp only [F,sq_abs]
    rfl
  have h (z) : 2*a*(Q.pmf z*F z) ≤ Q.pmf z*F z^2 + Q.pmf z*a^2 := by
    linarith only [mul_nonneg (Q.nonneg z) (sq_nonneg (F z-a))]
  have h' := sum_le_sum (s := univ) fun z _ => h z
  rw [← mul_sum,sum_add_distrib,hs,← sum_mul,Q.sum_one] at h'
  change 2*a*a ≤ _ at h'
  exact Real.le_sqrt_of_sq_le (by change a^2 ≤ _; linarith)

end
open Lean in
run_cmd do
  for decl in [``floor_spread] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
