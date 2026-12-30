import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateRetained

/-! A uniform likelihood-union lower bound under the actual pooled warden law. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_union {I : Type*} [Fintype I] [Nonempty I] (Q : I → ProbDist Z)
    (S : Finset Z) (d : I → ℝ) {p C q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ i, d i ≤ q → p ≤ eventMass (Q i) S)
    (hs : (∑ i, max (d i) 0) / Fintype.card I ≤ C) (hc : 2*C ≤ q) :
    p/2 ≤ eventMass (mixtureDist ProbDist.uniform Q) S := by
  have hpt (i : I) : p*q ≤ eventMass (Q i) S * q + p*max (d i) 0 := by
    by_cases hi : d i ≤ q
    · have hh := h i hi
      exact (mul_le_mul_of_nonneg_right hh hq.le).trans (le_add_of_nonneg_right
        (mul_nonneg hp.le (le_max_right _ _)))
    have h0 : 0 ≤ eventMass (Q i) S := sum_nonneg fun z _ => (Q i).nonneg z
    exact le_add_of_nonneg_of_le (mul_nonneg h0 hq.le)
      (mul_le_mul_of_nonneg_left ((not_le.mp hi).le.trans (le_max_left _ _)) hp.le)
  have ht := sum_le_sum (s := univ) fun i _ => hpt i
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← sum_mul,← mul_sum,mul_comm _ (p*q),
    ← le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),add_div,mul_div_right_comm,
    mul_div_assoc p,← fixedKey_mass] at ht
  apply (mul_le_mul_iff_left₀ hq).mp
  linarith only [ht,mul_le_mul_of_nonneg_left hs hp.le,mul_le_mul_of_nonneg_left hc hp.le]

end
open Lean in
run_cmd do
  for decl in [``moderate_union] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
