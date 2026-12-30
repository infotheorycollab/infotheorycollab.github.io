import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexWitnessUnion

/-! Independent uniform compartment assignments on a fixed support. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
variable {L n : ℕ}

theorem group_moment (hL : 0 < L) (S : Finset (Fin n)) (a : Fin L) (t : ℝ) :
    (∑ g : Fin n → Fin L, Real.exp (t*((S.filter fun i => g i = a).card:ℝ))) =
      (Fintype.card (Fin n → Fin L):ℝ)*(1+(Real.exp t-1)/L)^S.card := by
  let f (i : Fin n) (y : Fin L) := if i ∈ S then (if y = a then Real.exp t else 1) else 1
  have hg (g : Fin n → Fin L) :
      Real.exp (t*((S.filter fun i => g i = a).card:ℝ)) = ∏ i, f i (g i) := by
    unfold f
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,← prod_filter,prod_const,
      mul_comm,Real.exp_nat_mul]
  have hf (i) : (∑ y, f i y) = (L:ℝ)*(if i ∈ S then 1+(Real.exp t-1)/L else 1) := by
    by_cases hi : i ∈ S
    · have he (y : Fin L) : f i y = 1 + if y = a then Real.exp t - 1 else 0 := by
        by_cases hy : y = a <;> simp [f,hi,hy]
      simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        sum_ite_eq',mem_univ,if_true,hi]
      have : (L:ℝ) ≠ 0 := by positivity
      field_simp
      <;> ring
    · simp [f,hi]
  simp_rw [hg]
  rw [← Fintype.prod_sum f]
  simp_rw [hf]
  rw [prod_mul_distrib,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,prod_const]
  simp [Fintype.card_fun]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``group_moment
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
