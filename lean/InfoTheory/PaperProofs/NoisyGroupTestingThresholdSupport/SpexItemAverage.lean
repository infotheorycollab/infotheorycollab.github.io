import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexFiniteRisk
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexExposure

/-! Summing per-item tail estimates over designs and charging failure of expansion. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical
variable {n T : ℕ} {A : Type} [Fintype A]

theorem item_average (S : Finset (Fin n)) (P : A → Fin n → ℝ) (r : Prop → ℝ)
    (h : ∀ i, (∑ a, P a i) ≤ (Fintype.card A:ℝ)*r (i ∈ S)) :
    (∑ a, ∑ i, P a i) ≤
      (Fintype.card A:ℝ)*((S.card:ℝ)*r True+(n-S.card:ℕ)*r False) := by
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_add_sum_compl S]
  have h₁ : (∑ i ∈ S, r (i ∈ S)) = ∑ _i ∈ S, r True := by
    apply sum_congr rfl
    intro i hi
    rw [eq_true hi]
  have h₂ : (∑ i ∈ Sᶜ, r (i ∈ S)) = ∑ _i ∈ Sᶜ, r False := by
    apply sum_congr rfl
    intro i hi
    rw [eq_false (mem_compl.mp hi)]
  rw [h₁,h₂,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_compl,Fintype.card_fin]

theorem item_success (P Q : A → Fin n → ℝ) (f : A → ℝ) (E : A → Prop)
    {a x y z : ℝ} (ha : 0 ≤ a) (he : weight (fun u => ¬E u) ≤ (Fintype.card A:ℝ)*z)
    (hP : (∑ u, ∑ i, P u i) ≤ (Fintype.card A:ℝ)*x)
    (hQ : (∑ u, ∑ i, Q u i) ≤ (Fintype.card A:ℝ)*y)
    (hn : ∀ u, 0 ≤ f u) (hp : ∀ u i, 0 ≤ P u i) (hq : ∀ u i, 0 ≤ Q u i)
    (h : ∀ u, E u → 1-a*(∑ i, P u i)-(∑ i, Q u i) ≤ f u) :
    (Fintype.card A:ℝ)*(1-z-a*x-y) ≤ ∑ u, f u := by
  have hh : (∑ u, ((1:ℝ) - (@ite ℝ (¬E u) (Classical.propDecidable _) 1 0) - a*(∑ i, P u i)-(∑ i, Q u i))) ≤
      ∑ u, f u := by
    apply sum_le_sum
    intro u _
    by_cases hu : E u
    · simpa [hu] using h u hu
    · simp only [hu,not_false_eq_true,if_true,sub_self]
      linarith only [hn u,mul_nonneg ha (sum_nonneg (s := univ) (fun i _ => hp u i)),
        sum_nonneg (s := univ) (fun i _ => hq u i)]
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum] at hh
  simp only [weight] at he
  linarith only [he,mul_le_mul_of_nonneg_left hP ha,hQ,hh]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``item_average,``item_success] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
