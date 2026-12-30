import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Coefficients

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {t : ℕ} {r θ η : ℝ}

lemma MixParams.multiplier_le (M : MixParams q t r θ) (d : ℕ) :
    |multiplier M.x M.y d| ≤ 1 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  exact M.cost.trans M.ceiling

/-- Low-degree correlations control all moments of the noise up to the query
count after subtracting the signed combination of the two clean laws. -/
theorem MixParams.cancel (M : MixParams q t r θ) (P Q : Law (Word n))
    (U : Finset (Fin n)) (hu : U.card ≤ q) (he : 0 ≤ η)
    (h : ∀ S ⊆ U, S.card ≤ t → |(LinearTest.diff P Q).run (monoSign S)| ≤ 2*η) :
    let m := level (midpoint P Q)
    |(response M.a M.b M.c m P Q U - response M.a M.b M.c m Q P U)/2 -
      multiplier M.x M.y U.card * (LinearTest.diff P Q).run (monoSign U)| ≤ 6*η := by
  intro m
  let a := coeff M.a M.b M.c m (midpoint P Q) U
  let b := multiplier M.x M.y U.card
  let T := fun S => (LinearTest.diff P Q).run (monoSign S)
  have h1 : U ∈ U.powerset := mem_powerset.mpr (Subset.refl _)
  have hs : (∑ S ∈ U.powerset, if S = U then b*T S else 0) = b*T U := by simp [h1]
  have hc : ∑ S ∈ U.powerset, (|a S| + if S = U then (1:ℝ) else 0) ≤ 3 := by
    rw [sum_add_distrib]
    have hh : ∑ S ∈ U.powerset, |a S| ≤ 2 := M.coeff_sum _ _
    rw [sum_ite_eq',if_pos h1]
    linarith
  rw [response_diff]
  change |(∑ S ∈ U.powerset, a S*T S) - b*T U| ≤ _
  rw [← hs,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ S ∈ U.powerset, (|a S| + if S = U then (1:ℝ) else 0) * (2*η) := by
      apply sum_le_sum
      intro S hS
      have hsub := mem_powerset.mp hS
      by_cases hd : S.card ≤ t
      · have hh : |T S| ≤ 2*η := h S hsub hd
        have ha : |a S * T S| ≤ |a S| *(2*η) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
        rw [add_mul]
        apply (abs_sub _ _).trans (add_le_add ha _)
        split
        · rw [abs_mul,one_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (M.multiplier_le _)).trans hh
        · simp
      · have hlarge : a S = if S = U then b else 0 :=
          M.largeCoeff _ U S hu hsub (lt_of_not_ge hd)
        rw [hlarge]
        split <;> simp <;> positivity
    _ ≤ 3 * (2*η) := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

open Lean in
run_cmd do
  for nm in #[``MixParams.multiplier_le, ``MixParams.cancel] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
