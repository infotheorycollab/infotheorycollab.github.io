import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultiplyAddCircuit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CauchyMultipoleFactorization

/-! The explicit multiply-add circuit for the interaction-list stage. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Accumulate the M2L coefficients at one level. Each target box uses at
    most five source boxes, at a cost of at most 5np² gates for n targets. -/
theorem multipole_interaction_circuit {I Box : Type*} [Fintype Box] {p : ℕ}
    (S : Set ((I → ℂ) → ℂ)) (partners : Box → Finset Box) (hCount : ∀ i, (partners i).card ≤ 5)
    (center : Box → ℂ) (moment : Box × Fin p → (I → ℂ) → ℂ)
    (h0 : (fun _ => (0 : ℂ)) ∈ S) (hMoment : ∀ j, moment j ∈ S) :
    ∃ k ≤ 5 * Fintype.card Box * p ^ 2, ∃ T, MultiplyAddSteps S k T ∧
      ∀ i : Box, ∀ r : Fin p,
        (fun x => ∑ j ∈ partners i, ∑ s : Fin p,
          multipoleTranslationCoefficient (center i - center j) r.val s.val * moment (j,s) x) ∈ T := by
  classical
  let support (i : Box × Fin p) := (partners i.1) ×ˢ (Finset.univ : Finset (Fin p))
  let coef (i j : Box × Fin p) := multipoleTranslationCoefficient (center i.1 - center j.1) i.2.val j.2.val
  let rows : Finset (Box × Fin p) := Finset.univ
  have hBudget : (∑ i ∈ rows, (support i).card) ≤ 5 * Fintype.card Box * p ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ rows, 5 * p := by
        apply Finset.sum_le_sum
        intro i _
        rw [show (support i).card = (partners i.1).card * p by
          simp [support, Finset.card_product, Fintype.card_fin]]
        exact Nat.mul_le_mul_right p (hCount i.1)
      _ = _ := by
        simp [rows, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
        ring
  obtain ⟨T,hT,hOut⟩ := MultiplyAddSteps.weightedLayer (S := S) rows support moment coef (fun _ _ => 0)
    (fun _ _ => h0) (fun _ _ j _ => hMoment j)
  refine ⟨_,hBudget,T,hT,?_⟩
  intro i r
  simpa [support, coef, Finset.sum_product] using hOut (i,r) (Finset.mem_univ _)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
