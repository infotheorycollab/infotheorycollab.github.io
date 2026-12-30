import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.IdentificationProduct
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.UniformRivals

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section
variable {m : ℕ}

theorem echo_marginal (p q : ℝ) (x y z : Word m) :
    (∑ w, midpointKernel p x y w * wordKernel q w z) =
      idKernel (idPlus p q) (mismatch x y) (matchEcho x z) := by
  let F := fun t (b : Bool) =>
    (if x t = y t then (if b = x t then 1-p else p) else 1/2) * (if z t = b then 1-q else q)
  have h : (∑ w, midpointKernel p x y w * wordKernel q w z) =
      ∑ w : Word m, ∏ t, F t (w t) := by
    simp only [midpointKernel,wordKernel,F,Finset.prod_mul_distrib]
  rw [h,word_product_sum]
  refine Finset.prod_congr rfl ?_
  intro t _
  cases hx : x t <;> cases hy : y t <;> cases hz : z t <;>
    simp [hx,hy,hz,F,idBit,idPlus,mismatch,matchEcho] <;> ring

theorem identification_echo (p q : ℝ) (x y : Word m) (f : Word m → ℝ) :
    (∑ w, midpointKernel p x y w * ∑ z, wordKernel q w z * f z) =
      ∑ z, idKernel (idPlus p q) (mismatch x y) z * f (matchEcho x z) := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,echo_marginal]
  rw [← Equiv.sum_comp (echoEquiv x) (fun z =>
    idKernel (idPlus p q) (mismatch x y) z * f (matchEcho x z))]
  apply Finset.sum_congr rfl
  intro z _
  have h : matchEcho x (echoEquiv x z) = z := (echoEquiv x).left_inv z
  rw [h]
  rfl

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``identification_echo
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "identification_echo depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
