import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! Rotation invariance of a pair of independent standard Gaussian vectors in `ℝ^d`. -/

open MeasureTheory ProbabilityTheory Real Complex

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-- The standard Gaussian vector `N(0, I_d)` with independent coordinates. -/
def gaussVec (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)

instance (d : ℕ) : IsProbabilityMeasure (gaussVec d) := by
  unfold gaussVec; infer_instance

/-- The rotation `(z, y) ↦ (z cos θ + y sin θ, -z sin θ + y cos θ)` as a continuous linear map. -/
def rotatePair (d : ℕ) (θ : ℝ) : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (Real.cos θ • ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ) +
      Real.sin θ • ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).prod
    ((-Real.sin θ) • ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ) +
      Real.cos θ • ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))

theorem rotatePair_apply (d : ℕ) (θ : ℝ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    rotatePair d θ p = (fun i => p.1 i * Real.cos θ + p.2 i * Real.sin θ,
      fun i => -(p.1 i * Real.sin θ) + p.2 i * Real.cos θ) := by
  ext i <;> simp [rotatePair] <;> ring

theorem charFunDual_gaussianReal_std (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = Complex.exp (-(((L 1)^2 : ℝ) : ℂ)/2) := by
  have hL : (L : ℝ → ℝ) = fun x => L 1 * x := by
    funext x
    rw [show x = x • (1 : ℝ) by simp, L.map_smul]
    simp [mul_comm]
  rw [charFunDual_eq_charFun_map_one, hL, gaussianReal_map_const_mul, charFun_gaussianReal]
  congr 1
  push_cast
  ring

private theorem charFunDual_gaussVec (d : ℕ) (L : StrongDual ℝ (Fin d → ℝ)) :
    charFunDual (gaussVec d) L =
      Complex.exp (-((∑ i, (L (Pi.single i 1))^2 : ℝ) : ℂ)/2) := by
  classical
  rw [gaussVec, charFunDual_pi]
  simp_rw [charFunDual_gaussianReal_std]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Function.comp_apply]

private theorem charFunDual_gaussPair (d : ℕ) (L : StrongDual ℝ ((Fin d → ℝ) × (Fin d → ℝ))) :
    charFunDual ((gaussVec d).prod (gaussVec d)) L =
      Complex.exp (-((∑ i, ((L (Pi.single i 1, 0))^2 + (L (0, Pi.single i 1))^2) : ℝ) : ℂ)/2) := by
  rw [charFunDual_prod, charFunDual_gaussVec, charFunDual_gaussVec, ← Complex.exp_add]
  congr 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, Finset.sum_add_distrib]
  push_cast
  ring

/-- The pair `(Z, Y)` of independent standard Gaussian vectors is invariant under rotations. -/
theorem gaussPair_map_rotatePair (d : ℕ) (θ : ℝ) :
    ((gaussVec d).prod (gaussVec d)).map (rotatePair d θ) = (gaussVec d).prod (gaussVec d) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_gaussPair, charFunDual_gaussPair]
  congr 3
  rw [Complex.ofReal_inj]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : rotatePair d θ (Pi.single i 1, 0) =
      Real.cos θ • ((Pi.single i 1 : Fin d → ℝ), (0 : Fin d → ℝ)) +
        (-Real.sin θ) • ((0 : Fin d → ℝ), (Pi.single i 1 : Fin d → ℝ)) := by
    rw [rotatePair_apply]
    ext j <;> by_cases h : j = i <;> simp [h]
  have h2 : rotatePair d θ (0, Pi.single i 1) =
      Real.sin θ • ((Pi.single i 1 : Fin d → ℝ), (0 : Fin d → ℝ)) +
        Real.cos θ • ((0 : Fin d → ℝ), (Pi.single i 1 : Fin d → ℝ)) := by
    rw [rotatePair_apply]
    ext j <;> by_cases h : j = i <;> simp [h]
  simp only [ContinuousLinearMap.comp_apply, h1, h2, map_add, map_smul, smul_eq_mul]
  have hs := Real.sin_sq_add_cos_sq θ
  linear_combination ((L (Pi.single i 1, 0))^2 + (L (0, Pi.single i 1))^2) * hs

theorem measurePreserving_rotatePair (d : ℕ) (θ : ℝ) :
    MeasurePreserving (rotatePair d θ) ((gaussVec d).prod (gaussVec d))
      ((gaussVec d).prod (gaussVec d)) :=
  ⟨(rotatePair d θ).continuous.measurable, gaussPair_map_rotatePair d θ⟩

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
