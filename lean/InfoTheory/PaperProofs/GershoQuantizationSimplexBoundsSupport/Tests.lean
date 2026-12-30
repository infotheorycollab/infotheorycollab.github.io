import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Generic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open scoped ContDiff
open Matrix

theorem det_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : E → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, ContDiff ℝ ω (fun x => A x i j)) :
    ContDiff ℝ ω (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply']
  refine ContDiff.sum (fun σ _ => contDiff_const.mul ?_)
  exact contDiff_prod (fun i _ => h (σ i) i)

noncomputable def liftEntry (x : Source 3) (j : ℕ) : ℝ :=
  if h : j < 3 then x ⟨j,h⟩ else ‖x‖^2

noncomputable def liftDiff {n : ℕ} (x : Fin (n+1) → Source 3) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => liftEntry (x i.succ) j.val - liftEntry (x 0) j.val)

theorem liftDiff_analytic (n : ℕ) :
    ContDiff ℝ ω (fun x : Fin (n+1) → Source 3 => (liftDiff x).det) := by
  refine det_analytic liftDiff (fun i j => ?_)
  simp only [liftDiff,Matrix.of_apply,liftEntry]
  split
  · fun_prop
  · exact ContDiff.sub (ContDiff.norm_sq ℝ (by fun_prop)) (ContDiff.norm_sq ℝ (by fun_prop))

/-- Shifted distance matrix. If the sites lie on a sphere of radius 7/6, it is
minus twice the Gram matrix of the vectors from the center. -/
noncomputable def shifted {n : ℕ} (x : Fin n → Source 3) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => ‖x i - x j‖^2 - 2*(7/6)^2)

theorem shifted_analytic (n : ℕ) :
    ContDiff ℝ ω (fun x : Fin n → Source 3 => (shifted x).det) := by
  refine det_analytic shifted (fun i j => ?_)
  exact ContDiff.sub (ContDiff.norm_sq ℝ (by fun_prop)) contDiff_const

noncomputable def positionTest (n : ℕ) (x : Fin (n+1) → Source 3) : ℝ :=
  (liftDiff x).det * if n ≤ 3 then (shifted x).det else 1

theorem test_analytic (n : ℕ) : ContDiff ℝ ω (positionTest n) := by
  unfold positionTest
  by_cases h : n ≤ 3
  · simp only [if_pos h]
    exact (liftDiff_analytic n).mul (shifted_analytic _)
  · simp only [if_neg h,mul_one]
    exact liftDiff_analytic n

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
