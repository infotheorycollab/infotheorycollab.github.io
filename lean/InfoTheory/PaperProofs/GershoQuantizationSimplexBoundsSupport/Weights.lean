import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Bounds

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real

theorem sine_difference (A B : ℝ) :
    sin A*cos A + sin B*cos B - sin (A+B)*cos (A+B) =
      2*sin A*sin B*sin (A+B) := by
  rw [sin_add,cos_add]
  linear_combination -(sin A*cos A)*sin_sq_add_cos_sq B - (sin B*cos B)*sin_sq_add_cos_sq A

theorem triangle_sum {A B C : ℝ} (h : A+B+C = π) :
    sin A*cos A + sin B*cos B + sin C*cos C = 2*sin A*sin B*sin C := by
  have p := sine_difference A B
  rw [show A+B = π-C by linarith,sin_pi_sub,cos_pi_sub] at p
  linarith

theorem triangle_squares {A B C : ℝ} (h : A+B+C = π) :
    sin A^2+sin B^2+sin C^2 = 2+2*cos A*cos B*cos C := by
  have k := sin_sq_add_cos_sq C
  have eq : cos C = sin A*sin B-cos A*cos B := by
    rw [show C=π-(A+B) by linarith,cos_pi_sub,cos_add]
    ring
  rw [eq] at k ⊢
  linear_combination k + (cos A)^2*sin_sq_add_cos_sq B + (1-(sin B)^2)*sin_sq_add_cos_sq A

theorem triangle_cubes {A B C : ℝ} (h : A+B+C = π) :
    sin A*cos A*sin A^2 + sin B*cos B*sin B^2 + sin C*cos C*sin C^2 =
      (sin A*cos A + sin B*cos B + sin C*cos C) * (1/2+2*cos A*cos B*cos C) := by
  have p := sine_difference (2*A) (2*B)
  rw [show 2*A+2*B = 2*π-2*C by linarith, sin_two_pi_sub, cos_two_pi_sub] at p
  simp only [sin_two_mul,cos_two_mul] at p
  linear_combination -p/4 - (2*cos A*cos B*cos C)*triangle_sum h +
    sin A*cos A*sin_sq_add_cos_sq A + sin B*cos B*sin_sq_add_cos_sq B +
    sin C*cos C*sin_sq_add_cos_sq C

noncomputable def triangleT (A B C u : ℝ) :=
  4*u*(sin A^2+sin B^2+sin C^2)/9

theorem trig_weight {A B C : ℝ} (h : A+B+C = π) (u : ℝ) :
    sin A*cos A*(4*u*sin A^2/3) + sin B*cos B*(4*u*sin B^2/3) +
      sin C*cos C*(4*u*sin C^2/3) =
      (sin A*cos A + sin B*cos B + sin C*cos C) * (3*triangleT A B C u - 2*u) := by
  unfold triangleT
  rw [triangle_squares h]
  linear_combination (4*u/3)*triangle_cubes h

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
