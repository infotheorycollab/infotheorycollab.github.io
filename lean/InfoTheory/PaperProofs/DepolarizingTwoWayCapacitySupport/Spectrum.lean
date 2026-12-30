import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Tangent
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Bell

theorem trace : aa + bb = -1 := by
  have hp := Pstar_pos
  simp only [aa,bb,fixed]
  field_simp
  linarith only [quartic]

theorem determinant : aa * bb - ab * ba = 2 - √2 := by
  have hp := Pstar_pos
  have h1 : bb = -ab := by unfold bb ab; ring
  have h2 : aa + ba = -(1-Pstar)/Pstar^2 := by
    simp only [aa,ba,fixed]
    field_simp
    linarith only [quartic]
  calc
    _ = -ab * (aa+ba) := by rw [h1]; ring
    _ = 1 + (1-2*Pstar)/Pstar^3 := by
      rw [h2]; simp only [ab,fixed]; field_simp; ring
    _ = 1 - (1-Pstar)^2/Pstar := by field_simp; linarith only [quartic]
    _ = _ := by field_simp; linarith only [quadratic]

def jac : Matrix (Fin 3) (Fin 3) ℂ := !![(√2 : ℝ), 0, 0; aa, aa, ab; ba, ba, bb]

def imagPart : ℝ := √(7-4*√2) / 2
def root (s : ℝ) : ℂ := -1/2 + ↑(s * imagPart) * Complex.I

theorem imag_sq : imagPart^2 = (7-4*√2)/4 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : 0 ≤ 7-4*√2 := by nlinarith
  rw [imagPart,div_pow,Real.sq_sqrt he]; ring

theorem eigen_factor (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - jac).det =
      (z - ↑(√2 : ℝ)) * (z - root 1) * (z - root (-1)) := by
  have ht : (aa : ℂ) + bb = -1 := by exact_mod_cast trace
  have hd : (aa : ℂ) * bb - (ab : ℂ) * ba = 2 - ↑(√2 : ℝ) := by exact_mod_cast determinant
  have hi : (imagPart : ℂ)^2 = (7-4*↑(√2 : ℝ))/4 := by exact_mod_cast imag_sq
  have hq : (↑imagPart * Complex.I)^2 = -(7-4*↑(√2 : ℝ))/4 := by
    rw [mul_pow,Complex.I_sq,hi]; ring
  simp [Matrix.det_fin_three,jac,Matrix.one_apply,root]
  linear_combination (z - ↑(√2 : ℝ)) * (hd - z * ht + hq)

theorem eigenvalues (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - jac).det = 0 ↔
      z = ↑(√2 : ℝ) ∨ z = root 1 ∨ z = root (-1) := by
  rw [eigen_factor]
  simp [mul_eq_zero,sub_eq_zero,or_assoc]

theorem modulus {s : ℝ} (hs : s^2 = 1) : ‖root s‖ = √(2-√2) ∧ √(2-√2) < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · rw [Complex.norm_def,Complex.normSq_apply]
    congr 1
    simp [root]
    nlinarith [show (s * imagPart)^2 = (7-4*√2)/4 by rw [mul_pow,hs,one_mul,imag_sq]]
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.sqrt_nonneg 2]

end Bell

open Lean in
run_cmd do
  for n in #[``Bell.trace, ``Bell.determinant, ``Bell.imag_sq, ``Bell.eigen_factor, ``Bell.eigenvalues, ``Bell.modulus] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
