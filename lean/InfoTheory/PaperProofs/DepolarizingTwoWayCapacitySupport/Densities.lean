import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Potential
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Metric

def density (v : ℝ) (z : ℂ) := P (pole v) z
def primal (a b : ℝ) (z : ℂ) := a/b*density a z-density b z
def dual (a b : ℝ) (z : ℂ) := density b z-beta a b

variable {a b v : ℝ} {z : ℂ}

theorem density_value (ha : 1 < a) (hv : 0 < v) (hz : ‖z‖ = 1) :
    density v z = v*(a^2-1)/((coord a z-1)*v^2+(a^2-coord a z)) := by
  unfold density P poissonKernel
  simp only [sub_zero,hz,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [norm_sub_rev,real_distance hz]
  unfold pole coord
  have h : 0 < a^2-1 := by nlinarith
  have h₁ : ((1-v)/(1+v))^2-2*((1-v)/(1+v))*z.re+1 ≠ 0 := by
    rw [← real_distance hz]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (ne_of_apply_ne norm (by rw [Complex.norm_real,Real.norm_eq_abs,hz];exact (pole_lt hv).ne))))
  have he : (1+(a^2-1)*(1+z.re)/2-1)*v^2+(a^2-(1+(a^2-1)*(1+z.re)/2)) =
      (a^2-1)*(1+v)^2/4 * (((1-v)/(1+v))^2-2*((1-v)/(1+v))*z.re+1) := by
    field_simp
    <;> ring
  rw [he,div_mul_eq_div_div]
  congr 1
  field_simp
  <;> ring

theorem density_a (h : Params a b) (hz : ‖z‖ = 1) : density a z = a/coord a z := by
  have ha := h.al
  rw [density_value ha (by linarith) hz,show
    (coord a z-1)*a^2+(a^2-coord a z) = coord a z*(a^2-1) by ring]
  exact mul_div_mul_right _ _ (by nlinarith : a^2-1 ≠ 0)

theorem density_b (h : Params a b) (hz : ‖z‖ = 1) : density b z = 3*b/(4-coord a z) := by
  have ha := h.al
  rw [density_value ha h.bl hz,show
    (coord a z-1)*b^2+(a^2-coord a z) = (4-coord a z)*((a^2-1)/3) by
      linear_combination ((coord a z-1)/3)*h.eq]
  conv_lhs => rw [show b*(a^2-1) = 3*b*((a^2-1)/3) by ring]
  exact mul_div_mul_right _ _ (by nlinarith : (a^2-1)/3 ≠ 0)

theorem densities_nonneg (h : Params a b) (hβ : beta a b < b) (hz : ‖z‖ = 1) :
    0 ≤ primal a b z ∧ 0 < dual a b z := by
  have hx := coord_mem h.al hz
  have h₁ : 0 < coord a z := by linarith [hx.1]
  have h₂ : 0 < 4-coord a z := by nlinarith [hx.2,h.eq,h.bl]
  have hb := h.bl
  unfold primal dual
  rw [density_a h hz,density_b h hz]
  constructor
  · rw [sub_nonneg]
    field_simp
    linarith only [hx.2,congrArg (fun y : ℝ => y*coord a z) h.eq]
  rw [sub_pos,lt_div_iff₀ h₂]
  nlinarith [mul_lt_mul_of_pos_right hβ h₂,hx.1]

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.density_value, ``Carleman.density_a, ``Carleman.density_b, ``Carleman.densities_nonneg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
