import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Potential
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory

def outer (u : ℝ) := (1+u)/(1-u)
variable {a x u v : ℝ}

theorem outer_far (hu : 0 < u) (hu' : u ≠ 1) : 1 < ‖(outer u:ℂ)‖ := by
  rw [Complex.norm_real,Real.norm_eq_abs,outer,abs_div,abs_of_pos (by positivity),
    one_lt_div (abs_pos.mpr (sub_ne_zero.mpr hu'.symm)),abs_lt]
  constructor <;> linarith

theorem exterior_distance (hu' : u ≠ 1) (hx : (x-1)*u^2 = x-a^2)
    {z : ℂ} (hz : ‖z‖ = 1) :
    |x-coord a z| = (|x-1| *(1-u)^2/4)*‖z-(outer u:ℂ)‖*‖z-(outer u:ℂ)‖ := by
  rw [mul_assoc,← sq,norm_sub_rev,real_distance hz]
  have he : 0 ≤ outer u^2-2*outer u*z.re+1 := by rw [← real_distance hz]; positivity
  have h : x-coord a z =
      ((x-1)*(1-u)^2/4)*(outer u^2-2*outer u*z.re+1) := by
    unfold outer coord
    have : 1-u ≠ 0 := sub_ne_zero.mpr hu'.symm
    field_simp
    <;> (clear * - hx; grind)
  rw [h,abs_mul,abs_of_nonneg he,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (1-u)),
    abs_of_pos (by norm_num : (0:ℝ)<4)]

theorem exterior_potential (ha : 1 < a) (hu : 0 < u) (hv : 0 < v)
    (hx : (x-1)*u^2 = x-a^2) :
    Integrable (pot a x) circleLaw ∧
      avg (pole v) (pot a x) = log (|x-1| *((u+v)/(1+v))^2) := by
  have hu' : u ≠ 1 := by rintro rfl;nlinarith
  have hx' : x ≠ 1 := by rintro rfl;nlinarith
  have h₀ : 1-u ≠ 0 := sub_ne_zero.mpr hu'.symm
  have h₁ := abs_pos.mpr (sub_ne_zero.mpr hx')
  have h₂ := (outer_far hu hu').le
  obtain ⟨hi,he⟩ := product_potential (pole_lt hv) (by positivity : 0 < |x-1| *(1-u)^2/4)
    h₂ h₂ (fun z hz => exterior_distance hu' hx hz)
  refine ⟨hi,he.trans (congrArg log ?_)⟩
  rw [mul_assoc,← sq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold outer pole
  field_simp
  <;> ring

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.outer_far, ``Carleman.exterior_distance, ``Carleman.exterior_potential] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
