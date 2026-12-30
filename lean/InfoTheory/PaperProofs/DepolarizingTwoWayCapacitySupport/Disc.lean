import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.StrongDuality
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open Metric

/-- Compact coordinates w=z/(1+‖z‖) for the Cauchy estimate. -/
def mag (c : ℝ) (w : ℂ) := ‖((1-‖w‖:ℝ):ℂ)+(↑(c-1:ℝ):ℂ)*w‖
def cutLog (δ y : ℝ) := log (max δ y)
variable {w : ℂ} {c δ y : ℝ}

theorem mag_le (hw : ‖w‖ ≤ 1) (hc : c ∈ Set.Icc (0:ℝ) 2) : mag c w ≤ 1 := by
  have h : |c-1| ≤ 1 := by rw [abs_le];constructor <;> linarith [hc.1,hc.2]
  unfold mag
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hw)]
  linarith [mul_le_of_le_one_left (norm_nonneg w) h]

theorem mag_sq (c : ℝ) (w : ℂ) :
    mag c w ^ 2 = (1-c*‖w‖)^2 + 2*(c-1)*(1-‖w‖)*(w.re+‖w‖) := by
  have he : ‖w‖^2 = w.re*w.re+w.im*w.im := by rw [Complex.sq_norm,Complex.normSq_apply]
  rw [mag,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.add_im,Complex.mul_im]
  linear_combination -(c-1)^2 * he

theorem mag_extreme (hw : mag 0 w = 1) (c : ℝ) :
    mag c w = |1-c*‖w‖| := by
  have h : (1-‖w‖)*(w.re+‖w‖) = 0 := by
    have hh := mag_sq 0 w
    rw [hw] at hh
    linarith only [hh]
  have h0 : 0 ≤ mag c w := norm_nonneg _
  apply (pow_left_inj₀ h0 (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mag_sq,sq_abs]
  linarith only [congrArg (fun y => 2*(c-1)*y) h]

theorem mag_normalize (c : ℝ) (z : ℂ) :
    mag c (z/(↑(1+‖z‖:ℝ):ℂ)) = ‖1+(↑(c-1):ℂ)*z‖/(1+‖z‖) := by
  have h : 0 < 1+‖z‖ := by positivity
  unfold mag
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
    show 1-‖z‖/(1+‖z‖) = 1/(1+‖z‖) by field_simp <;> ring,
    Complex.ofReal_div,Complex.ofReal_one,← mul_div_assoc,← add_div,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]

theorem cut_nonpos (hd : 0 < δ) (hd' : δ ≤ 1) (hy : y ≤ 1) : cutLog δ y ≤ 0 :=
  Real.log_nonpos (hd.le.trans (le_max_left _ _)) (max_le hd' hy)

theorem cut_bound (hd : 0 < δ) (y : ℝ) : y ≤ exp (cutLog δ y) := by
  rw [cutLog,Real.exp_log (hd.trans_le (le_max_left _ _))]
  exact le_max_right _ _

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.mag_le, ``Carleman.mag_sq, ``Carleman.mag_extreme, ``Carleman.mag_normalize, ``Carleman.cut_nonpos, ``Carleman.cut_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
