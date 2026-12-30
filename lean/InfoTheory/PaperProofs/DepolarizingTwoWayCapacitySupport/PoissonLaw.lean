import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.CircleLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Metric InnerProductSpace

def P (r : ℝ) (z : ℂ) := poissonKernel 0 r z
def avg (r : ℝ) (f : ℂ → ℝ) := ∫ z, P r z * f z ∂circleLaw

variable {r : ℝ} {f g : ℂ → ℝ}

theorem P_meas (r : ℝ) : Measurable (P r) := by unfold P poissonKernel;fun_prop

theorem P_integrable (hr : |r| < 1) (hf : Integrable f circleLaw) :
    Integrable (fun z => P r z * f z) circleLaw := by
  have h : ContinuousOn (P r) (sphere 0 1) := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    have hne : z - (r:ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      rintro rfl
      simp at hn
      linarith
    unfold P poissonKernel
    simp only [sub_zero]
    fun_prop (disch := simp [hne])
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn h
  exact hf.bdd_mul (P_meas r).aestronglyMeasurable (circle_mem.mono fun z hz => hM z hz)

theorem avg_const (hr : |r| < 1) (c : ℝ) : avg r (fun _ => c) = c := by
  rw [avg,circle_int (f := fun z => P r z*c) (by exact (P_meas r).mul measurable_const)]
  exact (harmonicOnNhd_const (s := closedBall (0:ℂ) 1) c).circleAverage_poissonKernel_smul
    (w := (r:ℂ)) (by simpa [mem_ball] using hr)

theorem avg_add (hr : |r| < 1) (hf : Integrable f circleLaw) (hg : Integrable g circleLaw) :
    avg r (fun z => f z + g z) = avg r f + avg r g := by
  simp only [avg,mul_add]
  exact integral_add (P_integrable hr hf) (P_integrable hr hg)

theorem avg_boundary (hr : |r| < 1) {w : ℂ} (hw : ‖w‖ = 1) :
    avg r (fun z => Real.log ‖z-w‖) = Real.log ‖(r:ℂ)-w‖ := by
  rw [avg,circle_int (f := fun z => P r z*log ‖z-w‖) (by unfold P poissonKernel;fun_prop)]
  simp only [P,poissonKernel_eq_re_herglotzRieszKernel]
  exact circleAverage_re_herglotzRieszKernel_mul_log (by simpa [mem_sphere] using hw)
    (by simpa [mem_ball] using hr)

theorem avg_outside (hr : |r| < 1) {w : ℂ} (hw : 1 < ‖w‖) :
    avg r (fun z => Real.log ‖z-w‖) = Real.log ‖(r:ℂ)-w‖ := by
  have hh : HarmonicOnNhd (fun z => Real.log ‖z-w‖) (closedBall (0:ℂ) 1) := by
    intro z hz
    have hn : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    exact AnalyticAt.harmonicAt_log_norm (by fun_prop)
      (by simp only [sub_ne_zero]; exact ne_of_apply_ne norm (hn.trans_lt hw).ne)
  rw [avg,circle_int (f := fun z => P r z*log ‖z-w‖) (by unfold P poissonKernel;fun_prop)]
  exact hh.circleAverage_poissonKernel_smul (w := (r:ℂ)) (by simpa [mem_ball] using hr)

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.P_meas, ``Carleman.P_integrable, ``Carleman.avg_const, ``Carleman.avg_add, ``Carleman.avg_boundary, ``Carleman.avg_outside] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
