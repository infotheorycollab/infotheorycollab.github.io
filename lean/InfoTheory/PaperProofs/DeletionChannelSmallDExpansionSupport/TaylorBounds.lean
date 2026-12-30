import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AnalyticPotential

/-! Cauchy estimates and a uniform Taylor remainder bound at half the disk radius. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

variable {f : ℂ → ℂ} {R B : ℝ}

def coefficient (f : ℂ → ℂ) (j : ℕ) := (j.factorial:ℂ)⁻¹ * iteratedDeriv j f 0

def trunc (f : ℂ → ℂ) (m : ℕ) (z : ℂ) :=
  ∑ j ∈ range m, coefficient f j * z^j

structure DiskBound (f : ℂ → ℂ) (R B : ℝ) : Prop where
  radius : 0 < R
  nonneg : 0 ≤ B
  analytic : AnalyticOnNhd ℂ f {z | ‖z‖ ≤ R}
  bound : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B

theorem DiskBound.diff (h : DiskBound f R B) :
    DifferentiableOn ℂ f (Metric.closedBall 0 R) := by
  intro z hz
  exact (h.analytic z (by simpa using hz)).differentiableAt.differentiableWithinAt

theorem DiskBound.cauchy (h : DiskBound f R B) (j : ℕ) :
    ‖coefficient f j‖ ≤ B / R^j := by
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j h.radius
    ((h.diff.mono Metric.closure_ball_subset_closedBall).diffContOnCl)
    (fun z hz => h.bound z (by simpa using (show dist z 0 ≤ R from (Metric.mem_sphere.mp hz).le)))
  rw [coefficient,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),
    ← mul_div_assoc]
  exact hc

theorem DiskBound.term (h : DiskBound f R B) (j : ℕ) (z : ℂ) :
    ‖coefficient f j * z^j‖ ≤ B * (‖z‖/R)^j := by
  rw [norm_mul,norm_pow,div_pow]
  refine (mul_le_mul_of_nonneg_right (h.cauchy j) (by positivity : 0 ≤ ‖z‖^j)).trans_eq ?_
  ring

theorem DiskBound.series (h : DiskBound f R B) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun j => coefficient f j * z^j) (f z) := by
  have hh := Complex.hasSum_taylorSeries_on_ball
    (h.diff.mono Metric.ball_subset_closedBall) (show z ∈ Metric.ball 0 R by simpa using hz)
  simpa only [sub_zero,smul_eq_mul,coefficient,mul_assoc,mul_left_comm,mul_comm] using hh

theorem DiskBound.remainder (h : DiskBound f R B) {z : ℂ} (hz : ‖z‖ ≤ R/2) (m : ℕ) :
    ‖f z - trunc f m z‖ ≤ 2*B*(‖z‖/R)^m := by
  have hr := h.radius
  have hb := h.nonneg
  have hs := (hasSum_nat_add_iff' m).mpr (h.series (show ‖z‖ < R by linarith))
  have hd : ‖z‖ / R ≤ 1/2 := (div_le_iff₀ hr).mpr (by linarith)
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (B*(‖z‖/R)^m)
  have ht (j : ℕ) : ‖coefficient f (j+m) * z^(j+m)‖ ≤ B*(‖z‖/R)^m*(1/2)^j := by
    refine (h.term _ _).trans ?_
    rw [Nat.add_comm,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd j) (by positivity)
  have ha := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht hg.summable
  unfold trunc
  rw [← hs.tsum_eq]
  refine (norm_tsum_le_tsum_norm ha).trans ((ha.tsum_le_tsum ht hg.summable).trans_eq ?_)
  rw [hg.tsum_eq]
  ring

open Lean in
run_cmd do
  for nm in #[``DiskBound.diff,``DiskBound.cauchy,``DiskBound.term,``DiskBound.series,``DiskBound.remainder] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
