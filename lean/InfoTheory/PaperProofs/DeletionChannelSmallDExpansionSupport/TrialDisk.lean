import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialConsistency
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TaylorBounds
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LocalEntropy

/-! Relative control of all short word probabilities and their logarithms on a common disk. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Gevrey

variable {W : ℂ → List Bool → ℂ} {τ c R : ℝ} {z : ℂ} {m : ℕ}

def trialRatio (W : ℂ → List Bool → ℂ) (w : List Bool) (z : ℂ) :=
  W z w * (2:ℂ)^w.length

theorem BenchmarkFamily.analytic (h : BenchmarkFamily W τ c) (w : List Bool)
    (hz : ‖z‖ < τ) : AnalyticAt ℂ (fun t => W t w) z :=
  (h.diff w).analyticAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)

theorem BenchmarkFamily.ratio_bound (h : BenchmarkFamily W τ c) (w : List Bool) :
    DiskBound (trialRatio W w) (τ/2) (18*exp (c*w.length)) := by
  have := h.pos
  refine ⟨by positivity,by positivity,fun z hz =>
    (h.analytic w ((show ‖z‖ ≤ τ/2 from hz).trans_lt (by linarith))).mul analyticAt_const,?_⟩
  intro z hz
  rw [trialRatio,norm_mul,norm_pow,Complex.norm_ofNat]
  exact (le_div_iff₀ (by positivity)).mp (h.bound z (by linarith) w)

structure TrialDisk (W : ℂ → List Bool → ℂ) (τ c R : ℝ) (m : ℕ) : Prop
    extends BenchmarkFamily W τ c where
  scale : 0 < R
  growth : 0 < c
  narrow : R ≤ τ/4
  small : R*exp (c*m) ≤ τ/144

theorem TrialDisk.close (h : TrialDisk W τ c R m) (w : List Bool) (hw : w.length ≤ m)
    (hz : ‖z‖ ≤ R) : ‖trialRatio W w z - 1‖ ≤ 1/2 := by
  have ht := h.pos
  have hh := (h.ratio_bound w).remainder (z:=z) (by linarith [h.narrow]) 1
  have he : trialRatio W w 0 = 1 := by
    rw [trialRatio,h.zero,cylinders,fair_mass]
    push_cast
    rw [← mul_pow]
    norm_num
  simp only [trunc,sum_range_one,coefficient,Nat.factorial_zero,Nat.cast_one,inv_one,
    iteratedDeriv_zero,he,pow_zero,mul_one,pow_one] at hh
  have hu : ‖z‖ * exp (c*w.length) ≤ τ/144 :=
    (mul_le_mul hz (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hw) h.growth.le)) (exp_pos _).le h.scale.le).trans h.small
  refine hh.trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem TrialDisk.values (h : TrialDisk W τ c R m) (w : List Bool) (hw : w.length ≤ m)
    (hz : ‖z‖ ≤ R) :
    1/2 ≤ (trialRatio W w z).re ∧ ‖W z w‖ ≤ 2/2^w.length ∧
    ‖Complex.log (trialRatio W w z)‖ ≤ (2+π)*2 := by
  have hc := h.close w hw hz
  have he := (Complex.abs_re_le_norm _).trans hc
  rw [Complex.sub_re,Complex.one_re] at he
  have hr : 1/2 ≤ (trialRatio W w z).re := by linarith [(abs_le.mp he).1]
  have hu : ‖trialRatio W w z‖ ≤ 2 := by
    have hh := (norm_sub_norm_le _ _).trans hc
    rw [norm_one] at hh
    linarith
  refine ⟨hr,?_,log_bound (a:=2) (by norm_num) hu (by linarith)⟩
  rwa [trialRatio,norm_mul,norm_pow,Complex.norm_ofNat,← le_div_iff₀ (by positivity)] at hu

open Lean in
run_cmd do
  for nm in #[``BenchmarkFamily.analytic,``BenchmarkFamily.ratio_bound,``TrialDisk.close,``TrialDisk.values] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
