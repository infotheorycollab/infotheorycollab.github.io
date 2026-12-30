import Mathlib.Tactic.FieldSimp
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Variational
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped Topology

open Set
namespace Bump
variable {j k : ℕ}


open scoped ContDiff

def energy (f : ℝ → ℝ) (x : ℝ) := (deriv f x)^2 / f x

structure Regular (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ x, 0 ≤ f x
  integral : Integrable f
  unit : ∫ x, f x = 1
  entropy : Integrable (fun x => f x * log (f x))
  second : Integrable (fun x => x^2 * f x)
  fisher : Integrable (energy f)

def normSq (b : ℝ → ℝ) := ∫ x, b x ^ 2

def density (b : ℝ → ℝ) (x : ℝ) := b x ^ 2 / normSq b

variable {b : ℝ → ℝ}

theorem norm_pos (hc : Continuous b) (hs : HasCompactSupport b) (hn : ∃ x, b x ≠ 0) :
    0 < normSq b := by
  obtain ⟨x,hx⟩ := hn
  exact (hc.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hs.comp_left (g := fun x => x^2) (by norm_num : (0:ℝ)^2 = 0)) (fun y => sq_nonneg _) (pow_ne_zero 2 hx)

theorem energy_le (hc : ContDiff ℝ ∞ b) (hp : 0 < normSq b) (x : ℝ) :
    energy (density b) x ≤ 4 * (deriv b x)^2 / normSq b := by
  by_cases h : b x = 0
  · simp only [energy,density,h,zero_pow (by decide : 2 ≠ 0),zero_div,div_zero]
    positivity
  have hd := (((hc.differentiable (by simp) x).hasDerivAt.pow 2).div_const (normSq b))
  unfold energy
  rw [show deriv (density b) x = _ from hd.deriv,density]
  norm_num
  field_simp
  <;> ring_nf <;> exact le_rfl

theorem regular (hc : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) (hn : ∃ x, b x ≠ 0) :
    Regular (density b) := by
  have hp := norm_pos hc.continuous hs hn
  have hd : ContDiff ℝ ∞ (density b) := (hc.pow 2).div_const _
  have hcs : HasCompactSupport (density b) :=
    hs.comp_left (g := fun x => x^2 / normSq b) (by simp)
  have hi := hd.continuous.integrable_of_hasCompactSupport (μ := volume) hcs
  refine ⟨hd, fun _ => div_nonneg (sq_nonneg _) hp.le, hi, ?_, ?_, ?_, ?_⟩
  · unfold density
    rw [integral_div,show (∫ x, b x^2) = normSq b from rfl,div_self hp.ne']
  · exact (continuous_mul_log.comp hd.continuous).integrable_of_hasCompactSupport
      (hcs.comp_left (g := fun x => x * log x) (by simp))
  · exact ((continuous_id.pow 2).mul hd.continuous).integrable_of_hasCompactSupport
      hcs.mul_left
  · have hdc := hc.continuous_deriv (by simp)
    have hd2 : Continuous (fun x => (deriv b x)^2) := hdc.pow 2
    have hs2 : HasCompactSupport (fun x => (deriv b x)^2) :=
      hs.deriv.comp_left (g := fun x : ℝ => x^2) (by simp)
    have hg : Integrable (fun x => 4 * (deriv b x)^2 / normSq b) :=
      ((hd2.integrable_of_hasCompactSupport hs2).const_mul 4).div_const (normSq b)
    refine hg.mono' (((hd.continuous_deriv (by simp)).measurable.pow_const 2).div
      hd.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards with x
    have hne : 0 ≤ energy (density b) x :=
      div_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hp.le)
    rw [Real.norm_eq_abs,abs_of_nonneg hne]
    exact energy_le hc hp x

end Bump

open Lean in
run_cmd do
  for n in #[``Bump.norm_pos, ``Bump.energy_le, ``Bump.regular] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
