import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! The fractional moment estimate used in the random-coding proof of
the uniform-input Forney lower bound. -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

/-- A finite score with negative mean admits a fractional exponential
moment strictly below one. The weights are normalized to sum to one. -/
theorem exists_fractional_exponential_moment_lt_one {ι : Type*} [Fintype ι]
    (p s : ι → ℝ) (hp : ∑ i, p i = 1) (hs : ∑ i, p i * s i < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (∑ i, p i * Real.exp (ρ * s i)) < 1 := by
  let F (ρ : ℝ) := ∑ i, p i * Real.exp (ρ * s i)
  have hF₀ : F 0 = 1 := by simpa [F] using hp
  have hterm (i : ι) : HasDerivAt (fun ρ => p i * Real.exp (ρ * s i)) (p i * s i) 0 := by
    have hdr := ((hasDerivAt_id (0 : ℝ)).mul_const (s i)).exp.const_mul (p i)
    simpa using hdr
  have hF : HasDerivAt F (∑ i, p i * s i) 0 := HasDerivAt.fun_sum fun i _ => hterm i
  have hRight : Tendsto (slope F 0) (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, p i * s i)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp hF.hasDerivWithinAt
  have hslope : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slope F 0 ρ < 0 :=
    hRight.eventually_lt_const hs
  have hUpper : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ρ < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num))
  have hLower : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, hlt, hneg⟩ := (hLower.and (hUpper.and hslope)).exists
  refine ⟨ρ, hρ, hlt, ?_⟩
  rw [slope_def_field, sub_zero, hF₀, div_lt_iff₀ hρ, zero_mul] at hneg
  exact sub_neg.mp hneg

run_cmd do
  let axioms ← Lean.collectAxioms ``exists_fractional_exponential_moment_lt_one
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "The fractional exponential moment depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
