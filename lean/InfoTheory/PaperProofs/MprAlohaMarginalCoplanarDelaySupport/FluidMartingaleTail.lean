import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! A finite-horizon maximal-error bound for the square submartingales in the fluid scaling. -/

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Doob's maximal inequality for the square submartingale bounds the probability of any
    absolute deviation above `scale * ε` before slot `n`. -/
theorem square_submartingale_scaled_tail {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : Filtration ℕ m) (M : ℕ → Ω → ℝ)
    (hsq : Submartingale (fun k ω => M k ω ^ 2) G μ) (n : ℕ)
    {scale ε : ℝ} (hscale : 0 < scale) (hε : 0 < ε) :
    μ.real {ω | ∃ k ≤ n, scale * ε < |M k ω|} ≤
      (∫ ω, M n ω ^ 2 ∂μ) / (scale * ε) ^ 2 := by
  let level : ℝ≥0 := ⟨(scale * ε) ^ 2, sq_nonneg _⟩
  let large := {ω | (level : ℝ) ≤
    (range (n + 1)).sup' nonempty_range_add_one (fun k => M k ω ^ 2)}
  have hset : {ω | ∃ k ≤ n, scale * ε < |M k ω|} ⊆ large := by
    rintro ω ⟨k, hk, hlarge⟩
    have hfirst : (level : ℝ) ≤ M k ω ^ 2 := by
      change (scale * ε) ^ 2 ≤ M k ω ^ 2
      rw [← sq_abs (M k ω)]
      exact (sq_le_sq₀ (mul_nonneg hscale.le hε.le) (abs_nonneg _)).2 hlarge.le
    exact hfirst.trans (Finset.le_sup' (fun j => M j ω ^ 2) (mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hnonneg : 0 ≤ fun k ω => M k ω ^ 2 := fun k ω => sq_nonneg (M k ω)
  have hsqNonneg : 0 ≤ᵐ[μ] fun ω => M n ω ^ 2 := ae_of_all μ fun ω => sq_nonneg (M n ω)
  have hcompare : (∫ ω in large, M n ω ^ 2 ∂μ) ≤ ∫ ω, M n ω ^ 2 ∂μ :=
    integral_mono_measure Measure.restrict_le_self hsqNonneg (hsq.integrable n)
  have hDoob : (level : ℝ≥0∞) * μ large ≤ ENNReal.ofReal (∫ ω, M n ω ^ 2 ∂μ) :=
    (maximal_ineq hsq hnonneg (ε := level) n).trans (ENNReal.ofReal_le_ofReal hcompare)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDoob
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal
    (integral_nonneg (fun ω => sq_nonneg (M n ω)))] at hreal
  calc
    μ.real {ω | ∃ k ≤ n, scale * ε < |M k ω|} ≤ μ.real large := measureReal_mono hset
    _ ≤ (∫ ω, M n ω ^ 2 ∂μ) / (scale * ε) ^ 2 :=
      (le_div_iff₀ (by positivity)).2 (by
        change (scale * ε) ^ 2 * (μ large).toReal ≤ _ at hreal
        change (μ large).toReal * (scale * ε) ^ 2 ≤ _
        rwa [mul_comm])

/-- A terminal second moment linear in the slot count makes scaled maximal errors
    vanish in probability whenever the slot horizon is at most linear in the scale. -/
theorem scaled_martingale_tail_tendsto {Ω : ℕ → Type*} [m : ∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsFiniteMeasure (μ j)] (G : ∀ j, Filtration ℕ (m j))
    (M : ∀ j, ℕ → Ω j → ℝ) (slots : ℕ → ℕ) (scale : ℕ → ℝ)
    (hscale : ∀ j, 0 < scale j) (hdiverge : Tendsto scale atTop atTop)
    (hsq : ∀ j, Submartingale (fun k ω => M j k ω ^ 2) (G j) (μ j))
    {horizon coefficient ε : ℝ} (hcoefficient : 0 ≤ coefficient) (hε : 0 < ε)
    (hslots : ∀ j, (slots j : ℝ) ≤ scale j * horizon)
    (hbound : ∀ j, (∫ ω, M j (slots j) ω ^ 2 ∂μ j) ≤ coefficient * (slots j : ℝ)) :
    Tendsto (fun j => (μ j).real {ω | ∃ k ≤ slots j, scale j * ε < |M j k ω|}) atTop (𝓝 0) := by
  have hupper (j : ℕ) : (μ j).real {ω | ∃ k ≤ slots j, scale j * ε < |M j k ω|} ≤
      (coefficient * horizon / ε ^ 2) * (scale j)⁻¹ := by
    calc
      _ ≤ (∫ ω, M j (slots j) ω ^ 2 ∂μ j) / (scale j * ε) ^ 2 :=
        square_submartingale_scaled_tail (μ j) (G j) (M j) (hsq j) (slots j) (hscale j) hε
      _ ≤ coefficient * (slots j : ℝ) / (scale j * ε) ^ 2 :=
        div_le_div_of_nonneg_right (hbound j) (sq_nonneg _)
      _ ≤ coefficient * (scale j * horizon) / (scale j * ε) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hslots j) hcoefficient) (sq_nonneg _)
      _ = _ := by field_simp [(hscale j).ne', hε.ne']
  have ht : Tendsto (fun j => (coefficient * horizon / ε ^ 2) * (scale j)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hdiverge)
  exact squeeze_zero (fun _ => measureReal_nonneg) hupper ht

open Lean Elab Command in
run_cmd do
  for n in [``square_submartingale_scaled_tail, ``scaled_martingale_tail_tendsto] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
