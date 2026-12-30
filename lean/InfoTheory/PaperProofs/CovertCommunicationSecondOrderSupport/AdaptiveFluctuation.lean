import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingBounds
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingMaximum

/-! Substep 2c: Elementary positive-part fluctuation bounds for mean-zero random variables
and reduction of TV and randomized/deterministic missed detection to the positive-part integral. -/

open InfoTheory InfoTheory.Bridge Real Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Classical

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Ω : Type*} [Fintype Ω]

theorem finiteMean_abs_le_sqrt (P : ProbDist Ω) (ξ : Ω → ℝ) :
    finiteMean P (fun ω => |ξ ω|) ≤ Real.sqrt (finiteMean P (fun ω => (ξ ω) ^ 2)) := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ P.nonneg
    (g := fun ω => P.pmf ω * (ξ ω) ^ 2) (fun ω => mul_nonneg (P.nonneg ω) (sq_nonneg _))
  simp only [Real.sqrt_mul (P.nonneg _), ← mul_assoc, Real.mul_self_sqrt (P.nonneg _),
    Real.sqrt_sq_eq_abs, P.sum_one, Real.sqrt_one, one_mul] at h
  exact h

/-- For any mean-zero finite random variable `ξ` and any `Δ : ℝ`,
`E[(Δ - ξ)_+] - Δ_+ ≤ √(E[ξ²])`. -/
theorem expect_posPart_sub_le_sqrt (P : ProbDist Ω) (ξ : Ω → ℝ) (Δ : ℝ) :
    finiteMean P (fun ω => max (Δ - ξ ω) 0) - max Δ 0 ≤
      Real.sqrt (finiteMean P (fun ω => (ξ ω) ^ 2)) := by
  have hpt (ω : Ω) : max (Δ - ξ ω) 0 - max Δ 0 ≤ |ξ ω| := by
    have h1 : Δ - ξ ω ≤ Δ + |ξ ω| := by linarith [neg_abs_le (ξ ω)]
    have h2 : Δ + |ξ ω| ≤ max Δ 0 + |ξ ω| := add_le_add_left (le_max_left Δ 0) _
    have h3 : (0 : ℝ) ≤ max Δ 0 + |ξ ω| := add_nonneg (le_max_right Δ 0) (abs_nonneg _)
    linarith [max_le (h1.trans h2) h3]
  have hmean : finiteMean P (fun ω => max (Δ - ξ ω) 0) - max Δ 0 ≤
      finiteMean P (fun ω => |ξ ω|) := by
    unfold finiteMean
    rw [show max Δ 0 = ∑ ω, P.pmf ω * max Δ 0 by rw [← sum_mul, P.sum_one, one_mul]]
    rw [← sum_sub_distrib]
    exact sum_le_sum fun ω _ => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hpt ω) (P.nonneg ω)
  exact hmean.trans (finiteMean_abs_le_sqrt P ξ)

/-- For any mean-zero finite random variable `ξ` and any `Δ ≠ 0`,
`E[(Δ - ξ)_+] - Δ_+ ≤ E[ξ²] / |Δ|`. -/
theorem expect_posPart_sub_le_div (P : ProbDist Ω) (ξ : Ω → ℝ)
    (hmean : finiteMean P ξ = 0) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    finiteMean P (fun ω => max (Δ - ξ ω) 0) - max Δ 0 ≤
      finiteMean P (fun ω => (ξ ω) ^ 2) / |Δ| := by
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · rw [max_eq_right hneg.le, sub_zero, abs_of_neg hneg]
    have hd : 0 < -Δ := neg_pos.mpr hneg
    have hpt (ω : Ω) : max (Δ - ξ ω) 0 ≤ (ξ ω) ^ 2 / (-Δ) := by
      apply max_le _ (by positivity)
      rw [le_div_iff₀ hd]
      by_cases h : 0 ≤ Δ - ξ ω
      · nlinarith
      · nlinarith [le_of_not_ge h]
    unfold finiteMean
    rw [sum_div]
    exact sum_le_sum fun ω _ => by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hpt ω) (P.nonneg ω)
  · rw [max_eq_left hpos.le, abs_of_pos hpos]
    have hpt (ω : Ω) : max (Δ - ξ ω) 0 - Δ + ξ ω ≤ (ξ ω) ^ 2 / Δ := by
      rw [le_div_iff₀ hpos]
      by_cases h : 0 ≤ Δ - ξ ω
      · rw [max_eq_left h]
        nlinarith [sq_nonneg (ξ ω)]
      · rw [max_eq_right (le_of_not_ge h)]
        nlinarith [le_of_not_ge h]
    have hsum : finiteMean P (fun ω => max (Δ - ξ ω) 0) - Δ + finiteMean P ξ ≤
        finiteMean P (fun ω => (ξ ω) ^ 2) / Δ := by
      unfold finiteMean
      have hΔsum : (∑ ω, P.pmf ω * Δ) = Δ := by rw [← sum_mul, P.sum_one, one_mul]
      have hlhs : (∑ ω, P.pmf ω * max (Δ - ξ ω) 0) - Δ + (∑ ω, P.pmf ω * ξ ω) =
          ∑ ω, P.pmf ω * (max (Δ - ξ ω) 0 - Δ + ξ ω) := by
        calc
          (∑ ω, P.pmf ω * max (Δ - ξ ω) 0) - Δ + (∑ ω, P.pmf ω * ξ ω)
              = (∑ ω, P.pmf ω * max (Δ - ξ ω) 0) - (∑ ω, P.pmf ω * Δ) + (∑ ω, P.pmf ω * ξ ω) := by
                rw [hΔsum]
          _ = ∑ ω, P.pmf ω * (max (Δ - ξ ω) 0 - Δ + ξ ω) := by
                rw [← sum_sub_distrib, ← sum_add_distrib]
                exact sum_congr rfl fun ω _ => by ring
      rw [hlhs, sum_div]
      exact sum_le_sum fun ω _ => by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hpt ω) (P.nonneg ω)
    linarith [hmean]

/-- Truncation + 1-Lipschitz shift inequality: if `y ≥ y_T`, then
`(λ - y)_+ ≤ (λ - rg - (y_T - μ_T))_+ + |μ_T - rg|`. -/
theorem posPart_le_of_truncation {lam rg y yT muT : ℝ} (hy : yT ≤ y) :
    max (lam - y) 0 ≤ max (lam - rg - (yT - muT)) 0 + |muT - rg| := by
  apply max_le _ (add_nonneg (le_max_right _ _) (abs_nonneg _))
  have h1 : lam - y ≤ lam - rg - (yT - muT) + |muT - rg| := by
    linarith [le_abs_self (rg - muT), abs_sub_comm rg muT]
  exact h1.trans (add_le_add_left (le_max_left _ _) _)

/-- Reduction of both deterministic and randomized missed detection to the
positive-part shortfall `∑ z, max (λ * N(z) - R(z)) 0`. -/
theorem testingBeta_ge_of_posPart (r : Bool) (R N : ProbDist Ω) {α lam : ℝ}
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) :
    1 - α - ((1 - α) * (1 - lam) + ∑ z, max (lam * N.pmf z - R.pmf z) 0) ≤
      testingBeta r α N R := by
  have hrand : 1 - α - ((1 - α) * (1 - lam) + ∑ z, max (lam * N.pmf z - R.pmf z) 0) ≤
      randomizedBeta α N R := by
    unfold randomizedBeta
    apply le_csInf
    · refine ⟨1, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using hα, ?_⟩
      simp [R.sum_one]
    · rintro _ ⟨ψ, hψ, hψα, rfl⟩
      have hpow := randomizedTest_power_excess_le R N ψ (fun z => (hψ z).1) (fun z => (hψ z).2) hlam hψα
      have hcomp : (∑ z, (1 - ψ z) * R.pmf z) = 1 - ∑ z, ψ z * R.pmf z := by
        simp_rw [sub_mul, one_mul, sum_sub_distrib, R.sum_one]
      linarith
  cases r with
  | true => exact hrand
  | false => exact hrand.trans (randomizedBeta_le_deterministic α N R hα)

end

open Lean in
run_cmd do
  for decl in [``finiteMean_abs_le_sqrt, ``expect_posPart_sub_le_sqrt,
      ``expect_posPart_sub_le_div, ``posPart_le_of_truncation,
      ``testingBeta_ge_of_posPart] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
