import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Sandwich
import Lean.Util.CollectAxioms

/-! # Mass rescaling with explicit off-diagonal entries -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

/-- Mixing with the singleton preserves LP feasibility and multiplies each
off-diagonal entry by the ratio of the two off-diagonal masses. -/
theorem delsarteFeasible_scale_offDiagonal {n : ℕ} {M T : ℝ} {A : Fin (n + 1) → ℝ}
    (hA : DelsarteFeasible n M A) (hM : 1 < M) (hT : 1 ≤ T) (hTM : T ≤ M) :
    DelsarteFeasible n T (fun i => if i = 0 then 1 else ((T - 1) / (M - 1)) * A i) := by
  let t := (T - 1) / (M - 1)
  let e (i : Fin (n + 1)) : ℝ := if i = 0 then 1 else 0
  let C (i : Fin (n + 1)) : ℝ := t * A i + (1 - t) * e i
  have he : DelsarteFeasible n 1 e := singleton_delsarteFeasible n
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr hM.le)
  have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr hM)).mpr (sub_le_sub_right hTM 1)
  have hC : DelsarteFeasible n T C := {
    A0_eq_one := by simp [C, e, hA.A0_eq_one]
    nonneg := fun i => add_nonneg (mul_nonneg ht₀ (hA.nonneg i))
      (mul_nonneg (sub_nonneg.mpr ht₁) (he.nonneg i))
    mass_eq := by
      simp only [C, sum_add_distrib, ← mul_sum, hA.mass_eq, he.mass_eq, mul_one]
      have ht : t * (M - 1) = T - 1 := div_mul_cancel₀ _ (sub_pos.mpr hM).ne'
      linarith only [ht]
    krawtchouk_nonneg := fun j => by
      simp only [C, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
      exact add_nonneg (mul_nonneg ht₀ (hA.krawtchouk_nonneg j))
        (mul_nonneg (sub_nonneg.mpr ht₁) (he.krawtchouk_nonneg j))
  }
  have hEq : C = (fun i => if i = 0 then 1 else t * A i) := by
    funext i
    by_cases hi : i = 0
    · simp [C, e, hi, hA.A0_eq_one]
    · simp [C, e, hi]
  rw [hEq] at hC
  exact hC

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let extra := (← collectAxioms ``delsarteFeasible_scale_offDiagonal).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "delsarteFeasible_scale_offDiagonal depends on disallowed axioms: {extra}"
