import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.ScalarIntegral
open Real

noncomputable def coeff (k : ℕ) := (-1:ℝ)^k / (k+1).factorial

noncomputable def poly (z : ℝ) := ∑ k ∈ Finset.range 8, coeff k * z^(k+1)

theorem derivative (z : ℝ) : HasDerivAt (fun t => exp t * (1-poly t))
    (exp z * z^8/40320) z := by
  have hd : HasDerivAt poly
      (∑ k ∈ Finset.range 8, coeff k * ((k+1:ℕ) * z^k)) z := by
    apply HasDerivAt.fun_sum (A := fun k t => coeff k * t^(k+1))
    intro k _
    simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (k+1) z).const_mul (coeff k)
  apply ((hasDerivAt_exp z).mul (hd.const_sub 1)).congr_deriv
  norm_num [poly,coeff,Nat.factorial,Finset.sum_range_succ]
  ring

theorem taylor8 {z : ℝ} (hz : 0 ≤ z) : poly z ≤ 1-exp (-z) := by
  have hm : Monotone (fun t => exp t * (1-poly t)) := by
    apply monotone_of_deriv_nonneg (fun x => (derivative x).differentiableAt)
    intro x
    rw [(derivative x).deriv]
    positivity
  have h := hm hz
  have he : poly 0 = 0 := by simp [poly]
  simp only [he,exp_zero,sub_zero,one_mul] at h
  rw [le_sub_comm,exp_neg,inv_eq_one_div,div_le_iff₀' (exp_pos _)]
  exact h

run_cmd do
  for result in #[``derivative, ``taylor8] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.ScalarIntegral
