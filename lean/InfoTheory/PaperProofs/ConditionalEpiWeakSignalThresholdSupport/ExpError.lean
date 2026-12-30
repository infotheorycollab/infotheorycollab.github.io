import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Variational
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology


open Set

theorem exponential_error {x a : ℝ} (hx : |x| ≤ a) :
    exp x - 1 ≤ x + (1/2 + exp a * a / 6) * x^2 := by
  by_cases hz : 0 = x
  · subst x; simp
  have hu := uniqueDiffOn_uIcc hz
  have hd (n : ℕ) : iteratedDerivWithin n Real.exp (uIcc 0 x) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (contDiff_exp.contDiffAt) left_mem_uIcc,
      iteratedDeriv_eq_iterate,Real.iter_deriv_exp,Real.exp_zero]
  obtain ⟨z,hz',he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (n := 2) hz contDiff_exp.contDiffOn
  have hp : taylorWithinEval Real.exp 2 (uIcc 0 x) 0 x = 1 + x + x^2 / 2 := by
    rw [taylorWithinEval_succ Real.exp 1,taylorWithinEval_succ Real.exp 0,hd,hd]
    norm_num
    <;> ring
  rw [hp,iteratedDeriv_eq_iterate,Real.iter_deriv_exp] at he
  norm_num [Nat.factorial] at he
  have hu' : z ≤ a := hz'.2.le.trans (max_le ((abs_nonneg x).trans hx) ((le_abs_self x).trans hx))
  have h := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ((le_abs_self x).trans hx) (exp_pos z).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu') ((abs_nonneg x).trans hx))) (sq_nonneg x)
  linarith only [he,h]

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- A centered bounded test incurs a quadratic cost with an explicit
third-order correction, with no absolute continuity restriction. -/
theorem centered_test {F : Ω → ℝ} {a : ℝ} (hm : Measurable F)
    (hb : ∀ x, |F x| ≤ a) (hc : ∫ x, F x ∂Q = 0) :
    ENNReal.ofReal ((∫ x, F x ∂P) - (1/2 + exp a * a / 6) * (∫ x, F x ^ 2 ∂Q)) ≤
      klDiv P Q := by
  have hi (μ : Measure Ω) [IsProbabilityMeasure μ] : Integrable F μ :=
    (integrable_const a).mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  have hs : Integrable (fun x => F x ^ 2) Q := by
    refine (integrable_const (a^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _
  have he : Integrable (fun x => exp (F x)) Q := by
    refine (integrable_const (exp a)).mono' hm.exp.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x))
  have hg := he.sub (integrable_const 1)
  let c := 1/2 + exp a * a / 6
  have h := integral_mono hg ((hi Q).add (hs.const_mul c))
    (fun x => exponential_error (hb x))
  simp only [Pi.add_apply,integral_add (hi Q) (hs.const_mul c),integral_const_mul,hc,zero_add] at h
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub_left h _)).trans (test_bound (hi P) hg)

open Lean in
run_cmd do
  for n in #[``exponential_error, ``centered_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
