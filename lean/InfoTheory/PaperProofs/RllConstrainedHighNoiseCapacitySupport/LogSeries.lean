import Mathlib.NumberTheory.ZetaValues
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ProfileValues

/-! Integral of the logarithmic correction via its power series
and the Basel sum, used in the exponential-profile area. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Set
noncomputable section

def logTerm (n : ℕ) (x : ℝ) := x^(2*n+1)/((n:ℝ)+1)

lemma logTerm_sum {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    HasSum (fun n => logTerm n x) (-Real.log (1-x^2)/x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |x^2| < 1 by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
  convert h.div_const x using 1
  funext n
  unfold logTerm
  rw [← pow_mul,show 2*(n+1) = 2*n+1+1 by omega,pow_succ x (2*n+1)]
  field_simp

lemma logTerm_integral (n : ℕ) :
    (∫ x in Ioc (0:ℝ) 1, logTerm n x) = 1/2*(1/((n:ℝ)+1)^2) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  unfold logTerm
  rw [intervalIntegral.integral_div,integral_pow]
  simp
  field_simp
  ring

theorem integral_log_ratio :
    (∫ x in (0:ℝ)..1, -Real.log (1-x^2)/x) = Real.pi^2/12 := by
  have hs : HasSum (fun n => ∫ x in Ioc (0:ℝ) 1, logTerm n x) (Real.pi^2/12) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).mul_left (1/2)
    simpa [logTerm_integral,show (2:ℝ)⁻¹*(Real.pi^2/6) = Real.pi^2/12 by norm_num; ring] using h
  have hint (n : ℕ) : IntegrableOn (logTerm n) (Ioc (0:ℝ) 1) := by
    exact ((show Continuous (logTerm n) by unfold logTerm; fun_prop).intervalIntegrable
      (μ := volume) 0 1).1
  have hn (n : ℕ) : (∫ x in Ioc (0:ℝ) 1, ‖logTerm n x‖) =
      ∫ x in Ioc (0:ℝ) 1, logTerm n x := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg]
    have hx0 := hx.1
    unfold logTerm
    positivity
  have h := hasSum_integral_of_summable_integral_norm (F := logTerm) hint
    (by simp_rw [hn]; exact hs.summable)
  rw [intervalIntegral.integral_of_le zero_le_one,← h.unique hs,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hx =>
    (logTerm_sum hx.1 hx.2).tsum_eq.symm

end
run_cmd do
  for result in #[``logTerm_sum, ``logTerm_integral, ``integral_log_ratio] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
