import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Exact triangular-profile integrals for Lemma 3(c), with the side
conditions needed to apply the deterministic profile converse. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory
noncomputable section

theorem integral_negMulLog : (∫ x in (0:ℝ)..1, Real.negMulLog x) = 1/4 := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (f := fun x => x^2) (f' := fun x => 2*x) (g := Real.log)
    (by fun_prop) (fun x _ => by simpa using! hasDerivAt_pow 2 x)
    (fun x hx => by
      have hx' : 0 < x := by simpa using hx.1
      positivity)
  have e : (fun x : ℝ => (Real.log ∘ fun u : ℝ => u^2) x * (2*x)) =
      fun x => (-4:ℝ) * Real.negMulLog x := by
    funext x
    simp only [Function.comp_apply, Real.log_pow, Real.negMulLog, Nat.cast_ofNat]
    ring
  rw [e, intervalIntegral.integral_const_mul] at h
  norm_num [integral_log] at h
  linarith

theorem integral_deficit : (∫ u in (0:ℝ)..1, deficit u) = Real.log 2 - 1/2 := by
  let L := fun x : ℝ => Real.negMulLog (1/2 - 1/2*x)
  let R := fun x : ℝ => Real.negMulLog (1/2 + 1/2*x)
  have hl : Continuous L := by unfold L; fun_prop
  have hr : Continuous R := by unfold R; fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (Real.continuous_negMulLog.intervalIntegrable 0 (1/2))
    (Real.continuous_negMulLog.intervalIntegrable (1/2) 1)
  rw [integral_negMulLog] at h
  have e : deficit = fun u => Real.log 2 - (L u + R u) := by
    funext u
    unfold deficit L R
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 1-(1-u)/2 = 1/2+1/2*u by ring, show (1-u)/2 = 1/2-1/2*u by ring]
  have hi : IntervalIntegrable (fun x => L x + R x) volume 0 1 :=
    (hl.add hr).intervalIntegrable _ _
  rw [e]
  change (∫ u in (0:ℝ)..1, Real.log 2 - (L u + R u)) = _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _)]
  simp only [L, R]
  rw [intervalIntegral.integral_comp_sub_mul Real.negMulLog (by norm_num : (1/2:ℝ) ≠ 0) (1/2),
    intervalIntegral.integral_comp_add_mul Real.negMulLog (by norm_num : (1/2:ℝ) ≠ 0) (1/2),
    smul_eq_mul, smul_eq_mul]
  norm_num at h ⊢
  linarith only [h]

theorem integral_quadratic : (∫ u in (0:ℝ)..1, u^2/2) = 1/6 := by
  rw [intervalIntegral.integral_div, integral_pow]
  norm_num

structure ProfileData (F : ℝ → ℝ) (J : ℝ) : Prop where
  zero : F 0 = 0
  one : F 1 ≤ 1
  mono : MonotoneOn F (Set.Icc 0 1)
  nonneg : ∀ u, 0 ≤ F u
  area : (∫ u in (0:ℝ)..1, F u) = J
  lower : 27/256 ≤ J
  upper : J ≤ 1/4

theorem profile_bec : ProfileData deficit (Real.log 2 - 1/2) := by
  refine ⟨?_, ?_, ?_, fun _ => sub_nonneg.mpr Real.binEntropy_le_log_two, integral_deficit,
    by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  · simp [deficit, one_div]
  · simp [deficit]
    linarith [Real.log_two_lt_d9]
  · intro x hx y hy hxy
    have hx0 := hx.1
    have hx1 := hx.2
    have hy0 := hy.1
    have hy1 := hy.2
    unfold deficit
    apply sub_le_sub_left
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)

theorem profile_bsc : ProfileData (fun u => u^2/2) (1/6) := by
  refine ⟨by norm_num, by norm_num, ?_, fun _ => by positivity, integral_quadratic,
    by norm_num, by norm_num⟩
  intro x hx y _ hxy
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy 2) (by norm_num)

end
run_cmd do
  for result in #[``integral_negMulLog, ``integral_deficit, ``integral_quadratic,
      ``profile_bec, ``profile_bsc] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
