import InfoTheory.PaperProofs.QubitEdgePenalty
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integration factors of the log-determinant expansion

For `a > 0` and `t ≥ 0` the factor `f_a(t) = a / (a + t)` lies in `(0, 1]`.
Its cutoff integrals satisfy `∫₀ᵀ f_a² ≤ a` and `∫₀ᵀ f_a f_b ≤ W(a, b)`,
where `W` is the logarithmic-mean kernel `QubitEdgePenalty.edgeWeight`.
-/

open scoped BigOperators
open MeasureTheory

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitEdgePenalty

/-- The integration factor `f_a(t) = a / (a + t)`. -/
noncomputable def factor (a t : ℝ) : ℝ := a / (a + t)

theorem factor_pos {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : 0 < factor a t :=
  div_pos ha (by linarith)

theorem factor_le_one {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : factor a t ≤ 1 :=
  (div_le_one (by linarith)).2 (by linarith)

theorem continuousOn_factor {a : ℝ} (ha : 0 < a) :
    ContinuousOn (factor a) (Set.Ici 0) := by
  apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
  intro t ht
  have : (0 : ℝ) ≤ t := ht
  simp only [Pi.add_apply, id]
  linarith

theorem intervalIntegrable_of_continuousOn_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable g volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  apply hg.mono
  rw [Set.uIcc_of_le hT]
  exact Set.Icc_subset_Ici_self

/-- `∫₀ᵀ f_a(t)² dt ≤ a`. -/
theorem integral_factor_sq_le {a : ℝ} (ha : 0 < a) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, factor a t * factor a t) ≤ a := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t => -(a ^ 2 / (a + t))) (factor a t * factor a t) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hne : a + t ≠ 0 := by linarith [ht.1]
    have h := ((hasDerivAt_id t).const_add a).inv hne
    have h2 := (h.const_mul (a ^ 2)).neg
    convert h2 using 1
    · funext s; simp [div_eq_mul_inv]
    · simp only [factor, id]; field_simp
  have hint : IntervalIntegrable (fun t => factor a t * factor a t) volume 0 T :=
    intervalIntegrable_of_continuousOn_Ici
      ((continuousOn_factor ha).mul (continuousOn_factor ha)) hT
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : a ^ 2 / (a + 0) = a := by rw [add_zero]; field_simp
  have h2 : 0 ≤ a ^ 2 / (a + T) := by positivity
  simp only [h1]
  linarith

private theorem integral_factor_mul_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) {T : ℝ}
    (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, factor a t * factor b t) ≤ edgeWeight a b := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := by linarith
  let F : ℝ → ℝ := fun t => a * b / (b - a) * (Real.log (a + t) - Real.log (b + t))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (factor a t * factor b t) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hat : 0 < a + t := by linarith [ht.1]
    have hbt : 0 < b + t := by linarith [ht.1]
    have h1 := ((hasDerivAt_id t).const_add a).log hat.ne'
    have h2 := ((hasDerivAt_id t).const_add b).log hbt.ne'
    have h := (h1.sub h2).const_mul (a * b / (b - a))
    convert h using 1
    · funext y; simp [F, Pi.sub_apply]
    · simp only [factor, id]
      have hba' : b - a ≠ 0 := hba.ne'
      field_simp
      ring
  have hint : IntervalIntegrable (fun t => factor a t * factor b t) volume 0 T :=
    intervalIntegrable_of_continuousOn_Ici
      ((continuousOn_factor ha).mul (continuousOn_factor hb)) hT
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hW : edgeWeight a b = a * b / (b - a) * (Real.log b - Real.log a) := by
    rw [edgeWeight, if_neg hab.ne]
    ring
  have hlogT : Real.log (a + T) ≤ Real.log (b + T) :=
    Real.log_le_log (by linarith) (by linarith)
  have hcoef : 0 ≤ a * b / (b - a) := by positivity
  simp only [F, add_zero, hW]
  nlinarith [mul_le_mul_of_nonneg_left hlogT hcoef]

/-- `∫₀ᵀ f_a(t) f_b(t) dt ≤ W(a, b)`. -/
theorem integral_factor_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, factor a t * factor b t) ≤ edgeWeight a b := by
  rcases lt_trichotomy a b with h | h | h
  · exact integral_factor_mul_of_lt ha h hT
  · subst h
    rw [edgeWeight, if_pos rfl]
    exact integral_factor_sq_le ha hT
  · rw [edgeWeight_comm]
    simp_rw [mul_comm (factor a _)]
    exact integral_factor_mul_of_lt hb h hT

/-- `∫₀ᵀ f_a f_b ≤ (a + b) / 2`. -/
theorem integral_factor_mul_le_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, factor a t * factor b t) ≤ (a + b) / 2 :=
  (integral_factor_mul_le ha hb hT).trans (edgeWeight_le_mean ha hb)

/-- A product of any factors bounded by `1` is bounded by `(f_a² + f_b²)/2`. -/
theorem integral_factor_mul_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {T : ℝ} (hT : 0 ≤ T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))     (hg1 : ∀ t, 0 ≤ t → g t ≤ 1) :
    (∫ t in (0 : ℝ)..T, factor a t * factor b t * g t) ≤ (a + b) / 2 := by
  refine le_trans ?_ (integral_factor_mul_le_mean ha hb hT)
  apply intervalIntegral.integral_mono_on hT
  · exact intervalIntegrable_of_continuousOn_Ici
      (((continuousOn_factor ha).mul (continuousOn_factor hb)).mul hg) hT
  · exact intervalIntegrable_of_continuousOn_Ici
      ((continuousOn_factor ha).mul (continuousOn_factor hb)) hT
  · intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hfa := (factor_pos ha ht0).le
    have hfb := (factor_pos hb ht0).le
    exact mul_le_of_le_one_right (mul_nonneg hfa hfb) (hg1 t ht0)

end InfoTheory.PaperProofs.QubitUnboundedHorizon
