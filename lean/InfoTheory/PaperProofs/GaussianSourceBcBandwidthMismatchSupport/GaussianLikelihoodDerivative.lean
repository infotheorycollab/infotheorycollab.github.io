import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorContinuity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of fixed-observation Gaussian likelihood moments. -/

noncomputable section

open Filter MeasureTheory Set Real
open scoped MeasureTheory Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_eq gd_pos gd_le continuous_gd pk sqn)

/-- Differentiate the unit Gaussian density along a line. -/
theorem hasDerivAt_gaussianDensity_line {n : ℕ} (u v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => gd 1 (u + r • v))
      (-(∑ i, (u + t • v) i * v i) * gd 1 (u + t • v)) t := by
  have hCoord (i : Fin n) : HasDerivAt (fun r : ℝ => (u + r • v) i) (v i) t := by
    change HasDerivAt ((fun _ : ℝ => u i) + fun r => id r * v i) (v i) t
    simpa only [one_mul, zero_add] using
      (hasDerivAt_const t (u i)).add ((hasDerivAt_id t).mul_const (v i))
  have hSq : HasDerivAt (fun r : ℝ => sqn (u + r • v))
      (2 * ∑ i, (u + t • v) i * v i) t := by
    unfold sqn
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => ?_
    change HasDerivAt ((fun r : ℝ => (u + r • v) i) ^ 2) (2 * ((u + t • v) i * v i)) t
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc] using (hCoord i).pow 2
  have hExp := ((hasDerivAt_const t (pk n 1)).sub (hSq.div_const 2)).exp
  simp_rw [gd_eq zero_lt_one]
  convert hExp using 1 <;> simp <;> ring

/-- A coordinate of the argument multiplied by the unit Gaussian density
has a bound uniform in the whole vector. -/
theorem abs_coord_mul_gaussianDensity_le {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    |w i| * gd 1 w ≤ Real.exp (pk n 1) := by
  have hCoord : (w i) ^ 2 ≤ sqn w :=
    Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
  have hAbs : |w i| ≤ Real.exp (sqn w / 2) := by
    have h₁ : |w i| ≤ (w i) ^ 2 / 2 + 1 := by
      nlinarith [sq_nonneg (|w i| - 1), sq_abs (w i)]
    exact h₁.trans ((add_le_add (div_le_div_of_nonneg_right hCoord (by norm_num)) le_rfl).trans
      (Real.add_one_le_exp _))
  calc
    _ ≤ Real.exp (sqn w / 2) * gd 1 w := mul_le_mul_of_nonneg_right hAbs (gd_pos zero_lt_one _).le
    _ = _ := by rw [gd_eq zero_lt_one, ← Real.exp_add]; congr 1; ring

/-- A uniform integrable majorant for the derivative along the Gaussian
density line is the density peak times the sum of absolute velocities. -/
theorem norm_gaussianDensity_lineDerivative_le {n : ℕ} (w v : Fin n → ℝ) :
    ‖-(∑ i, w i * v i) * gd 1 w‖ ≤ Real.exp (pk n 1) * ∑ i, |v i| := by
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (gd_pos zero_lt_one _)]
  calc
    _ ≤ (∑ i, |w i * v i|) * gd 1 w :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (gd_pos zero_lt_one _).le
    _ = ∑ i, (|w i| * gd 1 w) * |v i| := by
      rw [Finset.sum_mul]
      simp only [abs_mul, mul_assoc]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (abs_coord_mul_gaussianDensity_le w i) (abs_nonneg _)

/-- A likelihood moment differentiated along a measurable affine drift.
This differentiates the observation evidence by taking `f = 1`, and
differentiates the raw posterior moments by choosing polynomial tests `f`. -/
theorem hasDerivAt_gaussianLikelihood_moment_line {A : Type*} [MeasurableSpace A] {n : ℕ}
    {μ : Measure A} {u v : A → Fin n → ℝ} (hu : Measurable u) (hv : Measurable v)
    {f : A → ℝ} (hf : Integrable f μ)
    (hfv : Integrable (fun x => ‖f x‖ * ∑ i, |v x i|) μ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ x, f x * gd 1 (u x + r • v x) ∂μ)
      (∫ x, f x * (-(∑ i, (u x + t • v x) i * v x i) * gd 1 (u x + t • v x)) ∂μ) t := by
  let L (r : ℝ) (x : A) := u x + r • v x
  let C := Real.exp (pk n 1)
  have hL (r : ℝ) : Measurable (L r) := hu.add (hv.const_smul r)
  have hM (r : ℝ) : AEStronglyMeasurable (fun x => f x * gd 1 (L r x)) μ :=
    hf.aestronglyMeasurable.mul ((continuous_gd 1).measurable.comp (hL r)).aestronglyMeasurable
  have hInt : Integrable (fun x => f x * gd 1 (L t x)) μ := by
    refine (hf.norm.const_mul C).mono' (hM t) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (gd_pos zero_lt_one _).le, mul_comm C]
    exact mul_le_mul_of_nonneg_left (gd_le zero_lt_one _) (norm_nonneg _)
  have hDerivMeas : Measurable (fun x => -(∑ i, (L t x) i * v x i) * gd 1 (L t x)) := by
    have hCoord (i : Fin n) : Measurable (fun x => (L t x) i * v x i) :=
      ((measurable_pi_apply i).comp (hL t)).mul ((measurable_pi_apply i).comp hv)
    have hSum : Measurable (fun x => ∑ i, (L t x) i * v x i) := by fun_prop
    exact hSum.neg.mul ((continuous_gd 1).measurable.comp (hL t))
  have hDeriv (r : ℝ) (x : A) : HasDerivAt (fun z => f x * gd 1 (L z x))
      (f x * (-(∑ i, (L r x) i * v x i) * gd 1 (L r x))) r :=
    (hasDerivAt_gaussianDensity_line (u x) (v x) r).const_mul _
  have hBound (r : ℝ) (x : A) :
      ‖f x * (-(∑ i, (L r x) i * v x i) * gd 1 (L r x))‖ ≤ C * (‖f x‖ * ∑ i, |v x i|) := by
    rw [norm_mul, mul_left_comm C (‖f x‖)]
    exact mul_le_mul_of_nonneg_left (norm_gaussianDensity_lineDerivative_le (L r x) (v x)) (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Filter.univ_mem : Set.univ ∈ 𝓝 t) (Eventually.of_forall hM) hInt
    (hf.aestronglyMeasurable.mul hDerivMeas.aestronglyMeasurable)
    (ae_of_all _ fun x r _ => hBound r x) (hfv.const_mul C)
    (ae_of_all _ fun x r _ => hDeriv r x)).2

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
