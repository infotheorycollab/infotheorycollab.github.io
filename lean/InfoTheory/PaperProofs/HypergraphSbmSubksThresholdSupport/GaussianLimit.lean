import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Criterion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The large-degree limit of the local posterior entropy is the Gaussian softmax entropy. -/

open Finset BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {q d : ℕ}

/-- Affine image of a Poisson law. -/
noncomputable def scaledPoisson (lam : ℝ≥0) (m l : ℝ) : Measure ℝ :=
  (poissonMeasure lam).map fun n : ℕ => ((n : ℝ) - m) * l

instance (lam : ℝ≥0) (m l : ℝ) : IsProbabilityMeasure (scaledPoisson lam m l) :=
  (Measure.isProbabilityMeasure_map_iff .of_discrete).mpr inferInstance

/-- Bundled probability measure. -/
def bundle {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [h : IsProbabilityMeasure μ] :
    ProbabilityMeasure Ω := ⟨μ, h⟩

theorem charFun_scaledPoisson (lam : ℝ≥0) (m l t : ℝ) :
    charFun (scaledPoisson lam m l) t =
      Complex.exp ((lam : ℂ) * (Complex.exp ((t * l : ℝ) * Complex.I) - 1) -
        ((t * (m * l) : ℝ) : ℂ) * Complex.I) := by
  have h := charFun_map_cast_poissonMeasure lam (t * l)
  rw [charFun_apply_real, integral_map .of_discrete (by fun_prop)] at h
  rw [charFun_apply_real, scaledPoisson, integral_map .of_discrete (by fun_prop),
    sub_eq_add_neg, Complex.exp_add, ← h, ← integral_mul_const]
  congr 1
  funext n
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Second-order limit of the exponent. -/
theorem poisson_exponent_tendsto {ι : Type*} {f : Filter ι} {lam m l : ι → ℝ} {μ ν : ℝ}
    (hl : Tendsto l f (𝓝 0)) (hvar : Tendsto (fun i => lam i * l i ^ 2) f (𝓝 μ))
    (hmean : Tendsto (fun i => (lam i - m i) * l i) f (𝓝 ν)) (t : ℝ) :
    Tendsto (fun i => (lam i : ℂ) * (Complex.exp ((t * l i : ℝ) * Complex.I) - 1) -
      ((t * (m i * l i) : ℝ) : ℂ) * Complex.I) f
      (𝓝 (t * ν * Complex.I - μ * t ^ 2 / 2)) := by
  let w (i : ι) : ℂ := ((t * l i : ℝ) : ℂ) * Complex.I
  have hw : Tendsto w f (𝓝 0) := by
    have h1 : Tendsto (fun i => ((t * l i : ℝ) : ℂ)) f (𝓝 ((t * 0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hl.const_mul t)
    simpa [w] using h1.mul_const Complex.I
  have hrem := (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hw
  have hbd : Asymptotics.IsBigO f (fun i => (lam i : ℂ) * w i ^ 2) (fun _ => (1 : ℝ)) := by
    have h2 : Tendsto (fun i => (lam i : ℂ) * w i ^ 2) f (𝓝 (((-(t ^ 2 * μ) : ℝ)) : ℂ)) := by
      have h3 : Tendsto (fun i => ((-(t ^ 2 * (lam i * l i ^ 2)) : ℝ) : ℂ)) f
          (𝓝 (((-(t ^ 2 * μ) : ℝ)) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp (hvar.const_mul _).neg
      refine h3.congr fun i => ?_
      simp only [w, mul_pow, Complex.I_sq]
      push_cast; ring
    exact h2.isBigO_one ℝ
  have hsmall : Tendsto (fun i => (lam i : ℂ) *
      (Complex.exp (w i) - ∑ j ∈ Finset.range 3, w i ^ j / j.factorial)) f (𝓝 0) := by
    rw [← Asymptotics.isLittleO_one_iff ℝ]
    exact ((Asymptotics.isBigO_refl (fun i => (lam i : ℂ)) f).mul_isLittleO hrem).trans_isBigO hbd
  have hmain : Tendsto (fun i => ((t * ((lam i - m i) * l i) : ℝ) : ℂ) * Complex.I -
      ((lam i * l i ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)) f
      (𝓝 (((t * ν : ℝ) : ℂ) * Complex.I - ((μ * t ^ 2 / 2 : ℝ) : ℂ))) :=
    (((Complex.continuous_ofReal.tendsto _).comp (hmean.const_mul t)).mul_const _).sub
      ((Complex.continuous_ofReal.tendsto _).comp ((hvar.mul_const _).div_const _))
  have h := hsmall.add hmain
  rw [zero_add] at h
  push_cast at h
  refine h.congr fun i => ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, w, Nat.factorial, pow_zero, pow_one,
    mul_pow, Complex.I_sq]
  push_cast
  ring

/-- Poisson central limit theorem along any filter-parametrized sequence. -/
theorem scaledPoisson_tendsto {lam : ℕ → ℝ≥0} {m l : ℕ → ℝ} {μ : ℝ≥0} {ν : ℝ}
    (hl : Tendsto l atTop (𝓝 0)) (hvar : Tendsto (fun i => (lam i : ℝ) * l i ^ 2) atTop (𝓝 μ))
    (hmean : Tendsto (fun i => ((lam i : ℝ) - m i) * l i) atTop (𝓝 ν)) :
    Tendsto (fun i => bundle (scaledPoisson (lam i) (m i) (l i))) atTop
      (𝓝 (bundle (gaussianReal ν μ))) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  change Tendsto (fun i => charFun (scaledPoisson (lam i) (m i) (l i)) t) atTop
    (𝓝 (charFun (gaussianReal ν μ) t))
  simp only [charFun_scaledPoisson, charFun_gaussianReal]
  refine (Complex.continuous_exp.tendsto _).comp ?_
  have := poisson_exponent_tendsto hl hvar hmean t
  simpa using this

/-- The softmax entropy ignores a common shift. -/
theorem softmaxEntropy_shift (z : Fin q → ℝ) (c : ℝ) :
    softmaxEntropy (fun r => z r - c) = softmaxEntropy z := by
  unfold softmaxEntropy softmax
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  simp only [Real.exp_sub]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.exp_pos c).ne']

/-- The local entropy as an integral over independent scaled Poisson variables. -/
theorem localEntropy_eq_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℝ) :
    localEntropy d q a b = ∫ z, softmaxEntropy z ∂Measure.pi (fun r : Fin q =>
      scaledPoisson (monoFrac q d * if r.val = 0 then a else b).toNNReal m (Real.log (a / b))) := by
  have hp : 0 ≤ monoFrac q d := by unfold monoFrac; positivity
  set lam : Fin q → ℝ≥0 := fun r => (monoFrac q d * if r.val = 0 then a else b).toNNReal
  have hlam (r : Fin q) : ((lam r : ℝ≥0) : ℝ) = monoFrac q d * if r.val = 0 then a else b :=
    Real.coe_toNNReal _ (mul_nonneg hp (by split_ifs <;> assumption))
  set l := Real.log (a / b)
  have hcont : Continuous (fun z : Fin q → ℝ => softmaxEntropy z) :=
    continuous_softmaxEntropy fun i => continuous_apply i
  have hmap : Measure.pi (fun r : Fin q => scaledPoisson (lam r) m l) =
      (Measure.pi fun r => poissonMeasure (lam r)).map
        (fun τ r => ((τ r : ℝ) - m) * l) := by
    unfold scaledPoisson
    exact (Measure.pi_map_pi (μ := fun r => poissonMeasure (lam r))
      (f := fun _ (n : ℕ) => ((n : ℝ) - m) * l) fun r => .of_discrete).symm
  have hmeas : Measurable fun (τ : Fin q → ℕ) (r : Fin q) => ((τ r : ℝ) - m) * l :=
    Measurable.of_discrete
  rw [hmap, integral_map hmeas.aemeasurable hcont.aestronglyMeasurable, integral_countable]
  · unfold localEntropy
    refine tsum_congr fun τ => ?_
    rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [← measureReal_def, poissonMeasure_real_singleton, hlam]
      rfl
    · rw [← softmaxEntropy_shift (fun r => (τ r : ℝ) * l) (m * l)]
      congr 1; funext r; ring
  · refine Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable (q : ℝ)
      (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (softmaxEntropy_nonneg _)]
    exact softmaxEntropy_le_card _

/-- The series defining the local entropy converges. -/
theorem localEntropy_summable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Summable fun τ : Fin q → ℕ =>
      (∏ r, poissonWeight (monoFrac q d * if r.val = 0 then a else b) (τ r)) *
        softmaxEntropy (fun r => (τ r : ℝ) * Real.log (a / b)) := by
  have hp : 0 ≤ monoFrac q d := by unfold monoFrac; positivity
  set lam : Fin q → ℝ≥0 := fun r => (monoFrac q d * if r.val = 0 then a else b).toNNReal
  have hlam (r : Fin q) : ((lam r : ℝ≥0) : ℝ) = monoFrac q d * if r.val = 0 then a else b :=
    Real.coe_toNNReal _ (mul_nonneg hp (by split_ifs <;> assumption))
  have hint : Integrable (fun τ : Fin q → ℕ => softmaxEntropy fun r => (τ r : ℝ) *
      Real.log (a / b)) (Measure.pi fun r => poissonMeasure (lam r)) :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable (q : ℝ)
      (Filter.Eventually.of_forall fun τ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (softmaxEntropy_nonneg _)]
        exact softmaxEntropy_le_card _)
  rw [← Measure.sum_smul_dirac (Measure.pi fun r => poissonMeasure (lam r))] at hint
  have h := (hasSum_integral_measure hint).summable
  refine h.congr fun τ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, Measure.pi_singleton,
    ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [← measureReal_def, poissonMeasure_real_singleton, hlam]
  rfl

/-- Background degree along the trajectory of constant Kesten--Stigum ratio `K₀`. -/
noncomputable def ksBackground (d : ℕ) (K₀ s : ℝ) : ℝ := ((d - 1 : ℕ) : ℝ) * s ^ 2 / K₀ - s

/-- Within-class degree parameter with signal degree `s`. -/
noncomputable def withinDegree (d q : ℕ) (b s : ℝ) : ℝ := b + s / monoFrac q d

theorem ksBackground_div (_hd : 2 ≤ d) {K₀ : ℝ} (hK : 0 < K₀) :
    Tendsto (fun s => ksBackground d K₀ s / s ^ 2) atTop (𝓝 (((d - 1 : ℕ) : ℝ) / K₀)) := by
  have h1 : Tendsto (fun s : ℝ => ((d - 1 : ℕ) : ℝ) / K₀ - s⁻¹) atTop
      (𝓝 (((d - 1 : ℕ) : ℝ) / K₀ - 0)) := tendsto_const_nhds.sub tendsto_inv_atTop_zero
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  unfold ksBackground
  field_simp

theorem ksBackground_tendsto (hd : 2 ≤ d) {K₀ : ℝ} (hK : 0 < K₀) :
    Tendsto (ksBackground d K₀) atTop atTop := by
  have hk : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have h1 := (ksBackground_div hd hK).pos_mul_atTop (by positivity)
    (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  field_simp

/-- Signal-to-noise parameter of the Gaussian limit. -/
noncomputable def gaussianSnr (d q : ℕ) (K₀ : ℝ) : ℝ := K₀ * (q : ℝ) ^ (d - 1) / ((d - 1 : ℕ) : ℝ)

theorem log_ratio_limits (hq : 0 < q) (hd : 2 ≤ d) {K₀ : ℝ} (hK : 0 < K₀) :
    Tendsto (fun s => s * Real.log (withinDegree d q (ksBackground d K₀ s) s /
      ksBackground d K₀ s)) atTop (𝓝 (gaussianSnr d q K₀)) := by
  have hk : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 < monoFrac q d := (monoFrac_mem hq d).1
  have h1 : Tendsto (fun s => s * (s / monoFrac q d / ksBackground d K₀ s)) atTop
      (𝓝 (gaussianSnr d q K₀)) := by
    have h2 := ((ksBackground_div hd hK).inv₀ (by positivity)).mul_const (1 / monoFrac q d)
    have h3 : (((d - 1 : ℕ) : ℝ) / K₀)⁻¹ * (1 / monoFrac q d) = gaussianSnr d q K₀ := by
      unfold gaussianSnr monoFrac; field_simp
    rw [h3] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0, (ksBackground_tendsto hd hK).eventually_gt_atTop 0]
      with s hs hb
    field_simp
  refine (Real.tendsto_mul_log_one_add_of_tendsto h1).congr' ?_
  filter_upwards [(ksBackground_tendsto hd hK).eventually_gt_atTop 0] with s hb
  unfold withinDegree
  rw [add_div, div_self hb.ne']

/-- **Large-degree limit.** The local posterior entropy tends to the Gaussian softmax entropy. -/
theorem localEntropy_tendsto_gaussian (hq : 2 ≤ q) (hd : 2 ≤ d) {K₀ : ℝ} (hK : 0 < K₀) :
    Tendsto (fun s => localEntropy d q (withinDegree d q (ksBackground d K₀ s) s)
      (ksBackground d K₀ s)) atTop (𝓝 (gaussianEntropy q (gaussianSnr d q K₀))) := by
  have hk : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp : 0 < monoFrac q d := (monoFrac_mem (by omega) d).1
  set p := monoFrac q d with hpdef
  set μ := gaussianSnr d q K₀ with hμ
  have hμ0 : 0 < μ := by rw [hμ, gaussianSnr]; positivity
  let b (s : ℝ) := ksBackground d K₀ s
  let a (s : ℝ) := withinDegree d q (b s) s
  let l (s : ℝ) := Real.log (a s / b s)
  have hsl : Tendsto (fun s => s * l s) atTop (𝓝 μ) := log_ratio_limits (by omega) hd hK
  have hl : Tendsto l atTop (𝓝 0) := by
    have := hsl.mul tendsto_inv_atTop_zero
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
  have hvarb : Tendsto (fun s => p * b s * l s ^ 2) atTop (𝓝 μ) := by
    have h1 := ((ksBackground_div hd hK).const_mul p).mul (hsl.pow 2)
    have h2 : p * (((d - 1 : ℕ) : ℝ) / K₀) * μ ^ 2 = μ := by
      rw [hμ, gaussianSnr, hpdef, monoFrac]; field_simp
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
    exact mul_comm _ _
  have hpa (s : ℝ) : p * a s = p * b s + s := by
    simp only [a, withinDegree]; rw [← hpdef]; field_simp
  have hvara : Tendsto (fun s => p * a s * l s ^ 2) atTop (𝓝 μ) := by
    have h1 := hvarb.add (hsl.mul hl)
    rw [mul_zero, add_zero] at h1
    refine h1.congr fun s => ?_
    rw [hpa]; ring
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have hb0 : ∀ᶠ n in atTop, 0 < b (u n) :=
    hu.eventually ((ksBackground_tendsto hd hK).eventually_gt_atTop 0)
  have hu0 : ∀ᶠ n in atTop, 0 < u n := hu.eventually_gt_atTop 0
  let lam (n : ℕ) (r : Fin q) : ℝ≥0 := (p * if r.val = 0 then a (u n) else b (u n)).toNNReal
  have hlam : ∀ᶠ n in atTop, ∀ r, ((lam n r : ℝ≥0) : ℝ) =
      p * if r.val = 0 then a (u n) else b (u n) := by
    filter_upwards [hb0, hu0] with n h1 h2 r
    refine Real.coe_toNNReal _ (mul_nonneg hp.le ?_)
    have : 0 ≤ a (u n) := by simp only [a, withinDegree]; rw [← hpdef]; positivity
    split_ifs
    · exact this
    · exact h1.le
  have hcoord (r : Fin q) : Tendsto (fun n => bundle (scaledPoisson (lam n r) (p * b (u n)) (l (u n)))) atTop
      (𝓝 (bundle (gaussianReal (if r.val = 0 then μ else 0) μ.toNNReal))) := by
    refine scaledPoisson_tendsto (hl.comp hu) ?_ ?_
    · rw [Real.coe_toNNReal _ hμ0.le]
      by_cases hr : r.val = 0
      · refine (hvara.comp hu).congr' ?_
        filter_upwards [hlam] with n hn
        rw [hn r, if_pos hr]; rfl
      · refine (hvarb.comp hu).congr' ?_
        filter_upwards [hlam] with n hn
        rw [hn r, if_neg hr]; rfl
    · by_cases hr : r.val = 0
      · rw [if_pos hr]
        refine (hsl.comp hu).congr' ?_
        filter_upwards [hlam] with n hn
        rw [hn r, if_pos hr, hpa]; simp only [Function.comp_apply]; ring
      · rw [if_neg hr]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlam] with n hn
        rw [hn r, if_neg hr]; ring
  have hpi := (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.mpr hcoord)
  let F : BoundedContinuousFunction (Fin q → ℝ) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z => softmaxEntropy z)
      (continuous_softmaxEntropy fun i => continuous_apply i) q fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (softmaxEntropy_nonneg _)]
        exact softmaxEntropy_le_card _
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hpi) F
  rw [gaussianEntropy_eq_integral_gaussianReal q hμ0.le]
  refine hint.congr' ?_
  filter_upwards [hb0, hu0] with n h1 h2
  have ha0 : 0 ≤ a (u n) := by simp only [a, withinDegree]; rw [← hpdef]; positivity
  have := localEntropy_eq_integral (d := d) (q := q) ha0 h1.le (p * b (u n))
  exact this.symm

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
