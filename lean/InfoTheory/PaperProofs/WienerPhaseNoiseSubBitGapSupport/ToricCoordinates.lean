module

public import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.ChannelModel
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The toric difference coordinates and the periodic boundary cancellation in the heat identity. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
namespace ToricCoordinates

/-- The first coordinate followed by consecutive differences. -/
def shear (A : Type*) [AddCommGroup A] (n : ℕ) : (Fin (n + 1) → A) →+ (Fin (n + 1) → A) where
  toFun x := Fin.cons (x 0) (fun i => x i.succ - x i.castSucc)
  map_zero' := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_add' := by
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.cons_succ, Pi.add_apply]
      abel

theorem shear_surjective (A : Type*) [AddCommGroup A] (n : ℕ) :
    Function.Surjective (shear A n) := by
  intro y
  let cumulative : Fin (n + 1) → A := Fin.induction (y 0) (fun i s => s + y i.succ)
  refine ⟨cumulative, funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
  · simp [shear, cumulative]
  · simp [shear, cumulative, add_sub_cancel_left]

theorem shear_continuous (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    (n : ℕ) : Continuous (shear A n) := by
  refine continuous_pi fun i => Fin.cases ?_ (fun j => ?_) i
  · simpa [shear] using (continuous_apply (0 : Fin (n + 1)))
  · change Continuous (fun x : Fin (n + 1) → A => x j.succ - x j.castSucc)
    exact (continuous_apply j.succ).sub (continuous_apply j.castSucc)

/-- The full multi-letter shear preserves the product of arc-length measures. -/
theorem shear_measurePreserving (n : ℕ) :
    MeasurePreserving (shear (AddCircle ChannelModel.turn) n) volume volume :=
  AddMonoidHom.measurePreserving (shear_continuous _ _) (shear_surjective _ _) rfl

/-- The initial angle reduces modulo one turn to normalized arc length. -/
theorem uniformAngle_map_torus :
    ChannelModel.uniformAngle.map ((↑) : ℝ → AddCircle ChannelModel.turn) =
      (ENNReal.ofReal ChannelModel.turn)⁻¹ • volume := by
  unfold ChannelModel.uniformAngle
  let hp := AddCircle.measurePreserving_mk ChannelModel.turn (0 : ℝ)
  rw [Measure.map_smul _ hp.measurable.aemeasurable]
  simpa using congrArg (fun μ : Measure (AddCircle ChannelModel.turn) =>
      (ENNReal.ofReal ChannelModel.turn)⁻¹ • μ) hp.map_eq

/-- Translating an independent Haar angle by a measurable function of the other variables
preserves the product law. In the polar reduction the angle is `Θ₁`, and the shift is `E₁`. -/
theorem shift_preserves_product {A Ω : Type*} [AddGroup A] [MeasurableSpace A] [MeasurableAdd₂ A]
    [MeasurableSpace Ω] (η : Measure A) (μ : Measure Ω) [SigmaFinite η] [SigmaFinite μ]
    [η.IsAddRightInvariant] {f : Ω → A} (hf : Measurable f) :
    (η.prod μ).map (fun ω => (ω.1 + f ω.2, ω.2)) = η.prod μ := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  have hmeas : Measurable (fun ω : A × Ω => (ω.1 + f ω.2, ω.2)) :=
    (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply_symm (hmeas (hs.prod ht))]
  have hsection (y : Ω) :
      η ((fun x : A => (x, y)) ⁻¹' ((fun ω : A × Ω => (ω.1 + f ω.2, ω.2)) ⁻¹' (s ×ˢ t))) =
        t.indicator (fun _ => η s) y := by
    by_cases hy : y ∈ t
    · rw [Set.indicator_of_mem hy]
      have heq : (fun x : A => (x, y)) ⁻¹'
          ((fun ω : A × Ω => (ω.1 + f ω.2, ω.2)) ⁻¹' (s ×ˢ t)) =
          (fun x : A => x + f y) ⁻¹' s := by
        ext x
        simp [hy]
      rw [heq, measure_preimage_add_right η (f y) s]
    · rw [Set.indicator_of_notMem hy]
      have heq : (fun x : A => (x, y)) ⁻¹'
          ((fun ω : A × Ω => (ω.1 + f ω.2, ω.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext x
        simp [hy]
      rw [heq, measure_empty]
  simp_rw [hsection]
  exact lintegral_indicator_const ht _

/-- Consecutive differences of the angular errors of the additive complex noise. -/
def differences {n : ℕ} (e : Fin (n + 1) → AddCircle ChannelModel.turn) :
    Fin n → AddCircle ChannelModel.turn := fun k => e k.succ - e k.castSucc

@[fun_prop]
theorem measurable_differences (n : ℕ) : Measurable (@differences n) :=
  Measurable.of_eval fun k => (measurable_pi_apply k.succ).sub (measurable_pi_apply k.castSucc)

/-- Independent wrapped Gaussian increments on the product torus. -/
def wrappedNoise (n : ℕ) (v : ℝ) : Measure (Fin n → AddCircle ChannelModel.turn) :=
  Measure.pi (fun _ => ChannelModel.wrappedAngle v)

instance (n : ℕ) (v : ℝ) : IsProbabilityMeasure (wrappedNoise n v) := by
  let _ : IsProbabilityMeasure (ChannelModel.wrappedAngle v) := by
    unfold ChannelModel.wrappedAngle
    infer_instance
  unfold wrappedNoise
  infer_instance

/-- The product wrapped heat measures form an additive-variance convolution semigroup. -/
theorem wrappedNoise_conv (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    wrappedNoise n s ∗ wrappedNoise n t = wrappedNoise n (s + t) := by
  let G (v : ℝ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 v.toNNReal)
  let q : (Fin n → ℝ) →+ (Fin n → AddCircle ChannelModel.turn) :=
    { toFun := fun x i => (x i : AddCircle ChannelModel.turn)
      map_zero' := funext fun _ => AddCircle.coe_zero _
      map_add' := fun x y => funext fun i => AddCircle.coe_add ChannelModel.turn (x i) (y i) }
  have hq' : Measurable ((↑) : ℝ → AddCircle ChannelModel.turn) :=
    (AddCircle.continuous_mk' ChannelModel.turn).measurable
  have hq : Measurable q := Measurable.of_eval fun i => hq'.comp (measurable_pi_apply i)
  have hwrap (v : ℝ) : (G v).map q = wrappedNoise n v := by
    change (Measure.pi (fun _ : Fin n => gaussianReal 0 v.toNNReal)).map
      (fun (x : Fin n → ℝ) i => (x i : AddCircle ChannelModel.turn)) = _
    exact Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 v.toNNReal)
      (f := fun (_ : Fin n) (x : ℝ) => (x : AddCircle ChannelModel.turn))
      (fun _ => hq'.aemeasurable)
  have hGaussian : G s ∗ G t = G (s + t) := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_conv]
    simp only [G, charFunDual_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← charFunDual_conv, gaussianReal_conv_gaussianReal, zero_add, ← Real.toNNReal_add hs ht]
  rw [← hwrap s, ← hwrap t, ← hwrap (s + t), ← Measure.map_conv_addMonoidHom q hq, hGaussian]

/-- With the conditional angular-error law fixed, independent wrapped Gaussian increments
convolve the angular difference law on the torus. -/
theorem increment_law_convolution {n : ℕ}
    (errors : Measure (Fin (n + 1) → AddCircle ChannelModel.turn)) (v : ℝ) :
    (errors.prod (wrappedNoise n v)).map (fun ω => differences ω.1 + ω.2) =
      (errors.map differences) ∗ wrappedNoise n v := by
  have hmap := Measure.map_prod_map errors (wrappedNoise n v) (measurable_differences n)
    (measurable_id (α := Fin n → AddCircle ChannelModel.turn))
  rw [Measure.map_id] at hmap
  have hadd : Measurable (fun ω : (Fin n → AddCircle ChannelModel.turn) ×
      (Fin n → AddCircle ChannelModel.turn) => ω.1 + ω.2) :=
    measurable_fst.add measurable_snd
  rw [Measure.conv, hmap, Measure.map_map hadd
    ((measurable_differences n).prodMap measurable_id)]
  rfl

/-- Periodic integration by parts for a single direction of the toric heat flow.
The value and first derivative repeat at both endpoints, so the entropy boundary term vanishes. -/
theorem periodic_log_mul_second_derivative {T : ℝ} (p : ℝ → ℝ)
    (hp : ∀ θ, 0 < p θ) (hC : ContDiff ℝ 2 p)
    (hp_period : p T = p 0) (hderiv_period : deriv p T = deriv p 0) :
    (∫ θ in (0 : ℝ)..T, (1 + Real.log (p θ)) * deriv (deriv p) θ) =
      -(∫ θ in (0 : ℝ)..T, (deriv p θ) ^ 2 / p θ) := by
  have hp1 : ContDiff ℝ 1 p := hC.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv p) := ContDiff.deriv' (n := 1) (show ContDiff ℝ (1 + 1) p from hC)
  have hu : Continuous (fun θ => 1 + Real.log (p θ)) :=
    continuous_const.add (hp1.continuous.log fun θ => (hp θ).ne')
  have hdu (θ : ℝ) : HasDerivAt (fun x => 1 + Real.log (p x)) (deriv p θ / p θ) θ :=
    ((hp1.differentiable one_ne_zero θ).hasDerivAt.log (hp θ).ne').const_add 1
  have hddu : Continuous (fun θ => deriv p θ / p θ) :=
    hd1.continuous.div hp1.continuous (fun θ => (hp θ).ne')
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := T)
    hu.continuousOn hd1.continuous.continuousOn (fun θ _ => hdu θ)
    (fun θ _ => (hd1.differentiable one_ne_zero θ).hasDerivAt)
    (hddu.intervalIntegrable _ _) ((hd1.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [hp_period, hderiv_period, sub_self, zero_sub] at h
  have hEq : (fun θ => (deriv p θ / p θ) * deriv p θ) =
      (fun θ => (deriv p θ) ^ 2 / p θ) := by
    funext θ
    ring
  rw [hEq] at h
  exact h

/-- The imaginary component law of the complex noise in the concrete model. -/
theorem complexGaussian_map_im (p : ℝ) :
    (ChannelModel.complexGaussian p).map Complex.im = gaussianReal 0 (p / 2).toNNReal := by
  unfold ChannelModel.complexGaussian
  rw [Measure.map_map Complex.continuous_im.measurable
    Complex.equivRealProdCLM.symm.continuous.measurable]
  change ((gaussianReal 0 (p / 2).toNNReal).prod (gaussianReal 0 (p / 2).toNNReal)).map
      Prod.snd = _
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- The translation score of a normalized von Mises density proportional to
`exp(2 √s r cos e)`, for any fixed positive normalizing constant. -/
theorem hasDerivAt_vonMises_log (s r e c : ℝ) (hc : 0 < c) :
    HasDerivAt (fun u => Real.log (Real.exp (2 * Real.sqrt s * r * Real.cos u) / c))
      (-(2 * Real.sqrt s * r * Real.sin e)) e := by
  have h := ((Real.hasDerivAt_cos e).const_mul (2 * Real.sqrt s * r)).exp.div_const c
  convert h.log (div_ne_zero (Real.exp_pos _).ne' hc.ne') using 1
  have h_exp := (Real.exp_pos (2 * Real.sqrt s * r * Real.cos e)).ne'
  field_simp

/-- Averaging the squared von Mises score over the radius and angle of `√s + Z`
gives `2s`, the noise-averaged increment in the Riccati recursion. -/
theorem vonMises_score_second_moment {s : ℝ} (hs : 0 ≤ s) :
    (∫ z, (-(2 * Real.sqrt s * ‖(Real.sqrt s : ℂ) + z‖ *
      Real.sin (Complex.arg ((Real.sqrt s : ℂ) + z)))) ^ 2 ∂ChannelModel.complexGaussian 1) = 2 * s := by
  let v : ℝ≥0 := ((1 : ℝ) / 2).toNNReal
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simp only [integral_id_gaussianReal, sub_zero] at hvar
  have heq (z : ℂ) : (-(2 * Real.sqrt s * ‖(Real.sqrt s : ℂ) + z‖ *
      Real.sin (Complex.arg ((Real.sqrt s : ℂ) + z)))) ^ 2 =
      (4 * s) * z.im ^ 2 := by
    rw [mul_assoc (2 * Real.sqrt s), Complex.norm_mul_sin_arg,
      Complex.add_im, Complex.ofReal_im, zero_add, neg_sq, mul_pow]
    rw [mul_pow, Real.sq_sqrt hs]
    ring
  simp_rw [heq]
  rw [integral_const_mul, ← integral_map Complex.continuous_im.measurable.aemeasurable
    (f := fun y : ℝ => y ^ 2) (by fun_prop), complexGaussian_map_im, hvar]
  simp [v]
  ring

end ToricCoordinates
end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
