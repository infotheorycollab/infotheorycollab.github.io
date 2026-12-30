import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.ConvCont
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 5: Cosine Fourier Coefficients and Periodization Bounds

Formalizes Lemma 5 (`lem:fourier`) of the paper for `Λ > 0` and symmetric decreasing
densities `f, g` vanishing outside `(-Λ/2, Λ/2)`, with cosine coefficients
`cosCoeff Λ f k = ∫ x, f x * cos(2π k x / Λ)`:
- (a) `cosCoeff Λ f 0 = 1` and `∑' k : ℕ, (cosCoeff Λ f (k + 1)) ^ 2 = (Λ * l2Sq f - 1) / 2`
- (b) `0 ≤ |cosCoeff Λ f k| ≤ cosCoeff Λ f 1` for all `k ≥ 1`
- (c) `(Λ * l2Sq (conv f g) - 1) / 2 ≤ ∑' k : ℕ, (cosCoeff Λ f (k + 1)) ^ 2 * (cosCoeff Λ g (k + 1)) ^ 2`
- (d) `(conv (conv f g) g) x ≤ Λ⁻¹ * (1 + 2 * ∑' k : ℕ, cosCoeff Λ f (k + 1) * (cosCoeff Λ g (k + 1)) ^ 2 * cos(2π(k+1)x/Λ))`
      and absolute summability of the series.
-/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

noncomputable section

/-- The `k`-th cosine Fourier coefficient of `f` with period `Λ`:
`f_k = ∫ f(x) cos(2π k x / Λ) dx`. -/
def cosCoeff (Λ : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x, f x * Real.cos (2 * Real.pi * k * x / Λ)

/-- Elementary trigonometric inequality `|sin(k θ)| ≤ k sin θ` for `k : ℕ` and `θ ∈ [0, π]`. -/
lemma abs_sin_nat_mul_le (k : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    |Real.sin (k * θ)| ≤ k * Real.sin θ := by
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc |Real.sin (n * θ) * Real.cos θ + Real.cos (n * θ) * Real.sin θ|
        ≤ |Real.sin (n * θ) * Real.cos θ| + |Real.cos (n * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin (n * θ)| * |Real.cos θ| + |Real.cos (n * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (n * θ)| * 1 + 1 * Real.sin θ := by
          rw [abs_of_nonneg hsin_nn]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin_nn)
      _ ≤ (n : ℝ) * Real.sin θ + Real.sin θ := by linarith
      _ = ((n : ℝ) + 1) * Real.sin θ := by ring

/-- Cosine coefficient of an indicator of `(-a, a)` for `0 ≤ a` and `k ≥ 1`. -/
lemma integral_cos_Ioo {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Ioo (-a) a, Real.cos (2 * Real.pi * k * x / Λ) =
      (Λ / (Real.pi * k)) * Real.sin (2 * Real.pi * k * a / Λ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  let F : ℝ → ℝ := fun x => (Λ / (2 * Real.pi * k)) * Real.sin (2 * Real.pi * k * x / Λ)
  have hderiv : ∀ x ∈ uIcc (-a) a, HasDerivAt F (Real.cos (2 * Real.pi * k * x / Λ)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * k * t / Λ) (2 * Real.pi * k / Λ) x := by
      have h0 : HasDerivAt (fun t : ℝ => (2 * Real.pi * k) * t) ((2 * Real.pi * k) * 1) x :=
        (hasDerivAt_id x).const_mul (2 * Real.pi * k)
      have h0' : HasDerivAt (fun t : ℝ => 2 * Real.pi * k * t / Λ) ((2 * Real.pi * k * 1) / Λ) x :=
        h0.div_const Λ
      simpa only [mul_one] using h0'
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * k * t / Λ))
        (Real.cos (2 * Real.pi * k * x / Λ) * (2 * Real.pi * k / Λ)) x :=
      h1.sin
    have h3 : HasDerivAt F ((Λ / (2 * Real.pi * k)) * (Real.cos (2 * Real.pi * k * x / Λ) * (2 * Real.pi * k / Λ))) x :=
      h2.const_mul (Λ / (2 * Real.pi * k))
    have hcancel : (Λ / (2 * Real.pi * k)) * (Real.cos (2 * Real.pi * k * x / Λ) * (2 * Real.pi * k / Λ)) =
        Real.cos (2 * Real.pi * k * x / Λ) := by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hΛ.ne', Real.pi_ne_zero, hk0]
    rwa [hcancel] at h3
  have hint : IntervalIntegrable (fun x => Real.cos (2 * Real.pi * k * x / Λ)) volume (-a) a :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_neg, neg_div, Real.sin_neg]
  ring

/-- **Lemma 5(a), part 1**: `cosCoeff Λ f 0 = 1` for any density `f`. -/
lemma lemma5_a_zero {Λ : ℝ} {f : ℝ → ℝ} (hf : IsDensity f) :
    cosCoeff Λ f 0 = 1 := by
  unfold cosCoeff
  simp [hf.2.2.2]

/-- Convolution multiplies cosine Fourier coefficients for even `L¹` functions. -/
lemma cosCoeff_conv_even {Λ : ℝ} {f g : ℝ → ℝ}
    (hf1 : Integrable f volume) (hfe : IsEvenFn f)
    (hg1 : Integrable g volume) (hge : IsEvenFn g) (k : ℕ) :
    cosCoeff Λ (conv f g) k = cosCoeff Λ f k * cosCoeff Λ g k := by
  set ω : ℝ := 2 * Real.pi * k / Λ
  have hprod : Integrable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2) * Real.cos (ω * p.1)) (volume.prod volume) := by
    have hp : Integrable (fun p : ℝ × ℝ => |f p.2| * |g p.1|) (volume.prod volume) := by
      simpa only [mul_comm, Real.norm_eq_abs] using hg1.norm.mul_prod hf1.norm
    have hdom : Integrable (fun p : ℝ × ℝ => |f p.2| * |g (p.1 - p.2)|) (volume.prod volume) :=
      (measurePreserving_sub_snd_prod.integrable_comp_emb subSndEquiv.measurableEmbedding).mpr hp
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2) * Real.cos (ω * p.1))
        (volume.prod volume) :=
      (hf1.aestronglyMeasurable.comp_snd.mul
        ((hg1.aestronglyMeasurable.comp_fst).comp_measurePreserving measurePreserving_sub_snd_prod)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |f p.2| * |g (p.1 - p.2)| * |Real.cos (ω * p.1)|
        ≤ |f p.2| * |g (p.1 - p.2)| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |f p.2| * |g (p.1 - p.2)| := mul_one _
  have hsin_g : ∫ u, g u * Real.sin (ω * u) = 0 := by
    have hneg := integral_neg_eq_self (fun u => g u * Real.sin (ω * u)) volume
    have hodd : (fun u => g (-u) * Real.sin (ω * (-u))) = fun u => -(g u * Real.sin (ω * u)) := by
      ext u; rw [hge u, mul_neg, Real.sin_neg, mul_neg]
    rw [hodd, integral_neg] at hneg; linarith
  have hcos_eq : ∀ x, 2 * Real.pi * k * x / Λ = ω * x := fun x => by unfold ω; ring
  unfold cosCoeff conv
  simp_rw [hcos_eq]
  have h1 : ∫ x, (∫ y, f y * g (x - y)) * Real.cos (ω * x) =
      ∫ x, ∫ y, f y * g (x - y) * Real.cos (ω * x) := by
    congr 1; ext x; rw [integral_mul_const]
  rw [h1, integral_integral_swap hprod]
  have hinner : ∀ y, ∫ x, f y * g (x - y) * Real.cos (ω * x) =
      (f y * Real.cos (ω * y)) * ∫ u, g u * Real.cos (ω * u) := by
    intro y
    have hsub := integral_add_right_eq_self (μ := volume) (fun u => f y * g u * Real.cos (ω * (u + y))) (-y)
    have h2 : ∫ x, f y * g (x - y) * Real.cos (ω * x) =
        ∫ u, f y * g u * Real.cos (ω * (u + y)) := by
      convert hsub using 2; ext x; congr 2; ring
    rw [h2]
    have hcos_int : Integrable (fun u => g u * Real.cos (ω * u)) volume := by
      refine hg1.norm.mono' (hg1.aestronglyMeasurable.mul (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable)
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc |g u| * |Real.cos _| ≤ |g u| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |g u| := mul_one _
    have hsin_int : Integrable (fun u => g u * Real.sin (ω * u)) volume := by
      refine hg1.norm.mono' (hg1.aestronglyMeasurable.mul (Real.continuous_sin.comp (by fun_prop)).aestronglyMeasurable)
        (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      calc |g u| * |Real.sin _| ≤ |g u| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |g u| := mul_one _
    have hexp : (fun u => f y * g u * Real.cos (ω * (u + y))) =
        fun u => (f y * Real.cos (ω * y)) * (g u * Real.cos (ω * u)) -
          (f y * Real.sin (ω * y)) * (g u * Real.sin (ω * u)) := by
      ext u; rw [mul_add, Real.cos_add]; ring
    rw [hexp, integral_sub (integrable_fun_const_mul _ hcos_int) (integrable_fun_const_mul _ hsin_int),
        integral_const_mul, integral_const_mul, hsin_g, mul_zero, sub_zero]
  simp_rw [hinner, integral_mul_const]

/-- Helper: complex Fourier integral of an even `L¹` function on `ℝ` equals `cosCoeff`. -/
lemma integral_fourier_eq_cosCoeff {Λ : ℝ} {f : ℝ → ℝ}
    (hf1 : Integrable f volume) (hfe : IsEvenFn f) (n : ℤ) :
    ∫ x : ℝ, fourier (T := Λ) (-n) (x : AddCircle Λ) • (f x : ℂ) =
      ((cosCoeff Λ f n.natAbs : ℝ) : ℂ) := by
  have heq_integrand : ∀ x : ℝ, fourier (T := Λ) (-n) (x : AddCircle Λ) • (f x : ℂ) =
      ((f x * Real.cos (2 * Real.pi * (n.natAbs : ℝ) * x / Λ) : ℝ) : ℂ) +
      Complex.I * ((f x * Real.sin (2 * Real.pi * (-n : ℝ) * x / Λ) : ℝ) : ℂ) := by
    intro x
    rw [smul_eq_mul, fourier_coe_apply]
    have hexp : 2 * Real.pi * Complex.I * (-n : ℤ) * x / Λ =
        ((2 * Real.pi * (-n : ℝ) * x / Λ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos_eq : Real.cos (2 * Real.pi * (-n : ℝ) * x / Λ) =
        Real.cos (2 * Real.pi * (n.natAbs : ℝ) * x / Λ) := by
      rcases Int.natAbs_eq n with hn | hn
      · have hnr : (n : ℝ) = (n.natAbs : ℝ) := by
          rw [← Int.cast_natCast]; exact congrArg (Int.cast : ℤ → ℝ) hn
        rw [hnr, show 2 * Real.pi * -(n.natAbs : ℝ) * x / Λ = -(2 * Real.pi * (n.natAbs : ℝ) * x / Λ) by ring,
            Real.cos_neg]
      · have hnr : (n : ℝ) = -(n.natAbs : ℝ) := by
          rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg (Int.cast : ℤ → ℝ) hn
        rw [hnr, show 2 * Real.pi * -(-(n.natAbs : ℝ)) * x / Λ = 2 * Real.pi * (n.natAbs : ℝ) * x / Λ by ring]
    rw [hcos_eq]; push_cast; ring
  have hcos_int : Integrable (fun x : ℝ => f x * Real.cos (2 * Real.pi * (n.natAbs : ℝ) * x / Λ)) volume := by
    refine hf1.norm.mono' (hf1.aestronglyMeasurable.mul (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |f x| * |Real.cos _| ≤ |f x| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |f x| := mul_one _
  have hsin_int : Integrable (fun x : ℝ => f x * Real.sin (2 * Real.pi * (-n : ℝ) * x / Λ)) volume := by
    refine hf1.norm.mono' (hf1.aestronglyMeasurable.mul (Real.continuous_sin.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |f x| * |Real.sin _| ≤ |f x| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |f x| := mul_one _
  have hsin_zero : ∫ x : ℝ, f x * Real.sin (2 * Real.pi * (-n : ℝ) * x / Λ) = 0 := by
    have hneg := integral_neg_eq_self (fun x : ℝ => f x * Real.sin (2 * Real.pi * (-n : ℝ) * x / Λ)) volume
    have hodd : (fun x : ℝ => f (-x) * Real.sin (2 * Real.pi * (-n : ℝ) * (-x) / Λ)) =
        fun x : ℝ => -(f x * Real.sin (2 * Real.pi * (-n : ℝ) * x / Λ)) := by
      ext x; rw [hfe x, mul_neg, neg_div, Real.sin_neg, mul_neg]
    rw [hodd, integral_neg] at hneg
    linarith
  simp_rw [heq_integrand]
  have h1c : Integrable (fun x : ℝ => ((f x * Real.cos (2 * Real.pi * (n.natAbs : ℝ) * x / Λ) : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hcos_int
  have h2c : Integrable (fun x : ℝ => Complex.I * ((f x * Real.sin (2 * Real.pi * (-n : ℝ) * x / Λ) : ℝ) : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp hsin_int).const_mul Complex.I
  rw [integral_add h1c h2c, integral_const_mul,
      show ∫ a : ℝ, ((f a * Real.cos (2 * Real.pi * (n.natAbs : ℝ) * a / Λ) : ℝ) : ℂ) =
        ((∫ a : ℝ, f a * Real.cos (2 * Real.pi * (n.natAbs : ℝ) * a / Λ) : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm hcos_int,
      show ∫ a : ℝ, ((f a * Real.sin (2 * Real.pi * (-n : ℝ) * a / Λ) : ℝ) : ℂ) =
        ((∫ a : ℝ, f a * Real.sin (2 * Real.pi * (-n : ℝ) * a / Λ) : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm hsin_int,
      hsin_zero]
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  rfl

/-- For any `a : ℕ → ℝ` with `n ↦ a n.natAbs` summable on `ℤ`,
`∑' n : ℤ, a n.natAbs = a 0 + 2 * ∑' k : ℕ, a (k + 1)`. -/
private lemma tsum_int_natAbs (a : ℕ → ℝ) (hsum : Summable (fun n : ℤ => a n.natAbs)) :
    ∑' n : ℤ, a n.natAbs = a 0 + 2 * ∑' k : ℕ, a (k + 1) := by
  have h1 : Summable (fun k : ℕ => a ((k : ℤ).natAbs)) := hsum.comp_injective Int.ofNat_injective
  have h2 : Summable (fun k : ℕ => a ((-(k + 1 : ℕ) : ℤ).natAbs)) :=
    hsum.comp_injective (fun x y h => by
      have h' : ((x + 1 : ℕ) : ℤ) = ((y + 1 : ℕ) : ℤ) := neg_inj.mp h
      have h'' : x + 1 = y + 1 := Int.ofNat.inj h'
      omega)
  have hsplit := tsum_of_nat_of_neg_add_one (f := fun n : ℤ => a n.natAbs) h1 h2
  have hnat : ∑' k : ℕ, a ((k : ℤ).natAbs) = a 0 + ∑' k : ℕ, a (k + 1) := by
    have hs : Summable a := by simpa only [Int.natAbs_natCast] using h1
    simpa only [Int.natAbs_natCast] using hs.tsum_eq_zero_add
  have hneg : ∑' k : ℕ, a (-((k : ℤ) + 1)).natAbs = ∑' k : ℕ, a (k + 1) := by
    refine tsum_congr (fun k => ?_)
    have : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
    rw [this]
  rw [hsplit, hnat, hneg]; ring

/-- **Lemma 5(a), part 2 (Parseval)**:
For an even density `f ∈ L²(ℝ)` vanishing outside `(-Λ/2, Λ/2)`,
`Summable (fun k : ℕ => cosCoeff Λ f (k + 1) ^ 2)` and
`∑' k : ℕ, (cosCoeff Λ f (k + 1)) ^ 2 = (Λ * l2Sq f - 1) / 2`. -/
theorem lemma5_a_parseval {Λ : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hfe : IsEvenFn f)
    (hsupp : ∀ x, Λ / 2 ≤ |x| → f x = 0) :
    Summable (fun k : ℕ => cosCoeff Λ f (k + 1) ^ 2) ∧
    ∑' k : ℕ, cosCoeff Λ f (k + 1) ^ 2 = (Λ * l2Sq f - 1) / 2 := by
  have hab : -(Λ / 2) < -(Λ / 2) + Λ := by linarith
  have hL2_c : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Ioc (-(Λ / 2)) (-(Λ / 2) + Λ))) :=
    (Complex.ofRealCLM.comp_memLp' hf2).restrict _
  have hpars := hasSum_sq_fourierCoeffOn hab hL2_c
  have hsub : -(Λ / 2) + Λ - -(Λ / 2) = Λ := by ring
  have hRHS : (-(Λ / 2) + Λ - -(Λ / 2))⁻¹ • ∫ x in -(Λ / 2)..(-(Λ / 2) + Λ), ‖(f x : ℂ)‖ ^ 2 =
      Λ⁻¹ * l2Sq f := by
    rw [hsub, smul_eq_mul, intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
    congr 1; unfold l2Sq; congr 1; ext x
    by_cases hx : x ∈ Ioc (-(Λ / 2)) (-(Λ / 2) + Λ)
    · simp [hx, Complex.norm_real]
    · have h0 : f x = 0 := by
        apply hsupp; by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
        exact hx ⟨hlt.1, by linarith⟩
      simp [hx, h0]
  rw [hRHS] at hpars
  have hcoeff : ∀ n : ℤ, ‖fourierCoeffOn hab (fun x => (f x : ℂ)) n‖ ^ 2 =
      Λ⁻¹ ^ 2 * cosCoeff Λ f n.natAbs ^ 2 := by
    intro n
    have hfc : fourierCoeffOn hab (fun x => (f x : ℂ)) n = ((Λ⁻¹ * cosCoeff Λ f n.natAbs : ℝ) : ℂ) := by
      rw [fourierCoeffOn_eq_integral]
      have hT : (-(Λ / 2) + Λ - -(Λ / 2)) = Λ := hsub
      have hint : ∫ x in -(Λ / 2)..(-(Λ / 2) + Λ),
          fourier (T := -(Λ / 2) + Λ - -(Λ / 2)) (-n) (x : AddCircle (-(Λ / 2) + Λ - -(Λ / 2))) • (f x : ℂ) =
          ∫ x : ℝ, fourier (T := Λ) (-n) (x : AddCircle Λ) • (f x : ℂ) := by
        rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
        congr 1; ext x
        by_cases hx : x ∈ Ioc (-(Λ / 2)) (-(Λ / 2) + Λ)
        · simp only [indicator_of_mem hx, smul_eq_mul, fourier_coe_apply, hT]
        · have h0 : f x = 0 := by
            apply hsupp; by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
            exact hx ⟨hlt.1, by linarith⟩
          simp [hx, h0]
      rw [hint, hT, integral_fourier_eq_cosCoeff hf.2.2.1 hfe n]
      simp
    rw [hfc, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  simp_rw [hcoeff] at hpars
  have hsum_Z : Summable (fun n : ℤ => Λ⁻¹ ^ 2 * cosCoeff Λ f n.natAbs ^ 2) := hpars.summable
  have hsum_pos : Summable (fun k : ℕ => Λ⁻¹ ^ 2 * cosCoeff Λ f (k + 1) ^ 2) := by
    have hinj : Function.Injective (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) := fun a b h => by
      have : a + 1 = b + 1 := Int.ofNat.inj h; omega
    simpa only [Function.comp_def, Int.natAbs_natCast] using hsum_Z.comp_injective hinj
  have hsum_cos : Summable (fun k : ℕ => cosCoeff Λ f (k + 1) ^ 2) := by
    have h1 := hsum_pos.mul_left (Λ ^ 2)
    refine h1.congr fun k => ?_
    field_simp [hΛ.ne']
  refine ⟨hsum_cos, ?_⟩
  have hsplit := tsum_int_natAbs (fun k => Λ⁻¹ ^ 2 * cosCoeff Λ f k ^ 2) hsum_Z
  rw [hpars.tsum_eq, lemma5_a_zero hf, one_pow, mul_one, tsum_mul_left] at hsplit
  have hΛ0 : Λ ≠ 0 := hΛ.ne'
  have hmul : Λ ^ 2 * (Λ⁻¹ * l2Sq f) = Λ ^ 2 * (Λ⁻¹ ^ 2 + 2 * (Λ⁻¹ ^ 2 * ∑' k : ℕ, cosCoeff Λ f (k + 1) ^ 2)) :=
    congrArg (Λ ^ 2 * ·) hsplit
  have hL : Λ ^ 2 * (Λ⁻¹ * l2Sq f) = Λ * l2Sq f := by field_simp [hΛ0]
  have hR : Λ ^ 2 * (Λ⁻¹ ^ 2 + 2 * (Λ⁻¹ ^ 2 * ∑' k : ℕ, cosCoeff Λ f (k + 1) ^ 2)) =
      1 + 2 * ∑' k : ℕ, cosCoeff Λ f (k + 1) ^ 2 := by field_simp [hΛ0]
  linarith

/-- Helper for Lemma 5(b): for `t > 0`, `{x | t < f x}` agrees a.e. with `Ioo (-r) r`. -/
private lemma levelSet_ae_eq_Ioo {Λ : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf_sd : IsSymmDecrOffZero f) (hsupp : ∀ x, Λ / 2 ≤ |x| → f x = 0) {t : ℝ} (ht : 0 < t) :
    let r := sSup {x : ℝ | 0 ≤ x ∧ t < f x}
    0 ≤ r ∧ r ≤ Λ / 2 ∧
    ∀ g : ℝ → ℝ, (fun x : ℝ => if 0 < t ∧ t < f x then g x else 0) =ᵐ[volume]
      (Ioo (-r) r).indicator g := by
  intro r
  have hbdd : BddAbove {y : ℝ | 0 ≤ y ∧ t < f y} := ⟨Λ / 2, fun y hy => by
    by_contra hgt; push Not at hgt
    have := hsupp y (by rw [abs_of_nonneg hy.1]; exact hgt.le)
    linarith [hy.2]⟩
  have hr_nn : 0 ≤ r := by
    by_cases hne : {x : ℝ | 0 ≤ x ∧ t < f x}.Nonempty
    · rcases hne with ⟨x0, hx0⟩; exact le_trans hx0.1 (le_csSup hbdd hx0)
    · dsimp only [r]; rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  have hr_le : r ≤ Λ / 2 := by
    by_cases hne : {x : ℝ | 0 ≤ x ∧ t < f x}.Nonempty
    · exact csSup_le hne fun y hy => by
        by_contra hgt; push Not at hgt
        have := hsupp y (by rw [abs_of_nonneg hy.1]; exact hgt.le)
        linarith [hy.2]
    · dsimp only [r]; rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; linarith
  refine ⟨hr_nn, hr_le, fun g => ?_⟩
  have hnull : volume ({-r, r} : Set ℝ) = 0 := (Set.toFinite ({-r, r} : Set ℝ)).measure_zero volume
  have hae_ne : ∀ᵐ x ∂volume, x ≠ -r ∧ x ≠ r := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬(x ≠ -r ∧ x ≠ r)} = {-r, r} := by
      ext x; simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]; tauto
    rw [hset]; exact hnull
  have hzero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hae_ne, hzero] with x ⟨hxm, hxp⟩ hx0
  by_cases hx_in : x ∈ Ioo (-r) r
  · have hax : |x| < r := abs_lt.mpr hx_in
    have hne : {y : ℝ | 0 ≤ y ∧ t < f y}.Nonempty := by
      by_contra hempty
      have hr0 : r = 0 := by dsimp only [r]; rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty]
      linarith [abs_nonneg x]
    obtain ⟨y, hy, hlt⟩ := exists_lt_of_lt_csSup hne hax
    have hfx : t < f x := by
      have heq : f x = f |x| := by
        rcases le_total 0 x with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_nonpos h0, hf_sd.1 x]
      rw [heq]; exact lt_of_lt_of_le hy.2 (hf_sd.2 (abs_pos.mpr hx0) ((abs_nonneg x).trans_lt hlt) hlt.le)
    simp [ht, hfx, hx_in]
  · have hax : r < |x| := by
      rcases lt_trichotomy |x| r with h | h | h
      · exact absurd (abs_lt.mp h) hx_in
      · rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
        · exact absurd rfl hxp
        · exact absurd rfl hxm
      · exact h
    have hfx : ¬(t < f x) := by
      intro hlt
      have hmem : |x| ∈ {y : ℝ | 0 ≤ y ∧ t < f y} := by
        refine ⟨abs_nonneg x, ?_⟩
        rcases le_total 0 x with h0 | h0
        · rwa [abs_of_nonneg h0]
        · rwa [abs_of_nonpos h0, hf_sd.1 x]
      linarith [le_csSup hbdd hmem]
    simp [ht, hfx, hx_in]

/-- **Lemma 5(b)**: For a symmetric decreasing density `f` vanishing outside `(-Λ/2, Λ/2)`,
`0 ≤ |cosCoeff Λ f k| ≤ cosCoeff Λ f 1` for all `k ≥ 1`. -/
theorem lemma5_b_bound {Λ : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsDensity f) (hf_sd : IsSymmDecrOffZero f)
    (hsupp : ∀ x, Λ / 2 ≤ |x| → f x = 0) {k : ℕ} (hk : 1 ≤ k) :
    |cosCoeff Λ f k| ≤ cosCoeff Λ f 1 := by
  have hf_meas : Measurable f := hf_sd.measurable
  have hprod_int : ∀ m : ℕ, Integrable (fun p : ℝ × ℝ =>
      if 0 < p.2 ∧ p.2 < f p.1 then Real.cos (2 * Real.pi * m * p.1 / Λ) else 0) (volume.prod volume) := by
    intro m
    have hS_meas : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < f p.1} := by
      have heq : {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < f p.1} =
          {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 < (f ∘ Prod.fst) p} := rfl
      rw [heq]
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (hf_meas.comp measurable_fst))
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        if 0 < p.2 ∧ p.2 < f p.1 then Real.cos (2 * Real.pi * m * p.1 / Λ) else 0) (volume.prod volume) := by
      have heq : (fun p : ℝ × ℝ => if 0 < p.2 ∧ p.2 < f p.1 then Real.cos (2 * Real.pi * m * p.1 / Λ) else 0) =
          {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < f p.1}.indicator (fun p => Real.cos (2 * Real.pi * m * p.1 / Λ)) := by
        ext p; simp [Set.indicator]
      rw [heq]
      exact (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable.indicator hS_meas
    rw [integrable_prod_iff hmeas]
    refine ⟨ae_of_all _ fun x => ?_, ?_⟩
    · have heq : (fun t : ℝ => if 0 < t ∧ t < f x then Real.cos (2 * Real.pi * m * x / Λ) else 0) =
          (Ioo 0 (f x)).indicator (fun _ => Real.cos (2 * Real.pi * m * x / Λ)) := by
        ext t; simp [Set.indicator, mem_Ioo]
      rw [heq]
      exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
    · refine hf.2.2.1.mono' (hmeas.norm.integral_prod_right') (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have heq : (fun t : ℝ => ‖if 0 < t ∧ t < f x then Real.cos (2 * Real.pi * m * x / Λ) else 0‖) =
          (Ioo 0 (f x)).indicator (fun _ => |Real.cos (2 * Real.pi * m * x / Λ)|) := by
        ext t; by_cases ht : t ∈ Ioo 0 (f x)
        · simp [ht.1, ht.2, ht]
        · rw [mem_Ioo] at ht; simp [ht]
      rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Measure.real,
          Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hf.2.1 x)]
      calc f x * |Real.cos _| ≤ f x * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hf.2.1 x)
        _ = f x := mul_one _
  have hinner_eq : ∀ (m : ℕ), 1 ≤ m → ∀ t ∈ Ioi (0 : ℝ),
      (∫ x, if 0 < t ∧ t < f x then Real.cos (2 * Real.pi * m * x / Λ) else 0) =
      (Λ / (Real.pi * m)) * Real.sin (2 * Real.pi * m * sSup {x : ℝ | 0 ≤ x ∧ t < f x} / Λ) := by
    intro m hm t ht
    obtain ⟨hr_nn, _, hae⟩ := levelSet_ae_eq_Ioo hΛ hf_sd hsupp ht
    rw [integral_congr_ae (hae _), integral_indicator measurableSet_Ioo, integral_cos_Ioo hΛ hr_nn hm]
  have hlayer : ∀ m : ℕ, 1 ≤ m →
      cosCoeff Λ f m = ∫ t in Ioi (0 : ℝ),
        (Λ / (Real.pi * m)) * Real.sin (2 * Real.pi * m * sSup {x : ℝ | 0 ≤ x ∧ t < f x} / Λ) := by
    intro m hm
    have h1 : cosCoeff Λ f m = ∫ x, ∫ t,
        (if 0 < t ∧ t < f x then Real.cos (2 * Real.pi * m * x / Λ) else 0) := by
      unfold cosCoeff; congr 1; ext x
      have heq : (fun t : ℝ => if 0 < t ∧ t < f x then Real.cos (2 * Real.pi * m * x / Λ) else 0) =
          (Ioo 0 (f x)).indicator (fun _ => Real.cos (2 * Real.pi * m * x / Λ)) := by
        ext t; simp [Set.indicator, mem_Ioo]
      rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Measure.real,
          Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hf.2.1 x)]
    rw [h1, integral_integral_swap (hprod_int m), ← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem ht]; exact hinner_eq m hm t ht
    · have ht' : ¬(0 < t) := ht
      simp [ht, ht']
  have hint1 : IntegrableOn (fun t : ℝ => (Λ / (Real.pi * ((1 : ℕ) : ℝ))) *
      Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) * sSup {x : ℝ | 0 ≤ x ∧ t < f x} / Λ)) (Ioi (0 : ℝ)) volume :=
    (hprod_int 1).integral_prod_right.integrableOn.congr_fun (hinner_eq 1 le_rfl) measurableSet_Ioi
  have hintk : IntegrableOn (fun t : ℝ => (Λ / (Real.pi * k)) *
      Real.sin (2 * Real.pi * k * sSup {x : ℝ | 0 ≤ x ∧ t < f x} / Λ)) (Ioi (0 : ℝ)) volume :=
    (hprod_int k).integral_prod_right.integrableOn.congr_fun (hinner_eq k hk) measurableSet_Ioi
  rw [hlayer k hk, hlayer 1 le_rfl]
  calc |∫ t in Ioi (0 : ℝ), (Λ / (Real.pi * k)) * Real.sin (2 * Real.pi * k * sSup {x : ℝ | 0 ≤ x ∧ t < f x} / Λ)|
      ≤ ∫ t in Ioi (0 : ℝ), |(Λ / (Real.pi * k)) * Real.sin (2 * Real.pi * k * sSup {x : ℝ | 0 ≤ x ∧ t < f x} / Λ)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioi (0 : ℝ), (Λ / (Real.pi * ((1 : ℕ) : ℝ))) *
          Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) * sSup {x : ℝ | 0 ≤ x ∧ t < f x} / Λ) := by
        have hintk_abs : IntegrableOn (fun t : ℝ => |(Λ / (Real.pi * k)) *
            Real.sin (2 * Real.pi * k * sSup {x : ℝ | 0 ≤ x ∧ t < f x} / Λ)|) (Ioi (0 : ℝ)) volume :=
          hintk.norm.congr (ae_of_all _ fun t => Real.norm_eq_abs _)
        apply setIntegral_mono_on hintk_abs hint1 measurableSet_Ioi
        intro t ht
        obtain ⟨hr_nn, hr_le, _⟩ := levelSet_ae_eq_Ioo hΛ hf_sd hsupp ht
        set r := sSup {x : ℝ | 0 ≤ x ∧ t < f x}
        set θ := 2 * Real.pi * r / Λ
        have hθ0 : 0 ≤ θ := by positivity
        have hθpi : θ ≤ Real.pi := by unfold θ; rw [div_le_iff₀ hΛ]; nlinarith [Real.pi_pos]
        have hsin := abs_sin_nat_mul_le k hθ0 hθpi
        have hargk : 2 * Real.pi * k * r / Λ = k * θ := by unfold θ; ring
        have harg1 : 2 * Real.pi * ((1 : ℕ) : ℝ) * r / Λ = θ := by unfold θ; simp
        rw [abs_mul, abs_of_pos (by positivity : 0 < Λ / (Real.pi * k)), hargk, harg1]
        have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ Λ / (Real.pi * k))
        have hcancel : Λ / (Real.pi * k) * (k * Real.sin θ) = (Λ / (Real.pi * ((1 : ℕ) : ℝ))) * Real.sin θ := by
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [Nat.cast_one, mul_one]
          field_simp [Real.pi_ne_zero, hk0]
        linarith

/-- **Lemma 5(c) (Periodization Parseval lower bound)**:
For symmetric decreasing densities `f, g ∈ L²(ℝ)` vanishing outside `(-Λ/2, Λ/2)`,
`(Λ * l2Sq (conv f g) - 1) / 2 ≤ ∑' k : ℕ, cosCoeff Λ f (k + 1) ^ 2 * cosCoeff Λ g (k + 1) ^ 2`. -/
theorem lemma5_c_conv_parseval {Λ : ℝ} (hΛ : 0 < Λ) {f g : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hf_sd : IsSymmDecrOffZero f)
    (hfsupp : ∀ x, Λ / 2 ≤ |x| → f x = 0)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hg_sd : IsSymmDecrOffZero g)
    (hgsupp : ∀ x, Λ / 2 ≤ |x| → g x = 0) :
    (Λ * l2Sq (conv f g) - 1) / 2 ≤
      ∑' k : ℕ, cosCoeff Λ f (k + 1) ^ 2 * cosCoeff Λ g (k + 1) ^ 2 := by
  set h := conv f g
  have hh_nn : ∀ x, 0 ≤ h x := fun x => integral_nonneg fun y => mul_nonneg (hf.2.1 y) (hg.2.1 (x - y))
  have hh_even : IsEvenFn h := isEven_conv hf_sd.1 hg_sd.1
  have hh_l1 : Integrable h volume := integrable_conv_of_integrable hf.2.2.1 hg.2.2.1
  have hh_l2 : HasFiniteL2 h := hasFiniteL2_conv hf.2.2.1 hg2
  have hh_supp : ∀ x, Λ ≤ |x| → h x = 0 := by
    intro x hx; unfold h conv
    apply integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.zero_apply]
    by_cases hy : Λ / 2 ≤ |y|
    · rw [hfsupp y hy, zero_mul]
    · push Not at hy
      have hxy : Λ / 2 ≤ |x - y| := by have := abs_sub_abs_le_abs_sub x y; linarith
      rw [hgsupp (x - y) hxy, mul_zero]
  -- Define the 3-term `Λ`-periodization `P(x) = h(x - Λ) + h(x) + h(x + Λ)` on `Ioc (-Λ/2) (Λ/2)`.
  let P : ℝ → ℝ := fun x => h (x - Λ) + h x + h (x + Λ)
  have hP_l2 : HasFiniteL2 P :=
    hasFiniteL2_fun_add (hasFiniteL2_fun_add (hasFiniteL2_comp_sub_right hh_l2 Λ) hh_l2)
      (hasFiniteL2_comp_add_right hh_l2 Λ)
  have hab : -(Λ / 2) < -(Λ / 2) + Λ := by linarith
  have hsub : -(Λ / 2) + Λ - -(Λ / 2) = Λ := by ring
  have hP_l2_c : MemLp (fun x => (P x : ℂ)) 2 (volume.restrict (Ioc (-(Λ / 2)) (-(Λ / 2) + Λ))) :=
    (Complex.ofRealCLM.comp_memLp' hP_l2).restrict _
  have hpars := hasSum_sq_fourierCoeffOn hab hP_l2_c
  -- Step 1: `l2Sq h ≤ ∫_{-Λ/2}^{Λ/2} P(x)² dx` since `h ≥ 0` and `h` vanishes outside `(-Λ, Λ)`.
  have hP_sq_ge : l2Sq h ≤ ∫ x in -(Λ / 2)..(-(Λ / 2) + Λ), ‖(P x : ℂ)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le]
    have hpt : ∀ x, h (x - Λ) ^ 2 + h x ^ 2 + h (x + Λ) ^ 2 ≤ ‖(P x : ℂ)‖ ^ 2 := by
      intro x
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      dsimp only [P]
      nlinarith [hh_nn (x - Λ), hh_nn x, hh_nn (x + Λ)]
    have hsum_int : IntegrableOn (fun x => h (x - Λ) ^ 2 + h x ^ 2 + h (x + Λ) ^ 2)
        (Ioc (-(Λ / 2)) (-(Λ / 2) + Λ)) volume :=
      (integrable_fun_add (integrable_fun_add (hasFiniteL2_comp_sub_right hh_l2 Λ).integrable_sq
        hh_l2.integrable_sq) (hasFiniteL2_comp_add_right hh_l2 Λ).integrable_sq).integrableOn
    have hP_int : IntegrableOn (fun x => ‖(P x : ℂ)‖ ^ 2) (Ioc (-(Λ / 2)) (-(Λ / 2) + Λ)) volume := by
      have : (fun x => ‖(P x : ℂ)‖ ^ 2) = fun x => P x ^ 2 := by
        ext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [this]; exact hP_l2.integrable_sq.integrableOn
    have hle := setIntegral_mono_on hsum_int hP_int measurableSet_Ioc (fun x _ => hpt x)
    have heval : ∫ x in Ioc (-(Λ / 2)) (-(Λ / 2) + Λ), (h (x - Λ) ^ 2 + h x ^ 2 + h (x + Λ) ^ 2) = l2Sq h := by
      rw [integral_add (integrable_fun_add (hasFiniteL2_comp_sub_right hh_l2 Λ).integrable_sq
            hh_l2.integrable_sq).integrableOn (hasFiniteL2_comp_add_right hh_l2 Λ).integrable_sq.integrableOn,
          integral_add (hasFiniteL2_comp_sub_right hh_l2 Λ).integrable_sq.integrableOn
            hh_l2.integrable_sq.integrableOn]
      have h1 : ∫ x in Ioc (-(Λ / 2)) (-(Λ / 2) + Λ), h (x - Λ) ^ 2 =
          ∫ u in Ioc (-(3 * Λ / 2)) (-(Λ / 2)), h u ^ 2 := by
        rw [← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le (by linarith : -(3 * Λ / 2) ≤ -(Λ / 2)),
            intervalIntegral.integral_comp_sub_right (fun u => h u ^ 2) Λ]
        congr 1 <;> ring
      have h3 : ∫ x in Ioc (-(Λ / 2)) (-(Λ / 2) + Λ), h (x + Λ) ^ 2 =
          ∫ u in Ioc (-(Λ / 2) + Λ) (3 * Λ / 2), h u ^ 2 := by
        rw [← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le (by linarith : -(Λ / 2) + Λ ≤ 3 * Λ / 2),
            intervalIntegral.integral_comp_add_right (fun u => h u ^ 2) Λ]
        congr 1 <;> ring
      rw [h1, h3, ← intervalIntegral.integral_of_le (by linarith : -(3 * Λ / 2) ≤ -(Λ / 2)),
          ← intervalIntegral.integral_of_le hab.le,
          ← intervalIntegral.integral_of_le (by linarith : -(Λ / 2) + Λ ≤ 3 * Λ / 2),
          intervalIntegral.integral_add_adjacent_intervals
            hh_l2.integrable_sq.intervalIntegrable hh_l2.integrable_sq.intervalIntegrable,
          intervalIntegral.integral_add_adjacent_intervals
            hh_l2.integrable_sq.intervalIntegrable hh_l2.integrable_sq.intervalIntegrable,
          intervalIntegral.integral_of_le (by linarith : -(3 * Λ / 2) ≤ 3 * Λ / 2),
          ← integral_indicator measurableSet_Ioc]
      unfold l2Sq; congr 1; ext u
      by_cases hu : u ∈ Ioc (-(3 * Λ / 2)) (3 * Λ / 2)
      · simp [hu]
      · have h0 : h u = 0 := by
          apply hh_supp; by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
          exact hu ⟨by linarith, by linarith⟩
        simp [hu, h0]
    linarith
  -- Step 2: `fourierCoeffOn hab P n = Λ⁻¹ * cosCoeff Λ f |n| * cosCoeff Λ g |n|`.
  have hfcP : ∀ n : ℤ, fourierCoeffOn hab (fun x => (P x : ℂ)) n =
      ((Λ⁻¹ * (cosCoeff Λ f n.natAbs * cosCoeff Λ g n.natAbs) : ℝ) : ℂ) := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    have hT : -(Λ / 2) + Λ - -(Λ / 2) = Λ := hsub
    have hper : ∀ (x : ℝ) (m : ℤ),
        fourier (T := Λ) (-n) ((x + m * Λ : ℝ) : AddCircle Λ) = fourier (T := Λ) (-n) (x : AddCircle Λ) := by
      intro x m
      rw [fourier_coe_apply, fourier_coe_apply]
      have harg : 2 * Real.pi * Complex.I * (-n : ℤ) * (x + m * Λ : ℝ) / Λ =
          2 * Real.pi * Complex.I * (-n : ℤ) * x / Λ + ((-n * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
        push_cast; field_simp [hΛc]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hfull_int : Integrable (fun u : ℝ => fourier (T := Λ) (-n) (u : AddCircle Λ) • (h u : ℂ)) volume := by
      have hcont : Continuous (fun u : ℝ => fourier (T := Λ) (-n) (u : AddCircle Λ)) :=
        (fourier (-n)).continuous.comp QuotientAddGroup.continuous_mk
      refine hh_l1.norm.mono' (hcont.aestronglyMeasurable.smul
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hh_l1.aestronglyMeasurable))
        (ae_of_all _ fun u => ?_)
      rw [norm_smul, Complex.norm_real]
      have hfnorm : ‖fourier (T := Λ) (-n) (u : AddCircle Λ)‖ = 1 := by
        rw [fourier_coe_apply]
        have heq : 2 * Real.pi * Complex.I * (-n : ℤ) * u / Λ =
            ((2 * Real.pi * (-n : ℝ) * u / Λ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [hfnorm, one_mul]
    have hint : ∫ x in -(Λ / 2)..(-(Λ / 2) + Λ),
        fourier (T := -(Λ / 2) + Λ - -(Λ / 2)) (-n) (x : AddCircle (-(Λ / 2) + Λ - -(Λ / 2))) • (P x : ℂ) =
        ∫ u : ℝ, fourier (T := Λ) (-n) (u : AddCircle Λ) • (h u : ℂ) := by
      have heq1 : (fun x : ℝ => fourier (T := -(Λ / 2) + Λ - -(Λ / 2)) (-n)
            (x : AddCircle (-(Λ / 2) + Λ - -(Λ / 2))) • (P x : ℂ)) =
          fun x : ℝ => fourier (T := Λ) (-n) ((x - Λ : ℝ) : AddCircle Λ) • (h (x - Λ) : ℂ) +
            fourier (T := Λ) (-n) (x : AddCircle Λ) • (h x : ℂ) +
            fourier (T := Λ) (-n) ((x + Λ : ℝ) : AddCircle Λ) • (h (x + Λ) : ℂ) := by
        ext x
        have hp1 := hper x (-1)
        have hp2 := hper x 1
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, one_mul] at hp1 hp2
        have hF : fourier (T := -(Λ / 2) + Λ - -(Λ / 2)) (-n) (x : AddCircle (-(Λ / 2) + Λ - -(Λ / 2))) =
            fourier (T := Λ) (-n) (x : AddCircle Λ) := by
          simp only [fourier_coe_apply, hT]
        rw [hF]
        simp only [P, Complex.ofReal_add, smul_add, hp1, hp2]
      rw [heq1]
      have hint_h : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ =>
          fourier (T := Λ) (-n) ((x + c : ℝ) : AddCircle Λ) • (h (x + c) : ℂ)) volume (-(Λ / 2)) (-(Λ / 2) + Λ) :=
        fun c => (hfull_int.comp_add_right c).intervalIntegrable
      have hint_sub : IntervalIntegrable (fun x : ℝ =>
          fourier (T := Λ) (-n) ((x - Λ : ℝ) : AddCircle Λ) • (h (x - Λ) : ℂ)) volume (-(Λ / 2)) (-(Λ / 2) + Λ) := by
        simpa only [sub_eq_add_neg] using hint_h (-Λ)
      have hint_zero : IntervalIntegrable (fun x : ℝ =>
          fourier (T := Λ) (-n) (x : AddCircle Λ) • (h x : ℂ)) volume (-(Λ / 2)) (-(Λ / 2) + Λ) := by
        simpa only [add_zero] using hint_h 0
      rw [intervalIntegral.integral_add (hint_sub.add hint_zero) (hint_h Λ),
          intervalIntegral.integral_add hint_sub hint_zero,
          intervalIntegral.integral_comp_sub_right (fun u => fourier (T := Λ) (-n) (u : AddCircle Λ) • (h u : ℂ)) Λ,
          intervalIntegral.integral_comp_add_right (fun u => fourier (T := Λ) (-n) (u : AddCircle Λ) • (h u : ℂ)) Λ]
      have ha1 : -(Λ / 2) + Λ - Λ = -(Λ / 2) := by ring
      rw [ha1, intervalIntegral.integral_add_adjacent_intervals
            hfull_int.intervalIntegrable hfull_int.intervalIntegrable,
          intervalIntegral.integral_add_adjacent_intervals
            hfull_int.intervalIntegrable hfull_int.intervalIntegrable,
          intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      congr 1; ext u
      by_cases hu : u ∈ Ioc (-(Λ / 2) - Λ) (-(Λ / 2) + Λ + Λ)
      · simp [hu]
      · have h0 : h u = 0 := by
          apply hh_supp; by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
          exact hu ⟨by linarith, by linarith⟩
        simp [hu, h0]
    rw [hint, hT, integral_fourier_eq_cosCoeff hh_l1 hh_even n,
        cosCoeff_conv_even hf.2.2.1 hf_sd.1 hg.2.2.1 hg_sd.1 n.natAbs]
    simp [smul_eq_mul]
  -- Step 3: Conclude from Parseval on `P`!
  have hcoeff_sq : ∀ n : ℤ, ‖fourierCoeffOn hab (fun x => (P x : ℂ)) n‖ ^ 2 =
      Λ⁻¹ ^ 2 * (cosCoeff Λ f n.natAbs ^ 2 * cosCoeff Λ g n.natAbs ^ 2) := by
    intro n
    rw [hfcP n, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow]
  simp_rw [hcoeff_sq] at hpars
  have hsum_Z := hpars.summable
  have hsplit := tsum_int_natAbs (fun k => Λ⁻¹ ^ 2 * (cosCoeff Λ f k ^ 2 * cosCoeff Λ g k ^ 2)) hsum_Z
  rw [hpars.tsum_eq, hsub, smul_eq_mul, lemma5_a_zero hf, lemma5_a_zero hg,
      one_pow, mul_one, mul_one, tsum_mul_left] at hsplit
  have hle_mul : Λ⁻¹ * l2Sq h ≤ Λ⁻¹ * ∫ x in -(Λ / 2)..(-(Λ / 2) + Λ), ‖(P x : ℂ)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hP_sq_ge (inv_nonneg.mpr hΛ.le)
  rw [hsplit] at hle_mul
  have hΛ0 : Λ ≠ 0 := hΛ.ne'
  have hmul : Λ ^ 2 * (Λ⁻¹ * l2Sq h) ≤
      Λ ^ 2 * (Λ⁻¹ ^ 2 + 2 * (Λ⁻¹ ^ 2 * ∑' k : ℕ, cosCoeff Λ f (k + 1) ^ 2 * cosCoeff Λ g (k + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_left hle_mul (sq_nonneg Λ)
  have hL : Λ ^ 2 * (Λ⁻¹ * l2Sq h) = Λ * l2Sq h := by field_simp [hΛ0]
  have hR : Λ ^ 2 * (Λ⁻¹ ^ 2 + 2 * (Λ⁻¹ ^ 2 * ∑' k : ℕ, cosCoeff Λ f (k + 1) ^ 2 * cosCoeff Λ g (k + 1) ^ 2)) =
      1 + 2 * ∑' k : ℕ, cosCoeff Λ f (k + 1) ^ 2 * cosCoeff Λ g (k + 1) ^ 2 := by field_simp [hΛ0]
  linarith

/-- **Lemma 5(d) (Absolute summability of `f_k g_k²`)**:
For symmetric decreasing densities `f, g ∈ L²(ℝ)` vanishing outside `(-Λ/2, Λ/2)`,
`Summable (fun k : ℕ => |cosCoeff Λ f (k + 1) * cosCoeff Λ g (k + 1) ^ 2|)`. -/
lemma lemma5_d_summable {Λ : ℝ} (hΛ : 0 < Λ) {f g : ℝ → ℝ}
    (hf : IsDensity f) (hf_sd : IsSymmDecrOffZero f) (hfsupp : ∀ x, Λ / 2 ≤ |x| → f x = 0)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hg_sd : IsSymmDecrOffZero g)
    (hgsupp : ∀ x, Λ / 2 ≤ |x| → g x = 0) :
    Summable (fun k : ℕ => |cosCoeff Λ f (k + 1) * cosCoeff Λ g (k + 1) ^ 2|) := by
  have hg_sum := (lemma5_a_parseval hΛ hg hg2 hg_sd.1 hgsupp).1
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
    (hg_sum.mul_left (cosCoeff Λ f 1))
  rw [abs_mul, abs_of_nonneg (sq_nonneg (cosCoeff Λ g (k + 1)))]
  exact mul_le_mul_of_nonneg_right (lemma5_b_bound hΛ hf hf_sd hfsupp (Nat.succ_pos k)) (sq_nonneg _)

set_option maxHeartbeats 400000 in
/-- **Lemma 5(d) (Pointwise Fourier series upper bound)**:
For symmetric decreasing densities `f, g ∈ L²(ℝ)` vanishing outside `(-Λ/2, Λ/2)`,
`(conv (conv f g) g) x ≤ Λ⁻¹ * (1 + 2 * ∑' k : ℕ, cosCoeff Λ f (k + 1) * (cosCoeff Λ g (k + 1)) ^ 2 * cos(2π(k+1)x/Λ))`
for every `x : ℝ`. -/
theorem lemma5_d_pointwise {Λ : ℝ} (hΛ : 0 < Λ) {f g : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hf_sd : IsSymmDecrOffZero f)
    (hfsupp : ∀ x, Λ / 2 ≤ |x| → f x = 0)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hg_sd : IsSymmDecrOffZero g)
    (hgsupp : ∀ x, Λ / 2 ≤ |x| → g x = 0) (x : ℝ) :
    conv (conv f g) g x ≤
      Λ⁻¹ * (1 + 2 * ∑' k : ℕ,
        cosCoeff Λ f (k + 1) * cosCoeff Λ g (k + 1) ^ 2 *
          Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / Λ)) := by
  have : Fact (0 < Λ) := ⟨hΛ⟩
  let fg := conv f g
  let h := conv fg g
  have hfg_l1 : Integrable fg volume := integrable_conv_of_integrable hf.2.2.1 hg.2.2.1
  have hfg_l2 : HasFiniteL2 fg := hasFiniteL2_conv hf.2.2.1 hg2
  have hfg_nn : ∀ y, 0 ≤ fg y := fun y => integral_nonneg (fun z => mul_nonneg (hf.2.1 z) (hg.2.1 (y - z)))
  have hfg_even : IsEvenFn fg := by
    intro y; unfold fg conv
    have := integral_neg_eq_self (fun z => f z * g (-y - z)) volume
    rw [← this]; congr 1; ext z
    rw [hf_sd.1 z, show -y - -z = -(y - z) by ring, hg_sd.1 (y - z)]
  have hfg_supp : ∀ y, Λ ≤ |y| → fg y = 0 := by
    intro y hy
    unfold fg conv
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hz : Λ / 2 ≤ |z|
    · simp [hfsupp z hz]
    · push Not at hz
      have htri : |y| ≤ |z| + |y - z| := by
        have := abs_add_le z (y - z); simpa [add_sub_cancel] using this
      simp [hgsupp (y - z) (by linarith)]
  have hh_l1 : Integrable h volume := integrable_conv_of_integrable hfg_l1 hg.2.2.1
  have hh_nn : ∀ y, 0 ≤ h y := fun y => integral_nonneg (fun z => mul_nonneg (hfg_nn z) (hg.2.1 (y - z)))
  have hh_even : IsEvenFn h := by
    intro y; unfold h conv
    have := integral_neg_eq_self (fun z => fg z * g (-y - z)) volume
    rw [← this]; congr 1; ext z
    rw [hfg_even z, show -y - -z = -(y - z) by ring, hg_sd.1 (y - z)]
  have hh_cont : Continuous h := continuous_conv_of_hasFiniteL2 hfg_l2 hg2
  have hh_supp : ∀ y, 3 * Λ / 2 ≤ |y| → h y = 0 := by
    intro y hy
    unfold h conv
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hz : Λ ≤ |z|
    · simp [hfg_supp z hz]
    · push Not at hz
      have htri : |y| ≤ |z| + |y - z| := by
        have := abs_add_le z (y - z); simpa [add_sub_cancel] using this
      simp [hgsupp (y - z) (by linarith)]
  -- Define the Λ-periodization Q(y) = ∑' m : ℤ, h (y + m * Λ)
  let Q : ℝ → ℝ := fun y => ∑' m : ℤ, h (y + (m : ℝ) * Λ)
  -- For any bounded interval (y₀ - Λ, y₀ + Λ), only finitely many m contribute
  have hQ_local_fin : ∀ y₀ : ℝ, ∃ N : ℕ, ∀ y, |y - y₀| < Λ →
      ∀ m : ℤ, m ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) → h (y + (m : ℝ) * Λ) = 0 := by
    intro y₀
    obtain ⟨N, hN⟩ := exists_nat_gt ((|y₀| + 5 * Λ / 2) / Λ)
    refine ⟨N, fun y hy m hm => ?_⟩
    apply hh_supp
    have hm_abs : (N : ℝ) < |(m : ℝ)| := by
      have hm' : ¬ (-(N : ℤ) ≤ m ∧ m ≤ (N : ℤ)) := by simpa [Finset.mem_Icc] using hm
      have hltZ : (N : ℤ) < |m| := by
        rcases lt_or_ge m 0 with hm0 | hm0
        · rw [abs_of_neg hm0]; omega
        · rw [abs_of_nonneg hm0]; omega
      exact_mod_cast hltZ
    have h1 : |y₀| + 5 * Λ / 2 < |(m : ℝ)| * Λ := by
      have := (div_lt_iff₀ hΛ).mp hN
      nlinarith
    have hy_le : |y| ≤ |y₀| + Λ := by
      have := abs_add_le (y - y₀) y₀; rw [sub_add_cancel] at this; linarith
    have htri : |(m : ℝ) * Λ| ≤ |y + (m : ℝ) * Λ| + |y| := by
      have := abs_add_le (y + (m : ℝ) * Λ) (-y)
      simpa [abs_neg, add_neg_cancel_left] using this
    rw [abs_mul, abs_of_pos hΛ] at htri
    linarith
  have hQ_eq_fin : ∀ y₀ : ℝ, ∃ N : ℕ, ∀ y, |y - y₀| < Λ →
      Q y = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), h (y + (m : ℝ) * Λ) := by
    intro y₀
    obtain ⟨N, hN⟩ := hQ_local_fin y₀
    refine ⟨N, fun y hy => ?_⟩
    exact tsum_eq_sum (fun m hm => hN y hy m hm)
  -- Q is continuous on ℝ
  have hQ_cont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro y₀
    obtain ⟨N, hN⟩ := hQ_eq_fin y₀
    have hfin_cont : ∀ s : Finset ℤ, Continuous (fun y => ∑ m ∈ s, h (y + (m : ℝ) * Λ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        have heq : (fun y => ∑ m ∈ Finset.cons a s ha, h (y + (m : ℝ) * Λ)) =
            (fun y => h (y + (a : ℝ) * Λ) + ∑ m ∈ s, h (y + (m : ℝ) * Λ)) := by
          ext y; exact Finset.sum_cons ha
        rw [heq]
        exact (hh_cont.comp (continuous_id.add continuous_const)).add ih
    refine (hfin_cont (Finset.Icc (-(N : ℤ)) (N : ℤ))).continuousAt.congr ?_
    filter_upwards [Metric.ball_mem_nhds y₀ hΛ] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    exact (hN y hy).symm
  -- Q is Λ-periodic
  have hQ_per : Function.Periodic Q Λ := by
    intro y
    unfold Q
    have hshift : (fun m : ℤ => h (y + Λ + (m : ℝ) * Λ)) =
        (fun m : ℤ => h (y + ((m + 1 : ℤ) : ℝ) * Λ)) := by
      ext m; push_cast; ring_nf
    rw [hshift]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun m : ℤ => h (y + (m : ℝ) * Λ))
  -- h y ≤ Q y for all y
  have hh_le_Q : ∀ y, h y ≤ Q y := by
    intro y
    obtain ⟨N, hN⟩ := hQ_eq_fin y
    rw [hN y (by simpa using hΛ)]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp [Finset.mem_Icc]
    have hle := Finset.single_le_sum (f := fun m : ℤ => h (y + (m : ℝ) * Λ))
      (fun m _ => hh_nn _) h0mem
    simpa using hle
  -- On [-(Λ/2), -(Λ/2) + Λ], Q reduces to the 5-term sum m ∈ {-2, -1, 0, 1, 2}
  have hQ_five : ∀ y ∈ Icc (-(Λ / 2)) (-(Λ / 2) + Λ),
      Q y = h (y - 2 * Λ) + h (y - Λ) + h y + h (y + Λ) + h (y + 2 * Λ) := by
    intro y hy
    have h5 : Q y = ∑ m ∈ Finset.Icc (-2 : ℤ) 2, h (y + (m : ℝ) * Λ) := by
      apply tsum_eq_sum
      intro m hm
      apply hh_supp
      have hm' : m ≤ -3 ∨ 3 ≤ m := by
        simp only [Finset.mem_Icc] at hm; omega
      rcases hm' with hm3 | hm3
      · have hmR : (m : ℝ) ≤ -3 := by exact_mod_cast hm3
        have hlt : y + (m : ℝ) * Λ ≤ -(3 * Λ / 2) := by nlinarith [hy.2]
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        have hgt : 3 * Λ / 2 ≤ y + (m : ℝ) * Λ := by nlinarith [hy.1]
        rw [abs_of_nonneg (by linarith)]; linarith
    rw [h5]
    have hIcc : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide
    rw [hIcc]
    have hsum5 : ∑ m ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), h (y + (m : ℝ) * Λ) =
        h (y + ((-2 : ℤ) : ℝ) * Λ) + h (y + ((-1 : ℤ) : ℝ) * Λ) +
        h (y + ((0 : ℤ) : ℝ) * Λ) + h (y + ((1 : ℤ) : ℝ) * Λ) +
        h (y + ((2 : ℤ) : ℝ) * Λ) := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Int.reduceEq, or_self, not_false_eq_true]
      ring
    rw [hsum5]
    have ha : y + ((-2 : ℤ) : ℝ) * Λ = y - 2 * Λ := by push_cast; ring
    have hb : y + ((-1 : ℤ) : ℝ) * Λ = y - Λ := by push_cast; ring
    have hc : y + ((0 : ℤ) : ℝ) * Λ = y := by push_cast; ring
    have hd : y + ((1 : ℤ) : ℝ) * Λ = y + Λ := by push_cast; ring
    have he : y + ((2 : ℤ) : ℝ) * Λ = y + 2 * Λ := by push_cast; ring
    rw [ha, hb, hc, hd, he]
  -- Lift Q to C(AddCircle Λ, ℂ) using AddCircle.liftIoc_continuous
  have hQ_c_cont : Continuous (fun y : ℝ => (Q y : ℂ)) := Complex.continuous_ofReal.comp hQ_cont
  have hQ_c_eq : ((Q (-(Λ / 2)) : ℂ)) = (Q (-(Λ / 2) + Λ) : ℂ) := by
    rw [hQ_per (-(Λ / 2))]
  let Q_circ : C(AddCircle Λ, ℂ) :=
    ⟨AddCircle.liftIoc Λ (-(Λ / 2)) (fun y => (Q y : ℂ)),
     AddCircle.liftIoc_continuous hQ_c_eq hQ_c_cont.continuousOn⟩
  -- Q_circ (x : AddCircle Λ) = (Q x : ℂ) for every x : ℝ
  have hQ_circ_coe : ∀ y : ℝ, Q_circ (y : AddCircle Λ) = (Q y : ℂ) := by
    intro y
    let z := AddCircle.equivIoc Λ (-(Λ / 2)) (y : AddCircle Λ)
    have hz_coe : ((z : ℝ) : AddCircle Λ) = (y : AddCircle Λ) := AddCircle.coe_equivIoc
    have hdiff : ∃ k : ℤ, (z : ℝ) - y = k • Λ := by
      have hmem : (z : ℝ) - y ∈ AddSubgroup.zmultiples Λ := by
        have hq := QuotientAddGroup.eq.mp hz_coe.symm
        simpa [sub_eq_add_neg, add_comm] using hq
      rcases hmem with ⟨k, hk⟩
      exact ⟨k, hk.symm⟩
    rcases hdiff with ⟨k, hk⟩
    have hQz : Q (z : ℝ) = Q y := by
      have hz_eq : (z : ℝ) = y + (k : ℝ) * Λ := by
        rw [zsmul_eq_mul] at hk; linarith
      rw [hz_eq]
      exact hQ_per.int_mul k y
    change AddCircle.liftIoc Λ (-(Λ / 2)) (fun u => (Q u : ℂ)) (y : AddCircle Λ) = (Q y : ℂ)
    rw [← hz_coe, AddCircle.liftIoc_coe_apply z.2, hQz]
  -- Compute Fourier coefficients of Q_circ
  have hab : -(Λ / 2) < -(Λ / 2) + Λ := by linarith
  have hfcQ : ∀ n : ℤ, fourierCoeff Q_circ n =
      ((Λ⁻¹ * (cosCoeff Λ f n.natAbs * cosCoeff Λ g n.natAbs ^ 2) : ℝ) : ℂ) := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral Q_circ n (-(Λ / 2))]
    have hfull_int : Integrable (fun u : ℝ =>
        fourier (T := Λ) (-n) (u : AddCircle Λ) • (h u : ℂ)) volume := by
      have h1 : Integrable (fun u : ℝ => (h u : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hh_l1
      refine h1.norm.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
      · exact ((fourier (T := Λ) (-n)).continuous.comp (AddCircle.continuous_mk' Λ)).aestronglyMeasurable.smul
          h1.aestronglyMeasurable
      · rw [norm_smul, fourier_coe_apply]
        have hnorm1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-n) * ↑u / ↑Λ)‖ = 1 := by
          have : (2 * ↑Real.pi * Complex.I * ↑(-n) * ↑u / ↑Λ : ℂ) =
              ((2 * Real.pi * ((-n : ℤ) : ℝ) * u / Λ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hnorm1, one_mul]
    have hint : ∫ y in -(Λ / 2)..(-(Λ / 2) + Λ),
          fourier (T := Λ) (-n) (y : AddCircle Λ) • Q_circ (y : AddCircle Λ) =
        ∫ u : ℝ, fourier (T := Λ) (-n) (u : AddCircle Λ) • (h u : ℂ) := by
      have hcongr : ∫ y in -(Λ / 2)..(-(Λ / 2) + Λ),
            fourier (T := Λ) (-n) (y : AddCircle Λ) • Q_circ (y : AddCircle Λ) =
          ∫ y in -(Λ / 2)..(-(Λ / 2) + Λ),
            (fourier (T := Λ) (-n) ((y - 2 * Λ : ℝ) : AddCircle Λ) • (h (y - 2 * Λ) : ℂ) +
             fourier (T := Λ) (-n) ((y - Λ : ℝ) : AddCircle Λ) • (h (y - Λ) : ℂ) +
             fourier (T := Λ) (-n) (y : AddCircle Λ) • (h y : ℂ) +
             fourier (T := Λ) (-n) ((y + Λ : ℝ) : AddCircle Λ) • (h (y + Λ) : ℂ) +
             fourier (T := Λ) (-n) ((y + 2 * Λ : ℝ) : AddCircle Λ) • (h (y + 2 * Λ) : ℂ)) := by
        apply intervalIntegral.integral_congr
        intro y hy
        dsimp only
        rw [uIcc_of_le hab.le] at hy
        rw [hQ_circ_coe y, hQ_five y hy]
        have hper1 : ((y + Λ : ℝ) : AddCircle Λ) = (y : AddCircle Λ) := by
          rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
        have hper_1 : ((y - Λ : ℝ) : AddCircle Λ) = (y : AddCircle Λ) := by
          rw [sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg,
              AddCircle.coe_period, neg_zero, add_zero]
        have hper2 : ((y + 2 * Λ : ℝ) : AddCircle Λ) = (y : AddCircle Λ) := by
          have : y + 2 * Λ = (y + Λ) + Λ := by ring
          rw [this, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero, hper1]
        have hper_2 : ((y - 2 * Λ : ℝ) : AddCircle Λ) = (y : AddCircle Λ) := by
          have : y - 2 * Λ = (y - Λ) - Λ := by ring
          rw [this, sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg,
              AddCircle.coe_period, neg_zero, add_zero, hper_1]
        rw [hper1, hper_1, hper2, hper_2]
        push_cast; simp only [smul_add]
      rw [hcongr]
      have hint_h : ∀ c : ℝ, IntervalIntegrable (fun y : ℝ =>
          fourier (T := Λ) (-n) ((y + c : ℝ) : AddCircle Λ) • (h (y + c) : ℂ))
          volume (-(Λ / 2)) (-(Λ / 2) + Λ) :=
        fun c => (hfull_int.comp_add_right c).intervalIntegrable
      have hi_m2 : IntervalIntegrable (fun y : ℝ =>
          fourier (T := Λ) (-n) ((y - 2 * Λ : ℝ) : AddCircle Λ) • (h (y - 2 * Λ) : ℂ))
          volume (-(Λ / 2)) (-(Λ / 2) + Λ) := by
        simpa only [sub_eq_add_neg] using hint_h (-(2 * Λ))
      have hi_m1 : IntervalIntegrable (fun y : ℝ =>
          fourier (T := Λ) (-n) ((y - Λ : ℝ) : AddCircle Λ) • (h (y - Λ) : ℂ))
          volume (-(Λ / 2)) (-(Λ / 2) + Λ) := by
        simpa only [sub_eq_add_neg] using hint_h (-Λ)
      have hi_0 : IntervalIntegrable (fun y : ℝ =>
          fourier (T := Λ) (-n) (y : AddCircle Λ) • (h y : ℂ))
          volume (-(Λ / 2)) (-(Λ / 2) + Λ) := by
        simpa only [add_zero] using hint_h 0
      rw [intervalIntegral.integral_add (((hi_m2.add hi_m1).add hi_0).add (hint_h Λ)) (hint_h (2 * Λ)),
          intervalIntegral.integral_add ((hi_m2.add hi_m1).add hi_0) (hint_h Λ),
          intervalIntegral.integral_add (hi_m2.add hi_m1) hi_0,
          intervalIntegral.integral_add hi_m2 hi_m1,
          intervalIntegral.integral_comp_sub_right (fun u => fourier (T := Λ) (-n) (u : AddCircle Λ) • (h u : ℂ)) (2 * Λ),
          intervalIntegral.integral_comp_sub_right (fun u => fourier (T := Λ) (-n) (u : AddCircle Λ) • (h u : ℂ)) Λ,
          intervalIntegral.integral_comp_add_right (fun u => fourier (T := Λ) (-n) (u : AddCircle Λ) • (h u : ℂ)) Λ,
          intervalIntegral.integral_comp_add_right (fun u => fourier (T := Λ) (-n) (u : AddCircle Λ) • (h u : ℂ)) (2 * Λ)]
      have he1 : -(Λ / 2) + Λ - 2 * Λ = -(Λ / 2) - Λ := by ring
      have he2 : -(Λ / 2) + Λ - Λ = -(Λ / 2) := by ring
      have he3 : -(Λ / 2) + 2 * Λ = -(Λ / 2) + Λ + Λ := by ring
      rw [he1, he2, he3,
          intervalIntegral.integral_add_adjacent_intervals hfull_int.intervalIntegrable hfull_int.intervalIntegrable,
          intervalIntegral.integral_add_adjacent_intervals hfull_int.intervalIntegrable hfull_int.intervalIntegrable,
          intervalIntegral.integral_add_adjacent_intervals hfull_int.intervalIntegrable hfull_int.intervalIntegrable,
          intervalIntegral.integral_add_adjacent_intervals hfull_int.intervalIntegrable hfull_int.intervalIntegrable,
          intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
      congr 1; ext u
      by_cases hu : u ∈ Ioc (-(Λ / 2) - 2 * Λ) (-(Λ / 2) + Λ + 2 * Λ)
      · simp [hu]
      · have h0 : h u = 0 := by
          apply hh_supp; by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
          exact hu ⟨by linarith, by linarith⟩
        simp [hu, h0]
    rw [hint, one_div, integral_fourier_eq_cosCoeff hh_l1 hh_even n,
        cosCoeff_conv_even hfg_l1 hfg_even hg.2.2.1 hg_sd.1 n.natAbs,
        cosCoeff_conv_even hf.2.2.1 hf_sd.1 hg.2.2.1 hg_sd.1 n.natAbs]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  -- Summability of fourierCoeff Q_circ
  have hsum_coeff : Summable (fourierCoeff Q_circ) := by
    have hsum_nat := lemma5_d_summable hΛ hf hf_sd hfsupp hg hg2 hg_sd hgsupp
    have hsum_Z_real : Summable (fun n : ℤ =>
        Λ⁻¹ * |cosCoeff Λ f n.natAbs * cosCoeff Λ g n.natAbs ^ 2|) := by
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · rw [← summable_nat_add_iff 1]
        have heq1 : (fun k : ℕ => Λ⁻¹ * |cosCoeff Λ f ((k : ℤ) + 1).natAbs *
              cosCoeff Λ g ((k : ℤ) + 1).natAbs ^ 2|) =
            (fun k : ℕ => Λ⁻¹ * |cosCoeff Λ f (k + 1) * cosCoeff Λ g (k + 1) ^ 2|) := by
          ext k
          have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
          rw [hk]
        exact heq1 ▸ hsum_nat.mul_left Λ⁻¹
      · have heq : (fun k : ℕ => Λ⁻¹ * |cosCoeff Λ f (-(k : ℤ)).natAbs *
              cosCoeff Λ g (-(k : ℤ)).natAbs ^ 2|) =
            (fun k : ℕ => Λ⁻¹ * |cosCoeff Λ f k * cosCoeff Λ g k ^ 2|) := by
          ext k; simp
        rw [heq, ← summable_nat_add_iff 1]
        exact hsum_nat.mul_left Λ⁻¹
    refine Summable.of_norm_bounded hsum_Z_real (fun n => ?_)
    rw [hfcQ n, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hΛ)]
  -- Pointwise Fourier series convergence at (x : AddCircle Λ)
  have hhas := has_pointwise_sum_fourier_series_of_summable hsum_coeff (x : AddCircle Λ)
  have hre := (Complex.reCLM.hasSum hhas)
  have hval : Complex.reCLM (Q_circ (x : AddCircle Λ)) = Q x := by
    rw [hQ_circ_coe x]; rfl
  rw [hval] at hre
  -- Simplify each real part term
  have hterm : ∀ n : ℤ, Complex.reCLM (fourierCoeff Q_circ n • fourier n (x : AddCircle Λ)) =
      Λ⁻¹ * (cosCoeff Λ f n.natAbs * cosCoeff Λ g n.natAbs ^ 2 *
        Real.cos (2 * Real.pi * (n.natAbs : ℝ) * x / Λ)) := by
    intro n
    rw [hfcQ n]
    change (((Λ⁻¹ * (cosCoeff Λ f n.natAbs * cosCoeff Λ g n.natAbs ^ 2) : ℝ) : ℂ) *
      fourier (T := Λ) n (x : AddCircle Λ)).re = _
    rw [Complex.re_ofReal_mul, fourier_coe_apply, Complex.exp_re]
    have hre0 : (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑Λ).re = 0 := by
      have : (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑Λ : ℂ) =
          Complex.I * ((2 * Real.pi * (n : ℝ) * x / Λ : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑Λ).im =
        2 * Real.pi * (n : ℝ) * x / Λ := by
      have : (2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑Λ : ℂ) =
          Complex.I * ((2 * Real.pi * (n : ℝ) * x / Λ : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre0, Real.exp_zero, one_mul, him]
    have hcos : Real.cos (2 * Real.pi * (n : ℝ) * x / Λ) =
        Real.cos (2 * Real.pi * (n.natAbs : ℝ) * x / Λ) := by
      rcases le_or_gt 0 n with hn | hn
      · have hcast : (n : ℝ) = (n.natAbs : ℝ) := by
          have : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
          have : ((n.natAbs : ℤ) : ℝ) = (n : ℝ) := by exact_mod_cast this
          simpa using this.symm
        rw [hcast]
      · have hcast : (n : ℝ) = -(n.natAbs : ℝ) := by
          have : n = -(n.natAbs : ℤ) := by omega
          have : (n : ℝ) = ((-(n.natAbs : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
          simpa using this
        rw [hcast]
        have : 2 * Real.pi * -(n.natAbs : ℝ) * x / Λ = -(2 * Real.pi * (n.natAbs : ℝ) * x / Λ) := by ring
        rw [this, Real.cos_neg]
    rw [hcos]; ring
  simp_rw [hterm] at hre
  have hQ_eq := hre.tsum_eq.symm
  have hsplit := tsum_int_natAbs (fun k => Λ⁻¹ * (cosCoeff Λ f k * cosCoeff Λ g k ^ 2 *
      Real.cos (2 * Real.pi * (k : ℝ) * x / Λ))) hre.summable
  rw [hsplit] at hQ_eq
  rw [lemma5_a_zero hf, lemma5_a_zero hg] at hQ_eq
  have h0 : Λ⁻¹ * (1 * 1 ^ 2 * Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) * x / Λ)) = Λ⁻¹ := by
    simp
  rw [h0, tsum_mul_left] at hQ_eq
  have hfinal : Q x = Λ⁻¹ * (1 + 2 * ∑' k : ℕ,
      cosCoeff Λ f (k + 1) * cosCoeff Λ g (k + 1) ^ 2 *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / Λ)) := by
    rw [hQ_eq]; ring
  linarith [hh_le_Q x]

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
