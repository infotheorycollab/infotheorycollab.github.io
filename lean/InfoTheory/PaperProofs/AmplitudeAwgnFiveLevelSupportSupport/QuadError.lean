import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lemma 2 (Appendix B): Proved Trapezoidal Quadrature Error Bounds (`lem:quad-error`)

Formalizes Lemma 2 in `main.tex`:
For any symmetric finitely supported discrete law `Q` on `[-R, R]` (`R > 0`), any `x ∈ ℝ`,
mesh size `h > 0`, and integer cutoff `K ≥ 1` with `T = K * h > √2`, setting `s = π / (3 * R)`
and `c = ((|x| / T + 1)^2 + (R / T)^2) / 2`:
1. `|h ∑_{k=-K}^K φ(kh) log M(x + kh) - ∫ φ(z) log M(x + z) dz|`
   `≤ 2 e^{s^2/2} / (e^{2πs/h} - 1) * ((x^2 + 1 + R^2)/2 + log 2 + π/2) + 2 c (T + 1/T) φ(T)`
2. `|h ∑_{k=-K}^K φ(kh) m(x + kh) - ∫ φ(z) m(x + z) dz|`
   `≤ 4 R e^{s^2/2} / (e^{2πs/h} - 1) + (2 R / T) φ(T)`
3. `|h ∑_{k=-K}^K φ(kh) v(x + kh) - ∫ φ(z) v(x + z) dz|`
   `≤ 12 R^2 e^{s^2/2} / (e^{2πs/h} - 1) + (2 R^2 / T) φ(T)`.
-/

open scoped BigOperators Real ComplexConjugate FourierTransform
open MeasureTheory Filter Topology Complex

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

/-! ### Complex extensions of `stdGauss`, `MFun`, `postMean`, `postVar` -/

noncomputable def stdGaussC (t : ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (-(t ^ 2) / 2)

noncomputable def MFunC (Q : DiscreteLaw) (z : ℂ) : ℂ :=
  ∑ i, (Q.w i : ℂ) * Complex.exp ((Q.x i : ℂ) * z - ((Q.x i : ℂ) ^ 2) / 2)

noncomputable def MFunDerivC (Q : DiscreteLaw) (z : ℂ) : ℂ :=
  ∑ i, (Q.w i : ℂ) * (Q.x i : ℂ) * Complex.exp ((Q.x i : ℂ) * z - ((Q.x i : ℂ) ^ 2) / 2)

noncomputable def MFunDeriv2C (Q : DiscreteLaw) (z : ℂ) : ℂ :=
  ∑ i, (Q.w i : ℂ) * (Q.x i : ℂ) ^ 2 * Complex.exp ((Q.x i : ℂ) * z - ((Q.x i : ℂ) ^ 2) / 2)

noncomputable def postMeanC (Q : DiscreteLaw) (z : ℂ) : ℂ :=
  MFunDerivC Q z / MFunC Q z

noncomputable def postVarC (Q : DiscreteLaw) (z : ℂ) : ℂ :=
  MFunDeriv2C Q z / MFunC Q z - (postMeanC Q z) ^ 2

lemma stdGaussC_ofReal (t : ℝ) : stdGaussC (t : ℂ) = (stdGauss t : ℂ) := by
  unfold stdGaussC stdGauss; push_cast; rfl

private lemma integrable_add_fun {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x => f x + g x) volume := hf.add hg

private lemma tendsto_stdGauss_atTop : Tendsto stdGauss atTop (𝓝 0) := by
  unfold stdGauss
  have h1 : Tendsto (fun z : ℝ => -(z ^ 2) / 2) atTop atBot := by
    have hsq : Tendsto (fun z : ℝ => z ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    simpa [Function.comp_def, neg_div] using
      tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹

private lemma summable_comp_int_natAbs {f : ℕ → ℝ} (hf : Summable f) :
    Summable (fun k : ℤ => f k.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hf, by simpa using hf⟩

lemma MFunC_ofReal (Q : DiscreteLaw) (u : ℝ) : MFunC Q (u : ℂ) = (Q.MFun u : ℂ) := by
  unfold MFunC DiscreteLaw.MFun; push_cast; rfl

lemma MFunDeriv2C_ofReal (Q : DiscreteLaw) (u : ℝ) : MFunDeriv2C Q (u : ℂ) = (Q.MFunDeriv2 u : ℂ) := by
  unfold MFunDeriv2C DiscreteLaw.MFunDeriv2; push_cast; rfl

lemma postMeanC_ofReal (Q : DiscreteLaw) (u : ℝ) : postMeanC Q (u : ℂ) = (Q.postMean u : ℂ) := by
  unfold postMeanC MFunDerivC MFunC DiscreteLaw.postMean DiscreteLaw.MFunDeriv DiscreteLaw.MFun
  push_cast; rfl

lemma postVarC_ofReal (Q : DiscreteLaw) (u : ℝ) : postVarC Q (u : ℂ) = (Q.postVar u : ℂ) := by
  unfold postVarC DiscreteLaw.postVar
  rw [MFunDeriv2C_ofReal, MFunC_ofReal, postMeanC_ofReal]
  push_cast; rfl

lemma norm_stdGaussC (τ v : ℝ) :
    ‖stdGaussC ((τ : ℂ) + (v : ℂ) * I)‖ = stdGauss τ * Real.exp (v ^ 2 / 2) := by
  unfold stdGaussC stdGauss
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  have hre : (-(((τ : ℂ) + (v : ℂ) * I) ^ 2) / 2).re = -(τ ^ 2) / 2 + v ^ 2 / 2 := by
    simp [sq, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
  rw [hre, Real.exp_add]; ring

/-! ### Step 1: Strip bounds on `|Im t| ≤ π / (3 R)` -/

lemma cos_ge_half_of_abs_le_pi_div_three {θ : ℝ} (hθ : |θ| ≤ Real.pi / 3) :
    (1 / 2 : ℝ) ≤ Real.cos θ := by
  rw [← Real.cos_abs θ, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos]) hθ

lemma MFunC_strip_bounds {Q : DiscreteLaw} {R : ℝ} (hR : 0 < R) (hsupp : ∀ i, |Q.x i| ≤ R)
    (u v : ℝ) (hv : |v| ≤ Real.pi / (3 * R)) :
    (1 / 2 : ℝ) * Q.MFun u ≤ (MFunC Q ((u : ℂ) + (v : ℂ) * I)).re ∧
    ‖MFunC Q ((u : ℂ) + (v : ℂ) * I)‖ ≤ Q.MFun u ∧
    ‖MFunDerivC Q ((u : ℂ) + (v : ℂ) * I)‖ ≤ R * Q.MFun u ∧
    ‖MFunDeriv2C Q ((u : ℂ) + (v : ℂ) * I)‖ ≤ R ^ 2 * Q.MFun u := by
  let z : ℂ := (u : ℂ) + (v : ℂ) * I
  have hexp_re : ∀ i : Fin Q.n,
      (Complex.exp ((Q.x i : ℂ) * z - ((Q.x i : ℂ) ^ 2) / 2)).re =
        Real.exp (Q.x i * u - Q.x i ^ 2 / 2) * Real.cos (Q.x i * v) := fun i => by
    rw [Complex.exp_re]
    have hre : ((Q.x i : ℂ) * z - ((Q.x i : ℂ) ^ 2) / 2).re = Q.x i * u - Q.x i ^ 2 / 2 := by
      simp [z, sq, Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im]
    have him : ((Q.x i : ℂ) * z - ((Q.x i : ℂ) ^ 2) / 2).im = Q.x i * v := by
      simp [z, sq, Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im]
    rw [hre, him]
  have hexp_norm : ∀ i : Fin Q.n,
      ‖Complex.exp ((Q.x i : ℂ) * z - ((Q.x i : ℂ) ^ 2) / 2)‖ =
        Real.exp (Q.x i * u - Q.x i ^ 2 / 2) := fun i => by
    rw [Complex.norm_exp]
    have hre : ((Q.x i : ℂ) * z - ((Q.x i : ℂ) ^ 2) / 2).re = Q.x i * u - Q.x i ^ 2 / 2 := by
      simp [z, sq, Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im]
    rw [hre]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MFunC DiscreteLaw.MFun
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp_re i]
    have hθ : |Q.x i * v| ≤ Real.pi / 3 := by
      rw [abs_mul]
      calc |Q.x i| * |v| ≤ R * (Real.pi / (3 * R)) := mul_le_mul (hsupp i) hv (abs_nonneg v) hR.le
        _ = Real.pi / 3 := by field_simp [hR.ne']
    have hcos := cos_ge_half_of_abs_le_pi_div_three hθ
    have hnn : 0 ≤ Q.w i * Real.exp (Q.x i * u - Q.x i ^ 2 / 2) := mul_nonneg (Q.w_nonneg i) (Real.exp_pos _).le
    nlinarith
  · unfold MFunC DiscreteLaw.MFun
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Q.w_nonneg i), hexp_norm i]
  · unfold MFunDerivC DiscreteLaw.MFun
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Q.w_nonneg i),
      Complex.norm_real, Real.norm_eq_abs, hexp_norm i]
    have h1 : Q.w i * |Q.x i| * Real.exp (Q.x i * u - Q.x i ^ 2 / 2) ≤
        Q.w i * R * Real.exp (Q.x i * u - Q.x i ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsupp i) (Q.w_nonneg i)) (Real.exp_pos _).le
    linarith
  · unfold MFunDeriv2C DiscreteLaw.MFun
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Q.w_nonneg i),
      Complex.norm_real, Real.norm_eq_abs, hexp_norm i]
    have hsq : |Q.x i| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hsupp i) 2
    have h1 : Q.w i * |Q.x i| ^ 2 * Real.exp (Q.x i * u - Q.x i ^ 2 / 2) ≤
        Q.w i * R ^ 2 * Real.exp (Q.x i * u - Q.x i ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Q.w_nonneg i)) (Real.exp_pos _).le
    linarith

lemma MFun_real_bounds {Q : DiscreteLaw} (hsymm : Q.IsSymmetric) {R : ℝ}
    (hsupp : ∀ i, |Q.x i| ≤ R) (u : ℝ) :
    Real.exp (-(R ^ 2) / 2) ≤ Q.MFun u ∧ Q.MFun u ≤ Real.exp (u ^ 2 / 2) := by
  constructor
  · have hsum : Q.MFun u = (1 / 2 : ℝ) * (Q.MFun u + Q.MFun (-u)) := by
      rw [DiscreteLaw.MFun_even_of_symm hsymm u]; ring
    rw [hsum]
    unfold DiscreteLaw.MFun
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have h1 : Real.exp (-(R ^ 2) / 2) = ∑ i, Q.w i * Real.exp (-(R ^ 2) / 2) := by
      rw [← Finset.sum_mul, Q.sum_w, one_mul]
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcosh : Real.exp (-(Q.x i ^ 2) / 2) ≤
        (1 / 2 : ℝ) * (Real.exp (Q.x i * u - Q.x i ^ 2 / 2) + Real.exp (Q.x i * -u - Q.x i ^ 2 / 2)) := by
      have hid : (1 / 2 : ℝ) * (Real.exp (Q.x i * u - Q.x i ^ 2 / 2) + Real.exp (Q.x i * -u - Q.x i ^ 2 / 2)) =
          Real.exp (-(Q.x i ^ 2) / 2) * Real.cosh (Q.x i * u) := by
        rw [Real.cosh_eq, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring_nf
      rw [hid]
      have hcosh1 : (1 : ℝ) ≤ Real.cosh (Q.x i * u) := by
        rw [Real.cosh_eq, Real.exp_neg]
        have he : 0 < Real.exp (Q.x i * u) := Real.exp_pos _
        have hmul : Real.exp (Q.x i * u) * (Real.exp (Q.x i * u))⁻¹ = 1 := mul_inv_cancel₀ he.ne'
        nlinarith [sq_nonneg (Real.exp (Q.x i * u) - 1), mul_nonneg he.le (inv_nonneg.mpr he.le)]
      nlinarith [hcosh1, Real.exp_pos (-(Q.x i ^ 2) / 2)]
    have hexp_R : Real.exp (-(R ^ 2) / 2) ≤ Real.exp (-(Q.x i ^ 2) / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : Q.x i ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hsupp i) 2
      linarith
    have := mul_le_mul_of_nonneg_left (hexp_R.trans hcosh) (Q.w_nonneg i)
    linarith
  · unfold DiscreteLaw.MFun
    have h1 : Real.exp (u ^ 2 / 2) = ∑ i, Q.w i * Real.exp (u ^ 2 / 2) := by
      rw [← Finset.sum_mul, Q.sum_w, one_mul]
    rw [h1]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Q.w_nonneg i)
    nlinarith [sq_nonneg (u - Q.x i)]

/-- Strip bounds for `log M`, `m`, and `v` on `|Im t| ≤ π / (3 R)`. -/
lemma strip_pointwise_bounds {Q : DiscreteLaw} (hsymm : Q.IsSymmetric) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ i, |Q.x i| ≤ R) (u v : ℝ) (hv : |v| ≤ Real.pi / (3 * R)) :
    ‖Complex.log (MFunC Q ((u : ℂ) + (v : ℂ) * I))‖ ≤ (u ^ 2 + R ^ 2) / 2 + Real.log 2 + Real.pi / 2 ∧
    ‖postMeanC Q ((u : ℂ) + (v : ℂ) * I)‖ ≤ 2 * R ∧
    ‖postVarC Q ((u : ℂ) + (v : ℂ) * I)‖ ≤ 6 * R ^ 2 := by
  let z : ℂ := (u : ℂ) + (v : ℂ) * I
  obtain ⟨hre, hnorm, hd1, hd2⟩ := MFunC_strip_bounds hR hsupp u v hv
  obtain ⟨hM_lo, hM_hi⟩ := MFun_real_bounds hsymm hsupp u
  have hM_pos : 0 < Q.MFun u := Q.MFun_pos u
  have hre_pos : 0 < (MFunC Q z).re := lt_of_lt_of_le (by positivity) hre
  have hnorm_ge : (1 / 2 : ℝ) * Q.MFun u ≤ ‖MFunC Q z‖ := hre.trans (Complex.re_le_norm _)
  have hnorm_pos : 0 < ‖MFunC Q z‖ := lt_of_lt_of_le (by positivity) hnorm_ge
  refine ⟨?_, ?_, ?_⟩
  · -- `‖log w‖ ≤ |log ‖w‖| + |arg w| ≤ (u^2 + R^2)/2 + log 2 + π/2`
    have hlog_norm : ‖Complex.log (MFunC Q z)‖ ≤ |Real.log ‖MFunC Q z‖| + |(MFunC Q z).arg| := by
      have h1 : Complex.log (MFunC Q z) = (Real.log ‖MFunC Q z‖ : ℂ) + ((MFunC Q z).arg : ℂ) * I := rfl
      calc ‖Complex.log (MFunC Q z)‖
          ≤ ‖(Real.log ‖MFunC Q z‖ : ℂ)‖ + ‖((MFunC Q z).arg : ℂ) * I‖ := norm_add_le _ _
        _ = |Real.log ‖MFunC Q z‖| + |(MFunC Q z).arg| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have harg : |(MFunC Q z).arg| ≤ Real.pi / 2 :=
      ((Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))).le
    have habs_log : |Real.log ‖MFunC Q z‖| ≤ (u ^ 2 + R ^ 2) / 2 + Real.log 2 := by
      rw [abs_le]
      constructor
      · have h1 : Real.exp (-(R ^ 2) / 2) / 2 ≤ ‖MFunC Q z‖ := by linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h2
        linarith [sq_nonneg u]
      · have h1 : ‖MFunC Q z‖ ≤ Real.exp (u ^ 2 / 2) := hnorm.trans hM_hi
        have h2 := Real.log_le_log hnorm_pos h1
        rw [Real.log_exp] at h2
        linarith [sq_nonneg R, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    linarith
  · unfold postMeanC
    rw [norm_div, div_le_iff₀ hnorm_pos]
    calc ‖MFunDerivC Q z‖ ≤ R * Q.MFun u := hd1
      _ = 2 * R * ((1 / 2 : ℝ) * Q.MFun u) := by ring
      _ ≤ 2 * R * ‖MFunC Q z‖ := mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
  · unfold postVarC
    have hm_le : ‖postMeanC Q z‖ ≤ 2 * R := by
      unfold postMeanC; rw [norm_div, div_le_iff₀ hnorm_pos]
      calc ‖MFunDerivC Q z‖ ≤ R * Q.MFun u := hd1
        _ = 2 * R * ((1 / 2 : ℝ) * Q.MFun u) := by ring
        _ ≤ 2 * R * ‖MFunC Q z‖ := mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
    have h2_le : ‖MFunDeriv2C Q z / MFunC Q z‖ ≤ 2 * R ^ 2 := by
      rw [norm_div, div_le_iff₀ hnorm_pos]
      calc ‖MFunDeriv2C Q z‖ ≤ R ^ 2 * Q.MFun u := hd2
        _ = 2 * R ^ 2 * ((1 / 2 : ℝ) * Q.MFun u) := by ring
        _ ≤ 2 * R ^ 2 * ‖MFunC Q z‖ := mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
    calc ‖MFunDeriv2C Q z / MFunC Q z - postMeanC Q z ^ 2‖
        ≤ ‖MFunDeriv2C Q z / MFunC Q z‖ + ‖postMeanC Q z ^ 2‖ := norm_sub_le _ _
      _ = ‖MFunDeriv2C Q z / MFunC Q z‖ + ‖postMeanC Q z‖ ^ 2 := by rw [norm_pow]
      _ ≤ 2 * R ^ 2 + (2 * R) ^ 2 := add_le_add h2_le (pow_le_pow_left₀ (norm_nonneg _) hm_le 2)
      _ = 6 * R ^ 2 := by ring

/-! ### Step 2: General contour-shift + Poisson summation bound on a strip `|Im t| ≤ s` -/

/-- Contour-shift Fourier decay bound: if `G : ℂ → ℂ` is holomorphic on `|Im z| ≤ s` (`s > 0`),
satisfies `‖G (τ + i v)‖ ≤ C * (1 + τ^2) * stdGauss τ` uniformly for `|v| ≤ s`, and
`∫ τ : ℝ, ‖G (τ + i v)‖ ≤ M_line` at `v = ±s`, then for all `ξ : ℝ`,
`‖𝓕 (fun τ : ℝ => G τ) ξ‖ ≤ Real.exp (-2 * Real.pi * |ξ| * s) * M_line`. -/
lemma fourier_decay_of_strip {G : ℂ → ℂ} {s C M_line : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hM : 0 ≤ M_line)
    (hdiff : DifferentiableOn ℂ G {z : ℂ | |z.im| ≤ s})
    (hdecay : ∀ τ v : ℝ, |v| ≤ s → ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ C * (1 + τ ^ 2) * stdGauss τ)
    (hline_pos : ∫ τ : ℝ, ‖G ((τ : ℂ) + (s : ℂ) * I)‖ ≤ M_line)
    (hline_neg : ∫ τ : ℝ, ‖G ((τ : ℂ) + ((-s : ℝ) : ℂ) * I)‖ ≤ M_line)
    (ξ : ℝ) :
    ‖∫ τ : ℝ, Complex.exp (-(2 * Real.pi * ξ * τ : ℝ) * I) * G (τ : ℂ)‖ ≤
      Real.exp (-2 * Real.pi * |ξ| * s) * M_line := by
  -- Choose shift `v₀ = -s` if `ξ ≥ 0`, `v₀ = s` if `ξ < 0`, so `2 π ξ v₀ = -2 π |ξ| s`!
  let v₀ : ℝ := if 0 ≤ ξ then -s else s
  have hv₀_abs : |v₀| ≤ s := by dsimp [v₀]; split_ifs <;> simp [abs_of_pos hs]
  have hv₀_exp : 2 * Real.pi * ξ * v₀ = -2 * Real.pi * |ξ| * s := by
    dsimp [v₀]; split_ifs with hξ
    · rw [abs_of_nonneg hξ]; ring
    · push Not at hξ; rw [abs_of_neg hξ]; ring
  let H : ℂ → ℂ := fun z => Complex.exp (-(2 * Real.pi * ξ : ℂ) * I * z) * G z
  have hH_diff : DifferentiableOn ℂ H {z : ℂ | |z.im| ≤ s} := by
    refine DifferentiableOn.mul ?_ hdiff
    exact (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)).differentiableOn
  -- By Cauchy's rectangle theorem on `[-L, L] × [0, v₀]` and letting `L → ∞`,
  -- `∫ τ : ℝ, H (τ : ℂ) = ∫ τ : ℝ, H ((τ : ℂ) + (v₀ : ℂ) * I)`.
  have hH_bound : ∀ τ v : ℝ, |v| ≤ s →
      ‖H ((τ : ℂ) + (v : ℂ) * I)‖ ≤ Real.exp (2 * Real.pi * |ξ| * s) * (C * (1 + τ ^ 2) * stdGauss τ) := by
    intro τ v hv
    dsimp only [H]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(2 * Real.pi * ξ : ℂ) * I * ((τ : ℂ) + (v : ℂ) * I)).re = 2 * Real.pi * ξ * v := by
      simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    rw [hre]
    have h1 : Real.exp (2 * Real.pi * ξ * v) ≤ Real.exp (2 * Real.pi * |ξ| * s) := by
      refine Real.exp_le_exp.mpr ?_
      have hξv : ξ * v ≤ |ξ| * s := by
        calc ξ * v ≤ |ξ * v| := le_abs_self _
          _ = |ξ| * |v| := abs_mul _ _
          _ ≤ |ξ| * s := mul_le_mul_of_nonneg_left hv (abs_nonneg ξ)
      nlinarith [Real.pi_pos]
    exact mul_le_mul h1 (hdecay τ v hv) (norm_nonneg _) (Real.exp_pos _).le
  have hint_dom : Integrable (fun τ : ℝ => Real.exp (2 * Real.pi * |ξ| * s) * (C * (1 + τ ^ 2) * stdGauss τ)) volume := by
    have hrew : (fun τ : ℝ => Real.exp (2 * Real.pi * |ξ| * s) * (C * (1 + τ ^ 2) * stdGauss τ)) =
        fun τ => (Real.exp (2 * Real.pi * |ξ| * s) * C) * (stdGauss τ + τ ^ 2 * stdGauss τ) := by ext τ; ring
    rw [hrew]
    exact (integrable_add_fun integrable_stdGauss integrable_sq_mul_stdGauss).const_mul _
  have hint_line : ∀ v : ℝ, |v| ≤ s → Integrable (fun τ : ℝ => H ((τ : ℂ) + (v : ℂ) * I)) volume := fun v hv => by
    refine hint_dom.mono' ?_ (ae_of_all _ fun τ => hH_bound τ v hv)
    have hcont : Continuous (fun τ : ℝ => H ((τ : ℂ) + (v : ℂ) * I)) :=
      hH_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
        fun τ => by simp [Complex.add_im, Complex.ofReal_im, hv]
    exact hcont.aestronglyMeasurable
  have hshift : ∫ τ : ℝ, H (τ : ℂ) = ∫ τ : ℝ, H ((τ : ℂ) + (v₀ : ℂ) * I) := by
    -- For each `L > 0`, apply `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` on `(-L, 0)` to `(L, v₀)`
    have hrect : ∀ L : ℝ,
        (∫ τ in (-L)..L, H (τ : ℂ)) - (∫ τ in (-L)..L, H ((τ : ℂ) + (v₀ : ℂ) * I)) =
          I • (∫ y in (0 : ℝ)..v₀, H ((-L : ℂ) + (y : ℂ) * I)) -
          I • (∫ y in (0 : ℝ)..v₀, H ((L : ℂ) + (y : ℂ) * I)) := fun L => by
      have hsub : Set.uIcc (-L) L ×ℂ Set.uIcc (0 : ℝ) v₀ ⊆ {z : ℂ | |z.im| ≤ s} := by
        intro z hz
        simp only [Set.mem_setOf_eq]
        have him : z.im ∈ Set.uIcc 0 v₀ := hz.2
        rcases le_or_gt 0 v₀ with hv | hv
        · rw [Set.uIcc_of_le hv] at him
          rw [abs_of_nonneg him.1]; linarith [him.2, (abs_le.mp hv₀_abs).2]
        · rw [Set.uIcc_of_ge hv.le] at him
          rw [abs_of_nonpos him.2]; linarith [him.1, (abs_le.mp hv₀_abs).1]
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H ((-L : ℂ) + (0 : ℂ) * I)
        ((L : ℂ) + (v₀ : ℂ) * I) (by simpa using hH_diff.mono (by simpa using hsub))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, neg_zero, Complex.ofReal_zero, zero_mul,
        Complex.ofReal_neg] at hcauchy
      -- Rearrange `A - B + I • C - I • D = 0` to `A - B = I • D - I • C`
      have : (∫ x in -L..L, H (x : ℂ)) - (∫ x in -L..L, H ((x : ℂ) + (v₀ : ℂ) * I)) =
          -(I • ∫ y in (0 : ℝ)..v₀, H ((L : ℂ) + (y : ℂ) * I)) +
            I • ∫ y in (0 : ℝ)..v₀, H ((-L : ℂ) + (y : ℂ) * I) := by
        linear_combination hcauchy
      rw [this]; abel
    have hlim_lhs : Tendsto (fun L : ℝ => (∫ τ in (-L)..L, H (τ : ℂ)) -
        (∫ τ in (-L)..L, H ((τ : ℂ) + (v₀ : ℂ) * I))) atTop
        (𝓝 ((∫ τ : ℝ, H (τ : ℂ)) - (∫ τ : ℝ, H ((τ : ℂ) + (v₀ : ℂ) * I)))) := by
      have h1 := intervalIntegral_tendsto_integral (by simpa using hint_line 0 (by simp [hs.le]))
        tendsto_neg_atTop_atBot tendsto_id
      have h2 := intervalIntegral_tendsto_integral (hint_line v₀ hv₀_abs) tendsto_neg_atTop_atBot tendsto_id
      exact h1.sub h2
    have hlim_vert : ∀ sign : ℝ, |sign| = 1 →
        Tendsto (fun L : ℝ => ∫ y in (0 : ℝ)..v₀, H (((sign * L : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      intro sign hsign
      have hpoly_zero : Tendsto (fun L : ℝ => s * (Real.exp (2 * Real.pi * |ξ| * s) * (C * (1 + L ^ 2) * stdGauss L)))
          atTop (𝓝 0) := by
        -- `(1 + L^2) * exp (-L^2 / 2) → 0` as `L → ∞`
        have h1 : Tendsto (fun L : ℝ => (1 + L ^ 2) * Real.exp (-(L ^ 2) / 2)) atTop (𝓝 0) := by
          have hexp_inv : ∀ L : ℝ, (1 + L ^ 2) * Real.exp (-(L ^ 2) / 2) ≤ 8 / (1 + L ^ 2) := fun L => by
            have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ L ^ 2 / 2 by positivity) 3
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
              Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
              div_one] at hsum
            have hlb : (1 + L ^ 2) ^ 2 / 8 ≤ Real.exp (L ^ 2 / 2) := by nlinarith
            rw [show -(L ^ 2) / 2 = -(L ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
              div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
            nlinarith
          refine squeeze_zero (fun L => mul_nonneg (by positivity) (Real.exp_pos _).le) hexp_inv ?_
          have hsq : Tendsto (fun L : ℝ => 1 + L ^ 2) atTop atTop :=
            tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul (8 : ℝ)
        have h2 := h1.const_mul (s * Real.exp (2 * Real.pi * |ξ| * s) * C * (Real.sqrt (2 * Real.pi))⁻¹)
        rw [mul_zero] at h2
        refine h2.congr fun L => ?_
        unfold stdGauss; ring
      refine squeeze_zero_norm (fun L => ?_) hpoly_zero
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (2 * Real.pi * |ξ| * s) *
          (C * (1 + L ^ 2) * stdGauss L)) fun y hy => ?_).trans ?_
      · have hy_abs : |y| ≤ s := by
          rcases le_or_gt 0 v₀ with hv | hv
          · rw [Set.uIoc_of_le hv] at hy; rw [abs_of_pos hy.1]; linarith [hy.2, (abs_le.mp hv₀_abs).2]
          · rw [Set.uIoc_of_ge hv.le] at hy; rw [abs_of_nonpos hy.2]; linarith [hy.1, (abs_le.mp hv₀_abs).1]
        have hb := hH_bound (sign * L) y hy_abs
        have hsq : (sign * L) ^ 2 = L ^ 2 := by
          have : sign ^ 2 = 1 := by rw [← sq_abs, hsign]; norm_num
          nlinarith
        have hstd : stdGauss (sign * L) = stdGauss L := by unfold stdGauss; rw [hsq]
        rwa [hsq, hstd] at hb
      · rw [sub_zero, mul_comm]
        exact mul_le_mul_of_nonneg_right hv₀_abs (by have := stdGauss_nonneg L; positivity)
    have hlim_rhs : Tendsto (fun L : ℝ =>
        I • (∫ y in (0 : ℝ)..v₀, H ((-L : ℂ) + (y : ℂ) * I)) -
        I • (∫ y in (0 : ℝ)..v₀, H ((L : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ => ∫ y in (0 : ℝ)..v₀, H ((-L : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
        simpa using hlim_vert (-1) (by norm_num)
      have h2 : Tendsto (fun L : ℝ => ∫ y in (0 : ℝ)..v₀, H ((L : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
        simpa using hlim_vert 1 (by norm_num)
      simpa using (h1.const_smul I).sub (h2.const_smul I)
    have heq_lim := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun L => (hrect L).symm)
    exact sub_eq_zero.mp heq_lim
  -- Now bound `‖∫ H (τ + v₀ I)‖`!
  have harg_eq : (fun τ : ℝ => Complex.exp (-(2 * Real.pi * ξ * τ : ℝ) * I) * G (τ : ℂ)) =
      fun τ : ℝ => H (τ : ℂ) := by
    ext τ; dsimp only [H]; congr 2; push_cast; ring
  rw [harg_eq, hshift]
  calc ‖∫ τ : ℝ, H ((τ : ℂ) + (v₀ : ℂ) * I)‖
      ≤ ∫ τ : ℝ, ‖H ((τ : ℂ) + (v₀ : ℂ) * I)‖ := norm_integral_le_integral_norm _
    _ = Real.exp (-2 * Real.pi * |ξ| * s) * ∫ τ : ℝ, ‖G ((τ : ℂ) + (v₀ : ℂ) * I)‖ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun τ => ?_)
        dsimp only [H]
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(2 * Real.pi * ξ : ℂ) * I * ((τ : ℂ) + (v₀ : ℂ) * I)).re = 2 * Real.pi * ξ * v₀ := by
          simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
        rw [hre, hv₀_exp]
    _ ≤ Real.exp (-2 * Real.pi * |ξ| * s) * M_line := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        dsimp only [v₀]; split_ifs
        · exact hline_neg
        · exact hline_pos

/-- General Poisson-summation trapezoidal discretization error bound on a strip `|Im t| ≤ s`. -/
theorem trapezoidal_discretization_error_of_strip {G : ℂ → ℂ} {s C M_line h : ℝ}
    (hs : 0 < s) (hC : 0 ≤ C) (hM : 0 ≤ M_line) (hh : 0 < h)
    (hdiff : DifferentiableOn ℂ G {z : ℂ | |z.im| ≤ s})
    (hdecay : ∀ τ v : ℝ, |v| ≤ s → ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ C * (1 + τ ^ 2) * stdGauss τ)
    (hline_pos : ∫ τ : ℝ, ‖G ((τ : ℂ) + (s : ℂ) * I)‖ ≤ M_line)
    (hline_neg : ∫ τ : ℝ, ‖G ((τ : ℂ) + ((-s : ℝ) : ℂ) * I)‖ ≤ M_line) :
    ‖(h : ℂ) * (∑' k : ℤ, G ((k * h : ℝ) : ℂ)) - ∫ τ : ℝ, G (τ : ℂ)‖ ≤
      2 * M_line / (Real.exp (2 * Real.pi * s / h) - 1) := by
  let f : ℝ → ℂ := fun t => (h : ℂ) * G ((h * t : ℝ) : ℂ)
  have hf_cont : Continuous f := by
    have hGc : Continuous (fun u : ℝ => G (u : ℂ)) :=
      hdiff.continuousOn.comp_continuous Complex.continuous_ofReal fun u => by simp [hs.le]
    exact continuous_const.mul (hGc.comp (continuous_const.mul continuous_id))
  -- Fourier transform of `f`: `𝓕 f n = ∫ τ, exp (-2π i (n / h) τ) G(τ)`
  have hFf_eq : ∀ n : ℤ, 𝓕 f (n : ℝ) =
      ∫ τ : ℝ, Complex.exp (-(2 * Real.pi * ((n : ℝ) / h) * τ : ℝ) * I) * G (τ : ℂ) := by
    intro n
    rw [Real.fourier_real_eq]
    dsimp only [f]
    have hcomp := Measure.integral_comp_mul_left
      (fun τ : ℝ => Complex.exp (-(2 * Real.pi * ((n : ℝ) / h) * τ : ℝ) * I) * G (τ : ℂ)) h
    -- `∫ t, e^{-2π i n t} * h * G(h t) = h * ∫ t, e^{-2π i (n/h) (h t)} G(h t) = ∫ τ, e^{-2π i (n/h) τ} G(τ)`
    have hrew : (fun t : ℝ => Real.fourierChar (-(t * (n : ℝ))) • ((h : ℂ) * G ((h * t : ℝ) : ℂ))) =
        fun t => (h : ℂ) * (Complex.exp (-(2 * Real.pi * ((n : ℝ) / h) * (h * t) : ℝ) * I) * G ((h * t : ℝ) : ℂ)) := by
      ext t
      have harg : 2 * Real.pi * -(t * (n : ℝ)) = -(2 * Real.pi * ((n : ℝ) / h) * (h * t)) := by
        field_simp [hh.ne']
      rw [Circle.smul_def, Real.fourierChar_apply, harg, Complex.ofReal_neg, smul_eq_mul]
      ring
    rw [hrew, integral_const_mul]
    have hcomp' : (h : ℂ) * ∫ t : ℝ, Complex.exp (-(2 * Real.pi * ((n : ℝ) / h) * (h * t) : ℝ) * I) * G ((h * t : ℝ) : ℂ) =
        ∫ τ : ℝ, Complex.exp (-(2 * Real.pi * ((n : ℝ) / h) * τ : ℝ) * I) * G (τ : ℂ) := by
      have hhne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      rw [hcomp, abs_inv, abs_of_pos hh, Complex.real_smul, Complex.ofReal_inv]
      rw [← mul_assoc, mul_inv_cancel₀ hhne, one_mul]
    exact hcomp'
  have hFf_bound : ∀ n : ℤ, ‖𝓕 f (n : ℝ)‖ ≤ Real.exp (-2 * Real.pi * s / h * |(n : ℝ)|) * M_line := fun n => by
    rw [hFf_eq n]
    have h1 := fourier_decay_of_strip hs hC hM hdiff hdecay hline_pos hline_neg ((n : ℝ) / h)
    have harg : -2 * Real.pi * |(n : ℝ) / h| * s = -2 * Real.pi * s / h * |(n : ℝ)| := by
      rw [abs_div, abs_of_pos hh]; ring
    rwa [harg] at h1
  let r := Real.exp (-(2 * Real.pi * s / h))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < 2 * Real.pi * s / h := div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hs) hh
    linarith)
  have hpow_eq : ∀ n : ℕ, Real.exp (-2 * Real.pi * s / h * (n : ℝ)) = r ^ n := fun n => by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hFf_summable : Summable (fun n : ℤ => 𝓕 f (n : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => r ^ n.natAbs * M_line) ?_ fun n => ?_
    · have hnat : Summable (fun n : ℕ => r ^ n * M_line) := (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_right M_line
      exact summable_comp_int_natAbs hnat
    · have h1 := hFf_bound n
      have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs, hpow_eq] at h1; exact h1
  -- Decay `f =O[cocompact ℝ] (|·| ^ (-2))`
  have hf_decay : Asymptotics.IsBigO (cocompact ℝ) f (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨h * C * 4 / h ^ 2 + h * C * 4, ?_⟩
    rw [Filter.Eventually, Filter.mem_cocompact]
    -- For `|x| ≥ 1`, `‖f x‖ = h ‖G (h x)‖ ≤ h C (1 + (h x)^2) stdGauss (h x) ≤ ... * |x|^{-2}`
    -- Specifically, `stdGauss u ≤ exp (-u^2/2) ≤ 2 / (1 + u^2)^2` (wait: `exp(u^2/2) ≥ 1 + u^2/2 + u^4/8 ≥ (1 + u^2)^2 / 8`)
    -- so `(1 + u^2) stdGauss u ≤ 8 / (1 + u^2) ≤ 8 / u^2`!
    refine ⟨Set.Icc (-1) 1, isCompact_Icc, fun x hx => ?_⟩
    have hx_gt : 1 < |x| := by
      by_contra hle; push Not at hle; exact hx (abs_le.mp hle)
    have hnorm_f : ‖f x‖ ≤ h * (C * (1 + (h * x) ^ 2) * stdGauss (h * x)) := by
      dsimp only [f]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      exact mul_le_mul_of_nonneg_left (by simpa using hdecay (h * x) 0 (by simp [hs.le])) hh.le
    have hgauss_ub : (1 + (h * x) ^ 2) * stdGauss (h * x) ≤ 4 / (h * x) ^ 2 := by
      have hstd_le : stdGauss (h * x) ≤ (1 / 2 : ℝ) * Real.exp (-((h * x) ^ 2) / 2) := by
        unfold stdGauss
        have h2pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
          calc (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt h2pi
        have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt2
        nlinarith [Real.exp_pos (-((h * x) ^ 2) / 2)]
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (h * x) ^ 2 / 2 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        div_one] at hsum
      have hlb : (1 + (h * x) ^ 2) * (h * x) ^ 2 / 8 ≤ Real.exp ((h * x) ^ 2 / 2) := by nlinarith [sq_nonneg (h * x)]
      have hexp_ub : (1 + (h * x) ^ 2) * Real.exp (-((h * x) ^ 2) / 2) ≤ 8 / (h * x) ^ 2 := by
        have hpos_hx : 0 < (h * x) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hh.ne' (abs_pos.mp (by linarith)))
        rw [show -((h * x) ^ 2) / 2 = -((h * x) ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.exp_pos _) hpos_hx]
        linarith
      calc (1 + (h * x) ^ 2) * stdGauss (h * x)
          ≤ (1 + (h * x) ^ 2) * ((1 / 2 : ℝ) * Real.exp (-((h * x) ^ 2) / 2)) :=
            mul_le_mul_of_nonneg_left hstd_le (by positivity)
        _ = (1 / 2 : ℝ) * ((1 + (h * x) ^ 2) * Real.exp (-((h * x) ^ 2) / 2)) := by ring
        _ ≤ (1 / 2 : ℝ) * (8 / (h * x) ^ 2) := mul_le_mul_of_nonneg_left hexp_ub (by norm_num)
        _ = 4 / (h * x) ^ 2 := by ring
    have hrpow : ‖|x| ^ (-(2 : ℝ))‖ = (x ^ 2)⁻¹ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), Real.rpow_neg (abs_nonneg x),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    change ‖f x‖ ≤ (h * C * 4 / h ^ 2 + h * C * 4) * ‖|x| ^ (-(2 : ℝ))‖
    rw [hrpow]
    have h1 : h * (C * (1 + (h * x) ^ 2) * stdGauss (h * x)) ≤ (h * C * 4 / h ^ 2) * (x ^ 2)⁻¹ := by
      have hpos : 0 ≤ h * C := mul_nonneg hh.le hC
      calc h * (C * (1 + (h * x) ^ 2) * stdGauss (h * x))
          = (h * C) * ((1 + (h * x) ^ 2) * stdGauss (h * x)) := by ring
        _ ≤ (h * C) * (4 / (h * x) ^ 2) := mul_le_mul_of_nonneg_left hgauss_ub hpos
        _ = (h * C * 4 / h ^ 2) * (x ^ 2)⁻¹ := by field_simp [hh.ne']
    have h2 : (h * C * 4 / h ^ 2) * (x ^ 2)⁻¹ ≤ (h * C * 4 / h ^ 2 + h * C * 4) * (x ^ 2)⁻¹ := by
      have hnn : 0 ≤ h * C * 4 := by positivity
      have hnn2 : 0 ≤ (x ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg x)
      nlinarith
    exact hnorm_f.trans (h1.trans h2)
  -- Apply Mathlib's Poisson summation formula at `x = 0`!
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont (b := 2) one_lt_two hf_decay hFf_summable 0
  have hfour0 : ∀ n : ℤ, fourier n (0 : AddCircle (1 : ℝ)) = 1 := fun n => by
    simp [fourier_apply]
  simp only [zero_add, QuotientAddGroup.mk_zero, hfour0, mul_one] at hpois
  -- Split `∑' n : ℤ, 𝓕 f n = 𝓕 f 0 + ∑' n : ℕ, (𝓕 f (n + 1) + 𝓕 f (-(n + 1)))`
  have hFf0 : 𝓕 f 0 = ∫ τ : ℝ, G (τ : ℂ) := by
    have := hFf_eq 0; simp at this; exact this
  have hsum_lhs : (h : ℂ) * (∑' k : ℤ, G ((k * h : ℝ) : ℂ)) = ∑' k : ℤ, f (k : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp only [f]; congr 2; ring
  rw [hsum_lhs, hpois, ← hFf0]
  have hsplit : (∑' n : ℤ, 𝓕 f (n : ℝ)) - 𝓕 f 0 =
      ∑' n : ℕ, (𝓕 f ((n + 1 : ℕ) : ℝ) + 𝓕 f (-((n + 1 : ℕ) : ℝ))) := by
    have hts := tsum_of_nat_of_neg_add_one (f := fun n : ℤ => 𝓕 f (n : ℝ))
      (hFf_summable.comp_injective (fun a b h => Int.ofNat.inj h))
      (hFf_summable.comp_injective (fun a b h => by omega))
    simp only [Int.cast_natCast] at hts
    have hpos_split : ∑' n : ℕ, 𝓕 f (n : ℝ) = 𝓕 f 0 + ∑' n : ℕ, 𝓕 f ((n + 1 : ℕ) : ℝ) := by
      simpa using (hFf_summable.comp_injective (fun a b h => Int.ofNat.inj h)).tsum_eq_zero_add
    have hneg_eq : (fun n : ℕ => 𝓕 f (((-((n : ℤ) + 1) : ℤ) : ℝ))) = fun n : ℕ => 𝓕 f (-((n + 1 : ℕ) : ℝ)) := by
      ext n; push_cast; rfl
    rw [hts, hpos_split, hneg_eq, add_assoc, add_sub_cancel_left]
    rw [← Summable.tsum_add]
    · exact (summable_nat_add_iff 1).mpr (hFf_summable.comp_injective (fun a b h => Int.ofNat.inj h))
    · rw [← hneg_eq]; exact hFf_summable.comp_injective (fun a b h => by omega)
  rw [hsplit]
  have hterm_le : ∀ n : ℕ, ‖𝓕 f ((n + 1 : ℕ) : ℝ) + 𝓕 f (-((n + 1 : ℕ) : ℝ))‖ ≤ 2 * M_line * r ^ (n + 1) := fun n => by
    have h1 := hFf_bound (n + 1 : ℕ)
    have h2 := hFf_bound (-(n + 1 : ℕ))
    have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg (n + 1)
    simp only [Int.cast_natCast, Int.cast_neg, abs_neg, abs_of_nonneg hnn] at h1 h2
    rw [hpow_eq (n + 1)] at h1 h2
    calc ‖𝓕 f ((n + 1 : ℕ) : ℝ) + 𝓕 f (-((n + 1 : ℕ) : ℝ))‖
        ≤ ‖𝓕 f ((n + 1 : ℕ) : ℝ)‖ + ‖𝓕 f (-((n + 1 : ℕ) : ℝ))‖ := norm_add_le _ _
      _ ≤ r ^ (n + 1) * M_line + r ^ (n + 1) * M_line := add_le_add h1 h2
      _ = 2 * M_line * r ^ (n + 1) := by ring
  have hgeom_sum : Summable (fun n : ℕ => 2 * M_line * r ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr_pos.le hr_lt1)).mul_left _
  have hnorm_le : ‖∑' n : ℕ, (𝓕 f ((n + 1 : ℕ) : ℝ) + 𝓕 f (-((n + 1 : ℕ) : ℝ)))‖ ≤
      ∑' n : ℕ, 2 * M_line * r ^ (n + 1) :=
    norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom_sum) |>.trans
      (Summable.tsum_le_tsum hterm_le (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom_sum) hgeom_sum)
  have hgeom_val : ∑' n : ℕ, 2 * M_line * r ^ (n + 1) = 2 * M_line / (Real.exp (2 * Real.pi * s / h) - 1) := by
    have hpow : (fun n : ℕ => 2 * M_line * r ^ (n + 1)) = fun n => (2 * M_line * r) * r ^ n := by
      ext n; rw [pow_succ]; ring
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
    have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt1).ne'
    have hexp_gt1 : 1 < Real.exp (2 * Real.pi * s / h) := Real.one_lt_exp_iff.mpr (by positivity)
    have hden : Real.exp (2 * Real.pi * s / h) - 1 ≠ 0 := (sub_pos.mpr hexp_gt1).ne'
    dsimp [r]
    rw [Real.exp_neg]
    field_simp [h1r, hden, (Real.exp_pos (2 * Real.pi * s / h)).ne']
  exact hnorm_le.trans_eq hgeom_val

/-! ### Step 3: Lattice-tail truncation bounds for `T = K * h > √2` -/

lemma riemann_tail_le_integral {f : ℝ → ℝ} {h : ℝ} {K : ℕ} (hh : 0 < h)
    (hanti : AntitoneOn f (Set.Ici (K * h)))
    (hnn : ∀ t ≥ K * h, 0 ≤ f t)
    (hint : IntegrableOn f (Set.Ioi (K * h)) volume) :
    h * ∑' m : ℕ, f (((K + 1 + m : ℕ) : ℝ) * h) ≤ ∫ t in Set.Ioi (K * h), f t := by
  -- For each `m : ℕ`, `h * f ((K + 1 + m) * h) ≤ ∫ t in ((K + m) * h)..((K + 1 + m) * h), f t`
  have hstep : ∀ m : ℕ, h * f (((K + 1 + m : ℕ) : ℝ) * h) ≤
      ∫ t in Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h), f t := by
    intro m
    let a := ((K + m : ℕ) : ℝ) * h
    let b := ((K + 1 + m : ℕ) : ℝ) * h
    have hab : a ≤ b := by dsimp [a, b]; push_cast; nlinarith
    have hba : b - a = h := by dsimp [a, b]; push_cast; ring
    have hsub : Set.Ioc a b ⊆ Set.Ioi (K * h) := fun t ht => by
      have : (K : ℝ) * h ≤ a := by dsimp [a]; push_cast; nlinarith
      exact lt_of_le_of_lt this ht.1
    have hpt : ∀ t ∈ Set.Ioc a b, f b ≤ f t := fun t ht =>
      hanti (Set.mem_Ici.mpr (le_of_lt (hsub ht))) (Set.mem_Ici.mpr (by dsimp [b]; push_cast; nlinarith)) ht.2
    have hconst : h * f b = ∫ _ in Set.Ioc a b, f b := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hba]
    rw [hconst]
    exact setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Ioc hpt
  -- Sum over `m : ℕ` using `integral_iUnion` for disjoint `Ioc ((K+m)h) ((K+m+1)h)` whose union is `Ioi (K*h)`
  have hunion : (⋃ m : ℕ, Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h)) = Set.Ioi (K * h) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨m, ht1, _⟩
      have : (K : ℝ) * h ≤ ((K + m : ℕ) : ℝ) * h := by push_cast; nlinarith
      exact lt_of_le_of_lt this ht1
    · intro ht
      have hpos : 0 < t / h - K := by rw [sub_pos, lt_div_iff₀ hh]; linarith
      -- Pick `m = ⌈t / h - K⌉₊ - 1`
      let n := Nat.ceil (t / h - K)
      have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
      refine ⟨n - 1, ?_, ?_⟩
      · have hlt : ((n - 1 : ℕ) : ℝ) < t / h - K := by
          have := Nat.lt_ceil.mp (Nat.sub_lt hn_pos one_pos)
          exact this
        have h1 : ((K + (n - 1) : ℕ) : ℝ) < t / h := by push_cast; linarith
        exact (lt_div_iff₀ hh).mp h1
      · have hle : t / h - K ≤ (n : ℝ) := Nat.le_ceil _
        have h1 : t / h ≤ ((K + 1 + (n - 1) : ℕ) : ℝ) := by
          have : K + 1 + (n - 1) = K + n := by omega
          rw [this]; push_cast; linarith
        exact (div_le_iff₀ hh).mp h1
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ => Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h)) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : ((K + 1 + m₁ : ℕ) : ℝ) ≤ ((K + m₂ : ℕ) : ℝ) := by exact_mod_cast (show K + 1 + m₁ ≤ K + m₂ by omega)
      have : ((K + 1 + m₁ : ℕ) : ℝ) * h ≤ ((K + m₂ : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right h1 hh.le
      linarith [ht₁.2, ht₂.1]
    · have h1 : ((K + 1 + m₂ : ℕ) : ℝ) ≤ ((K + m₁ : ℕ) : ℝ) := by exact_mod_cast (show K + 1 + m₂ ≤ K + m₁ by omega)
      have : ((K + 1 + m₂ : ℕ) : ℝ) * h ≤ ((K + m₁ : ℕ) : ℝ) * h := mul_le_mul_of_nonneg_right h1 hh.le
      linarith [ht₂.2, ht₁.1]
  have hint_union : IntegrableOn f (⋃ m : ℕ, Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h)) volume := by
    rwa [hunion]
  have hsum_int : Summable (fun m : ℕ => ∫ t in Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h), f t) := by
    have h := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj hint_union
    exact h.summable
  have hsum_eq : ∑' m : ℕ, ∫ t in Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h), f t =
      ∫ t in Set.Ioi (K * h), f t := by
    have h := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj hint_union
    rw [hunion] at h; exact h.tsum_eq
  have hsum_f : Summable (fun m : ℕ => h * f (((K + 1 + m : ℕ) : ℝ) * h)) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg hh.le (hnn _ (by push_cast; nlinarith))) hstep hsum_int
  rw [← tsum_mul_left, ← hsum_eq]
  exact Summable.tsum_le_tsum hstep hsum_f hsum_int

lemma lattice_tail_bounds {h : ℝ} {K : ℕ} (hh : 0 < h) (hT : Real.sqrt 2 < K * h) :
    let T := (K : ℝ) * h
    h * ∑' m : ℕ, stdGauss (((K + 1 + m : ℕ) : ℝ) * h) ≤ stdGauss T / T ∧
    h * ∑' m : ℕ, (((K + 1 + m : ℕ) : ℝ) * h) ^ 2 * stdGauss (((K + 1 + m : ℕ) : ℝ) * h) ≤
      (T + 1 / T) * stdGauss T := by
  intro T
  have hT_pos : 0 < T := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hT
  have hT2 : 2 < T ^ 2 := by
    have := pow_lt_pow_left₀ hT (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by norm_num)] at this
  have hI1 : ∫ t in Set.Ioi T, t * stdGauss t = stdGauss T := by
    have hcont : ContinuousWithinAt (fun u : ℝ => -stdGauss u) (Set.Ici T) T :=
      continuous_stdGauss.neg.continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.Ioi T, HasDerivAt (fun u : ℝ => -stdGauss u) (t * stdGauss t) t := fun t _ => by
      unfold stdGauss
      have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-t) t := by
        convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
      convert ((h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg) using 1; ring
    have hlim_top : Tendsto (fun u : ℝ => -stdGauss u) atTop (𝓝 0) := by
      simpa using tendsto_stdGauss_atTop.neg
    have h := integral_Ioi_of_hasDerivAt_of_nonneg hcont hd
      (fun t ht => mul_nonneg (lt_trans hT_pos ht).le (stdGauss_nonneg t)) hlim_top
    linarith
  have hI0 : ∫ t in Set.Ioi T, stdGauss t ≤ stdGauss T / T := by
    have hle := setIntegral_mono_on integrable_stdGauss.integrableOn
      (integrable_mul_stdGauss.const_mul T⁻¹).integrableOn measurableSet_Ioi fun t ht => by
        have h1 : (1 : ℝ) ≤ T⁻¹ * t := by rw [inv_mul_eq_div, one_le_div hT_pos]; exact (Set.mem_Ioi.mp ht).le
        have := mul_le_mul_of_nonneg_right h1 (stdGauss_nonneg t); linarith
    rw [integral_const_mul, hI1, inv_mul_eq_div] at hle
    exact hle
  have hI2 : ∫ t in Set.Ioi T, t ^ 2 * stdGauss t ≤ (T + 1 / T) * stdGauss T := by
    have hd : ∀ t ∈ Set.Ioi T, HasDerivAt (fun u : ℝ => -u * stdGauss u) ((t ^ 2 - 1) * stdGauss t) t := fun t _ => by
      have hsg : HasDerivAt stdGauss (-t * stdGauss t) t := by
        unfold stdGauss
        have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-t) t := by
          convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
        refine (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_; ring
      refine ((hasDerivAt_id' t).neg.mul hsg).congr_deriv ?_; dsimp only [Pi.neg_apply]; ring
    have hcont : ContinuousWithinAt (fun u : ℝ => -u * stdGauss u) (Set.Ici T) T :=
      (continuous_id.neg.mul continuous_stdGauss).continuousAt.continuousWithinAt
    have hlim_top : Tendsto (fun u : ℝ => -u * stdGauss u) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u * Real.exp (-(u ^ 2) / 2)) atTop (𝓝 0) := by
        have hub : ∀ u : ℝ, 0 ≤ u → u * Real.exp (-(u ^ 2) / 2) ≤ 2 * u / (2 + u ^ 2) := fun u hu => by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u ^ 2 / 2 by positivity) 2
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
            Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at hsum
          rw [show -(u ^ 2) / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
            div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          nlinarith
        refine squeeze_zero' (g := fun u : ℝ => 2 * u⁻¹) ?_ ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
          exact mul_nonneg (by linarith) (Real.exp_pos _).le
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
          calc u * Real.exp (-(u ^ 2) / 2) ≤ 2 * u / (2 + u ^ 2) := hub u (by linarith)
            _ ≤ 2 * u⁻¹ := by
              rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by linarith : (0 : ℝ) < u)]
              nlinarith
        · simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
      have h2 := h1.const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
      rw [mul_zero] at h2
      refine h2.congr fun u => ?_; unfold stdGauss; ring
    have hnn : ∀ t ∈ Set.Ioi T, 0 ≤ (t ^ 2 - 1) * stdGauss t := fun t ht =>
      mul_nonneg (by nlinarith [Set.mem_Ioi.mp ht]) (stdGauss_nonneg t)
    have hsub := integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hnn hlim_top
    have hsplit : ∫ t in Set.Ioi T, (t ^ 2 - 1) * stdGauss t =
        (∫ t in Set.Ioi T, t ^ 2 * stdGauss t) - ∫ t in Set.Ioi T, stdGauss t := by
      have hrew : (fun t : ℝ => (t ^ 2 - 1) * stdGauss t) = fun t => t ^ 2 * stdGauss t - stdGauss t := by ext t; ring
      rw [hrew, integral_sub integrable_sq_mul_stdGauss.integrableOn integrable_stdGauss.integrableOn]
    rw [hsplit] at hsub
    have : ∫ t in Set.Ioi T, t ^ 2 * stdGauss t = T * stdGauss T + ∫ t in Set.Ioi T, stdGauss t := by linarith
    have : T * stdGauss T + stdGauss T / T = (T + 1 / T) * stdGauss T := by ring
    linarith
  constructor
  · have hanti0 : AntitoneOn stdGauss (Set.Ici T) := by
      intro a ha b hb hab
      unfold stdGauss
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [Set.mem_Ici.mp ha, Set.mem_Ici.mp hb]
    exact (riemann_tail_le_integral hh hanti0 (fun t _ => stdGauss_nonneg t) integrable_stdGauss.integrableOn).trans hI0
  · have hanti2 : AntitoneOn (fun t : ℝ => t ^ 2 * stdGauss t) (Set.Ici T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici T)
        ((continuous_pow 2 |>.mul continuous_stdGauss).continuousOn) ?_ ?_
      · intro t _
        have hsg : HasDerivAt stdGauss (-t * stdGauss t) t := by
          unfold stdGauss
          have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-t) t := by
            convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
          refine (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_; ring
        exact ((hasDerivAt_pow 2 t).mul hsg).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have hsg : HasDerivAt stdGauss (-t * stdGauss t) t := by
          unfold stdGauss
          have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-t) t := by
            convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
          refine (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_; ring
        have hd : HasDerivAt (fun u : ℝ => u ^ 2 * stdGauss u) (t * (2 - t ^ 2) * stdGauss t) t := by
          convert (hasDerivAt_pow 2 t).mul hsg using 1; ring
        rw [hd.deriv]
        have ht_gt : T < t := Set.mem_Ioi.mp ht
        have ht2 : 2 < t ^ 2 := by nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (lt_trans hT_pos ht_gt).le (by linarith))
          (stdGauss_nonneg t)
    exact (riemann_tail_le_integral hh hanti2 (fun t _ => mul_nonneg (sq_nonneg t) (stdGauss_nonneg t))
      integrable_sq_mul_stdGauss.integrableOn).trans hI2

/-! ### Main Theorem: Lemma 2 (`lem:quad-error`) -/

/-- Truncated trapezoidal quadrature sum `h * ∑_{k = -K}^K f (k * h)`. -/
noncomputable def trapSum (f : ℝ → ℝ) (h : ℝ) (K : ℕ) : ℝ :=
  h * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f ((k : ℝ) * h)

set_option maxHeartbeats 400000 in
/-- Helper splitting `h * ∑' k : ℤ, f (k * h) - trapSum f h K` into the two tails `k > K` and `k < -K`. -/
lemma tsum_sub_trapSum_le {f : ℝ → ℝ} {B : ℝ → ℝ} {h : ℝ} {K : ℕ} (hh : 0 < h)
    (hB_even : ∀ t, B (-t) = B t)
    (hbound : ∀ k : ℤ, K < k.natAbs → |f ((k : ℝ) * h)| ≤ B ((k : ℝ) * h))
    (hf_sum : Summable fun k : ℤ => f ((k : ℝ) * h))
    (hB_sum : Summable fun m : ℕ => B (((K + 1 + m : ℕ) : ℝ) * h)) :
    |h * (∑' k : ℤ, f ((k : ℝ) * h)) - trapSum f h K| ≤
      2 * (h * ∑' m : ℕ, B (((K + 1 + m : ℕ) : ℝ) * h)) := by
  unfold trapSum
  rw [← mul_sub, abs_mul, abs_of_pos hh]
  -- Split `∑' k : ℤ, f (k * h)` into `Icc (-K) K`, `k ≥ K + 1`, and `k ≤ -(K + 1)`
  have hneg_inj : Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) := fun a b h => by
    have h1 := neg_inj.mp h
    omega
  have hts := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => f ((k : ℝ) * h))
    (hf_sum.comp_injective (fun a b h => Int.ofNat.inj h))
    (hf_sum.comp_injective hneg_inj)
  simp only [Int.cast_natCast] at hts
  have hpos_sp := (hf_sum.comp_injective (fun a b h => Int.ofNat.inj h)).sum_add_tsum_nat_add (K + 1)
  have hneg_sp := (hf_sum.comp_injective hneg_inj).sum_add_tsum_nat_add K
  have hfin_eq : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f ((k : ℝ) * h) =
      (∑ n ∈ Finset.range (K + 1), f ((n : ℝ) * h)) +
      (∑ n ∈ Finset.range K, f (((-((n : ℤ) + 1) : ℤ) : ℝ) * h)) := by
    have hsplit : Finset.Icc (-(K : ℤ)) (K : ℤ) =
        (Finset.range (K + 1)).image (fun n : ℕ => (n : ℤ)) ∪
        (Finset.range K).image (fun n : ℕ => -((n : ℤ) + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        rcases le_or_gt 0 k with hk | hk
        · left; refine ⟨k.toNat, ?_, Int.toNat_of_nonneg hk⟩; omega
        · right; refine ⟨(-k - 1).toNat, ?_, ?_⟩
          · omega
          · have hnn : 0 ≤ -k - 1 := by omega
            have htn : ((-k - 1).toNat : ℤ) = -k - 1 := Int.toNat_of_nonneg hnn
            omega
      · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> constructor <;> omega
    have hdisj : Disjoint
        ((Finset.range (K + 1)).image (fun n : ℕ => (n : ℤ)))
        ((Finset.range K).image (fun n : ℕ => -((n : ℤ) + 1))) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      obtain ⟨n₁, _, rfl⟩ := h1; obtain ⟨n₂, _, h⟩ := h2; omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (g := fun n : ℕ => (n : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h),
      Finset.sum_image (g := fun n : ℕ => -((n : ℤ) + 1)) (fun _ _ _ _ h => hneg_inj h)]
    simp only [Int.cast_natCast]
  have hdiff : (∑' k : ℤ, f ((k : ℝ) * h)) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f ((k : ℝ) * h) =
      (∑' m : ℕ, f (((m + (K + 1) : ℕ) : ℝ) * h)) +
      (∑' m : ℕ, f (((-((m + K : ℕ) : ℤ) - 1 : ℤ) : ℝ) * h)) := by
    rw [hts, hfin_eq]
    have h1 : (∑' n : ℕ, f ((n : ℝ) * h)) =
        (∑ n ∈ Finset.range (K + 1), f ((n : ℝ) * h)) + ∑' m : ℕ, f (((m + (K + 1) : ℕ) : ℝ) * h) := by
      simpa [Int.cast_natCast] using hpos_sp.symm
    have h2 : (∑' n : ℕ, f (((-((n : ℤ) + 1) : ℤ) : ℝ) * h)) =
        (∑ n ∈ Finset.range K, f (((-((n : ℤ) + 1) : ℤ) : ℝ) * h)) +
          ∑' m : ℕ, f (((-((m + K : ℕ) : ℤ) - 1 : ℤ) : ℝ) * h) := by
      have hsp := hneg_sp.symm
      dsimp only [Function.comp_apply] at hsp
      rw [hsp]; congr 1; refine tsum_congr fun m => ?_; congr 2; push_cast; ring
    rw [h1, h2]; ring
  rw [hdiff]
  have htail1 : |∑' m : ℕ, f (((m + (K + 1) : ℕ) : ℝ) * h)| ≤
      ∑' m : ℕ, B (((K + 1 + m : ℕ) : ℝ) * h) := by
    have hbd : ∀ m : ℕ, |f (((m + (K + 1) : ℕ) : ℝ) * h)| ≤ B (((K + 1 + m : ℕ) : ℝ) * h) := fun m => by
      have h1 := hbound ((K + 1 + m : ℕ) : ℤ) (by simp; omega)
      have heq : m + (K + 1) = K + 1 + m := by omega
      rw [heq]; simpa using h1
    have hsum1 : Summable fun m : ℕ => |f (((m + (K + 1) : ℕ) : ℝ) * h)| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd hB_sum
    exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsum1).trans (Summable.tsum_le_tsum hbd hsum1 hB_sum)
  have htail2 : |∑' m : ℕ, f (((-((m + K : ℕ) : ℤ) - 1 : ℤ) : ℝ) * h)| ≤
      ∑' m : ℕ, B (((K + 1 + m : ℕ) : ℝ) * h) := by
    have hbd : ∀ m : ℕ, |f (((-((m + K : ℕ) : ℤ) - 1 : ℤ) : ℝ) * h)| ≤ B (((K + 1 + m : ℕ) : ℝ) * h) := fun m => by
      let k : ℤ := -((K + 1 + m : ℕ) : ℤ)
      have h1 := hbound k (by dsimp [k]; simp; omega)
      have heq : (-((m + K : ℕ) : ℤ) - 1 : ℤ) = k := by dsimp [k]; omega
      rw [heq]
      have hBe : B ((k : ℝ) * h) = B (((K + 1 + m : ℕ) : ℝ) * h) := by
        dsimp [k]; rw [Int.cast_neg, neg_mul, hB_even]
        congr 1
      rw [hBe] at h1; exact h1
    have hsum2 : Summable fun m : ℕ => |f (((-((m + K : ℕ) : ℤ) - 1 : ℤ) : ℝ) * h)| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbd hB_sum
    exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsum2).trans (Summable.tsum_le_tsum hbd hsum2 hB_sum)
  have htri := (abs_add_le _ _).trans (add_le_add htail1 htail2)
  nlinarith

set_option maxHeartbeats 600000 in
/-- Lemma 2 (`lem:quad-error`): Complete proved trapezoidal quadrature error bounds for
`E[log M(x + Z)]`, `E[m(x + Z)]`, and `E[v(x + Z)]`. -/
theorem trapezoidal_quadrature_error_bounds
    {Q : DiscreteLaw} (hsymm : Q.IsSymmetric) {R : ℝ} (hR : 0 < R) (hsupp : ∀ i, |Q.x i| ≤ R)
    (x h : ℝ) (K : ℕ) (hh : 0 < h) (hT : Real.sqrt 2 < (K : ℝ) * h) :
    let T := (K : ℝ) * h
    let s := Real.pi / (3 * R)
    let c := ((|x| / T + 1) ^ 2 + (R / T) ^ 2) / 2
    |trapSum (fun t => stdGauss t * Real.log (Q.MFun (x + t))) h K -
      ∫ t : ℝ, stdGauss t * Real.log (Q.MFun (x + t))| ≤
      2 * Real.exp (s ^ 2 / 2) / (Real.exp (2 * Real.pi * s / h) - 1) *
        ((x ^ 2 + 1 + R ^ 2) / 2 + Real.log 2 + Real.pi / 2) +
        2 * c * (T + 1 / T) * stdGauss T ∧
    |trapSum (fun t => stdGauss t * Q.postMean (x + t)) h K -
      ∫ t : ℝ, stdGauss t * Q.postMean (x + t)| ≤
      4 * R * Real.exp (s ^ 2 / 2) / (Real.exp (2 * Real.pi * s / h) - 1) +
        2 * R / T * stdGauss T ∧
    |trapSum (fun t => stdGauss t * Q.postVar (x + t)) h K -
      ∫ t : ℝ, stdGauss t * Q.postVar (x + t)| ≤
      12 * R ^ 2 * Real.exp (s ^ 2 / 2) / (Real.exp (2 * Real.pi * s / h) - 1) +
        2 * R ^ 2 / T * stdGauss T := by
  intro T s c
  have hs : 0 < s := by dsimp [s]; positivity
  have hT_pos : 0 < T := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hT
  have ⟨htail0, htail2⟩ := lattice_tail_bounds hh hT
  have hsum_tail0 : Summable (fun m : ℕ => stdGauss (((K + 1 + m : ℕ) : ℝ) * h)) := by
    -- Summable since dominated by `∫_T^∞ stdGauss < ∞` via `riemann_tail_le_integral`
    have hstep : ∀ m : ℕ, stdGauss (((K + 1 + m : ℕ) : ℝ) * h) ≤
        h⁻¹ * ∫ t in Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h), stdGauss t := by
      intro m
      have hab : ((K + m : ℕ) : ℝ) * h ≤ ((K + 1 + m : ℕ) : ℝ) * h := by push_cast; nlinarith
      have hba : ((K + 1 + m : ℕ) : ℝ) * h - ((K + m : ℕ) : ℝ) * h = h := by push_cast; ring
      have hpt : ∀ t ∈ Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h),
          stdGauss (((K + 1 + m : ℕ) : ℝ) * h) ≤ stdGauss t := fun t ht => by
        unfold stdGauss; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hnn : 0 ≤ t := le_trans (by positivity) ht.1.le
        nlinarith [ht.2]
      have hconst : h * stdGauss (((K + 1 + m : ℕ) : ℝ) * h) =
          ∫ _ in Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h), stdGauss (((K + 1 + m : ℕ) : ℝ) * h) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hba]
      have hle := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        integrable_stdGauss.integrableOn measurableSet_Ioc hpt
      rw [← hconst] at hle
      exact (le_inv_mul_iff₀ hh).mpr hle
    have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ => Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h)) := by
      intro m₁ m₂ hne; rw [Function.onFun, Set.disjoint_left]; intro t ht₁ ht₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((K + 1 + m₁ : ℕ) : ℝ) ≤ ((K + m₂ : ℕ) : ℝ) := by exact_mod_cast (show K + 1 + m₁ ≤ K + m₂ by omega)
        nlinarith [mul_le_mul_of_nonneg_right h1 hh.le, ht₁.2, ht₂.1]
      · have h1 : ((K + 1 + m₂ : ℕ) : ℝ) ≤ ((K + m₁ : ℕ) : ℝ) := by exact_mod_cast (show K + 1 + m₂ ≤ K + m₁ by omega)
        nlinarith [mul_le_mul_of_nonneg_right h1 hh.le, ht₂.2, ht₁.1]
    have hsum_i := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj integrable_stdGauss.integrableOn).summable
    exact Summable.of_nonneg_of_le (fun _ => stdGauss_nonneg _) hstep (hsum_i.mul_left _)
  have hsum_tail2 : Summable (fun m : ℕ => (((K + 1 + m : ℕ) : ℝ) * h) ^ 2 * stdGauss (((K + 1 + m : ℕ) : ℝ) * h)) := by
    have hstep : ∀ m : ℕ, (((K + 1 + m : ℕ) : ℝ) * h) ^ 2 * stdGauss (((K + 1 + m : ℕ) : ℝ) * h) ≤
        h⁻¹ * ∫ t in Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h), t ^ 2 * stdGauss t := by
      intro m
      have hab : ((K + m : ℕ) : ℝ) * h ≤ ((K + 1 + m : ℕ) : ℝ) * h := by push_cast; nlinarith
      have hba : ((K + 1 + m : ℕ) : ℝ) * h - ((K + m : ℕ) : ℝ) * h = h := by push_cast; ring
      have hanti2 : AntitoneOn (fun t : ℝ => t ^ 2 * stdGauss t) (Set.Ici T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici T)
          ((continuous_pow 2 |>.mul continuous_stdGauss).continuousOn) ?_ ?_
        · intro t _
          have hsg : HasDerivAt stdGauss (-t * stdGauss t) t := by
            unfold stdGauss
            have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-t) t := by
              convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
            refine (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_; ring
          exact ((hasDerivAt_pow 2 t).mul hsg).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have hsg : HasDerivAt stdGauss (-t * stdGauss t) t := by
            unfold stdGauss
            have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-t) t := by
              convert ((hasDerivAt_pow 2 t).neg).div_const 2 using 1; ring
            refine (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_; ring
          have hd : HasDerivAt (fun u : ℝ => u ^ 2 * stdGauss u) (t * (2 - t ^ 2) * stdGauss t) t := by
            convert (hasDerivAt_pow 2 t).mul hsg using 1; ring
          rw [hd.deriv]
          have hT2 : 2 < T ^ 2 := by
            have := pow_lt_pow_left₀ hT (Real.sqrt_nonneg 2) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (by norm_num)] at this
          have ht_gt : T < t := Set.mem_Ioi.mp ht
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (lt_trans hT_pos ht_gt).le (by nlinarith))
            (stdGauss_nonneg t)
      have hpt : ∀ t ∈ Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h),
          (((K + 1 + m : ℕ) : ℝ) * h) ^ 2 * stdGauss (((K + 1 + m : ℕ) : ℝ) * h) ≤ t ^ 2 * stdGauss t := fun t ht => by
        have hKm : T ≤ ((K + m : ℕ) : ℝ) * h := by dsimp [T]; push_cast; nlinarith
        exact hanti2 (Set.mem_Ici.mpr (le_trans hKm ht.1.le))
          (Set.mem_Ici.mpr (by dsimp [T]; push_cast; nlinarith)) ht.2
      have hconst : h * ((((K + 1 + m : ℕ) : ℝ) * h) ^ 2 * stdGauss (((K + 1 + m : ℕ) : ℝ) * h)) =
          ∫ _ in Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h),
            (((K + 1 + m : ℕ) : ℝ) * h) ^ 2 * stdGauss (((K + 1 + m : ℕ) : ℝ) * h) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hba]
      have hle := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        integrable_sq_mul_stdGauss.integrableOn measurableSet_Ioc hpt
      rw [← hconst] at hle
      exact (le_inv_mul_iff₀ hh).mpr hle
    have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ => Set.Ioc (((K + m : ℕ) : ℝ) * h) (((K + 1 + m : ℕ) : ℝ) * h)) := by
      intro m₁ m₂ hne; rw [Function.onFun, Set.disjoint_left]; intro t ht₁ ht₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : ((K + 1 + m₁ : ℕ) : ℝ) ≤ ((K + m₂ : ℕ) : ℝ) := by exact_mod_cast (show K + 1 + m₁ ≤ K + m₂ by omega)
        nlinarith [mul_le_mul_of_nonneg_right h1 hh.le, ht₁.2, ht₂.1]
      · have h1 : ((K + 1 + m₂ : ℕ) : ℝ) ≤ ((K + m₁ : ℕ) : ℝ) := by exact_mod_cast (show K + 1 + m₂ ≤ K + m₁ by omega)
        nlinarith [mul_le_mul_of_nonneg_right h1 hh.le, ht₂.2, ht₁.1]
    have hsum_i := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj integrable_sq_mul_stdGauss.integrableOn).summable
    exact Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (stdGauss_nonneg _)) hstep (hsum_i.mul_left _)
  -- Helper: real-part extraction from `trapezoidal_discretization_error_of_strip`
  have hdisc_real : ∀ (G : ℂ → ℂ) (f : ℝ → ℝ) (C M_line : ℝ),
      0 ≤ C → 0 ≤ M_line →
      (∀ t : ℝ, G (t : ℂ) = (f t : ℂ)) →
      DifferentiableOn ℂ G {z : ℂ | |z.im| ≤ s} →
      (∀ τ v : ℝ, |v| ≤ s → ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ C * (1 + τ ^ 2) * stdGauss τ) →
      (∫ τ : ℝ, ‖G ((τ : ℂ) + (s : ℂ) * I)‖ ≤ M_line) →
      (∫ τ : ℝ, ‖G ((τ : ℂ) + ((-s : ℝ) : ℂ) * I)‖ ≤ M_line) →
      |h * (∑' k : ℤ, f ((k : ℝ) * h)) - ∫ τ : ℝ, f τ| ≤
        2 * M_line / (Real.exp (2 * Real.pi * s / h) - 1) := by
    intro G f C M_line hC hM hGf hdiff hdec hlpos hlneg
    have h1 := trapezoidal_discretization_error_of_strip hs hC hM hh hdiff hdec hlpos hlneg
    have hrew_sum : (h : ℂ) * (∑' k : ℤ, G ((k * h : ℝ) : ℂ)) = ((h * ∑' k : ℤ, f ((k : ℝ) * h) : ℝ) : ℂ) := by
      simp_rw [hGf]; rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul]
    have hrew_int : ∫ τ : ℝ, G (τ : ℂ) = ((∫ τ : ℝ, f τ : ℝ) : ℂ) := by
      simp_rw [hGf]; exact integral_ofReal
    rw [hrew_sum, hrew_int, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  -- Holomorphicity of `MFunC`, `MFunDerivC`, `MFunDeriv2C`, `stdGaussC`
  have hM_diff : Differentiable ℂ (MFunC Q) := by
    unfold MFunC; refine Differentiable.fun_sum fun i _ => ?_; fun_prop
  have hM1_diff : Differentiable ℂ (MFunDerivC Q) := by
    unfold MFunDerivC; refine Differentiable.fun_sum fun i _ => ?_; fun_prop
  have hM2_diff : Differentiable ℂ (MFunDeriv2C Q) := by
    unfold MFunDeriv2C; refine Differentiable.fun_sum fun i _ => ?_; fun_prop
  have hsg_diff : Differentiable ℂ stdGaussC := by unfold stdGaussC; fun_prop
  have hM_re_pos : ∀ z : ℂ, |z.im| ≤ s → 0 < (MFunC Q ((x : ℂ) + z)).re := fun z hz => by
    have h1 := (MFunC_strip_bounds hR hsupp (x + z.re) z.im hz).1
    have heq : (x : ℂ) + z = (((x + z.re : ℝ) : ℂ) + (z.im : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [heq]; exact lt_of_lt_of_le (by have := Q.MFun_pos (x + z.re); positivity) h1
  have hM_ne : ∀ z : ℂ, |z.im| ≤ s → MFunC Q ((x : ℂ) + z) ≠ 0 := fun z hz h0 => by
    have := hM_re_pos z hz; rw [h0] at this; simp at this
  have hint_x_sq : ∫ τ : ℝ, stdGauss τ * (x + τ) ^ 2 = x ^ 2 + 1 := by
    have hrew : (fun τ : ℝ => stdGauss τ * (x + τ) ^ 2) =
        fun τ => x ^ 2 * stdGauss τ + (2 * x * (τ * stdGauss τ) + τ ^ 2 * stdGauss τ) := by ext τ; ring
    rw [hrew, integral_add (integrable_stdGauss.const_mul _)
        (integrable_add_fun (integrable_mul_stdGauss.const_mul _) integrable_sq_mul_stdGauss),
      integral_add (integrable_mul_stdGauss.const_mul _) integrable_sq_mul_stdGauss,
      integral_const_mul, integral_const_mul, integral_stdGauss, integral_mul_stdGauss, integral_sq_mul_stdGauss]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `log M`
    let G : ℂ → ℂ := fun t => stdGaussC t * Complex.log (MFunC Q ((x : ℂ) + t))
    let f : ℝ → ℝ := fun t => stdGauss t * Real.log (Q.MFun (x + t))
    let M_line := Real.exp (s ^ 2 / 2) * ((x ^ 2 + 1 + R ^ 2) / 2 + Real.log 2 + Real.pi / 2)
    have hGf : ∀ t : ℝ, G (t : ℂ) = (f t : ℂ) := fun t => by
      dsimp only [G, f]; rw [stdGaussC_ofReal, ← Complex.ofReal_add, MFunC_ofReal,
        ← Complex.ofReal_log (Q.MFun_pos _).le, ← Complex.ofReal_mul]
    have hG_diff : DifferentiableOn ℂ G {z : ℂ | |z.im| ≤ s} := fun z hz => by
      have h1 := hsg_diff.differentiableAt (x := z)
      have h2 := (hM_diff.differentiableAt (x := (x : ℂ) + z)).comp z (differentiableAt_const _ |>.add differentiableAt_id)
      have h3 := (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (hM_re_pos z hz)))).comp z h2
      exact (h1.mul h3).differentiableWithinAt
    have hG_pt : ∀ τ v : ℝ, |v| ≤ s →
        ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤
          Real.exp (s ^ 2 / 2) * (stdGauss τ * ((x + τ) ^ 2 / 2 + R ^ 2 / 2 + Real.log 2 + Real.pi / 2)) := by
      intro τ v hv
      dsimp only [G]
      rw [norm_mul, norm_stdGaussC]
      have heq : (x : ℂ) + ((τ : ℂ) + (v : ℂ) * I) = (((x + τ : ℝ) : ℂ) + (v : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [heq]
      have hbd := (strip_pointwise_bounds hsymm hR hsupp (x + τ) v hv).1
      have hexp : Real.exp (v ^ 2 / 2) ≤ Real.exp (s ^ 2 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have : v ^ 2 ≤ s ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
        linarith
      have hnn : 0 ≤ (x + τ) ^ 2 / 2 + R ^ 2 / 2 + Real.log 2 + Real.pi / 2 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); have := Real.pi_pos; positivity
      have h1 : stdGauss τ * Real.exp (v ^ 2 / 2) * ‖Complex.log (MFunC Q (((x + τ : ℝ) : ℂ) + (v : ℂ) * I))‖ ≤
          stdGauss τ * Real.exp (s ^ 2 / 2) * ((x + τ) ^ 2 / 2 + R ^ 2 / 2 + Real.log 2 + Real.pi / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (stdGauss_nonneg τ)) (by linarith) (norm_nonneg _)
          (mul_nonneg (stdGauss_nonneg τ) (Real.exp_pos _).le)
      linarith
    have hline : ∀ v : ℝ, |v| ≤ s → ∫ τ : ℝ, ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ M_line := fun v hv => by
      have hint_rhs : Integrable (fun τ : ℝ => Real.exp (s ^ 2 / 2) *
          (stdGauss τ * ((x + τ) ^ 2 / 2 + R ^ 2 / 2 + Real.log 2 + Real.pi / 2))) volume := by
        have hrew : (fun τ : ℝ => Real.exp (s ^ 2 / 2) *
            (stdGauss τ * ((x + τ) ^ 2 / 2 + R ^ 2 / 2 + Real.log 2 + Real.pi / 2))) =
            fun τ => Real.exp (s ^ 2 / 2) * ((1 / 2 : ℝ) * (stdGauss τ * (x + τ) ^ 2) +
              (R ^ 2 / 2 + Real.log 2 + Real.pi / 2) * stdGauss τ) := by ext τ; ring
        rw [hrew]
        have hint_x2 : Integrable (fun τ : ℝ => stdGauss τ * (x + τ) ^ 2) volume := by
          have : (fun τ : ℝ => stdGauss τ * (x + τ) ^ 2) =
              fun τ => x ^ 2 * stdGauss τ + (2 * x * (τ * stdGauss τ) + τ ^ 2 * stdGauss τ) := by ext τ; ring
          rw [this]
          exact integrable_add_fun (integrable_stdGauss.const_mul _)
            (integrable_add_fun (integrable_mul_stdGauss.const_mul _) integrable_sq_mul_stdGauss)
        exact (integrable_add_fun (hint_x2.const_mul _) (integrable_stdGauss.const_mul _)).const_mul _
      have hint_lhs : Integrable (fun τ : ℝ => ‖G ((τ : ℂ) + (v : ℂ) * I)‖) volume := by
        refine hint_rhs.mono' ?_ (ae_of_all _ fun τ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hG_pt τ v hv)
        have hc : Continuous (fun τ : ℝ => ‖G ((τ : ℂ) + (v : ℂ) * I)‖) :=
          (hG_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
            fun τ => by simp [Complex.add_im, Complex.ofReal_im, hv]).norm
        exact hc.aestronglyMeasurable
      have hle := integral_mono hint_lhs hint_rhs (fun τ => hG_pt τ v hv)
      have hval : ∫ τ : ℝ, Real.exp (s ^ 2 / 2) *
          (stdGauss τ * ((x + τ) ^ 2 / 2 + R ^ 2 / 2 + Real.log 2 + Real.pi / 2)) = M_line := by
        have hrew : (fun τ : ℝ => Real.exp (s ^ 2 / 2) *
            (stdGauss τ * ((x + τ) ^ 2 / 2 + R ^ 2 / 2 + Real.log 2 + Real.pi / 2))) =
            fun τ => Real.exp (s ^ 2 / 2) * ((1 / 2 : ℝ) * (stdGauss τ * (x + τ) ^ 2) +
              (R ^ 2 / 2 + Real.log 2 + Real.pi / 2) * stdGauss τ) := by ext τ; ring
        have hint_x2 : Integrable (fun τ : ℝ => stdGauss τ * (x + τ) ^ 2) volume := by
          have : (fun τ : ℝ => stdGauss τ * (x + τ) ^ 2) =
              fun τ => x ^ 2 * stdGauss τ + (2 * x * (τ * stdGauss τ) + τ ^ 2 * stdGauss τ) := by ext τ; ring
          rw [this]
          exact integrable_add_fun (integrable_stdGauss.const_mul _)
            (integrable_add_fun (integrable_mul_stdGauss.const_mul _) integrable_sq_mul_stdGauss)
        rw [hrew, integral_const_mul, integral_add (hint_x2.const_mul _) (integrable_stdGauss.const_mul _),
          integral_const_mul, integral_const_mul, hint_x_sq, integral_stdGauss]
        dsimp [M_line]; ring
      linarith
    let C₁ := Real.exp (s ^ 2 / 2) * (x ^ 2 + 1 + R ^ 2 / 2 + Real.log 2 + Real.pi / 2)
    have hC₁ : 0 ≤ C₁ := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); have := Real.pi_pos; positivity
    have hM₁ : 0 ≤ M_line := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); have := Real.pi_pos; positivity
    have hdec : ∀ τ v : ℝ, |v| ≤ s → ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ C₁ * (1 + τ ^ 2) * stdGauss τ := fun τ v hv => by
      refine (hG_pt τ v hv).trans ?_
      have hxτ : (x + τ) ^ 2 / 2 ≤ x ^ 2 + τ ^ 2 := by nlinarith [sq_nonneg (x - τ)]
      have h1 : (x + τ) ^ 2 / 2 + R ^ 2 / 2 + Real.log 2 + Real.pi / 2 ≤
          (x ^ 2 + 1 + R ^ 2 / 2 + Real.log 2 + Real.pi / 2) * (1 + τ ^ 2) := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); have := Real.pi_pos
        nlinarith [sq_nonneg τ, sq_nonneg x, sq_nonneg R]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (stdGauss_nonneg τ)) (Real.exp_pos (s ^ 2 / 2)).le
      dsimp [C₁]; linarith
    have hdisc := hdisc_real G f C₁ M_line hC₁ hM₁ hGf hG_diff hdec
      (hline s (by simp [abs_of_pos hs])) (hline (-s) (by simp [abs_of_pos hs]))
    -- Tail bound: for `|t| ≥ T`, `|log M(x + t)| ≤ c * t^2`
    have hf_tail : ∀ k : ℤ, K < k.natAbs → |f ((k : ℝ) * h)| ≤ c * ((k : ℝ) * h) ^ 2 * stdGauss ((k : ℝ) * h) := by
      intro k hk
      let t := (k : ℝ) * h
      have ht_abs : T ≤ |t| := by
        dsimp [t, T]; rw [abs_mul, abs_of_pos hh]
        have hk' : (K : ℝ) ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hk.le
        exact mul_le_mul_of_nonneg_right hk' hh.le
      dsimp only [f]; rw [abs_mul, abs_of_pos (stdGauss_pos t)]
      obtain ⟨hlo, hhi⟩ := MFun_real_bounds hsymm hsupp (x + t)
      have hlog_ub : |Real.log (Q.MFun (x + t))| ≤ ((x + t) ^ 2 + R ^ 2) / 2 := by
        rw [abs_le]
        constructor
        · have := Real.log_le_log (Real.exp_pos _) hlo; rw [Real.log_exp] at this; linarith [sq_nonneg (x + t)]
        · have := Real.log_le_log (Q.MFun_pos _) hhi; rw [Real.log_exp] at this; linarith [sq_nonneg R]
      have hc_ub : ((x + t) ^ 2 + R ^ 2) / 2 ≤ c * t ^ 2 := by
        have h1 : |x + t| ≤ (|x| / T + 1) * |t| := by
          calc |x + t| ≤ |x| + |t| := abs_add_le x t
            _ ≤ (|x| / T) * |t| + |t| := by
                have : |x| = (|x| / T) * T := by field_simp [hT_pos.ne']
                nlinarith [mul_le_mul_of_nonneg_left ht_abs (div_nonneg (abs_nonneg x) hT_pos.le)]
            _ = (|x| / T + 1) * |t| := by ring
        have hsq1 : (x + t) ^ 2 ≤ (|x| / T + 1) ^ 2 * t ^ 2 := by
          rw [← sq_abs (x + t), ← sq_abs t, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hsq2 : R ^ 2 ≤ (R / T) ^ 2 * t ^ 2 := by
          have : R = (R / T) * T := by field_simp [hT_pos.ne']
          have hR_le : R ≤ (R / T) * |t| := by
            nlinarith [mul_le_mul_of_nonneg_left ht_abs (div_nonneg hR.le hT_pos.le)]
          rw [← sq_abs t, ← mul_pow]
          exact pow_le_pow_left₀ hR.le hR_le 2
        dsimp [c]; linarith
      have := mul_le_mul_of_nonneg_left (hlog_ub.trans hc_ub) (stdGauss_nonneg t)
      linarith
    have hf_sum : Summable (fun k : ℤ => f ((k : ℝ) * h)) := by
      have hB_int : Summable (fun k : ℤ => c * ((k : ℝ) * h) ^ 2 * stdGauss ((k : ℝ) * h)) := by
        have hnat : Summable (fun n : ℕ => c * ((n : ℝ) * h) ^ 2 * stdGauss ((n : ℝ) * h)) :=
          (summable_nat_add_iff (K + 1)).mp (by
            convert hsum_tail2.mul_left c using 1; ext m; push_cast; ring)
        refine (summable_comp_int_natAbs hnat).congr fun k => ?_
        have hsq : ((k.natAbs : ℝ) * h) ^ 2 = ((k : ℝ) * h) ^ 2 := by
          rw [mul_pow, mul_pow, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
        have hstd : stdGauss ((k.natAbs : ℝ) * h) = stdGauss ((k : ℝ) * h) := by
          unfold stdGauss; rw [hsq]
        rw [hsq, hstd]
      refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => c * ((k : ℝ) * h) ^ 2 * stdGauss ((k : ℝ) * h))
        hB_int ?_
      rw [Filter.eventually_cofinite]
      have hfin : {k : ℤ | ¬ ‖f ((k : ℝ) * h)‖ ≤ c * ((k : ℝ) * h) ^ 2 * stdGauss ((k : ℝ) * h)} ⊆
          (Finset.Icc (-(K : ℤ)) (K : ℤ) : Set ℤ) := fun k hk => by
        by_contra hnot
        have hgt : K < k.natAbs := by
          simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hnot
          omega
        exact hk (by rw [Real.norm_eq_abs]; exact hf_tail k hgt)
      exact (Finset.finite_toSet _).subset hfin
    have htail := tsum_sub_trapSum_le (B := fun t => c * t ^ 2 * stdGauss t) hh
      (fun t => by simp [stdGauss_even]) hf_tail hf_sum
      (by convert hsum_tail2.mul_left c using 1; ext m; ring)
    have htail_val : 2 * (h * ∑' m : ℕ, c * (((K + 1 + m : ℕ) : ℝ) * h) ^ 2 * stdGauss (((K + 1 + m : ℕ) : ℝ) * h)) ≤
        2 * c * (T + 1 / T) * stdGauss T := by
      have hrew : (fun m : ℕ => c * (((K + 1 + m : ℕ) : ℝ) * h) ^ 2 * stdGauss (((K + 1 + m : ℕ) : ℝ) * h)) =
          fun m => c * ((((K + 1 + m : ℕ) : ℝ) * h) ^ 2 * stdGauss (((K + 1 + m : ℕ) : ℝ) * h)) := by ext m; ring
      rw [hrew, tsum_mul_left]
      have hc_nn : 0 ≤ c := by dsimp [c]; positivity
      nlinarith [htail2]
    have htri : |trapSum f h K - ∫ t : ℝ, f t| ≤
        |h * ∑' k : ℤ, f ((k : ℝ) * h) - trapSum f h K| + |h * ∑' k : ℤ, f ((k : ℝ) * h) - ∫ t : ℝ, f t| := by
      have h1 := abs_sub_le (trapSum f h K) (h * ∑' k : ℤ, f ((k : ℝ) * h)) (∫ t : ℝ, f t)
      rw [abs_sub_comm (trapSum f h K) (h * ∑' k : ℤ, f ((k : ℝ) * h))] at h1
      exact h1
    dsimp only [f] at htri
    have hrew_M : 2 * M_line / (Real.exp (2 * Real.pi * s / h) - 1) =
        2 * Real.exp (s ^ 2 / 2) / (Real.exp (2 * Real.pi * s / h) - 1) *
          ((x ^ 2 + 1 + R ^ 2) / 2 + Real.log 2 + Real.pi / 2) := by dsimp [M_line]; ring
    linarith
  · -- Part 2: `postMean`
    let G : ℂ → ℂ := fun t => stdGaussC t * postMeanC Q ((x : ℂ) + t)
    let f : ℝ → ℝ := fun t => stdGauss t * Q.postMean (x + t)
    let M_line := 2 * R * Real.exp (s ^ 2 / 2)
    have hGf : ∀ t : ℝ, G (t : ℂ) = (f t : ℂ) := fun t => by
      dsimp only [G, f]; rw [stdGaussC_ofReal, ← Complex.ofReal_add, postMeanC_ofReal, ← Complex.ofReal_mul]
    have hG_diff : DifferentiableOn ℂ G {z : ℂ | |z.im| ≤ s} := fun z hz => by
      have h1 := hsg_diff.differentiableAt (x := z)
      have hadd : DifferentiableAt ℂ (fun t : ℂ => (x : ℂ) + t) z :=
        (differentiableAt_const (x : ℂ)).add differentiableAt_id
      have h2 := ((hM1_diff.differentiableAt (x := (x : ℂ) + z)).comp z hadd).div
        ((hM_diff.differentiableAt (x := (x : ℂ) + z)).comp z hadd) (hM_ne z hz)
      exact (h1.mul h2).differentiableWithinAt
    have hG_pt : ∀ τ v : ℝ, |v| ≤ s → ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ M_line * stdGauss τ := fun τ v hv => by
      dsimp only [G, M_line]; rw [norm_mul, norm_stdGaussC]
      have heq : (x : ℂ) + ((τ : ℂ) + (v : ℂ) * I) = (((x + τ : ℝ) : ℂ) + (v : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [heq]
      have hbd := (strip_pointwise_bounds hsymm hR hsupp (x + τ) v hv).2.1
      have hexp : Real.exp (v ^ 2 / 2) ≤ Real.exp (s ^ 2 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have : v ^ 2 ≤ s ^ 2 := by rw [← sq_abs v, ← sq_abs s, abs_of_pos hs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
        linarith
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp (stdGauss_nonneg τ)) hbd (norm_nonneg _)
        (mul_nonneg (stdGauss_nonneg τ) (Real.exp_pos _).le)
      linarith
    have hline : ∀ v : ℝ, |v| ≤ s → ∫ τ : ℝ, ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ M_line := fun v hv => by
      have hint_lhs : Integrable (fun τ : ℝ => ‖G ((τ : ℂ) + (v : ℂ) * I)‖) volume := by
        refine (integrable_stdGauss.const_mul M_line).mono' ?_ (ae_of_all _ fun τ => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hG_pt τ v hv)
        exact ((hG_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
          fun τ => by simp [Complex.add_im, Complex.ofReal_im, hv]).norm).aestronglyMeasurable
      have hle := integral_mono hint_lhs (integrable_stdGauss.const_mul M_line) (fun τ => hG_pt τ v hv)
      rw [integral_const_mul, integral_stdGauss, mul_one] at hle; exact hle
    have hdec : ∀ τ v : ℝ, |v| ≤ s → ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ M_line * (1 + τ ^ 2) * stdGauss τ := fun τ v hv => by
      refine (hG_pt τ v hv).trans ?_
      have : M_line ≤ M_line * (1 + τ ^ 2) := by
        have hM_nn : 0 ≤ M_line := by dsimp [M_line]; positivity
        nlinarith [sq_nonneg τ]
      exact mul_le_mul_of_nonneg_right this (stdGauss_nonneg τ)
    have hdisc := hdisc_real G f M_line M_line (by dsimp [M_line]; positivity) (by dsimp [M_line]; positivity)
      hGf hG_diff hdec (hline s (by simp [abs_of_pos hs])) (hline (-s) (by simp [abs_of_pos hs]))
    have hf_bd : ∀ t : ℝ, |f t| ≤ R * stdGauss t := fun t => by
      dsimp only [f]; rw [abs_mul, abs_of_pos (stdGauss_pos t)]
      have hpm : |Q.postMean (x + t)| ≤ R := (Q.abs_postMean_le (x + t)).trans
        (Finset.sup'_le _ _ fun i _ => hsupp i)
      have := mul_le_mul_of_nonneg_left hpm (stdGauss_nonneg t); linarith
    have hf_sum : Summable (fun k : ℤ => f ((k : ℝ) * h)) := by
      have hB_int : Summable (fun k : ℤ => R * stdGauss ((k : ℝ) * h)) := by
        have hnat : Summable (fun n : ℕ => R * stdGauss ((n : ℝ) * h)) :=
          (summable_nat_add_iff (K + 1)).mp (by
            convert hsum_tail0.mul_left R using 1; ext m; push_cast; ring_nf)
        refine (summable_comp_int_natAbs hnat).congr fun k => ?_
        have hstd : stdGauss ((k.natAbs : ℝ) * h) = stdGauss ((k : ℝ) * h) := by
          unfold stdGauss; congr 3
          rw [mul_pow, mul_pow, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
        rw [hstd]
      exact Summable.of_norm_bounded hB_int fun k => by rw [Real.norm_eq_abs]; exact hf_bd _
    have htail := tsum_sub_trapSum_le (B := fun t => R * stdGauss t) hh
      (fun t => by simp [stdGauss_even]) (fun k _ => hf_bd _) hf_sum (hsum_tail0.mul_left R)
    rw [tsum_mul_left] at htail
    have htri : |trapSum f h K - ∫ t : ℝ, f t| ≤
        |h * ∑' k : ℤ, f ((k : ℝ) * h) - trapSum f h K| + |h * ∑' k : ℤ, f ((k : ℝ) * h) - ∫ t : ℝ, f t| := by
      have h1 := abs_sub_le (trapSum f h K) (h * ∑' k : ℤ, f ((k : ℝ) * h)) (∫ t : ℝ, f t)
      rw [abs_sub_comm (trapSum f h K) (h * ∑' k : ℤ, f ((k : ℝ) * h))] at h1
      exact h1
    dsimp only [f] at htri
    have hrew1 : 2 * M_line / (Real.exp (2 * Real.pi * s / h) - 1) =
        4 * R * Real.exp (s ^ 2 / 2) / (Real.exp (2 * Real.pi * s / h) - 1) := by dsimp [M_line]; ring
    have hrew2 : 2 * (h * (R * ∑' m : ℕ, stdGauss (((K + 1 + m : ℕ) : ℝ) * h))) ≤ 2 * R / T * stdGauss T := by
      have : 2 * (h * (R * ∑' m : ℕ, stdGauss (((K + 1 + m : ℕ) : ℝ) * h))) =
          2 * R * (h * ∑' m : ℕ, stdGauss (((K + 1 + m : ℕ) : ℝ) * h)) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left htail0 (by positivity : (0 : ℝ) ≤ 2 * R)
      linarith [show 2 * R * (stdGauss T / T) = 2 * R / T * stdGauss T by ring]
    linarith
  · -- Part 3: `postVar`
    let G : ℂ → ℂ := fun t => stdGaussC t * postVarC Q ((x : ℂ) + t)
    let f : ℝ → ℝ := fun t => stdGauss t * Q.postVar (x + t)
    let M_line := 6 * R ^ 2 * Real.exp (s ^ 2 / 2)
    have hGf : ∀ t : ℝ, G (t : ℂ) = (f t : ℂ) := fun t => by
      dsimp only [G, f]; rw [stdGaussC_ofReal, ← Complex.ofReal_add, postVarC_ofReal, ← Complex.ofReal_mul]
    have hG_diff : DifferentiableOn ℂ G {z : ℂ | |z.im| ≤ s} := fun z hz => by
      have h1 := hsg_diff.differentiableAt (x := z)
      have hadd : DifferentiableAt ℂ (fun t : ℂ => (x : ℂ) + t) z :=
        (differentiableAt_const (x : ℂ)).add differentiableAt_id
      have hm := ((hM1_diff.differentiableAt (x := (x : ℂ) + z)).comp z hadd).div
        ((hM_diff.differentiableAt (x := (x : ℂ) + z)).comp z hadd) (hM_ne z hz)
      have hv := (((hM2_diff.differentiableAt (x := (x : ℂ) + z)).comp z hadd).div
        ((hM_diff.differentiableAt (x := (x : ℂ) + z)).comp z hadd) (hM_ne z hz)).sub (hm.pow 2)
      exact (h1.mul hv).differentiableWithinAt
    have hG_pt : ∀ τ v : ℝ, |v| ≤ s → ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ M_line * stdGauss τ := fun τ v hv => by
      dsimp only [G, M_line]; rw [norm_mul, norm_stdGaussC]
      have heq : (x : ℂ) + ((τ : ℂ) + (v : ℂ) * I) = (((x + τ : ℝ) : ℂ) + (v : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [heq]
      have hbd := (strip_pointwise_bounds hsymm hR hsupp (x + τ) v hv).2.2
      have hexp : Real.exp (v ^ 2 / 2) ≤ Real.exp (s ^ 2 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have : v ^ 2 ≤ s ^ 2 := by rw [← sq_abs v, ← sq_abs s, abs_of_pos hs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
        linarith
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp (stdGauss_nonneg τ)) hbd (norm_nonneg _)
        (mul_nonneg (stdGauss_nonneg τ) (Real.exp_pos _).le)
      linarith
    have hline : ∀ v : ℝ, |v| ≤ s → ∫ τ : ℝ, ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ M_line := fun v hv => by
      have hint_lhs : Integrable (fun τ : ℝ => ‖G ((τ : ℂ) + (v : ℂ) * I)‖) volume := by
        refine (integrable_stdGauss.const_mul M_line).mono' ?_ (ae_of_all _ fun τ => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hG_pt τ v hv)
        exact ((hG_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
          fun τ => by simp [Complex.add_im, Complex.ofReal_im, hv]).norm).aestronglyMeasurable
      have hle := integral_mono hint_lhs (integrable_stdGauss.const_mul M_line) (fun τ => hG_pt τ v hv)
      rw [integral_const_mul, integral_stdGauss, mul_one] at hle; exact hle
    have hdec : ∀ τ v : ℝ, |v| ≤ s → ‖G ((τ : ℂ) + (v : ℂ) * I)‖ ≤ M_line * (1 + τ ^ 2) * stdGauss τ := fun τ v hv => by
      refine (hG_pt τ v hv).trans ?_
      have : M_line ≤ M_line * (1 + τ ^ 2) := by
        have hM_nn : 0 ≤ M_line := by dsimp [M_line]; positivity
        nlinarith [sq_nonneg τ]
      exact mul_le_mul_of_nonneg_right this (stdGauss_nonneg τ)
    have hdisc := hdisc_real G f M_line M_line (by dsimp [M_line]; positivity) (by dsimp [M_line]; positivity)
      hGf hG_diff hdec (hline s (by simp [abs_of_pos hs])) (hline (-s) (by simp [abs_of_pos hs]))
    have hf_bd : ∀ t : ℝ, |f t| ≤ R ^ 2 * stdGauss t := fun t => by
      dsimp only [f]; rw [abs_of_nonneg (mul_nonneg (stdGauss_nonneg t) (Q.postVar_nonneg _))]
      have hmax_le : Q.maxAbs ≤ R := Finset.sup'_le _ _ fun i _ => hsupp i
      have hmax_nn : 0 ≤ Q.maxAbs := le_trans (abs_nonneg _) (Q.abs_x_le_maxAbs ⟨0, Q.n_pos⟩)
      have hpv : Q.postVar (x + t) ≤ R ^ 2 := (Q.postVar_le (x + t)).trans (pow_le_pow_left₀ hmax_nn hmax_le 2)
      have := mul_le_mul_of_nonneg_left hpv (stdGauss_nonneg t); linarith
    have hf_sum : Summable (fun k : ℤ => f ((k : ℝ) * h)) := by
      have hB_int : Summable (fun k : ℤ => R ^ 2 * stdGauss ((k : ℝ) * h)) := by
        have hnat : Summable (fun n : ℕ => R ^ 2 * stdGauss ((n : ℝ) * h)) :=
          (summable_nat_add_iff (K + 1)).mp (by
            convert hsum_tail0.mul_left (R ^ 2) using 1; ext m; push_cast; ring_nf)
        refine (summable_comp_int_natAbs hnat).congr fun k => ?_
        have hstd : stdGauss ((k.natAbs : ℝ) * h) = stdGauss ((k : ℝ) * h) := by
          unfold stdGauss; congr 3
          rw [mul_pow, mul_pow, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
        rw [hstd]
      exact Summable.of_norm_bounded hB_int fun k => by rw [Real.norm_eq_abs]; exact hf_bd _
    have htail := tsum_sub_trapSum_le (B := fun t => R ^ 2 * stdGauss t) hh
      (fun t => by simp [stdGauss_even]) (fun k _ => hf_bd _) hf_sum (hsum_tail0.mul_left (R ^ 2))
    rw [tsum_mul_left] at htail
    have htri : |trapSum f h K - ∫ t : ℝ, f t| ≤
        |h * ∑' k : ℤ, f ((k : ℝ) * h) - trapSum f h K| + |h * ∑' k : ℤ, f ((k : ℝ) * h) - ∫ t : ℝ, f t| := by
      have h1 := abs_sub_le (trapSum f h K) (h * ∑' k : ℤ, f ((k : ℝ) * h)) (∫ t : ℝ, f t)
      rw [abs_sub_comm (trapSum f h K) (h * ∑' k : ℤ, f ((k : ℝ) * h))] at h1
      exact h1
    dsimp only [f] at htri
    have hrew1 : 2 * M_line / (Real.exp (2 * Real.pi * s / h) - 1) =
        12 * R ^ 2 * Real.exp (s ^ 2 / 2) / (Real.exp (2 * Real.pi * s / h) - 1) := by dsimp [M_line]; ring
    have hrew2 : 2 * (h * (R ^ 2 * ∑' m : ℕ, stdGauss (((K + 1 + m : ℕ) : ℝ) * h))) ≤ 2 * R ^ 2 / T * stdGauss T := by
      have : 2 * (h * (R ^ 2 * ∑' m : ℕ, stdGauss (((K + 1 + m : ℕ) : ℝ) * h))) =
          2 * R ^ 2 * (h * ∑' m : ℕ, stdGauss (((K + 1 + m : ℕ) : ℝ) * h)) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left htail0 (by positivity : (0 : ℝ) ≤ 2 * R ^ 2)
      linarith [show 2 * R ^ 2 * (stdGauss T / T) = 2 * R ^ 2 / T * stdGauss T by ring]
    linarith

end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport
