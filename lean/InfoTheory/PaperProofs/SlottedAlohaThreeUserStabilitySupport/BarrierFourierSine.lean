import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BarrierDiskWeight
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Lean.Util.CollectAxioms

/-! Fourier coefficients of real odd boundary data give the real
Taylor coefficients of its analytic phase on the disk. -/

open Complex MeasureTheory Metric Set
open scoped ComplexConjugate

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unit_fourier_neg_argument (n : ℤ) (x : AddCircle (1 : ℝ)) :
    fourier n (-x) = fourier (-n) x := by
  simp only [fourier_apply, smul_neg, neg_smul]

private theorem unit_fourier_pow (n : ℕ) (x : AddCircle (1 : ℝ)) :
    fourier (n : ℤ) x = (fourier 1 x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.natCast_succ, fourier_add, ih, pow_succ]

private theorem odd_fourier_neg (f : C(AddCircle (1 : ℝ), ℂ))
    (hodd : ∀ x, f (-x) = -f x) (n : ℤ) :
    fourierCoeff f (-n) = -fourierCoeff f n := by
  simp only [fourierCoeff, neg_neg, smul_eq_mul]
  calc
    (∫ x, fourier n x * f x ∂AddCircle.haarAddCircle) =
        ∫ x, fourier n (-x) * f (-x) ∂AddCircle.haarAddCircle := by
      symm
      exact integral_neg_eq_self (fun x : AddCircle (1 : ℝ) => fourier n x * f x)
        AddCircle.haarAddCircle
    _ = -(∫ x, fourier (-n) x * f x ∂AddCircle.haarAddCircle) := by
      simp only [unit_fourier_neg_argument, hodd, mul_neg, integral_neg]

private theorem real_fourier_neg (f : C(AddCircle (1 : ℝ), ℂ))
    (hreal : ∀ x, (f x).im = 0) (n : ℤ) :
    fourierCoeff f (-n) = conj (fourierCoeff f n) := by
  have hf (x : AddCircle (1 : ℝ)) : conj (f x) = f x := by
    apply Complex.ext <;> simp [hreal x]
  simp only [fourierCoeff, neg_neg, smul_eq_mul, ← integral_conj, map_mul, map_neg,
    ← fourier_neg, neg_neg, hf]

/-- Real Taylor coefficients for the analytic series of the sine phase. -/
noncomputable def barrierSineCoefficient (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℕ) : ℝ :=
  -2 * (fourierCoeff f n).im

theorem barrier_sine_coefficient_norm_le (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℕ) :
    ‖barrierSineCoefficient f n‖ ≤ 2 * ‖fourierCoeff f n‖ := by
  simp only [barrierSineCoefficient, norm_mul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)

private theorem sine_coefficients_summable (f : C(AddCircle (1 : ℝ), ℂ))
    (hs : Summable (fun n : ℤ => ‖fourierCoeff f n‖)) :
    Summable (fun n => ‖barrierSineCoefficient f n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (barrier_sine_coefficient_norm_le f)
    ((hs.comp_injective Int.ofNat_injective).mul_left 2)

/-- For real odd data the explicit sine coefficients give precisely the
imaginary boundary trace of their Taylor series. -/
theorem barrier_real_sine_coefficients_explicit (f : C(AddCircle (1 : ℝ), ℂ))
    (hodd : ∀ x, f (-x) = -f x) (hreal : ∀ x, (f x).im = 0)
    (hs : Summable (fun n : ℤ => ‖fourierCoeff f n‖)) :
    ∀ x, (barrierPhaseSeries (barrierSineCoefficient f) (fourier 1 x)).im = (f x).re := by
  let c := fourierCoeff f
  let a := barrierSineCoefficient f
  have hc (n : ℤ) : (c n).re = 0 := by
    have hn := (odd_fourier_neg f hodd n).symm.trans (real_fourier_neg f hreal n)
    have hr := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.conj_re] at hr
    change (c n).re = 0
    linarith only [hr]
  have hc0 : c 0 = 0 := by
    have h := odd_fourier_neg f hodd (0 : ℤ)
    change c (-(0 : ℤ)) = -c 0 at h
    rw [neg_zero] at h
    linear_combination (1/2 : ℂ)*h
  have ha : Summable (fun n => ‖a n‖) := sine_coefficients_summable f hs
  intro x
  let z := fourier 1 x
  let G := fun n : ℤ => c n * fourier n x
  have hG : HasSum G (f x) := by
    simpa only [G,c,smul_eq_mul] using
      has_pointwise_sum_fourier_series_of_summable hs.of_norm x
  have hp : Summable fun n : ℕ+ => G n := by
    apply hG.summable.comp_injective
    exact Int.ofNat_injective.comp PNat.coe_injective
  have hm : Summable fun n : ℕ+ => G (-n) := by
    apply hG.summable.comp_injective
    exact neg_injective.comp (Int.ofNat_injective.comp PNat.coe_injective)
  have hpair (n : ℕ+) : (G n + G (-n)).re = (((a n : ℝ) : ℂ)*z^(n : ℕ)).im := by
    dsimp only [G]
    rw [show c (-(n : ℤ)) = -c n from odd_fourier_neg f hodd n,
      fourier_neg, unit_fourier_pow]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, hc, zero_mul, zero_sub, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, a, barrierSineCoefficient]
    ring
  have hseries : Summable fun n : ℕ => ((a n : ℝ) : ℂ)*z^n := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ha
    simp [norm_mul, norm_pow, z, fourier_apply, Circle.norm_coe]
  have hz0 : a 0 = 0 := by simp [a,barrierSineCoefficient,show fourierCoeff f 0 = 0 from hc0]
  calc
    (barrierPhaseSeries a (fourier 1 x)).im = ∑' n : ℕ, (((a n : ℝ) : ℂ)*z^n).im :=
      Complex.im_tsum hseries
    _ = ∑' n : ℕ+, (((a n : ℝ) : ℂ)*z^(n : ℕ)).im := by
      symm
      exact tsum_pnat_eq_tsum_of_eq_zero
        (f := fun n : ℕ => (((a n : ℝ) : ℂ)*z^n).im) (by simp [hz0])
    _ = ∑' n : ℕ+, (G n + G (-n)).re := tsum_congr fun n => (hpair n).symm
    _ = (f x).re := by
      rw [← Complex.re_tsum (hp.add hm), hp.tsum_add hm]
      -- The sum over nonzero frequencies has no constant term.
      have hzero : G 0 = 0 := by simp [G,hc0]
      simpa only [hzero,zero_add, hG.tsum_eq] using
        congrArg Complex.re (tsum_int_eq_zero_add_tsum_pnat hG.summable).symm

/-- An absolutely summable real odd Fourier series has a representation
as the imaginary boundary trace of a Taylor series with real coefficients. -/
theorem barrier_real_sine_coefficients (f : C(AddCircle (1 : ℝ), ℂ))
    (hodd : ∀ x, f (-x) = -f x) (hreal : ∀ x, (f x).im = 0)
    (hs : Summable (fun n : ℤ => ‖fourierCoeff f n‖)) :
    ∃ a : ℕ → ℝ, Summable (fun n => ‖a n‖) ∧
      ∀ x, (barrierPhaseSeries a (fourier 1 x)).im = (f x).re :=
  ⟨barrierSineCoefficient f, sine_coefficients_summable f hs,
    barrier_real_sine_coefficients_explicit f hodd hreal hs⟩

open Lean Elab Command in
run_cmd do
  for n in [``barrierSineCoefficient, ``barrier_sine_coefficient_norm_le,
      ``barrier_real_sine_coefficients_explicit, ``barrier_real_sine_coefficients] do
    let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless axioms.isEmpty do
      throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
