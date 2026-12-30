import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier inversion for lattice atoms and the two peak integrals
-/

open scoped BigOperators Real
open Finset MeasureTheory intervalIntegral

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

/-- Unit phase. -/
noncomputable def ph (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

lemma norm_ph (θ : ℝ) : ‖ph θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
lemma ph_add (a b : ℝ) : ph (a + b) = ph a * ph b := by
  simp [ph, add_mul, Complex.exp_add]
@[simp] lemma ph_zero : ph 0 = 1 := by simp [ph]
lemma continuous_ph : Continuous ph := by unfold ph; fun_prop

lemma integral_ph (k : ℤ) :
    ∫ u in (-π)..π, ph (u * k) = if k = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
    ring
  · have hc : (k : ℂ) * Complex.I ≠ 0 := by simp [h]
    have e : ∀ u : ℝ, ph (u * k) = Complex.exp ((k : ℂ) * Complex.I * u) := by
      intro u; unfold ph; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((k : ℂ) * Complex.I * (π : ℝ)) =
        Complex.exp ((k : ℂ) * Complex.I * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

/-- Fourier inversion for one lattice variable with complex weights. -/
lemma atom_inversion {ι : Type*} [Fintype ι] (w : ι → ℂ) (N : ι → ℕ) (j : ℕ) :
    ((2 * π : ℝ) : ℂ) * ∑ i, (if N i = j then w i else 0) =
      ∫ u in (-π)..π, ph (u * (-(j : ℤ) : ℤ)) * ∑ i, w i * ph (u * N i) := by
  have e : ∀ u : ℝ, ph (u * (-(j : ℤ) : ℤ)) * ∑ i, w i * ph (u * N i) =
      ∑ i, w i * ph (u * ((N i : ℤ) - (j : ℤ) : ℤ)) := by
    intro u
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← ph_add]
    congr 2
    push_cast
    ring
  simp_rw [e]
  have hint : ∀ i ∈ (univ : Finset ι), IntervalIntegrable
      (fun u : ℝ => w i * ph (u * ((N i : ℤ) - (j : ℤ) : ℤ))) volume (-π) π := fun i _ =>
    Continuous.intervalIntegrable (continuous_const.mul
      (continuous_ph.comp (continuous_id.mul continuous_const))) _ _
  rw [intervalIntegral.integral_finsetSum hint]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_ph]
  by_cases h : N i = j
  · simp [h]; ring
  · have : ((N i : ℤ) - (j : ℤ)) ≠ 0 := by omega
    simp [h, this]

/-- Bound for an atom by the integral of a majorant of the characteristic function. -/
lemma norm_atom_le {ι : Type*} [Fintype ι] (w : ι → ℂ) (N : ι → ℕ) (j : ℕ) {g : ℝ → ℝ}
    (hg : Continuous g) (h : ∀ u, ‖∑ i, w i * ph (u * N i)‖ ≤ g u) :
    2 * π * ‖∑ i, (if N i = j then w i else 0)‖ ≤ ∫ u in (-π)..π, g u := by
  have h1 := congrArg norm (atom_inversion w N j)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  rw [h1]
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])).trans ?_
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) ?_
    (hg.intervalIntegrable _ _) fun u _ => ?_
  · refine Continuous.intervalIntegrable (Continuous.norm (Continuous.mul
      (continuous_ph.comp (by fun_prop)) ?_)) _ _
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_ph.comp (by fun_prop))
  · rw [norm_mul, norm_ph, one_mul]; exact h u

/-- The peak integral. -/
noncomputable def peak (K : ℝ) : ℝ := ∫ θ in (-π)..π, Real.exp (-(K * (1 - Real.cos θ)))

lemma peak_nonneg (K : ℝ) : 0 ≤ peak K :=
  intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => (Real.exp_pos _).le

/-- `∫ exp(-K(1-cos θ)) ≤ π √(π/(2K))`. -/
lemma peak_le {K : ℝ} (hK : 0 < K) : peak K ≤ π * Real.sqrt (π / (2 * K)) := by
  have hb : 0 < 2 * K / π ^ 2 := by positivity
  have h1 : peak K ≤ ∫ θ in (-π)..π, Real.exp (-(2 * K / π ^ 2) * θ ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun θ hθ => ?_
    apply Real.exp_le_exp.2
    have hc := Real.cos_le_one_sub_mul_cos_sq (abs_le.2 hθ)
    have : K * (2 / π ^ 2 * θ ^ 2) ≤ K * (1 - Real.cos θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hK.le
    have e : K * (2 / π ^ 2 * θ ^ 2) = 2 * K / π ^ 2 * θ ^ 2 := by ring
    linarith
  refine h1.trans ?_
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine (setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).trans ?_
  rw [integral_gaussian]
  have e : π / (2 * K / π ^ 2) = π ^ 2 * (π / (2 * K)) := by field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]

/-- A doubled and shifted argument gives the same peak integral. -/
lemma peak_double (K φ : ℝ) :
    ∫ u in (-π)..π, Real.exp (-(K * (1 - Real.cos (2 * u + φ)))) = peak K := by
  let f : ℝ → ℝ := fun θ => Real.exp (-(K * (1 - Real.cos θ)))
  have hf : Function.Periodic f (2 * π) := fun θ => by simp [f, Real.cos_add_two_pi]
  have hc : Continuous f := by fun_prop
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hc.intervalIntegrable a b
  have h1 : ∫ u in (-π)..π, f (2 * u + φ) = (2 : ℝ)⁻¹ • ∫ θ in (2 * (-π) + φ)..(2 * π + φ), f θ :=
    intervalIntegral.integral_comp_mul_add f (by norm_num) φ
  have hper : ∀ a, ∫ θ in a..(a + 2 * π), f θ = peak K := by
    intro a
    rw [hf.intervalIntegral_add_eq a (-π), show -π + 2 * π = π by ring]
    rfl
  have h2 : ∫ θ in (2 * (-π) + φ)..(2 * π + φ), f θ = 2 * peak K := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (2 * (-π) + φ + 2 * π)) (hi _ _),
      hper]
    have : 2 * π + φ = (2 * (-π) + φ + 2 * π) + 2 * π := by ring
    rw [this, hper]
    ring
  change ∫ u in (-π)..π, f (2 * u + φ) = _
  rw [h1, h2, smul_eq_mul]
  ring

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
