import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Lean.Util.CollectAxioms

/-! An analytic extension that maps the real axis to the real axis and
the upper side to the upper side has a simple boundary differential. -/

open Complex Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem tendency_along_ray (v : ℂ) :
    Tendsto (fun t : ℝ => (t : ℂ)*v) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * v) 0 :=
    (Complex.continuous_ofReal.mul (continuous_const (y := v))).continuousAt
  simpa only [Complex.ofReal_zero, zero_mul] using
    hc.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

theorem barrier_real_boundary_derivative_ne {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hzero : f 0 = 0) (hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0)
    (hreal : ∀ᶠ z in 𝓝 (0 : ℂ), z.im = 0 → (f z).im = 0)
    (hupper : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < z.im → 0 ≤ (f z).im) :
    deriv f 0 ≠ 0 := by
  obtain ⟨m,w,hw,hw0,heq⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h := heq.self_of_nhds
    exact hw0 (by simpa [hzero] using h.symm)
  by_cases hm : m = 1
  · have hlocal : f =ᶠ[𝓝 (0 : ℂ)] (id * w) := by
      filter_upwards [heq] with z hz
      change f z = z * w z
      simpa only [hm, sub_zero, pow_one, smul_eq_mul] using hz
    have h := (hasDerivAt_id (0 : ℂ)).mul hw.differentiableAt.hasDerivAt
    have hd : deriv f 0 = w 0 := by
      simpa only [id_eq, one_mul, zero_mul, add_zero] using (h.congr_of_eventuallyEq hlocal).deriv
    exact hd.trans_ne hw0
  have hm2 : 2 ≤ m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  have hRay1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [mul_one] using tendency_along_ray 1
  have hwR : (w 0).im = 0 := by
    have hC := (Complex.continuous_im.continuousAt.comp hw.continuousAt).tendsto.comp hRay1
    have hEvent : (fun t : ℝ => (w (t : ℂ)).im) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0) := by
      filter_upwards [hpos,hRay1.eventually hreal,hRay1.eventually heq] with t ht htR htE
      have hi := congrArg Complex.im htE
      simp only [sub_zero,smul_eq_mul,← Complex.ofReal_pow,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hi
      have h0 := htR (Complex.ofReal_im t)
      rw [h0,eq_comm,mul_eq_zero] at hi
      exact hi.resolve_left (pow_ne_zero m ht.ne')
    exact tendsto_nhds_unique hC (tendsto_const_nhds.congr' hEvent.symm)
  have hsign (v : ℂ) (hvi : 0 < v.im) : 0 ≤ (v^m*w 0).im := by
    have hRay := tendency_along_ray v
    have hC := (Complex.continuous_im.continuousAt.comp
      (hw.continuousAt.const_mul (v ^ m))).tendsto.comp hRay
    have hTest : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), 0 ≤ (v^m*w ((t : ℂ)*v)).im := by
      filter_upwards [hpos,hRay.eventually hupper,hRay.eventually heq] with t ht htU htE
      have hu := htU (show 0 < ((t : ℂ)*v).im by simp [Complex.mul_im,ht,hvi])
      rw [htE, sub_zero, smul_eq_mul, mul_pow, mul_assoc, ← Complex.ofReal_pow,
        Complex.im_ofReal_mul] at hu
      exact nonneg_of_mul_nonneg_right hu (pow_pos ht m)
    exact ge_of_tendsto hC hTest
  have hSign (a : ℝ) (ha : 0 < a) (ham : a < Real.pi*m) :
      0 ≤ (Complex.exp ((a : ℂ)*I)*w 0).im := by
    let θ := a/(m : ℝ)
    have hθ₀ : 0 < θ := by dsimp [θ]; positivity
    have hθ₁ : θ < Real.pi := (div_lt_iff₀ (by positivity)).2 ham
    let v := Complex.exp ((θ : ℂ)*I)
    have hv : 0 < v.im := by
      dsimp [v]
      rw [Complex.exp_mul_I]
      simpa only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.sin_ofReal_re] using
        Real.sin_pos_of_pos_of_lt_pi hθ₀ hθ₁
    have hvpow : v^m = Complex.exp ((a : ℂ)*I) := by
      dsimp only [v,θ]
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      field_simp [Nat.cast_ne_zero.mpr hm0] <;> ring
    rw [← hvpow]
    exact hsign v hv
  have hposR := hSign (Real.pi/2) (by positivity) (by nlinarith only [Real.pi_pos,hmR])
  have hnegR := hSign (3*Real.pi/2) (by positivity) (by nlinarith only [Real.pi_pos,hmR])
  have hnegExp : Complex.exp (((3*Real.pi/2 : ℝ) : ℂ)*I) = -I := by
    rw [show (((3*Real.pi/2 : ℝ) : ℂ)*I) = (Real.pi : ℂ)*I+(Real.pi : ℂ)/2*I by push_cast; ring,
      Complex.exp_add,Complex.exp_pi_mul_I,Complex.exp_pi_div_two_mul_I,neg_one_mul]
  rw [hnegExp,neg_mul,Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    zero_add] at hnegR
  push_cast at hposR
  rw [Complex.exp_pi_div_two_mul_I,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    zero_add] at hposR
  exact False.elim (hw0 (Complex.ext (by simp; linarith only [hposR,hnegR]) (by simpa using hwR)))

open Lean Elab Command in
run_cmd do
  let n := ``barrier_real_boundary_derivative_ne
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
