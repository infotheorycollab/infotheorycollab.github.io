import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonConditional
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Lean.Util.CollectAxioms

/-! # The logarithmic elliptic remainder in the high-noise expansion -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Asymptotics Filter Set
open scoped Topology

private def ellipticLog (κ : ℝ) : ℝ := Real.log (4 / κ)

private theorem eventually_ellipticLog_ge_one :
    ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ∧ κ < 1 ∧ 1 ≤ ellipticLog κ := by
  have hδ : 0 < min (1 : ℝ) (4 / Real.exp 1) := lt_min one_pos (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with κ hκ hSmall
  change 0 < κ at hκ
  change κ < min (1 : ℝ) (4 / Real.exp 1) at hSmall
  have hOne : κ < 1 := hSmall.trans_le (min_le_left _ _)
  have hRatio : κ < (4 : ℝ) / Real.exp 1 := hSmall.trans_le (min_le_right _ _)
  have hMul : κ * Real.exp 1 ≤ 4 := ((lt_div_iff₀ (Real.exp_pos 1)).mp hRatio).le
  have hExp : Real.exp 1 ≤ 4 / κ := (le_div_iff₀ hκ).mpr <| by
    rwa [mul_comm]
  have h := Real.log_le_log (Real.exp_pos 1) hExp
  rw [Real.log_exp] at h
  exact ⟨hκ, hOne, h⟩

private theorem elliptic_bounded_near_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    f =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) :=
  (hf.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ

private theorem elliptic_one_bigO_log :
    (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] 0] ellipticLog := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ellipticLog_ge_one] with κ h
  simpa only [norm_one, one_mul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h.2.2)] using h.2.2

private theorem elliptic_linear_bigO_log (a b : ℝ) :
    (fun κ => a * ellipticLog κ + b) =O[𝓝[>] 0] ellipticLog := by
  have h := (isBigO_refl ellipticLog (𝓝[>] (0 : ℝ))).const_mul_left a
  exact (h.add (elliptic_one_bigO_log.const_mul_left b)).congr_left fun κ => by rw [mul_one]

private theorem log_one_sub_quadratic_remainder :
    (fun x : ℝ => Real.log (1 - x) + x + x ^ 2 / 2)
      =O[𝓝[>] 0] (fun x : ℝ => x ^ 3) := by
  apply IsBigO.of_bound 2
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
    (show (0 : ℝ) < 1 / 2 by norm_num))] with x hx hHalf
  change 0 < x at hx
  change x < 1 / 2 at hHalf
  have hAbs : |x| < 1 := by rw [abs_of_pos hx]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hAbs 2
  norm_num [Finset.sum_range_succ, abs_of_pos hx] at h
  have h₁ : (1 - x)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - x)).mpr (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.le _)]
  calc
    _ = |(x + x ^ 2 / 2) + Real.log (1 - x)| := by congr 1; ring
    _ ≤ x ^ 3 / (1 - x) := by convert h using 1
    _ ≤ _ := by rw [div_eq_mul_inv, mul_comm 2]; exact mul_le_mul_of_nonneg_left h₁ (by positivity)

/-- The singular term of binary entropy is exact and the analytic remainder
after the quadratic term is of cubic order. -/
theorem binary_entropy_at_zero_remainder :
    (fun x : ℝ => h2 x * Real.log 2 - (x * (1 - Real.log x) - x ^ 2 / 2))
      =O[𝓝[>] 0] (fun x : ℝ => x ^ 3) := by
  have hLinear : (fun x : ℝ => -(1 - x)) =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) :=
    elliptic_bounded_near_zero (by fun_prop)
  have hLog := (hLinear.mul log_one_sub_quadratic_remainder).congr_right fun x => one_mul (x ^ 3)
  have hCubic := (isBigO_refl (fun x : ℝ => x ^ 3) (𝓝[>] (0 : ℝ))).const_mul_left (1 / 2 : ℝ)
  apply (hLog.sub hCubic).congr_left
  intro x
  unfold h2
  rw [div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  unfold Real.binEntropy
  simp only [Real.log_inv]
  ring

private theorem weighted_elliptic_K_remainder (H : EllipticExpansionDLMF) :
    (fun κ : ℝ => (1 - κ ^ 2) * ((2 / Real.pi) * H.K κ) -
      (1 - 3 * κ ^ 2 / 4 - 7 * κ ^ 4 / 64)) =O[𝓝[>] 0] (fun κ : ℝ => κ ^ 6) := by
  let l : Filter ℝ := 𝓝[>] 0
  have hFactor : (fun κ : ℝ => 1 - κ ^ 2) =O[l] (fun _ : ℝ => (1 : ℝ)) :=
    elliptic_bounded_near_zero (by fun_prop)
  have hK := (hFactor.mul H.K_exp).congr_right fun κ => one_mul (κ ^ 6)
  have hExtra := (isBigO_refl (fun κ : ℝ => κ ^ 6) l).const_mul_left (9 / 64 : ℝ)
  exact (hK.sub hExtra).congr_left fun κ => by ring

/-- The exact distance parameter in the elliptic formula. -/
def ellipticEta (H : EllipticExpansionDLMF) (κ : ℝ) : ℝ :=
  (H.E κ - (1 - κ ^ 2) * H.K κ) / (Real.pi * κ)

/-- The elliptic distance offset is κ/4 + κ³/32 up to fifth order. -/
theorem elliptic_eta_remainder (H : EllipticExpansionDLMF) :
    (fun κ : ℝ => ellipticEta H κ - (κ / 4 + κ ^ 3 / 32))
      =O[𝓝[>] 0] (fun κ : ℝ => κ ^ 5) := by
  let l : Filter ℝ := 𝓝[>] 0
  have hDiff :
      (fun κ : ℝ => (2 / Real.pi) * (H.E κ - (1 - κ ^ 2) * H.K κ) -
        (κ ^ 2 / 2 + κ ^ 4 / 16)) =O[l] (fun κ : ℝ => κ ^ 6) :=
    (H.E_exp.sub (weighted_elliptic_K_remainder H)).congr_left fun κ => by ring
  have hProduct := hDiff.mul (isBigO_refl (fun κ : ℝ => (2 * κ)⁻¹) l)
  have hPower : (fun κ : ℝ => κ ^ 6 * (2 * κ)⁻¹) =O[l] (fun κ : ℝ => κ ^ 5) := by
    refine ((isBigO_refl (fun κ : ℝ => κ ^ 5) l).const_mul_left (1 / 2 : ℝ)).congr'
      ?_ (EventuallyEq.rfl)
    filter_upwards [eventually_ellipticLog_ge_one] with κ hκ
    field_simp [hκ.1.ne']
  refine (hProduct.trans hPower).congr' ?_ (EventuallyEq.rfl)
  filter_upwards [eventually_ellipticLog_ge_one] with κ hκ
  unfold ellipticEta
  field_simp [hκ.1.ne', Real.pi_ne_zero]
  ring

/-- The entropy argument after changing from distance to the offset from one half. -/
def tauFromEta (η : ℝ) : ℝ := 1 / 2 - Real.sqrt (1 / 4 - η ^ 2)

/-- The small root of τ(1−τ)=η² differs from η²+η⁴ by order η⁶. -/
theorem tauFromEta_remainder :
    (fun η : ℝ => tauFromEta η - (η ^ 2 + η ^ 4)) =O[𝓝 0] (fun η : ℝ => η ^ 6) := by
  apply IsBigO.of_bound 12
  filter_upwards [Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)] with η hη
  let τ := tauFromEta η
  have hRad : 0 ≤ 1 / 4 - η ^ 2 := by
    nlinarith only [mul_pos (show 0 < η + 1 / 2 by linarith [hη.1])
      (sub_pos.mpr hη.2)]
  have hSqrt : Real.sqrt (1 / 4 - η ^ 2) ≤ 1 / 2 := by
    calc
      _ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg η))
      _ = _ := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hτ₀ : 0 ≤ τ := sub_nonneg.mpr hSqrt
  have hτ₁ : τ ≤ 1 / 2 := sub_le_self _ (Real.sqrt_nonneg _)
  have hIdentity : τ * (1 - τ) = η ^ 2 := by
    calc
      _ = 1 / 4 - (Real.sqrt (1 / 4 - η ^ 2)) ^ 2 := by dsimp [τ, tauFromEta]; ring
      _ = _ := by rw [Real.sq_sqrt hRad]; ring
  have hClose : τ - η ^ 2 = τ ^ 2 := by nlinarith only [hIdentity]
  have hτBound : τ ≤ 2 * η ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - τ by linarith) hτ₀
    rw [hIdentity] at h
    linarith
  have hError : τ - (η ^ 2 + η ^ 4) = τ ^ 2 * (τ + η ^ 2) := by
    calc
      _ = (τ - η ^ 2) * (τ + η ^ 2) := by nlinarith only [hClose]
      _ = _ := by rw [hClose]
  have hτSq : τ ^ 2 ≤ 4 * η ^ 4 := by
    nlinarith only [pow_le_pow_left₀ hτ₀ hτBound 2]
  have hProduct := mul_le_mul hτSq (show τ + η ^ 2 ≤ 3 * η ^ 2 by linarith)
    (add_nonneg hτ₀ (sq_nonneg η)) (by positivity)
  change ‖τ - (η ^ 2 + η ^ 4)‖ ≤ 12 * ‖η ^ 6‖
  rw [hError, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg τ) (add_nonneg hτ₀ (sq_nonneg η))),
    abs_of_nonneg (by positivity : 0 ≤ η ^ 6)]
  nlinarith only [hProduct]

set_option maxHeartbeats 600000 in
/-- The scaled elliptic rate formula has the stated quadratic expansion in
the squared modulus, with the logarithmic third-order remainder. -/
theorem elliptic_J_scaled_remainder (H : EllipticExpansionDLMF) :
    (fun κ : ℝ =>
      let m := κ ^ 2
      let B := Real.log (4 / κ)
      (1 / 4) * B - (1 / 4) * (1 - m) * ((2 / Real.pi) * H.K κ) * H.K' κ -
        (m * (B / 8 + 1 / 16) + m ^ 2 * (5 * B / 128 - 3 / 512)))
      =O[𝓝[>] 0] (fun κ : ℝ => κ ^ 6 * Real.log (4 / κ)) := by
  let B := ellipticLog
  let l : Filter ℝ := 𝓝[>] 0
  let P (κ : ℝ) := 1 - 3 * κ ^ 2 / 4 - 7 * κ ^ 4 / 64
  let Q (κ : ℝ) := B κ + (κ ^ 2 / 4) * (B κ - 1) + (9 * κ ^ 4 / 64) * (B κ - 7 / 6)
  let A (κ : ℝ) := (1 - κ ^ 2) * ((2 / Real.pi) * H.K κ)
  have hP : P =O[l] (fun _ : ℝ => (1 : ℝ)) := elliptic_bounded_near_zero (by dsimp [P]; fun_prop)
  have hQPoly : (fun κ : ℝ => 1 + κ ^ 2 / 4 + (9 * κ ^ 4 / 64)) =O[l] (fun _ : ℝ => (1 : ℝ)) :=
    elliptic_bounded_near_zero (by fun_prop)
  have hQConstContinuous : ContinuousAt (fun κ : ℝ => -(κ ^ 2 / 4) - (9 * κ ^ 4 / 64) * (7 / 6)) 0 :=
    by fun_prop
  have hQConst : (fun κ : ℝ => -(κ ^ 2 / 4) - (9 * κ ^ 4 / 64) * (7 / 6)) =O[l] B :=
    (elliptic_bounded_near_zero hQConstContinuous).trans elliptic_one_bigO_log
  have hQ : Q =O[l] B :=
    (((hQPoly.mul (isBigO_refl B l)).congr_right fun κ => one_mul (B κ)).add hQConst).congr_left
      fun κ => by dsimp [Q]; ring
  have hSix : (fun κ : ℝ => κ ^ 6) =O[l] (fun _ : ℝ => (1 : ℝ)) :=
    elliptic_bounded_near_zero (by fun_prop)
  have hScale : (fun κ : ℝ => κ ^ 6 * B κ) =O[l] B :=
    (hSix.mul (isBigO_refl B l)).congr_right fun κ => one_mul (B κ)
  have hQerr : (fun κ => H.K' κ - Q κ) =O[l] (fun κ => κ ^ 6 * B κ) := H.K'_exp
  have hK' : H.K' =O[l] B :=
    ((hQerr.trans hScale).add hQ).congr_left fun κ => sub_add_cancel _ _
  have hAerr : (fun κ => A κ - P κ) =O[l] (fun κ : ℝ => κ ^ 6) :=
    weighted_elliptic_K_remainder H
  have hProduct : (fun κ => A κ * H.K' κ - P κ * Q κ) =O[l] (fun κ => κ ^ 6 * B κ) := by
    have hSecond := (hP.mul hQerr).congr_right fun κ => one_mul (κ ^ 6 * B κ)
    exact ((hAerr.mul hK').add hSecond).congr_left fun κ => by ring
  have hTwo : (fun κ : ℝ => κ ^ 2) =O[l] (fun _ : ℝ => (1 : ℝ)) :=
    elliptic_bounded_near_zero (by fun_prop)
  have hTail₁ := elliptic_linear_bigO_log (17 / 512) (-77 / 2048)
  have hTail₂ := (hTwo.mul (elliptic_linear_bigO_log (63 / 16384) (-147 / 32768))).congr_right
    fun κ => one_mul (B κ)
  have hTail := (isBigO_refl (fun κ : ℝ => κ ^ 6) l).mul (hTail₁.add hTail₂)
  refine ((hProduct.const_mul_left (-1 / 4 : ℝ)).add hTail).congr_left ?_
  intro κ
  dsimp [A, P, Q, B, ellipticLog]
  ring

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``elliptic_eta_remainder, ``tauFromEta_remainder, ``binary_entropy_at_zero_remainder,
      ``elliptic_J_scaled_remainder] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
