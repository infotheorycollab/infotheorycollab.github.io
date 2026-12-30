import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EllipticRemainder
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Composition of the small-modulus distance and entropy arguments -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Asymptotics Filter
open scoped Topology

private theorem power_tendsto_from_right {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun x : ℝ => x ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hId : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_pow hk] using hId.pow k

private theorem polynomial_bigO_pow {a b : ℕ} (hab : a ≤ b) :
    (fun x : ℝ => x ^ b) =O[𝓝[>] 0] (fun x : ℝ => x ^ a) := by
  apply IsBigO.of_bound 1
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with x hx hx₁
  change 0 < x at hx
  change x < 1 at hx₁
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.le _)] using
    pow_le_pow_of_le_one hx.le hx₁.le hab

private theorem elliptic_eta_bigO (H : EllipticExpansionDLMF) :
    ellipticEta H =O[𝓝[>] 0] (fun x : ℝ => x) := by
  let l : Filter ℝ := 𝓝[>] 0
  have hCube : (fun x : ℝ => x ^ 3) =O[l] (fun x : ℝ => x) := by
    simpa only [pow_one] using (polynomial_bigO_pow (show 1 ≤ 3 by decide))
  have hFifth : (fun x : ℝ => x ^ 5) =O[l] (fun x : ℝ => x) := by
    simpa only [pow_one] using (polynomial_bigO_pow (show 1 ≤ 5 by decide))
  have hLinear := (isBigO_refl (fun x : ℝ => x) l).const_mul_left (1 / 4 : ℝ)
  have hCubic := hCube.const_mul_left (1 / 32 : ℝ)
  exact (((elliptic_eta_remainder H).trans hFifth).add (hLinear.add hCubic)).congr_left
    fun x => by ring

private theorem elliptic_eta_squared (H : EllipticExpansionDLMF) :
    (fun x => ellipticEta H x ^ 2 - (x ^ 2 / 16 + x ^ 4 / 64))
      =O[𝓝[>] 0] (fun x : ℝ => x ^ 6) := by
  let l : Filter ℝ := 𝓝[>] 0
  let P (x : ℝ) := x / 4 + x ^ 3 / 32
  have hCube : (fun x : ℝ => x ^ 3) =O[l] (fun x : ℝ => x) := by
    simpa only [pow_one] using (polynomial_bigO_pow (show 1 ≤ 3 by decide))
  have hP : P =O[l] (fun x : ℝ => x) := by
    refine (((isBigO_refl (fun x : ℝ => x) l).const_mul_left (1 / 4 : ℝ)).add
      (hCube.const_mul_left (1 / 32 : ℝ))).congr_left (fun x => ?_)
    dsimp [P]
    ring
  have hSum := (elliptic_eta_bigO H).add hP
  have hDiff : (fun x => ellipticEta H x - P x) =O[l] (fun x : ℝ => x ^ 5) :=
    elliptic_eta_remainder H
  have hSq : (fun x => (ellipticEta H x - P x) * (ellipticEta H x + P x))
      =O[l] (fun x : ℝ => x ^ 6) :=
    (hDiff.mul hSum).congr_right fun x => (pow_succ x 5).symm
  have hTail := (isBigO_refl (fun x : ℝ => x ^ 6) l).const_mul_left (1 / 1024 : ℝ)
  refine (hSq.add hTail).congr_left ?_
  intro x
  dsimp [P]
  ring

/-- The small entropy argument at the actual elliptic distance has the
two printed coefficients in powers of the squared modulus. -/
theorem elliptic_entropy_argument_remainder (H : EllipticExpansionDLMF) :
    (fun x => tauFromEta (ellipticEta H x) - (x ^ 2 / 16 + 5 * x ^ 4 / 256))
      =O[𝓝[>] 0] (fun x : ℝ => x ^ 6) := by
  let l : Filter ℝ := 𝓝[>] 0
  let e := ellipticEta H
  have hEta : e =O[l] (fun x : ℝ => x) := elliptic_eta_bigO H
  have hId : Tendsto (fun x : ℝ => x) l (𝓝 0) := nhdsWithin_le_nhds
  have hEta0 : Tendsto e l (𝓝 0) := hEta.trans_tendsto hId
  have hSix : (fun x : ℝ => e x ^ 6) =O[l] (fun x : ℝ => x ^ 6) := hEta.pow 6
  have hTau := (tauFromEta_remainder.comp_tendsto hEta0).trans hSix
  have hTwo : (fun x : ℝ => e x ^ 2) =O[l] (fun x : ℝ => x ^ 2) := hEta.pow 2
  have hSq : (fun x : ℝ => e x ^ 2 - (x ^ 2 / 16 + x ^ 4 / 64))
      =O[l] (fun x : ℝ => x ^ 6) := elliptic_eta_squared H
  have hFourth : (fun x : ℝ => e x ^ 2 - x ^ 2 / 16) =O[l] (fun x : ℝ => x ^ 4) := by
    have hPoly := (isBigO_refl (fun x : ℝ => x ^ 4) l).const_mul_left (1 / 64 : ℝ)
    exact ((hSq.trans (polynomial_bigO_pow (show 4 ≤ 6 by decide))).add hPoly).congr_left
      fun x => by ring
  have hSum : (fun x : ℝ => e x ^ 2 + x ^ 2 / 16) =O[l] (fun x : ℝ => x ^ 2) := by
    have hPoly := (isBigO_refl (fun x : ℝ => x ^ 2) l).const_mul_left (1 / 16 : ℝ)
    exact (hTwo.add hPoly).congr_left fun x => by ring
  have hPowFour : (fun x : ℝ => e x ^ 4 - x ^ 4 / 256) =O[l] (fun x : ℝ => x ^ 6) := by
    exact (((hFourth.mul hSum).congr_right fun x => by ring).congr_left fun x => by ring)
  refine ((hTau.add hSq).add hPowFour).congr_left ?_
  intro x
  dsimp only [Function.comp_apply, e]
  ring

private theorem log_one_add_linear_remainder :
    (fun u : ℝ => Real.log (1 + u) - u) =O[𝓝 0] (fun u : ℝ => u ^ 2) := by
  apply IsBigO.of_bound 2
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
  have huLeft : -(1 / 2 : ℝ) < u := by
    rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
    exact hu.1
  have huAbs : |u| < 1 / 2 := abs_lt.mpr ⟨huLeft, hu.2⟩
  have hnAbs : |(-u)| < 1 := by rw [abs_neg]; linarith
  have hRemainder := Real.abs_log_sub_add_sum_range_le hnAbs 1
  have hDen : 0 < 1 - |u| := by linarith
  have hTwo : (1 - |u|)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hDen).mpr (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
  have hAbsSq : |u| ^ 2 = u ^ 2 := sq_abs _
  have hBound : |Real.log (1 + u) - u| ≤ u ^ 2 / (1 - |u|) := by
    rw [show Real.log (1 + u) - u = -u + Real.log (1 + u) by ring]
    simpa [abs_neg, hAbsSq, sub_neg_eq_add, Finset.sum_range_succ] using hRemainder
  exact hBound.trans (by
    rw [div_eq_mul_inv, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hTwo (sq_nonneg _))

private theorem log_elliptic_entropy_argument (H : EllipticExpansionDLMF) :
    (∀ᶠ x : ℝ in 𝓝[>] 0, 0 < tauFromEta (ellipticEta H x)) ∧
    ((fun x => Real.log (tauFromEta (ellipticEta H x)) -
      (-2 * Real.log (4 / x) + 5 * x ^ 2 / 16))
      =O[𝓝[>] 0] (fun x : ℝ => x ^ 4)) := by
  let l : Filter ℝ := 𝓝[>] 0
  let T (x : ℝ) := tauFromEta (ellipticEta H x)
  let u (x : ℝ) := 16 * T x / x ^ 2 - 1
  have hPos : ∀ᶠ x : ℝ in l, 0 < x := self_mem_nhdsWithin
  have hS := (elliptic_entropy_argument_remainder H).mul
    (isBigO_refl (fun x : ℝ => 16 / x ^ 2) l)
  have hU : (fun x => u x - 5 * x ^ 2 / 16) =O[l] (fun x : ℝ => x ^ 4) := by
    have hScale : (fun x : ℝ => x ^ 6 * (16 / x ^ 2)) =O[l] (fun x : ℝ => x ^ 4) := by
      refine ((isBigO_refl (fun x : ℝ => x ^ 4) l).const_mul_left (16 : ℝ)).congr'
        ?_ (EventuallyEq.rfl)
      filter_upwards [hPos] with x hx
      field_simp [hx.ne']
    refine (hS.trans hScale).congr' ?_ (EventuallyEq.rfl)
    filter_upwards [hPos] with x hx
    dsimp [u, T]
    field_simp [hx.ne']
    ring
  have huBound : u =O[l] (fun x : ℝ => x ^ 2) := by
    have hDirect := (isBigO_refl (fun x : ℝ => x ^ 2) l).const_mul_left (5 / 16 : ℝ)
    exact ((hU.trans (polynomial_bigO_pow (show 2 ≤ 4 by decide))).add hDirect).congr_left
      fun x => by ring
  have hu0 : Tendsto u l (𝓝 0) := huBound.trans_tendsto (power_tendsto_from_right (by decide : 2 ≠ 0))
  have hUSquare : (fun x : ℝ => u x ^ 2) =O[l] (fun x : ℝ => x ^ 4) :=
    (huBound.pow 2).congr_right fun x => by ring
  have hLog := (log_one_add_linear_remainder.comp_tendsto hu0).trans hUSquare
  have hShape (x : ℝ) (hx : 0 < x) : T x = (x ^ 2 / 16) * (1 + u x) := by
    dsimp [u]
    field_simp [hx.ne']
    ring
  have huSmall := hu0.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  refine ⟨?_, ?_⟩
  · filter_upwards [hPos, huSmall] with x hx hu
    change 0 < T x
    rw [hShape x hx]
    exact mul_pos (by positivity) (by linarith)
  refine (hLog.add hU).congr' ?_ (EventuallyEq.rfl)
  filter_upwards [hPos, huSmall] with x hx hu
  have hBase : Real.log (x ^ 2 / 16) = -2 * Real.log (4 / x) := by
    rw [Real.log_div (pow_ne_zero _ hx.ne') (by norm_num), Real.log_pow,
      Real.log_div (by norm_num) hx.ne', show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    ring
  change (Real.log (1 + u x) - u x) + (u x - 5 * x ^ 2 / 16) =
    Real.log (T x) - (-2 * Real.log (4 / x) + 5 * x ^ 2 / 16)
  rw [hShape x hx, Real.log_mul (by positivity) (by linarith), hBase]
  ring

private theorem one_bigO_elliptic_log :
    (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] 0] (fun x : ℝ => Real.log (4 / x)) := by
  have hInv := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hLog : Tendsto (fun x : ℝ => Real.log (4 / x)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, div_eq_mul_inv] using Real.tendsto_log_atTop.comp hInv
  apply IsBigO.of_bound 1
  filter_upwards [hLog.eventually_ge_atTop 1] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using hx

private theorem pow_bigO_elliptic_log (k : ℕ) :
    (fun x : ℝ => x ^ k) =O[𝓝[>] 0] (fun x : ℝ => Real.log (4 / x)) := by
  have hPower : Tendsto (fun x : ℝ => x ^ k) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ k)) :=
    (continuousAt_id.pow k).tendsto.mono_left nhdsWithin_le_nhds
  exact (hPower.isBigO_one ℝ).trans one_bigO_elliptic_log

private theorem sixth_order_bigO_elliptic_remainder :
    (fun x : ℝ => x ^ 6) =O[𝓝[>] 0] (fun x : ℝ => x ^ 6 * Real.log (4 / x)) :=
  ((isBigO_refl (fun x : ℝ => x ^ 6) (𝓝[>] (0 : ℝ))).mul one_bigO_elliptic_log).congr_left
    fun x => mul_one (x ^ 6)

set_option maxHeartbeats 600000 in
/-- Binary entropy at the elliptic MRRW argument, with the printed cubically
small logarithmic remainder in the squared modulus. -/
theorem elliptic_entropy_scaled_remainder (H : EllipticExpansionDLMF) :
    (fun x =>
      let B := Real.log (4 / x)
      h2 (tauFromEta (ellipticEta H x)) * Real.log 2 -
        (x ^ 2 * (B / 8 + 1 / 16) + x ^ 4 * (5 * B / 128 - 1 / 512)))
      =O[𝓝[>] 0] (fun x : ℝ => x ^ 6 * Real.log (4 / x)) := by
  let l : Filter ℝ := 𝓝[>] 0
  let B (x : ℝ) := Real.log (4 / x)
  let T (x : ℝ) := tauFromEta (ellipticEta H x)
  let P (x : ℝ) := x ^ 2 / 16 + 5 * x ^ 4 / 256
  let Q (x : ℝ) := -2 * B x + 5 * x ^ 2 / 16
  have hPoly := (isBigO_refl (fun x : ℝ => x ^ 2) l).const_mul_left (1 / 16 : ℝ)
  have hPoly4 := (isBigO_refl (fun x : ℝ => x ^ 4) l).const_mul_left (5 / 256 : ℝ)
  have hP : P =O[l] (fun x : ℝ => x ^ 2) :=
    (hPoly.add (hPoly4.trans (polynomial_bigO_pow (show 2 ≤ 4 by decide)))).congr_left
      fun x => by dsimp [P]; ring
  have hTerror : (fun x => T x - P x) =O[l] (fun x : ℝ => x ^ 6) :=
    elliptic_entropy_argument_remainder H
  have hT : T =O[l] (fun x : ℝ => x ^ 2) :=
    ((hTerror.trans (polynomial_bigO_pow (show 2 ≤ 6 by decide))).add hP).congr_left
      fun _ => sub_add_cancel _ _
  have hT0 : Tendsto T l (𝓝 0) := hT.trans_tendsto (power_tendsto_from_right (by decide : 2 ≠ 0))
  obtain ⟨hTpos, hLog⟩ := log_elliptic_entropy_argument H
  have hT0right : Tendsto T l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hT0, hTpos⟩
  have hTCube : (fun x => T x ^ 3) =O[l] (fun x : ℝ => x ^ 6) :=
    (hT.pow 3).congr_right fun x => (pow_mul x 2 3).symm
  have hEntropy := (binary_entropy_at_zero_remainder.comp_tendsto hT0right).trans hTCube
  have hQ : Q =O[l] B :=
    (((isBigO_refl B l).const_mul_left (-2 : ℝ)).add
      ((pow_bigO_elliptic_log 2).const_mul_left (5 / 16 : ℝ))).congr_left
      fun x => by dsimp [Q]; ring
  have hLogT : (fun x => Real.log (T x)) =O[l] B :=
    ((hLog.trans (pow_bigO_elliptic_log 4)).add hQ).congr_left fun _ => sub_add_cancel _ _
  have hOneLog : (fun x => 1 - Real.log (T x)) =O[l] B := one_bigO_elliptic_log.sub hLogT
  have hProduct :
      (fun x => T x * (1 - Real.log (T x)) - P x * (1 - Q x))
        =O[l] (fun x => x ^ 6 * B x) := by
    have hFirst := hTerror.mul hOneLog
    have hSecond : (fun x => P x * (Real.log (T x) - Q x)) =O[l] (fun x : ℝ => x ^ 6) :=
      (hP.mul hLog).congr_right fun x => (pow_add x 2 4).symm
    exact (hFirst.sub (hSecond.trans sixth_order_bigO_elliptic_remainder)).congr_left fun x => by ring
  have hTlow : (fun x => T x - x ^ 2 / 16) =O[l] (fun x : ℝ => x ^ 4) :=
    ((hTerror.trans (polynomial_bigO_pow (show 4 ≤ 6 by decide))).add hPoly4).congr_left
      fun x => by dsimp [P]; ring
  have hTplus : (fun x => T x + x ^ 2 / 16) =O[l] (fun x : ℝ => x ^ 2) :=
    (hT.add hPoly).congr_left fun x => by ring
  have hSq : (fun x => T x ^ 2 - x ^ 4 / 256) =O[l] (fun x : ℝ => x ^ 6) :=
    ((hTlow.mul hTplus).congr_right fun x => by ring).congr_left fun x => by ring
  have hTail := (isBigO_refl (fun x : ℝ => x ^ 6) l).const_mul_left (-25 / 4096 : ℝ)
  have hError := ((hEntropy.trans sixth_order_bigO_elliptic_remainder).add hProduct).sub
    ((hSq.trans sixth_order_bigO_elliptic_remainder).const_mul_left (1 / 2 : ℝ))
  refine (hError.add (hTail.trans sixth_order_bigO_elliptic_remainder)).congr_left ?_
  intro x
  dsimp only [Function.comp_apply, P, Q, B, T]
  ring

/-- The logarithmic terms of the two expansions cancel at the elliptic distance. -/
theorem elliptic_rate_gap_remainder (H : EllipticExpansionDLMF) (J : ℝ → ℝ)
    (hJ : ∀ x : ℝ, 0 < x → x < 1 →
      J (1 / 2 - ellipticEta H x) =
        1 / 2 - ((1 / 4) * Real.log x +
          (1 - x ^ 2) * H.K x * H.K' x / (2 * Real.pi)) / Real.log 2) :
    (fun x => (h2 (tauFromEta (ellipticEta H x)) - J (1 / 2 - ellipticEta H x)) * Real.log 2 -
        x ^ 4 / 256)
      =O[𝓝[>] 0] (fun x : ℝ => x ^ 6 * Real.log (4 / x)) := by
  have hE := elliptic_entropy_scaled_remainder H
  have hRate := elliptic_J_scaled_remainder H
  refine (hE.sub hRate).congr' ?_ (EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with x hx hx₁
  change 0 < x at hx
  change x < 1 at hx₁
  have hB : Real.log (4 / x) = 2 * Real.log 2 - Real.log x := by
    rw [Real.log_div (by norm_num) hx.ne', show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  dsimp only
  rw [hJ x hx hx₁, hB]
  field_simp [(Real.log_pos one_lt_two).ne', Real.pi_ne_zero]
  ring

private theorem elliptic_eta_ratio (H : EllipticExpansionDLMF) :
    Tendsto (fun x : ℝ => ellipticEta H x / x) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  let l : Filter ℝ := 𝓝[>] 0
  have hPower : (fun x : ℝ => x ^ 5) =o[l] (fun x : ℝ => x) := by
    apply isLittleO_of_tendsto fun x hx => by simp [hx]
    refine (power_tendsto_from_right (by decide : 4 ≠ 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    field_simp [hx.ne']
  have hErr := ((elliptic_eta_remainder H).trans_isLittleO hPower).tendsto_div_nhds_zero
  have hCubic : Tendsto (fun x : ℝ => x ^ 2 / 32) l (𝓝 0) := by
    simpa only [zero_div] using (power_tendsto_from_right (by decide : 2 ≠ 0)).div_const 32
  have h := (hErr.add hCubic).const_add (1 / 4 : ℝ)
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  field_simp [hx.ne']
  ring

private theorem elliptic_log_power_isLittleO {k m : ℕ} (hkm : m < k) :
    (fun x : ℝ => x ^ k * Real.log (4 / x)) =o[𝓝[>] 0] (fun x : ℝ => x ^ m) := by
  let l : Filter ℝ := 𝓝[>] 0
  have hPos : ∀ᶠ x : ℝ in l, 0 < x := self_mem_nhdsWithin
  apply isLittleO_of_tendsto' (hPos.mono fun _ hx h => False.elim ((pow_ne_zero _ hx.ne') h))
  have hExp : 0 < k - m := Nat.sub_pos_of_lt hkm
  have hLog : Tendsto (fun x : ℝ => Real.log x * x ^ (k - m)) l (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_log_mul_rpow_nhdsGT_zero (Nat.cast_pos.mpr hExp : (0 : ℝ) < ((k - m : ℕ) : ℝ))
  have hPower : Tendsto (fun x : ℝ => x ^ (k - m)) l (𝓝 0) := power_tendsto_from_right hExp.ne'
  have h := (hPower.const_mul (Real.log 4)).sub hLog
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hPos] with x hx
  rw [Real.log_div (by norm_num) hx.ne']
  have hPow : x ^ k = x ^ (k - m) * x ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm.le]
  rw [hPow]
  field_simp [hx.ne']

/-- The exact leading gap in the fourth power of the offset from one half,
with the lower-branch elliptic formula as printed in the assumption. -/
theorem elliptic_rate_gap_offset_ratio (H : EllipticExpansionDLMF) (J : ℝ → ℝ)
    (hJ : ∀ x : ℝ, 0 < x → x < 1 →
      J (1 / 2 - ellipticEta H x) =
        1 / 2 - ((1 / 4) * Real.log x +
          (1 - x ^ 2) * H.K x * H.K' x / (2 * Real.pi)) / Real.log 2) :
    Tendsto (fun x =>
      (h2 (tauFromEta (ellipticEta H x)) - J (1 / 2 - ellipticEta H x)) /
        (ellipticEta H x) ^ 4) (𝓝[>] 0) (𝓝 (1 / Real.log 2)) := by
  let C (x : ℝ) := h2 (tauFromEta (ellipticEta H x)) - J (1 / 2 - ellipticEta H x)
  have hMod := ((elliptic_rate_gap_remainder H J hJ).trans_isLittleO
    (elliptic_log_power_isLittleO (show 4 < 6 by decide))).tendsto_div_nhds_zero.const_add (1 / 256 : ℝ)
  have hModRatio : Tendsto (fun x => C x * Real.log 2 / x ^ 4) (𝓝[>] 0) (𝓝 (1 / 256)) := by
    simp only [add_zero] at hMod
    refine hMod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    dsimp [C]
    field_simp [hx.ne']
    ring
  have hNorm := (elliptic_eta_ratio H).pow 4
  have hRatio := (hModRatio.div hNorm (by norm_num)).div_const (Real.log 2)
  rw [show ((1 / 256 : ℝ) / (1 / 4) ^ 4) / Real.log 2 = 1 / Real.log 2 by norm_num] at hRatio
  refine hRatio.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (elliptic_eta_ratio H).eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx he
  change 0 < x at hx
  have hEta : ellipticEta H x ≠ 0 := ((div_pos_iff_of_pos_right hx).mp he).ne'
  dsimp [C]
  field_simp [hx.ne', hEta, (Real.log_pos one_lt_two).ne']

private theorem elliptic_rate_div_modulus (H : EllipticExpansionDLMF) (J : ℝ → ℝ)
    (hJ : ∀ x : ℝ, 0 < x → x < 1 →
      J (1 / 2 - ellipticEta H x) =
        1 / 2 - ((1 / 4) * Real.log x +
          (1 - x ^ 2) * H.K x * H.K' x / (2 * Real.pi)) / Real.log 2) :
    Tendsto (fun x : ℝ => J (1 / 2 - ellipticEta H x) / x) (𝓝[>] 0) (𝓝 0) := by
  let l : Filter ℝ := 𝓝[>] 0
  let B (x : ℝ) := Real.log (4 / x)
  let P (x : ℝ) := x ^ 2 * (B x / 8 + 1 / 16) + x ^ 4 * (5 * B x / 128 - 3 / 512)
  have hBase := isBigO_refl B l
  have hLinear (a b : ℝ) : (fun x => a * B x + b) =O[l] B :=
    ((hBase.const_mul_left a).add (one_bigO_elliptic_log.const_mul_left b)).congr_left
      fun x => by rw [mul_one]
  have hP : P =O[l] (fun x => x ^ 2 * B x) := by
    have h₂ := (isBigO_refl (fun x : ℝ => x ^ 2) l).mul (hLinear (1 / 8) (1 / 16))
    have h₄ := (polynomial_bigO_pow (show 2 ≤ 4 by decide)).mul (hLinear (5 / 128) (-3 / 512))
    exact (h₂.add h₄).congr_left fun x => by dsimp [P]; ring
  have hTail : (fun x : ℝ => x ^ 6 * B x) =O[l] (fun x : ℝ => x ^ 2 * B x) :=
    (polynomial_bigO_pow (show 2 ≤ 6 by decide)).mul hBase
  have hExpansion : (fun x => (1 / 4) * B x -
        (1 / 4) * (1 - x ^ 2) * ((2 / Real.pi) * H.K x) * H.K' x - P x)
      =O[l] (fun x : ℝ => x ^ 6 * B x) :=
    (elliptic_J_scaled_remainder H).congr_left fun x => by dsimp [P, B]; ring
  have hJBound : (fun x => J (1 / 2 - ellipticEta H x) * Real.log 2)
      =O[l] (fun x => x ^ 2 * B x) := by
    refine ((hExpansion.trans hTail).add hP).congr' ?_ (EventuallyEq.rfl)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with x hx h₁
    change 0 < x at hx
    change x < 1 at h₁
    have hLog : B x = 2 * Real.log 2 - Real.log x := by
      unfold B
      rw [Real.log_div (by norm_num) hx.ne', show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    simp only [sub_add_cancel]
    rw [hLog, hJ x hx h₁]
    field_simp [(Real.log_pos one_lt_two).ne', Real.pi_ne_zero]
    ring
  have h := ((hJBound.trans_isLittleO
    (elliptic_log_power_isLittleO (show 1 < 2 by decide))).tendsto_div_nhds_zero).div_const (Real.log 2)
  simp only [pow_one, zero_div] at h
  refine h.congr fun x => ?_
  rw [div_right_comm, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- At the elliptic high-noise distance, the conditional rate is smaller
than the cutoff rate by a vanishing factor. -/
theorem elliptic_rate_div_cutoff_tendsto_zero (H : EllipticExpansionDLMF) (J : ℝ → ℝ)
    (hJ : ∀ x : ℝ, 0 < x → x < 1 →
      J (1 / 2 - ellipticEta H x) =
        1 / 2 - ((1 / 4) * Real.log x +
          (1 - x ^ 2) * H.K x * H.K' x / (2 * Real.pi)) / Real.log 2) :
    Tendsto (fun x : ℝ => J (1 / 2 - ellipticEta H x) /
      aParam ((1 - 2 * ellipticEta H x) / (1 + 2 * ellipticEta H x)))
      (𝓝[>] 0) (𝓝 0) := by
  let l : Filter ℝ := 𝓝[>] 0
  let η := ellipticEta H
  let z (x : ℝ) := (1 - 2 * η x) / (1 + 2 * η x)
  have hLog : Tendsto (fun u : ℝ => Real.log (1 + u) / u) l (𝓝 1) := by
    simpa only [Real.log_one, sub_zero, inv_one, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero_right
  have hEta0 : Tendsto η l (𝓝 0) := (elliptic_eta_bigO H).trans_tendsto nhdsWithin_le_nhds
  have hPos : ∀ᶠ x : ℝ in l, 0 < x ∧ 0 < η x := by
    filter_upwards [self_mem_nhdsWithin, (elliptic_eta_ratio H).eventually
      (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx he
    exact ⟨hx, (div_pos_iff_of_pos_right hx).mp he⟩
  have hEtaRight : Tendsto (fun x => 2 * η x) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hPos.mono fun _ h => mul_pos zero_lt_two h.2⟩
    simpa only [mul_zero] using hEta0.const_mul (2 : ℝ)
  have hCutEq (x : ℝ) (he : 0 < η x) : aParam (z x) = log2 (1 + 2 * η x) := by
    have hDen : 0 < 1 + 2 * η x := by linarith
    have hzEq : 1 + z x = 2 / (1 + 2 * η x) := by
      dsimp only [z]
      field_simp [hDen.ne']
      ring
    unfold aParam
    rw [hzEq, log2_div (by norm_num) hDen.ne', log2_two, sub_sub_cancel]
  have hCut : Tendsto (fun x => aParam (z x) / x) l (𝓝 (1 / (2 * Real.log 2))) := by
    have h := ((hLog.comp hEtaRight).mul ((elliptic_eta_ratio H).const_mul (2 : ℝ))).div_const (Real.log 2)
    rw [show 1 * (2 * (1 / 4 : ℝ)) / Real.log 2 = 1 / (2 * Real.log 2) by ring] at h
    refine h.congr' ?_
    filter_upwards [hPos] with x ⟨hx, he⟩
    rw [hCutEq x he]
    change (Real.log (1 + 2 * η x) / (2 * η x) * (2 * (η x / x))) / Real.log 2 =
      (Real.log (1 + 2 * η x) / Real.log 2) / x
    field_simp [hx.ne', he.ne', (Real.log_pos one_lt_two).ne']
  have h := (elliptic_rate_div_modulus H J hJ).div hCut (by positivity)
  simp only [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hPos] with x ⟨hx, he⟩
  change (J (1 / 2 - η x) / x) / (aParam (z x) / x) = J (1 / 2 - η x) / aParam (z x)
  rw [hCutEq x he, div_div_div_cancel_right₀ hx.ne']

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``elliptic_entropy_argument_remainder, ``elliptic_entropy_scaled_remainder,
      ``elliptic_rate_gap_remainder, ``elliptic_rate_gap_offset_ratio,
      ``elliptic_rate_div_cutoff_tendsto_zero] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
