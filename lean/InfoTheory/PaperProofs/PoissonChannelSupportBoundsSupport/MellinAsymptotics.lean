/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BinetIntegral
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MellinSaddleBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Lemma 4: Complex Binet Formula and Mellin Root-Coordinate Density Asymptotics

Formalizes the analytic core of Lemma 4 (`lem:mellin-density`, eqs. (12) and (41)) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Monotonicity of `realDigamma` on `(0, ∞)` from Bohr–Mollerup `Real.convexOn_log_Gamma`.
2. Real Binet's digamma formula for all `x > 0`.
3. Complex Binet's digamma formula for all `s : ℂ` with `0 < s.re` via the identity theorem
   on the open right half-plane `{s : ℂ | 0 < s.re}`.
4. Complex Binet error bound (eq. (41)):
   `‖s * Complex.digamma s - s * Complex.log s + 1/2‖ ≤ ‖s‖ / (12 * s.re^2) ≤ 1/(12 * s.re) + |s.im|/(12 * s.re^2)`.
5. Mellin density `mellinRhoDensity u` (eq. (12)) and root-coordinate density `mellinRhoRoot r = (r/2) mellinRhoDensity (r^2/4)`:
   - Continuity on `[1, ∞)`,
   - Uniform `L¹` dominator `exp(-1/2 + 1/6) * (exp(-v^2/4) + exp(-(3/10)|v|))` after `t = v √u`,
   - Uniform boundedness `sup_{u ≥ 1} |√u * mellinRhoDensity u| < ∞`,
   - Dominated convergence `√u * mellinRhoDensity u → c_* = (2π e)^{-1/2}` as `u → ∞`,
   - Root-coordinate boundedness on `[2, ∞)` and `mellinRhoRoot r → c_*` as `r → ∞`.
-/

open scoped BigOperators Topology Real
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Monotonicity of `realDigamma` on `(0, ∞)` and Real Binet Formula -/

/-- `HasDerivAt (Real.log ∘ Real.Gamma) (realDigamma x) x` for all `x > 0`. -/
lemma hasDerivAt_log_Gamma_real {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.log (Real.Gamma t)) (realDigamma x) x := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdC : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
    (Complex.differentiableAt_Gamma (x : ℂ) hne).hasDerivAt
  have hdR_C : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
    hdC.comp_ofReal
  have hdR : HasDerivAt Real.Gamma (deriv Complex.Gamma (x : ℂ)).re x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdR_C
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [Complex.Gamma_ofReal]
  have hGpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hlog := hdR.log hGpos.ne'
  convert hlog using 1
  unfold realDigamma
  rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal]
  rw [Complex.div_ofReal_re]

/-- `realDigamma` is monotone increasing on `(0, ∞)` (from log-convexity of `Real.Gamma`). -/
lemma monotoneOn_realDigamma_Ioi : MonotoneOn realDigamma (Ioi 0) := by
  have hconv : ConvexOn ℝ (Ioi 0) (fun t : ℝ => Real.log (Real.Gamma t)) :=
    Real.convexOn_log_Gamma
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hslope1 : realDigamma x ≤ (Real.log (Real.Gamma y) - Real.log (Real.Gamma x)) / (y - x) := by
      have hmono : ∀ z ∈ Ioo x y,
          (Real.log (Real.Gamma z) - Real.log (Real.Gamma x)) / (z - x) ≤
            (Real.log (Real.Gamma y) - Real.log (Real.Gamma x)) / (y - x) :=
        fun z hz => hconv.secant_mono hx (lt_trans (mem_Ioi.mp hx) hz.1) hy hz.1.ne' (ne_of_gt hlt) hz.2.le
      have htend : Tendsto (fun z : ℝ => (Real.log (Real.Gamma z) - Real.log (Real.Gamma x)) / (z - x))
          (𝓝[>] x) (nhds (realDigamma x)) := by
        have h := (hasDerivAt_log_Gamma_real hx).tendsto_slope_zero_right
        have hcomp : Tendsto (fun z : ℝ => z - x) (𝓝[>] x) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have h0 : Tendsto (fun z : ℝ => z - x) (𝓝 x) (𝓝 (x - x)) :=
              (continuous_id.sub continuous_const).tendsto x
            rw [sub_self] at h0
            exact h0.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            exact sub_pos.mpr (mem_Ioi.mp hz)
        refine (h.comp hcomp).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with z hz
      exact hmono z hz
    have hslope2 : (Real.log (Real.Gamma y) - Real.log (Real.Gamma x)) / (y - x) ≤ realDigamma y := by
      have hmono : ∀ z ∈ Ioo x y,
          (Real.log (Real.Gamma y) - Real.log (Real.Gamma x)) / (y - x) ≤
            (Real.log (Real.Gamma y) - Real.log (Real.Gamma z)) / (y - z) := by
        intro z hz
        have h := hconv.secant_mono hy hx (lt_trans (mem_Ioi.mp hx) hz.1) (ne_of_lt hlt) (ne_of_lt hz.2) hz.1.le
        have h1 : (Real.log (Real.Gamma x) - Real.log (Real.Gamma y)) / (x - y) =
            (Real.log (Real.Gamma y) - Real.log (Real.Gamma x)) / (y - x) := by
          rw [← neg_div_neg_eq]; ring_nf
        have h2 : (Real.log (Real.Gamma z) - Real.log (Real.Gamma y)) / (z - y) =
            (Real.log (Real.Gamma y) - Real.log (Real.Gamma z)) / (y - z) := by
          rw [← neg_div_neg_eq]; ring_nf
        linarith
      have htend : Tendsto (fun z : ℝ => (Real.log (Real.Gamma y) - Real.log (Real.Gamma z)) / (y - z))
          (𝓝[<] y) (nhds (realDigamma y)) := by
        have h := (hasDerivAt_log_Gamma_real hy).tendsto_slope_zero_left
        have hcomp : Tendsto (fun z : ℝ => z - y) (𝓝[<] y) (𝓝[<] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have h0 : Tendsto (fun z : ℝ => z - y) (𝓝 y) (𝓝 (y - y)) :=
              (continuous_id.sub continuous_const).tendsto y
            rw [sub_self] at h0
            exact h0.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with z hz
            exact sub_neg.mpr (mem_Iio.mp hz)
        refine (h.comp hcomp).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel]
        have hne : z - y ≠ 0 := sub_ne_zero.mpr (ne_of_lt hz)
        have hne' : y - z ≠ 0 := sub_ne_zero.mpr (ne_of_gt hz)
        field_simp; ring
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hlt] with z hz
      exact hmono z hz
    exact hslope1.trans hslope2

/-- **Real Binet's formula for the digamma function at every real `x > 0`:**
    `realDigamma x = log x - 1 / (2 * x) - ∫_0^∞ h(v) e^{-x v} dv`. -/
theorem binet_digamma_real {x : ℝ} (hx : 0 < x) :
    realDigamma x = Real.log x - 1 / (2 * x) -
      ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-x * v) := by
  let f : ℕ → ℝ := fun n =>
    realDigamma (x + n) - Real.log (x + n) + 1 / (2 * (x + n)) +
      ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-(x + n) * v)
  have hf_const : ∀ n : ℕ, f (n + 1) = f n := by
    intro n
    dsimp [f]
    have hxn : 0 < x + (n : ℝ) := by positivity
    have h1 : x + ((n + 1 : ℕ) : ℝ) = (x + (n : ℝ)) + 1 := by push_cast; ring
    rw [h1, realDigamma_add_one hxn]
    have hstep := binet_digamma_integral_step hxn
    have hlog : Real.log (((x + (n : ℝ)) + 1) / (x + (n : ℝ))) =
        Real.log ((x + (n : ℝ)) + 1) - Real.log (x + (n : ℝ)) :=
      Real.log_div (by positivity) hxn.ne'
    rw [hlog] at hstep
    linarith
  have hf_all : ∀ n : ℕ, f n = f 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [hf_const n, ih]
  -- Show `Tendsto f atTop (nhds 0)` by squeezing `realDigamma (x + n)` between `⌊x⌋ + n` and `⌊x⌋ + n + 1`!
  let m : ℕ := Nat.floor x
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx.le
  have hm_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have h1 : Tendsto (fun n : ℕ => realDigamma (x + (n : ℝ)) - Real.log (x + (n : ℝ))) atTop (nhds 0) := by
    -- For `n ≥ 1`, `realDigamma (m + n) ≤ realDigamma (x + n) ≤ realDigamma (m + n + 1)`.
    have hlow : Tendsto (fun n : ℕ => realDigamma ((m + n + 1 : ℕ) : ℝ) - Real.log ((m + n + 1 : ℕ) : ℝ))
        atTop (nhds 0) := by
      have hnat : ∀ k : ℕ, realDigamma ((k + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) =
          -1 / (2 * ((k + 1 : ℕ) : ℝ)) - ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-((k + 1 : ℕ) : ℝ) * v) := by
        intro k
        have hb := binet_digamma_nat (y := k + 1) (by omega)
        have hneg : -1 / (2 * ((k + 1 : ℕ) : ℝ)) = -(1 / (2 * ((k + 1 : ℕ) : ℝ))) := neg_div _ _
        linarith
      -- Wait: `realDigamma (k + 1) - log (k + 1) → 0` directly from `binet_digamma_nat`!
      have ht_all : Tendsto (fun k : ℕ => realDigamma ((k + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))
          atTop (nhds 0) := by
        simp_rw [hnat]
        have ha : Tendsto (fun k : ℕ => -1 / (2 * ((k + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
          have ht : Tendsto (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ)) atTop atTop :=
            Filter.Tendsto.const_mul_atTop (by norm_num)
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          simpa [neg_div, one_div] using (tendsto_inv_atTop_zero.comp ht).neg
        have hb : Tendsto (fun k : ℕ => ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-((k + 1 : ℕ) : ℝ) * v))
            atTop (nhds 0) := by
          refine squeeze_zero (fun k => setIntegral_nonneg measurableSet_Ioi fun v hv =>
              mul_nonneg (binetH_nonneg hv) (Real.exp_pos _).le)
            (fun k => ?_) (show Tendsto (fun k : ℕ => 1 / (12 * ((k + 1 : ℕ) : ℝ) ^ 2)) atTop (nhds 0) by
              have ht : Tendsto (fun k : ℕ => 12 * ((k + 1 : ℕ) : ℝ) ^ 2) atTop atTop := by
                refine Filter.Tendsto.const_mul_atTop (by norm_num) ?_
                have hbase : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
                  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
                simpa [sq] using hbase.atTop_mul_atTop₀ hbase
              exact (tendsto_inv_atTop_zero.comp ht).congr fun k => by simp [one_div])
          have hkx : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hle := setIntegral_mono_on (integrableOn_binetH_mul_exp hkx)
            ((integrableOn_pow_mul_exp_neg_mul_Ioi hkx 1).const_mul (1 / 12 : ℝ))
            measurableSet_Ioi fun v hv => by
              rw [pow_one]
              nlinarith [binetH_le hv, Real.exp_pos (-((k + 1 : ℕ) : ℝ) * v)]
          rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi hkx 1] at hle
          simp only [Nat.factorial_one, Nat.cast_one] at hle
          linarith [show (1 / 12 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) =
            1 / (12 * ((k + 1 : ℕ) : ℝ) ^ 2) by ring]
        simpa using ha.sub hb
      exact ht_all.comp (tendsto_add_atTop_nat m) |>.congr fun n => by simp [Nat.add_comm]
    have hlog_diff_lo : Tendsto (fun n : ℕ => Real.log ((m + n : ℕ) : ℝ) - Real.log (x + (n : ℝ))) atTop (nhds 0) := by
      have hdiv : Tendsto (fun n : ℕ => ((m + n : ℕ) : ℝ) / (x + (n : ℝ))) atTop (nhds 1) := by
        have hrew : ∀ᶠ n : ℕ in atTop,
            ((m + n : ℕ) : ℝ) / (x + (n : ℝ)) = ((m : ℝ) / (n : ℝ) + 1) / (x / (n : ℝ) + 1) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp
        rw [tendsto_congr' hrew]
        have h0m : Tendsto (fun n : ℕ => (m : ℝ) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h0x : Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun n : ℕ => ((m : ℝ) / (n : ℝ) + 1) / (x / (n : ℝ) + 1)) atTop
            (nhds ((0 + 1) / (0 + 1))) :=
          (h0m.add tendsto_const_nhds).div (h0x.add tendsto_const_nhds) (by norm_num)
        simpa using h1
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      rw [Real.log_one] at hlog
      refine hlog.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_apply]
      exact Real.log_div (by exact_mod_cast (by omega : m + n ≠ 0)) (by positivity)
    have hlog_diff_hi : Tendsto (fun n : ℕ => Real.log ((m + n + 1 : ℕ) : ℝ) - Real.log (x + (n : ℝ))) atTop (nhds 0) := by
      have hdiv : Tendsto (fun n : ℕ => ((m + n + 1 : ℕ) : ℝ) / (x + (n : ℝ))) atTop (nhds 1) := by
        have hrew : ∀ᶠ n : ℕ in atTop,
            ((m + n + 1 : ℕ) : ℝ) / (x + (n : ℝ)) = (((m : ℝ) + 1) / (n : ℝ) + 1) / (x / (n : ℝ) + 1) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp; ring
        rw [tendsto_congr' hrew]
        have h0m : Tendsto (fun n : ℕ => ((m : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h0x : Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun n : ℕ => (((m : ℝ) + 1) / (n : ℝ) + 1) / (x / (n : ℝ) + 1)) atTop
            (nhds ((0 + 1) / (0 + 1))) :=
          (h0m.add tendsto_const_nhds).div (h0x.add tendsto_const_nhds) (by norm_num)
        simpa using h1
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      rw [Real.log_one] at hlog
      refine hlog.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_apply]
      exact Real.log_div (by exact_mod_cast (by omega : m + n + 1 ≠ 0)) (by positivity)
    have hlo_seq : Tendsto (fun n : ℕ => realDigamma ((m + n : ℕ) : ℝ) - Real.log (x + (n : ℝ))) atTop (nhds 0) := by
      have hshift : Tendsto (fun n : ℕ => realDigamma ((m + (n + 1) : ℕ) : ℝ) - Real.log ((m + (n + 1) : ℕ) : ℝ))
          atTop (nhds 0) := hlow.congr fun n => by simp [Nat.add_assoc]
      have hbase : Tendsto (fun n : ℕ => realDigamma ((m + n : ℕ) : ℝ) - Real.log ((m + n : ℕ) : ℝ))
          atTop (nhds 0) := (tendsto_add_atTop_iff_nat 1).mp hshift
      simpa using hbase.add hlog_diff_lo
    have hhi_seq : Tendsto (fun n : ℕ => realDigamma ((m + n + 1 : ℕ) : ℝ) - Real.log (x + (n : ℝ))) atTop (nhds 0) := by
      simpa using hlow.add hlog_diff_hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_seq hhi_seq ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hmn_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n)
      have hle := monotoneOn_realDigamma_Ioi (mem_Ioi.mpr hmn_pos)
        (mem_Ioi.mpr (show (0 : ℝ) < x + (n : ℝ) by positivity)) (by push_cast; linarith)
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hmn1_pos : (0 : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + n + 1)
      have hle := monotoneOn_realDigamma_Ioi (mem_Ioi.mpr (show (0 : ℝ) < x + (n : ℝ) by positivity))
        (mem_Ioi.mpr hmn1_pos) (by push_cast; linarith)
      linarith
  have h2 : Tendsto (fun n : ℕ => 1 / (2 * (x + (n : ℝ)))) atTop (nhds 0) := by
    have ht : Tendsto (fun n : ℕ => 2 * (x + (n : ℝ))) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
    exact (tendsto_inv_atTop_zero.comp ht).congr fun n => by simp [one_div]
  have h3 : Tendsto (fun n : ℕ => ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-(x + (n : ℝ)) * v))
      atTop (nhds 0) := by
    refine squeeze_zero (fun n => setIntegral_nonneg measurableSet_Ioi fun v hv =>
        mul_nonneg (binetH_nonneg hv) (Real.exp_pos _).le)
      (fun n => ?_) (show Tendsto (fun n : ℕ => 1 / (12 * (x + (n : ℝ)) ^ 2)) atTop (nhds 0) by
        have ht : Tendsto (fun n : ℕ => 12 * (x + (n : ℝ)) ^ 2) atTop atTop := by
          refine Filter.Tendsto.const_mul_atTop (by norm_num) ?_
          have hbase : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
            tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
          simpa [sq] using hbase.atTop_mul_atTop₀ hbase
        exact (tendsto_inv_atTop_zero.comp ht).congr fun n => by simp [one_div])
    have hxn : 0 < x + (n : ℝ) := by positivity
    have hle := setIntegral_mono_on (integrableOn_binetH_mul_exp hxn)
      ((integrableOn_pow_mul_exp_neg_mul_Ioi hxn 1).const_mul (1 / 12 : ℝ))
      measurableSet_Ioi fun v hv => by
        rw [pow_one]
        nlinarith [binetH_le hv, Real.exp_pos (-(x + (n : ℝ)) * v)]
    rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi hxn 1] at hle
    simp only [Nat.factorial_one, Nat.cast_one] at hle
    have hpow2 : (x + (n : ℝ)) ^ (1 + 1) = (x + (n : ℝ)) ^ 2 := rfl
    rw [hpow2] at hle
    exact hle.trans_eq (by field_simp)
  have hft : Tendsto f atTop (nhds 0) := by
    simpa [f] using (h1.add h2).add h3
  have hf0 : f 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hf_all n).symm) hft
  dsimp [f] at hf0
  simp only [Nat.cast_zero, add_zero] at hf0
  linarith

/-! ## 2. Complex Binet's Formula on `{s : ℂ | 0 < s.re}` via Identity Theorem -/

lemma measurable_binetH : Measurable binetH := by
  unfold binetH
  fun_prop

lemma integrableOn_binetH_mul_cexp {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun v : ℝ => (binetH v : ℂ) * Complex.exp (-s * (v : ℂ))) (Ioi 0) volume := by
  have hdom := integrableOn_binetH_mul_exp hs
  have hmeas : Measurable (fun v : ℝ => (binetH v : ℂ) * Complex.exp (-s * (v : ℂ))) :=
    (Complex.continuous_ofReal.measurable.comp measurable_binetH).mul (by fun_prop)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (binetH_nonneg hv), Complex.norm_exp]
  have hre : (-s * (v : ℂ)).re = -s.re * v := by simp [Complex.mul_re]
  rw [hre]

/-- Holomorphy of `Complex.Gamma` on `{z : ℂ | 0 < z.re}`. -/
lemma differentiableOn_Gamma_re_pos : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz_ne : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m, show 0 < z.re from hz]
  exact (Complex.differentiableAt_Gamma z hz_ne).differentiableWithinAt

/-- Holomorphy of the Binet Laplace transform `s ↦ ∫_0^∞ h(v) e^{-sv} dv` on `{0 < s.re}`. -/
lemma differentiableOn_binetLaplace :
    DifferentiableOn ℂ (fun s : ℂ => ∫ v in Ioi (0 : ℝ), (binetH v : ℂ) * Complex.exp (-s * (v : ℂ)))
      {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs_pos : 0 < s.re := hs
  set ε : ℝ := s.re / 2
  have hε : 0 < ε := half_pos hs_pos
  have hbound : IntegrableOn (fun v : ℝ => (v ^ 2 / 12) * Real.exp (-ε * v)) (Ioi 0) volume := by
    have h : IntegrableOn (fun v : ℝ => (1 / 12 : ℝ) * (v ^ 2 * Real.exp (-ε * v))) (Ioi 0) volume :=
      (integrableOn_pow_mul_exp_neg_mul_Ioi hε 2).const_mul (1 / 12 : ℝ)
    refine h.congr_fun (fun v _ => by ring) measurableSet_Ioi
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable (fun v : ℝ => (binetH v : ℂ) * Complex.exp (-z * (v : ℂ)))
      (volume.restrict (Ioi 0)) := fun z =>
    ((Complex.continuous_ofReal.measurable.comp measurable_binetH).mul (by fun_prop)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun v : ℝ => -(binetH v : ℂ) * (v : ℂ) * Complex.exp (-s * (v : ℂ)))
      (volume.restrict (Ioi 0)) :=
    ((((Complex.continuous_ofReal.measurable.comp measurable_binetH).neg).mul
      Complex.continuous_ofReal.measurable).mul (by fun_prop)).aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun z v => (binetH v : ℂ) * Complex.exp (-z * (v : ℂ)))
    (F' := fun z v => -(binetH v : ℂ) * (v : ℂ) * Complex.exp (-z * (v : ℂ)))
    (x₀ := s) (s := Metric.ball s ε)
    (bound := fun v : ℝ => (v ^ 2 / 12) * Real.exp (-ε * v))
    (Metric.ball_mem_nhds s hε)
    (Eventually.of_forall hmeas_F)
    (integrableOn_binetH_mul_cexp hs_pos)
    hmeas_F'
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv z hz
      have hv_pos : 0 < v := mem_Ioi.mp hv
      have hre : ε ≤ z.re := by
        have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - s)
        have h2 : ‖z - s‖ < ε := by rwa [Metric.mem_ball, Complex.dist_eq] at hz
        have h3 : -(z.re - s.re) ≤ ε := by linarith [(abs_le.mp (h1.trans h2.le)).1]
        dsimp [ε] at h3 ⊢; linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (binetH_nonneg hv_pos), Real.norm_of_nonneg hv_pos.le, Complex.norm_exp]
      have hre_mul : (-z * (v : ℂ)).re = -z.re * v := by simp [Complex.mul_re]
      rw [hre_mul]
      have h1 : binetH v ≤ v / 12 := binetH_le hv_pos
      have h2 : Real.exp (-z.re * v) ≤ Real.exp (-ε * v) :=
        Real.exp_le_exp.mpr (by nlinarith [hv_pos.le])
      calc binetH v * v * Real.exp (-z.re * v)
          ≤ (v / 12) * v * Real.exp (-ε * v) := by
            gcongr
        _ = v ^ 2 / 12 * Real.exp (-ε * v) := by ring)
    hbound
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _ z _
      have h1 : HasDerivAt (fun u : ℂ => -u * (v : ℂ)) (-(v : ℂ)) z := by
        simpa using (hasDerivAt_id' z).neg.mul_const (v : ℂ)
      have h2 := (h1.cexp).const_mul (binetH v : ℂ)
      convert h2 using 1; ring)
  exact hd.2.differentiableAt.differentiableWithinAt

/-- **Complex Binet's Formula for `Complex.digamma` on `{s : ℂ | 0 < s.re}`:**
    `Complex.digamma s = Complex.log s - 1 / (2 * s) - ∫_0^∞ h(v) e^{-sv} dv`. -/
theorem binet_digamma_complex {s : ℂ} (hs : 0 < s.re) :
    Complex.digamma s = Complex.log s - 1 / (2 * s) -
      ∫ v in Ioi (0 : ℝ), (binetH v : ℂ) * Complex.exp (-s * (v : ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let g : ℂ → ℂ := fun z =>
    Complex.digamma z - Complex.log z + 1 / (2 * z) +
      ∫ v in Ioi (0 : ℝ), (binetH v : ℂ) * Complex.exp (-z * (v : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hz_pos : 0 < z.re := hz
    have hz_ne : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz_pos; exact lt_irrefl 0 hz_pos
    have hz_ne_nat : ∀ m : ℕ, z ≠ -(m : ℂ) := by
      intro m hm; have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdig : DifferentiableAt ℂ Complex.digamma z := by
      have hG := Complex.differentiableAt_Gamma z hz_ne_nat
      have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz_pos
      have hG_ana : AnalyticAt ℂ Complex.Gamma z :=
        differentiableOn_Gamma_re_pos.analyticAt (hU_open.mem_nhds hz)
      have hd_ana : AnalyticAt ℂ (deriv Complex.Gamma) z := hG_ana.deriv
      have hdiv : AnalyticAt ℂ (fun u => deriv Complex.Gamma u / Complex.Gamma u) z :=
        hd_ana.div hG_ana hG_ne
      exact hdiv.differentiableAt
    have hlog : DifferentiableAt ℂ Complex.log z :=
      Complex.differentiableAt_log (Or.inl hz_pos)
    have hinv : DifferentiableAt ℂ (fun u : ℂ => 1 / (2 * u)) z :=
      (differentiableAt_const (1 : ℂ)).div (differentiableAt_id.const_mul 2) (mul_ne_zero two_ne_zero hz_ne)
    have hlap : DifferentiableAt ℂ (fun u : ℂ => ∫ v in Ioi (0 : ℝ), (binetH v : ℂ) * Complex.exp (-u * (v : ℂ))) z :=
      (differentiableOn_binetLaplace z hz).differentiableAt (hU_open.mem_nhds hz)
    exact (((hdig.sub hlog).add hinv).add hlap).differentiableWithinAt
  have hg_ana : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  -- `g` vanishes on all positive reals `(x : ℂ)`!
  have hg_real : ∀ x : ℝ, 0 < x → g (x : ℂ) = 0 := by
    intro x hx
    dsimp [g]
    have hre_dig : Complex.digamma (x : ℂ) = (realDigamma x : ℂ) := by
      -- Since `Gamma` is real on positive reals, `deriv Gamma x` is real, so `digamma x` is real!
      have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := by
        intro m hm; have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hdC : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
        (Complex.differentiableAt_Gamma (x : ℂ) hne).hasDerivAt
      have hdR : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
        hdC.comp_ofReal
      have him : (deriv Complex.Gamma (x : ℂ)).im = 0 := by
        have h : HasDerivAt (fun t : ℝ => (Complex.Gamma (t : ℂ)).im) (deriv Complex.Gamma (x : ℂ)).im x :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdR
        have hzero : (fun t : ℝ => (Complex.Gamma (t : ℂ)).im) = fun _ => 0 := by
          ext t; simp [Complex.Gamma_ofReal]
        rw [hzero] at h
        exact h.unique (hasDerivAt_const x 0)
      unfold realDigamma
      apply Complex.ext
      · rfl
      · rw [Complex.ofReal_im, Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal,
          Complex.div_ofReal_im, him, zero_div]
    have hlog_real : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
    have hint_real : ∫ v in Ioi (0 : ℝ), (binetH v : ℂ) * Complex.exp (-(x : ℂ) * (v : ℂ)) =
        ((∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-x * v) : ℝ) : ℂ) := by
      have hcongr : ∀ v : ℝ, (binetH v : ℂ) * Complex.exp (-(x : ℂ) * (v : ℂ)) =
          ((binetH v * Real.exp (-x * v) : ℝ) : ℂ) := by
        intro v
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2; push_cast; ring
      simp_rw [hcongr]
      exact integral_ofReal
    rw [hre_dig, hlog_real, hint_real]
    have hbin := binet_digamma_real hx
    have hcast : (((realDigamma x - Real.log x + 1 / (2 * x) +
        ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-x * v)) : ℝ) : ℂ) = 0 := by
      rw [show realDigamma x - Real.log x + 1 / (2 * x) +
        ∫ v in Ioi (0 : ℝ), binetH v * Real.exp (-x * v) = 0 by linarith]; simp
    push_cast at hcast
    exact hcast
  -- Apply identity theorem at `z₀ = 1 ∈ U`!
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), g z = 0 := by
    rw [Filter.frequently_iff]
    intro S hS
    rw [Metric.mem_nhdsWithin_iff] at hS
    obtain ⟨ε, hε, hball⟩ := hS
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hball ⟨?_, ?_⟩, hg_real (1 + ε / 2) (by linarith)⟩
    · rw [Metric.mem_ball, Complex.dist_eq,
        show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
  have hzero := hg_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_pre
    (show (1 : ℂ) ∈ U by simp [U]) hfreq hs
  dsimp [g] at hzero
  linear_combination hzero

/-- **Lemma 4 (Complex Binet Error Bound, eq. (41)):**
    For all `s : ℂ` with `0 < s.re`,
    `‖s * Complex.digamma s - s * Complex.log s + 1/2‖ ≤ ‖s‖ / (12 * s.re^2) ≤ 1/(12 * s.re) + |s.im|/(12 * s.re^2)`. -/
theorem complex_binet_digamma_bound {s : ℂ} (hs : 0 < s.re) :
    ‖s * Complex.digamma s - s * Complex.log s + 1 / 2‖ ≤ ‖s‖ / (12 * s.re ^ 2) ∧
    ‖s‖ / (12 * s.re ^ 2) ≤ 1 / (12 * s.re) + |s.im| / (12 * s.re ^ 2) := by
  have hs_ne : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hrew : s * Complex.digamma s - s * Complex.log s + 1 / 2 =
      -s * ∫ v in Ioi (0 : ℝ), (binetH v : ℂ) * Complex.exp (-s * (v : ℂ)) := by
    rw [binet_digamma_complex hs]
    field_simp; ring
  constructor
  · rw [hrew, norm_mul, norm_neg]
    have hint_le : ‖∫ v in Ioi (0 : ℝ), (binetH v : ℂ) * Complex.exp (-s * (v : ℂ))‖ ≤
        1 / (12 * s.re ^ 2) := by
      calc ‖∫ v in Ioi (0 : ℝ), (binetH v : ℂ) * Complex.exp (-s * (v : ℂ))‖
          ≤ ∫ v in Ioi (0 : ℝ), ‖(binetH v : ℂ) * Complex.exp (-s * (v : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ v in Ioi (0 : ℝ), (1 / 12 : ℝ) * (v ^ 1 * Real.exp (-s.re * v)) := by
            refine setIntegral_mono_on (integrableOn_binetH_mul_cexp hs).norm
              ((integrableOn_pow_mul_exp_neg_mul_Ioi hs 1).const_mul (1 / 12 : ℝ))
              measurableSet_Ioi fun v hv => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (binetH_nonneg hv), Complex.norm_exp, pow_one]
            have hre : (-s * (v : ℂ)).re = -s.re * v := by simp [Complex.mul_re]
            rw [hre]
            nlinarith [binetH_le hv, Real.exp_pos (-s.re * v)]
        _ = 1 / (12 * s.re ^ 2) := by
            rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi hs 1]
            simp only [Nat.factorial_one, Nat.cast_one]; ring
    calc ‖s‖ * ‖∫ v in Ioi (0 : ℝ), (binetH v : ℂ) * Complex.exp (-s * (v : ℂ))‖
        ≤ ‖s‖ * (1 / (12 * s.re ^ 2)) := mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
      _ = ‖s‖ / (12 * s.re ^ 2) := by ring
  · have hnorm_le : ‖s‖ ≤ s.re + |s.im| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im s
      rwa [abs_of_pos hs] at h1
    have hden : 0 < 12 * s.re ^ 2 := by positivity
    rw [div_le_iff₀ hden]
    have hrhs : (1 / (12 * s.re) + |s.im| / (12 * s.re ^ 2)) * (12 * s.re ^ 2) = s.re + |s.im| := by
      have : s.re ≠ 0 := hs.ne'
      field_simp
    linarith

/-! ## 3. Mellin Exponent, Uniform L¹ Dominator, and Dominated Convergence -/

/-- Mellin exponent `Ψ_u(s) = u + s ψ(s) - s - s log u` (Lemma 4, eq. (12) and Appendix A). -/
noncomputable def mellinPsi (u : ℝ) (s : ℂ) : ℂ :=
  (u : ℂ) + s * Complex.digamma s - s - s * Complex.log (u : ℂ)

/-- Mellin root-coordinate density `ρ'(u) = (2π u)⁻¹ Re ∫_ℝ exp(Ψ_u(u + i t)) dt` (eq. (12)). -/
noncomputable def mellinRhoDensity (u : ℝ) : ℝ :=
  (2 * Real.pi * u)⁻¹ * (∫ t : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + (t : ℂ) * Complex.I))).re

/-- Root-coordinate density `ρ_r(r) = (r / 2) * ρ'(r^2 / 4)` (Lemma 4). -/
noncomputable def mellinRhoRoot (r : ℝ) : ℝ :=
  (r / 2) * mellinRhoDensity (r ^ 2 / 4)

lemma arg_one_add_mul_I (w : ℝ) : Complex.arg ((1 : ℂ) + (w : ℂ) * Complex.I) = Real.arctan w := by
  have hnorm : ‖(1 : ℂ) + (w : ℂ) * Complex.I‖ = Real.sqrt (1 + w ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
  have hcos : Real.cos (Real.arctan w) = (Real.sqrt (1 + w ^ 2))⁻¹ := by
    rw [Real.cos_arctan, one_div]
  have hsin : Real.sin (Real.arctan w) = w / Real.sqrt (1 + w ^ 2) := by
    rw [Real.sin_arctan]
  have hpos : 0 < Real.sqrt (1 + w ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hmem : Real.arctan w ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := Real.neg_pi_div_two_lt_arctan w
    have h2 := Real.arctan_lt_pi_div_two w
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hre : ((1 : ℂ) + (w : ℂ) * Complex.I).re = ‖(1 : ℂ) + (w : ℂ) * Complex.I‖ * Real.cos (Real.arctan w) := by
    rw [hnorm, hcos, mul_inv_cancel₀ hpos.ne']; simp
  have him : ((1 : ℂ) + (w : ℂ) * Complex.I).im = ‖(1 : ℂ) + (w : ℂ) * Complex.I‖ * Real.sin (Real.arctan w) := by
    rw [hnorm, hsin, mul_div_cancel₀ _ hpos.ne']; simp
  have hpolar : (1 : ℂ) + (w : ℂ) * Complex.I =
      (‖(1 : ℂ) + (w : ℂ) * Complex.I‖ : ℂ) * Complex.exp ((Real.arctan w : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]; exact hre
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]; exact him
  have harg := Complex.arg_mul_cos_add_sin_mul_I hpos hmem
  have hpolar2 : (Real.sqrt (1 + w ^ 2) : ℂ) * (Complex.cos (Real.arctan w) + Complex.sin (Real.arctan w) * Complex.I) =
      (1 : ℂ) + (w : ℂ) * Complex.I := by
    rw [← Complex.exp_mul_I, ← hnorm, ← hpolar]
  rwa [hpolar2] at harg

lemma complex_log_div_ofReal_pos {s : ℂ} {u : ℝ} (hs : 0 < s.re) (hu : 0 < u) :
    Complex.log (s / (u : ℂ)) = Complex.log s - Complex.log (u : ℂ) := by
  have hs_ne : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hnorm_s : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  apply Complex.ext
  · rw [Complex.log_re, Complex.sub_re, Complex.log_re, Complex.log_re, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hu.le, Real.log_div hnorm_s.ne' hu.ne']
  · rw [Complex.log_im, Complex.sub_im, Complex.log_im, Complex.log_im,
      Complex.arg_ofReal_of_nonneg hu.le, sub_zero,
      show s / (u : ℂ) = ((u⁻¹ : ℝ) : ℂ) * s by push_cast; ring,
      Complex.arg_real_mul s (inv_pos.mpr hu)]

lemma abs_sub_arctan_le_cube (t : ℝ) : |t - Real.arctan t| ≤ |t| ^ 3 := by
  have hderiv2 : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun y : ℝ => y - Real.arctan y) (x ^ 2 / (1 + x ^ 2)) x := by
    intro x _
    have hd := (hasDerivAt_id' x).sub (Real.hasDerivAt_arctan x)
    convert hd using 1
    have hne : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hcont2 : Continuous (fun x : ℝ => x ^ 2 / (1 + x ^ 2)) :=
    (continuous_pow 2).div (continuous_const.add (continuous_pow 2)) (fun x => (show (0 : ℝ) < 1 + x ^ 2 by positivity).ne')
  have hint2 : t - Real.arctan t = ∫ x in (0 : ℝ)..t, x ^ 2 / (1 + x ^ 2) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 (hcont2.intervalIntegrable _ _)
    simpa [Real.arctan_zero] using this.symm
  rw [hint2]
  have hbound : ∀ x ∈ uIoc (0 : ℝ) t, ‖x ^ 2 / (1 + x ^ 2)‖ ≤ |t| ^ 2 := by
    intro x hx
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : x ^ 2 / (1 + x ^ 2) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by nlinarith)
    have h2 : x ^ 2 ≤ t ^ 2 := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [uIoc_of_le ht0] at hx; nlinarith [hx.1, hx.2]
      · rw [uIoc_of_ge ht0.le] at hx; nlinarith [hx.1, hx.2]
    rw [sq_abs]; linarith
  calc |∫ x in (0 : ℝ)..t, x ^ 2 / (1 + x ^ 2)|
      ≤ |t| ^ 2 * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = |t| ^ 3 := by rw [sub_zero]; ring

/-- Real part of `s * log (s / x) - i t` at `s = x + i t` (`x > 0`) equals `x * saddlePhase (t / x)`. -/
lemma re_mul_log_div_sub_it {x t : ℝ} (hx : 0 < x) :
    let s : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
    (s * Complex.log (s / (x : ℂ)) - (t : ℂ) * Complex.I).re = x * saddlePhase (t / x) := by
  intro s
  set w : ℝ := t / x
  have hdiv : s / (x : ℂ) = (1 : ℂ) + (w : ℂ) * Complex.I := by
    dsimp [s, w]
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    push_cast; field_simp
  have hlog_re : (Complex.log (s / (x : ℂ))).re = (1 / 2 : ℝ) * Real.log (1 + w ^ 2) := by
    rw [hdiv, Complex.log_re]
    have hnorm : ‖(1 : ℂ) + (w : ℂ) * Complex.I‖ = Real.sqrt (1 + w ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    rw [hnorm, Real.log_sqrt (by positivity)]; ring
  have hlog_im : (Complex.log (s / (x : ℂ))).im = Real.arctan w := by
    rw [hdiv, Complex.log_im, arg_one_add_mul_I]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero]
  have hs_re : s.re = x := by simp [s]
  have hs_im : s.im = t := by simp [s]
  rw [hs_re, hs_im, hlog_re, hlog_im]
  unfold saddlePhase
  have ht : t = x * w := by dsimp [w]; field_simp [hx.ne']
  rw [ht]; ring

/-- Uniform L¹ dominator bound on `‖exp(Ψ_u(u + i v √u))‖` for all `u ≥ 1` and `v ∈ ℝ`. -/
lemma norm_exp_mellinPsi_le {u : ℝ} (hu : 1 ≤ u) (v : ℝ) :
    ‖Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I))‖ ≤
      Real.exp (-1 / 2 + 1 / 6) * (Real.exp (-(v ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |v|)) := by
  have hu_pos : 0 < u := by linarith
  set t : ℝ := v * Real.sqrt u
  set s : ℂ := (u : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = u := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_pos : 0 < s.re := by rwa [hs_re]
  have hlog_split : Complex.log s - Complex.log (u : ℂ) = Complex.log (s / (u : ℂ)) :=
    (complex_log_div_ofReal_pos hs_pos hu_pos).symm
  have hpsi_split : mellinPsi u s = -(1 / 2 : ℂ) + (s * Complex.digamma s - s * Complex.log s + 1 / 2) +
      (s * Complex.log (s / (u : ℂ)) - (t : ℂ) * Complex.I) := by
    unfold mellinPsi
    rw [← hlog_split]
    have hsu : (u : ℂ) - s = -((t : ℂ) * Complex.I) := by dsimp [s]; ring
    linear_combination hsu
  rw [Complex.norm_exp, hpsi_split, Complex.add_re, Complex.add_re,
    re_mul_log_div_sub_it hu_pos]
  have hre_half : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
  have hbin := complex_binet_digamma_bound hs_pos
  have hre_err : (s * Complex.digamma s - s * Complex.log s + 1 / 2).re ≤
      1 / (12 * u) + |t| / (12 * u ^ 2) := by
    have h1 : (s * Complex.digamma s - s * Complex.log s + 1 / 2).re ≤
        ‖s * Complex.digamma s - s * Complex.log s + 1 / 2‖ := Complex.re_le_norm _
    rw [hs_re, hs_im] at hbin
    linarith [hbin.1, hbin.2]
  have h12u : 1 / (12 * u) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htw : |t| / (12 * u ^ 2) = |t / u| / (12 * u) := by
    rw [abs_div, abs_of_pos hu_pos]; field_simp
  have henv := saddlePhase_uniform_envelope hu (t / u)
  -- Compare with `exp(-1/2 + 1/6) * (exp(-v^2/4) + exp(-(3/10)|v|))`!
  have hsqrtu : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu
  have hwu : u * (t / u) ^ 2 = v ^ 2 := by
    dsimp [t]; rw [mul_div_assoc, mul_pow, div_pow, Real.sq_sqrt hu_pos.le]
    field_simp [hu_pos.ne']
  have hwu_abs : u * |t / u| = Real.sqrt u * |v| := by
    dsimp [t]; rw [abs_div, abs_mul, abs_of_pos hu_pos, abs_of_pos (Real.sqrt_pos.mpr hu_pos)]
    have : u ≠ 0 := hu_pos.ne'
    field_simp
  split_ifs at henv with hw
  · have hre_le : (-(1 / 2 : ℂ)).re + (s * Complex.digamma s - s * Complex.log s + 1 / 2).re +
        u * saddlePhase (t / u) ≤ (-1 / 2 + 1 / 6) + -(v ^ 2) / 4 := by
      rw [hre_half]; linarith
    calc Real.exp ((-(1 / 2 : ℂ)).re + (s * Complex.digamma s - s * Complex.log s + 1 / 2).re +
            u * saddlePhase (t / u))
        ≤ Real.exp ((-1 / 2 + 1 / 6) + -(v ^ 2) / 4) := Real.exp_le_exp.mpr hre_le
      _ = Real.exp (-1 / 2 + 1 / 6) * Real.exp (-(v ^ 2) / 4) := Real.exp_add _ _
      _ ≤ Real.exp (-1 / 2 + 1 / 6) * (Real.exp (-(v ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |v|)) := by
          gcongr; linarith [Real.exp_pos (-(3 / 10 : ℝ) * |v|)]
  · have hre_le : (-(1 / 2 : ℂ)).re + (s * Complex.digamma s - s * Complex.log s + 1 / 2).re +
        u * saddlePhase (t / u) ≤ (-1 / 2 + 1 / 6) + -(3 / 10 : ℝ) * |v| := by
      rw [hre_half]
      have hv_le : |v| ≤ Real.sqrt u * |v| := by nlinarith [abs_nonneg v]
      linarith
    calc Real.exp ((-(1 / 2 : ℂ)).re + (s * Complex.digamma s - s * Complex.log s + 1 / 2).re +
            u * saddlePhase (t / u))
        ≤ Real.exp ((-1 / 2 + 1 / 6) + -(3 / 10 : ℝ) * |v|) := Real.exp_le_exp.mpr hre_le
      _ = Real.exp (-1 / 2 + 1 / 6) * Real.exp (-(3 / 10 : ℝ) * |v|) := Real.exp_add _ _
      _ ≤ Real.exp (-1 / 2 + 1 / 6) * (Real.exp (-(v ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |v|)) := by
          gcongr; linarith [Real.exp_pos (-(v ^ 2) / 4)]

/-- Pointwise limit of the Mellin integrand `exp(Ψ_u(u + i v √u)) → exp(-1/2 - v^2 / 2)` as `u → ∞`. -/
lemma tendsto_exp_mellinPsi_atTop (v : ℝ) :
    Tendsto (fun u : ℝ => Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I)))
      atTop (nhds (Complex.exp ((-1 / 2 - v ^ 2 / 2 : ℝ) : ℂ))) := by
  refine (Complex.continuous_exp.tendsto _).comp ?_
  -- Rewrite `Ψ_u(s) = -1/2 + (s ψ(s) - s log s + 1/2) + (s log(s/u) - i t)` for `u ≥ 1`.
  have h1 : Tendsto (fun u : ℝ =>
      let s : ℂ := (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I
      s * Complex.digamma s - s * Complex.log s + 1 / 2) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun u : ℝ => 1 / (12 * u) + |v| / (12 * u * Real.sqrt u)) atTop (nhds 0) by
        have ha : Tendsto (fun u : ℝ => 1 / (12 * u)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
        have hb : Tendsto (fun u : ℝ => |v| / (12 * u * Real.sqrt u)) atTop (nhds 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          exact (tendsto_id.const_mul_atTop (by norm_num)).atTop_mul_atTop₀ Real.tendsto_sqrt_atTop
        simpa using ha.add hb)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := by linarith
    set s : ℂ := (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I
    have hs_re : s.re = u := by simp [s]
    have hs_im : s.im = v * Real.sqrt u := by simp [s]
    have hbin := complex_binet_digamma_bound (show 0 < s.re by rwa [hs_re])
    rw [hs_re, hs_im] at hbin
    have hrew : |v * Real.sqrt u| / (12 * u ^ 2) = |v| / (12 * u * Real.sqrt u) := by
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hu_pos)]
      have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
      have hne1 : u ≠ 0 := hu_pos.ne'
      have hne2 : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
      field_simp; rw [hsq]
    linarith [hbin.1, hbin.2]
  -- Second term: `(u + i v √u) * log(1 + i v / √u) - i v √u → -v^2 / 2`!
  -- Using `log(1 + z) = z - z^2 / 2 + O(|z|^3)` at `z = i v / √u`!
  have h2 : Tendsto (fun u : ℝ =>
      let s : ℂ := (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I
      s * Complex.log (s / (u : ℂ)) - ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I)
      atTop (nhds ((-(v ^ 2 / 2 : ℝ) : ℂ))) := by
    -- Real part is `u * saddlePhase (v / √u) → -v^2 / 2`; imaginary part is `u * (arctan(v/√u) + (v/√u)*(1/2)*log(1 + v^2/u) - v/√u) → 0`!
    -- Even simpler: compute `Re` and `Im` separately using `Complex.tendsto_iff_re_im`!
    have hre : Tendsto (fun u : ℝ =>
        ((let s : ℂ := (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I
          s * Complex.log (s / (u : ℂ)) - ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I)).re)
        atTop (nhds (-(v ^ 2 / 2))) := by
      -- For `u > 0`, `Re = u * saddlePhase (v / √u)`.
      -- And `saddlePhase w = -w^2 / 2 + O(w^4)` because `|g(w) + w^2/2| ≤ w^4 / 4`!
      have hg_est : ∀ w : ℝ, |saddlePhase w + w ^ 2 / 2| ≤ w ^ 4 := by
        intro w
        have hderiv : ∀ t ∈ uIcc (0 : ℝ) w,
            HasDerivAt (fun x : ℝ => saddlePhase x + x ^ 2 / 2) (t - Real.arctan t) t := by
          intro t _
          have hd := (hasDerivAt_saddlePhase t).add ((hasDerivAt_pow 2 t).div_const 2)
          convert hd using 1; ring
        have hcont : Continuous (fun t : ℝ => t - Real.arctan t) := continuous_id.sub Real.continuous_arctan
        have hint : saddlePhase w + w ^ 2 / 2 = ∫ t in (0 : ℝ)..w, (t - Real.arctan t) := by
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
          simpa [saddlePhase_zero] using this.symm
        rw [hint]
        have hbd : ∀ t ∈ uIoc (0 : ℝ) w, ‖t - Real.arctan t‖ ≤ |w| ^ 3 := by
          intro t ht
          rw [Real.norm_eq_abs]
          refine (abs_sub_arctan_le_cube t).trans (pow_le_pow_left₀ (abs_nonneg t) ?_ 3)
          rcases le_or_gt 0 w with hw0 | hw0
          · rw [uIoc_of_le hw0] at ht; rw [abs_of_pos ht.1, abs_of_nonneg hw0]; exact ht.2
          · rw [uIoc_of_ge hw0.le] at ht; rw [abs_of_nonpos ht.2, abs_of_neg hw0]; linarith [ht.1]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [Real.norm_eq_abs, sub_zero] at hle
        have h4 : |w| ^ 3 * |w| = w ^ 4 := by
          have hsq : |w| ^ 2 = w ^ 2 := sq_abs w
          calc |w| ^ 3 * |w| = (|w| ^ 2) ^ 2 := by ring
            _ = (w ^ 2) ^ 2 := by rw [hsq]
            _ = w ^ 4 := by ring
        linarith
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun u : ℝ => v ^ 4 / u) atTop (nhds 0))) ε hε
      refine ⟨max 1 U, fun u hu => ?_⟩
      have hu1 : 1 ≤ u := (le_max_left 1 U).trans hu
      have huU : U ≤ u := (le_max_right 1 U).trans hu
      have hu_pos : 0 < u := by linarith
      rw [Real.dist_eq, re_mul_log_div_sub_it hu_pos]
      have hw : v * Real.sqrt u / u = v / Real.sqrt u := by
        have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
        have hne1 : u ≠ 0 := hu_pos.ne'
        have hne2 : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        field_simp; rw [hsq]
      rw [hw]
      have hsub : u * saddlePhase (v / Real.sqrt u) - -(v ^ 2 / 2) =
          u * (saddlePhase (v / Real.sqrt u) + (v / Real.sqrt u) ^ 2 / 2) := by
        rw [div_pow, Real.sq_sqrt hu_pos.le]; field_simp [hu_pos.ne']; ring
      rw [hsub, abs_mul, abs_of_pos hu_pos]
      have h1 : u * |saddlePhase (v / Real.sqrt u) + (v / Real.sqrt u) ^ 2 / 2| ≤ v ^ 4 / u := by
        have h2 := mul_le_mul_of_nonneg_left (hg_est (v / Real.sqrt u)) hu_pos.le
        have h3 : u * (v / Real.sqrt u) ^ 4 = v ^ 4 / u := by
          have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
          have h4 : Real.sqrt u ^ 4 = u ^ 2 := by
            calc Real.sqrt u ^ 4 = (Real.sqrt u ^ 2) ^ 2 := by ring
              _ = u ^ 2 := by rw [hsq]
          rw [div_pow, h4]; field_simp [hu_pos.ne']
        linarith
      have hU_val := hU u huU
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hU_val
      linarith
    have him : Tendsto (fun u : ℝ =>
        ((let s : ℂ := (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I
          s * Complex.log (s / (u : ℂ)) - ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I)).im)
        atTop (nhds 0) := by
      have him_eq : ∀ u : ℝ, 0 < u →
          ((let s : ℂ := (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I
            s * Complex.log (s / (u : ℂ)) - ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I)).im =
          u * (Real.arctan (v / Real.sqrt u) - v / Real.sqrt u) +
            (v * Real.sqrt u) * ((1 / 2 : ℝ) * Real.log (1 + (v / Real.sqrt u) ^ 2)) := by
        intro u hu_pos
        set t : ℝ := v * Real.sqrt u
        set w : ℝ := v / Real.sqrt u
        set s : ℂ := (u : ℂ) + (t : ℂ) * Complex.I
        have hdiv : s / (u : ℂ) = (1 : ℂ) + (w : ℂ) * Complex.I := by
          dsimp [s, t, w]
          have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
          have hu_ne : (u : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
          have hsq_ne : (Real.sqrt u : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hu_pos).ne'
          push_cast; field_simp
          have hsqC : (Real.sqrt u : ℂ) * (Real.sqrt u : ℂ) = (u : ℂ) := by
            rw [← Complex.ofReal_mul, hsq]
          linear_combination (v : ℂ) * Complex.I * hsqC
        have hlog_re : (Complex.log (s / (u : ℂ))).re = (1 / 2 : ℝ) * Real.log (1 + w ^ 2) := by
          rw [hdiv, Complex.log_re]
          have hnorm : ‖(1 : ℂ) + (w : ℂ) * Complex.I‖ = Real.sqrt (1 + w ^ 2) := by
            rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]
          rw [hnorm, Real.log_sqrt (by positivity)]; ring
        have hlog_im : (Complex.log (s / (u : ℂ))).im = Real.arctan w := by
          rw [hdiv, Complex.log_im, arg_one_add_mul_I]
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, sub_zero]
        have hs_re : s.re = u := by simp [s]
        have hs_im : s.im = t := by simp [s]
        rw [hs_re, hs_im, hlog_re, hlog_im]
        have htu : t = u * w := by
          dsimp [t, w]
          have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
          field_simp [(Real.sqrt_pos.mpr hu_pos).ne']; rw [hsq]
        rw [htu]; ring
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (show Tendsto (fun u : ℝ => (3 / 2 : ℝ) * |v| ^ 3 / Real.sqrt u) atTop (nhds 0) from
          tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      rw [Real.norm_eq_abs, him_eq u hu_pos]
      set w : ℝ := v / Real.sqrt u
      have hdiff_le : |Real.arctan w - w| ≤ |w| ^ 3 := by
        rw [abs_sub_comm]; exact abs_sub_arctan_le_cube w
      have hlog_le : |Real.log (1 + w ^ 2)| ≤ w ^ 2 := by
        rw [abs_of_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg w]))]
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + w ^ 2 by positivity)]
      have hw3 : u * |w| ^ 3 = |v| ^ 3 / Real.sqrt u := by
        dsimp [w]
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hu_pos), div_pow]
        have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
        have hne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        have hpow3 : Real.sqrt u ^ 3 = u * Real.sqrt u := by rw [pow_succ, sq, hsq]
        rw [hpow3]; field_simp [hu_pos.ne']
      have hw2 : |v * Real.sqrt u| * ((1 / 2 : ℝ) * w ^ 2) = (1 / 2 : ℝ) * |v| ^ 3 / Real.sqrt u := by
        dsimp [w]
        rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hu_pos), div_pow, Real.sq_sqrt hu_pos.le]
        have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
        have hne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
        have hv3 : |v| * v ^ 2 = |v| ^ 3 := by rw [← sq_abs v]; ring
        field_simp [hu_pos.ne']
        rw [hsq]; nlinarith [hv3]
      calc |u * (Real.arctan w - w) + v * Real.sqrt u * ((1 / 2 : ℝ) * Real.log (1 + w ^ 2))|
          ≤ |u * (Real.arctan w - w)| + |v * Real.sqrt u * ((1 / 2 : ℝ) * Real.log (1 + w ^ 2))| :=
            abs_add_le _ _
        _ = u * |Real.arctan w - w| + |v * Real.sqrt u| * ((1 / 2 : ℝ) * |Real.log (1 + w ^ 2)|) := by
            rw [abs_mul, abs_of_pos hu_pos, abs_mul, abs_mul (1 / 2 : ℝ),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ u * |w| ^ 3 + |v * Real.sqrt u| * ((1 / 2 : ℝ) * w ^ 2) := by
            gcongr
        _ = (3 / 2 : ℝ) * |v| ^ 3 / Real.sqrt u := by rw [hw3, hw2]; ring
    have hreC : Tendsto (fun u : ℝ =>
        (((let s : ℂ := (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I
          s * Complex.log (s / (u : ℂ)) - ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I).re : ℝ) : ℂ))
        atTop (nhds ((-(v ^ 2 / 2 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.tendsto _).comp hre
    have himC : Tendsto (fun u : ℝ =>
        (((let s : ℂ := (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I
          s * Complex.log (s / (u : ℂ)) - ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I).im : ℝ) : ℂ) * Complex.I)
        atTop (nhds 0) := by
      have h := ((Complex.continuous_ofReal.tendsto _).comp him).mul (tendsto_const_nhds (x := Complex.I))
      rwa [Complex.ofReal_zero, zero_mul] at h
    have hsum := hreC.add himC
    rw [add_zero] at hsum
    exact hsum.congr fun u => Complex.re_add_im _
  have hcomb : Tendsto (fun u : ℝ =>
      (-(1 / 2 : ℂ)) +
      (let s : ℂ := (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I;
        s * Complex.digamma s - s * Complex.log s + 1 / 2) +
      (let s : ℂ := (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I;
        s * Complex.log (s / (u : ℂ)) - ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I))
      atTop (nhds ((-1 / 2 - v ^ 2 / 2 : ℝ) : ℂ)) := by
    have h := (tendsto_const_nhds (x := -(1 / 2 : ℂ)).add h1).add h2
    have hlim : -(1 / 2 : ℂ) + 0 + (-(v ^ 2 / 2 : ℝ) : ℂ) = ((-1 / 2 - v ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rwa [hlim] at h
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hu_pos : 0 < u := by linarith
  set t : ℝ := v * Real.sqrt u
  set s : ℂ := (u : ℂ) + (t : ℂ) * Complex.I
  have hs_pos : 0 < s.re := by simp [s, hu_pos]
  have hlog_split : Complex.log s - Complex.log (u : ℂ) = Complex.log (s / (u : ℂ)) :=
    (complex_log_div_ofReal_pos hs_pos hu_pos).symm
  dsimp only
  unfold mellinPsi
  rw [← hlog_split]
  have hsu : (u : ℂ) - s = -((t : ℂ) * Complex.I) := by dsimp [s]; ring
  linear_combination -hsu

/-- Change of variables `t = v √u` in `mellinRhoDensity u` for `u > 0`:
    `√u * mellinRhoDensity u = (2π)⁻¹ * (∫ v : ℝ, exp(Ψ_u(u + i v √u))).re`. -/
lemma sqrt_mul_mellinRhoDensity_eq {u : ℝ} (hu : 0 < u) :
    Real.sqrt u * mellinRhoDensity u =
      (2 * Real.pi)⁻¹ * (∫ v : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I))).re := by
  unfold mellinRhoDensity
  have hsub : ∫ v : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I)) =
      (Real.sqrt u)⁻¹ • ∫ t : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + (t : ℂ) * Complex.I)) := by
    have h := Measure.integral_comp_mul_right
      (fun t : ℝ => Complex.exp (mellinPsi u ((u : ℂ) + (t : ℂ) * Complex.I))) (Real.sqrt u)
    simpa [abs_of_pos (Real.sqrt_pos.mpr hu)] using h
  rw [hsub, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hne1 : u ≠ 0 := hu.ne'
  have hne2 : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  set Ival : ℝ := (∫ t : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + (t : ℂ) * Complex.I))).re
  change Real.sqrt u * ((2 * Real.pi * u)⁻¹ * Ival) = (2 * Real.pi)⁻¹ * ((Real.sqrt u)⁻¹ * Ival)
  field_simp; rw [hsq]

/-- **Lemma 4 (Uniform Boundedness on `[1, ∞)`):**
    There exists a constant `M > 0` such that `|√u * mellinRhoDensity u| ≤ M` for all `u ≥ 1`. -/
theorem mellinRhoDensity_mul_sqrt_bdd :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, 1 ≤ u → |Real.sqrt u * mellinRhoDensity u| ≤ M := by
  set D : ℝ := (2 * Real.pi)⁻¹ * (Real.exp (-1 / 2 + 1 / 6) *
    ∫ v : ℝ, (Real.exp (-(v ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |v|)))
  refine ⟨D + 1, by
    have hint_nn : 0 ≤ ∫ v : ℝ, (Real.exp (-(v ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |v|)) :=
      integral_nonneg fun v => by positivity
    have hD : 0 ≤ D := by dsimp [D]; positivity
    linarith, fun u hu => ?_⟩
  have hu_pos : 0 < u := by linarith
  rw [sqrt_mul_mellinRhoDensity_eq hu_pos, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  have hre_le : |(∫ v : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I))).re| ≤
      ‖∫ v : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I))‖ :=
    Complex.abs_re_le_norm _
  have hnorm_le : ‖∫ v : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I))‖ ≤
      Real.exp (-1 / 2 + 1 / 6) * ∫ v : ℝ, (Real.exp (-(v ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |v|)) := by
    rw [← integral_const_mul]
    calc ‖∫ v : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I))‖
        ≤ ∫ v : ℝ, ‖Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, Real.exp (-1 / 2 + 1 / 6) * (Real.exp (-(v ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |v|)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (saddlePhase_dominator_integrable.const_mul _)
            (Eventually.of_forall fun v => norm_exp_mellinPsi_le hu v)
  have hmul := mul_le_mul_of_nonneg_left (hre_le.trans hnorm_le) (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
  dsimp [D]
  linarith

/-- **Lemma 4 (Asymptotic Limit `√u * ρ'(u) → c_*`):**
    `Tendsto (fun u => Real.sqrt u * mellinRhoDensity u) atTop (nhds cStar)`. -/
theorem tendsto_sqrt_mul_mellinRhoDensity_atTop :
    Tendsto (fun u : ℝ => Real.sqrt u * mellinRhoDensity u) atTop (nhds cStar) := by
  have hint_dom : Integrable (fun v : ℝ => Real.exp (-1 / 2 + 1 / 6) *
      (Real.exp (-(v ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |v|))) volume :=
    saddlePhase_dominator_integrable.const_mul _
  have htend_int : Tendsto (fun u : ℝ =>
      ∫ v : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I)))
      atTop (nhds (∫ v : ℝ, Complex.exp ((-1 / 2 - v ^ 2 / 2 : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => Real.exp (-1 / 2 + 1 / 6) * (Real.exp (-(v ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |v|)))
      ?_ ?_ hint_dom (Eventually.of_forall fun v => tendsto_exp_mellinPsi_atTop v)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hcont : Continuous (fun v : ℝ => Complex.exp (mellinPsi u ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I))) := by
        unfold mellinPsi
        refine Complex.continuous_exp.comp ?_
        have hs_cont : Continuous (fun v : ℝ => (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I) := by fun_prop
        have hdig_cont : Continuous (fun v : ℝ => Complex.digamma ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I)) := by
          refine continuous_iff_continuousAt.mpr fun v => ?_
          have hre_pos : 0 < ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I).re := by simp [hu_pos]
          have hG_ana : AnalyticAt ℂ Complex.Gamma ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I) :=
            differentiableOn_Gamma_re_pos.analyticAt
              ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre_pos)
          have hdig_c : ContinuousAt Complex.digamma ((u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I) :=
            (hG_ana.deriv.div hG_ana (Complex.Gamma_ne_zero_of_re_pos hre_pos)).continuousAt
          exact ContinuousAt.comp (g := Complex.digamma)
            (f := fun v : ℝ => (u : ℂ) + ((v * Real.sqrt u : ℝ) : ℂ) * Complex.I)
            hdig_c hs_cont.continuousAt
        exact ((continuous_const.add (hs_cont.mul hdig_cont)).sub hs_cont).sub (hs_cont.mul continuous_const)
      exact hcont.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      exact Eventually.of_forall fun v => norm_exp_mellinPsi_le hu v
  have hval_lim : (2 * Real.pi)⁻¹ * (∫ v : ℝ, Complex.exp ((-1 / 2 - v ^ 2 / 2 : ℝ) : ℂ)).re = cStar := by
    have hrew : ∀ v : ℝ, Complex.exp ((-1 / 2 - v ^ 2 / 2 : ℝ) : ℂ) =
        ((Real.exp (-1 / 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) : ℝ) : ℂ) := by
      intro v
      rw [← Complex.ofReal_exp, ← Real.exp_add]; congr 2; ring
    simp_rw [hrew]
    have hof : ∫ v : ℝ, ((Real.exp (-1 / 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) : ℝ) : ℂ) =
        ((∫ v : ℝ, Real.exp (-1 / 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof, Complex.ofReal_re, integral_const_mul, integral_gaussian]
    rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    unfold cStar
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Real.exp 1), mul_inv]
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hexp : Real.exp (-1 / 2) = (Real.sqrt (Real.exp 1))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul, ← Real.exp_neg]; congr 1; ring
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    rw [hexp]
    field_simp [hpi.ne', (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']
    nlinarith [hsq]
  have htend_re := ((Complex.continuous_re.tendsto _).comp htend_int).const_mul (2 * Real.pi)⁻¹
  rw [hval_lim] at htend_re
  refine htend_re.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact (sqrt_mul_mellinRhoDensity_eq hu).symm

/-- **Lemma 4 (Root-Coordinate Density Boundedness and Limit on `[2, ∞)`):**
    `mellinRhoRoot r = (r / 2) * mellinRhoDensity (r^2 / 4)` is uniformly bounded on `[2, ∞)`
    and converges to `c_* = (2π e)^{-1/2}` as `r → ∞`. -/
theorem mellinRhoRoot_bdd_and_tendsto :
    (∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 2 ≤ r → |mellinRhoRoot r| ≤ M) ∧
    Tendsto mellinRhoRoot atTop (nhds cStar) := by
  have heq : ∀ r : ℝ, 0 ≤ r → mellinRhoRoot r = Real.sqrt (r ^ 2 / 4) * mellinRhoDensity (r ^ 2 / 4) := by
    intro r hr
    unfold mellinRhoRoot
    rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  constructor
  · obtain ⟨M, hMpos, hM⟩ := mellinRhoDensity_mul_sqrt_bdd
    refine ⟨M, hMpos, fun r hr => ?_⟩
    rw [heq r (by linarith)]
    exact hM (r ^ 2 / 4) (by nlinarith)
  · have hcomp : Tendsto (fun r : ℝ => r ^ 2 / 4) atTop atTop :=
      (tendsto_id.atTop_mul_atTop₀ tendsto_id).congr (fun r => (sq r).symm) |>.atTop_div_const (by norm_num)
    refine (tendsto_sqrt_mul_mellinRhoDensity_atTop.comp hcomp).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (heq r hr).symm

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

