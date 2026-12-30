import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ParallelBinning
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConverseTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ThreeSourceAndStructural

/-!
# Theorem 3(b)(i) (`thm:hierarchy`): Binary `w₀ = 0` Separation `conv R₁(P) ⊊ conv R₂(P)`

This file proves Theorem 3(b)(i) of the manuscript:
On `X ~ Bern(1/2)`, `Y₁ = E_{1/2}(X)`, `Y₂ = B_{4/5}(X)`, `Y₃ = B_{3/4}(X)`, `w = ![0, 2, -1, -1]`:
1. For any `r ∈ (0, 1)` and `q ∈ (0, r^2)`, `z ↦ J(r z) - q J(z)` has a unique maximizer
   `zStar(r) ∈ (0, 1)` with `d_r(q) := J(r zStar(r)) - q J(zStar(r)) > 0`, strictly increasing in `r`
   (`j_erasure_unique_max`).
2. `kSourceSupport P w = c + d_{4/5}(1/2) + d_{3/4}(1/2)`, attained in `Rm P 2`.
3. Strict separation: `∃ δ > 0, ∀ v ∈ convexHull ℝ (Rm P 1), dot w v ≤ kSourceSupport P w - δ`
   (in particular `s_{conv R₁}(w) < s_{R₂}(w) = s_P(w)`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 1. Exact Analysis of `ψ(z) = J(r z) - q J(z)` on `[0, 1]` -/

/-- Inverse hyperbolic tangent `atanh u = (1/2) log ((1 + u) / (1 - u))` on `(-1, 1)`. -/
noncomputable def myAtanh (u : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))

lemma myAtanh_deriv {u : ℝ} (hu0 : -1 < u) (hu1 : u < 1) :
    HasDerivAt myAtanh (1 / (1 - u ^ 2)) u := by
  have h1p : 0 < 1 + u := by linarith
  have h1m : 0 < 1 - u := by linarith
  have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
  have heq : myAtanh =ᶠ[nhds u] fun t => (1 / 2 : ℝ) * (Real.log (1 + t) - Real.log (1 - t)) := by
    filter_upwards [Ioo_mem_nhds hu0 hu1] with t ⟨ht0, ht1⟩
    unfold myAtanh; rw [Real.log_div (by linarith) (by linarith)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have d1 : HasDerivAt (fun t => Real.log (1 + t)) ((1 + u)⁻¹) u := by
    simpa [Function.comp_def, mul_one] using (Real.hasDerivAt_log h1p.ne').comp u ((hasDerivAt_id u).const_add 1)
  have d2 : HasDerivAt (fun t => Real.log (1 - t)) (-(1 - u)⁻¹) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log h1m.ne').comp u ((hasDerivAt_id u).const_sub 1)
  convert (d1.sub d2).const_mul (1 / 2 : ℝ) using 1
  field_simp [h1p.ne', h1m.ne', hne]; ring

lemma myAtanh_zero : myAtanh 0 = 0 := by simp [myAtanh]

lemma myAtanh_strictMonoOn : StrictMonoOn myAtanh (Set.Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
  · have h1 : ContinuousOn (fun t : ℝ => (1 + t) / (1 - t)) (Set.Ico 0 1) :=
      (continuous_const.add continuous_id).continuousOn.div
        (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ne_of_gt (show 0 < 1 - t by linarith [ht.2]))
    exact (h1.log fun t ht => ne_of_gt (div_pos (by linarith [ht.1]) (by linarith [ht.2]))).const_mul _
  · intro u hu
    rw [interior_Ico] at hu
    rw [(myAtanh_deriv (by linarith [hu.1]) hu.2).deriv]
    exact div_pos one_pos (by nlinarith [hu.1, hu.2])

lemma myAtanh_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < myAtanh u := by
  rw [← myAtanh_zero]
  exact myAtanh_strictMonoOn ⟨le_rfl, zero_lt_one⟩ ⟨hu0.le, hu1⟩ hu0

lemma myAtanh_ge_self {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : u ≤ myAtanh u := by
  let g : ℝ → ℝ := fun t => myAtanh t - t
  suffices h : g 0 ≤ g u by simp [g, myAtanh_zero] at h; linarith
  have hcont : ContinuousOn g (Set.Icc 0 u) := by
    have h1 : ContinuousOn (fun t : ℝ => (1 + t) / (1 - t)) (Set.Icc 0 u) :=
      (continuous_const.add continuous_id).continuousOn.div
        (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ne_of_gt (show 0 < 1 - t by linarith [ht.2, hu1]))
    exact ((h1.log fun t ht => ne_of_gt (div_pos (by linarith [ht.1]) (by linarith [ht.2, hu1]))).const_mul _).sub
      continuous_id.continuousOn
  exact monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont
    (fun t ht => by
      rw [interior_Icc] at ht
      exact ((myAtanh_deriv (by linarith [ht.1]) (lt_trans ht.2 hu1)).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      have ht1 : t < 1 := lt_trans ht.2 hu1
      have hd := (myAtanh_deriv (by linarith [ht.1]) ht1).sub (hasDerivAt_id t)
      change HasDerivAt g _ t at hd
      rw [hd.deriv]
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht1]
      rw [sub_nonneg, le_div_iff₀ hpos]; nlinarith)
    (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0

lemma myAtanh_le_div {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : myAtanh u ≤ u / (1 - u ^ 2) := by
  let g : ℝ → ℝ := fun t => t / (1 - t ^ 2) - myAtanh t
  suffices h : g 0 ≤ g u by simp [g, myAtanh_zero] at h; linarith
  have hcont : ContinuousOn g (Set.Icc 0 u) := by
    have h1 : ContinuousOn (fun t : ℝ => (1 + t) / (1 - t)) (Set.Icc 0 u) :=
      (continuous_const.add continuous_id).continuousOn.div
        (continuous_const.sub continuous_id).continuousOn
        (fun t ht => ne_of_gt (show 0 < 1 - t by linarith [ht.2, hu1]))
    have h2 : ContinuousOn (fun t : ℝ => t / (1 - t ^ 2)) (Set.Icc 0 u) :=
      continuous_id.continuousOn.div (continuous_const.sub (continuous_pow 2)).continuousOn
        (fun t ht => ne_of_gt (show 0 < 1 - t ^ 2 by nlinarith [ht.1, ht.2, hu1]))
    exact h2.sub ((h1.log fun t ht => ne_of_gt (div_pos (by linarith [ht.1]) (by linarith [ht.2, hu1]))).const_mul _)
  have hd : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
    intro t ⟨ht0, htu⟩
    have ht1 : t < 1 := lt_trans htu hu1
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
    have d1 : HasDerivAt (fun x : ℝ => x / (1 - x ^ 2)) ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) t := by
      have dd : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_sub (1 : ℝ) using 1; ring
      have hdiv := (hasDerivAt_id t).div dd hne
      change HasDerivAt (fun x : ℝ => x / (1 - x ^ 2)) ((1 * (1 - t ^ 2) - t * (-2 * t)) / (1 - t ^ 2) ^ 2) t at hdiv
      convert hdiv using 1; field_simp [hne]; ring
    convert d1.sub (myAtanh_deriv (by linarith) ht1) using 1
    field_simp [hne]; ring
  exact monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont
    (fun t ht => by rw [interior_Icc] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]; positivity)
    (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0

/-- Derivative of `Jfunc u = 1 - binaryEntropy ((1 + u) / 2)` is `myAtanh u / Real.log 2` on `(-1, 1)`. -/
lemma Jfunc_hasDerivAt {u : ℝ} (hu0 : -1 < u) (hu1 : u < 1) :
    HasDerivAt Jfunc (myAtanh u / Real.log 2) u := by
  have hp0 : 0 < (1 + u) / 2 := by linarith
  have hp1 : (1 + u) / 2 < 1 := by linarith
  have hd_be : HasDerivAt binaryEntropy (Real.log ((1 - (1 + u) / 2) / ((1 + u) / 2)) / Real.log 2) ((1 + u) / 2) := by
    have heq : binaryEntropy =ᶠ[nhds ((1 + u) / 2)] fun t =>
        (-(t * Real.log t) - (1 - t) * Real.log (1 - t)) / Real.log 2 := by
      filter_upwards [Ioo_mem_nhds hp0 hp1] with t ⟨ht0, ht1⟩
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr ht0), if_neg (not_le.mpr (sub_pos.mpr ht1))]; ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have d1 : HasDerivAt (fun t => t * Real.log t) (Real.log ((1 + u) / 2) + 1) ((1 + u) / 2) := by
      have h := (hasDerivAt_id ((1 + u) / 2)).mul (Real.hasDerivAt_log hp0.ne')
      change HasDerivAt (fun t => t * Real.log t) (1 * Real.log ((1 + u) / 2) + (1 + u) / 2 * ((1 + u) / 2)⁻¹) ((1 + u) / 2) at h
      convert h using 1; rw [one_mul, mul_inv_cancel₀ hp0.ne']
    have d2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - (1 + u) / 2) + 1)) ((1 + u) / 2) := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) ((1 + u) / 2) := by
        simpa using (hasDerivAt_id ((1 + u) / 2)).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun t => Real.log (1 - t)) (-(1 - (1 + u) / 2)⁻¹) ((1 + u) / 2) := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log (sub_pos.mpr hp1).ne').comp ((1 + u) / 2) hsub
      have hmul := hsub.mul hlog
      change HasDerivAt (fun t => (1 - t) * Real.log (1 - t)) ((-1) * Real.log (1 - (1 + u) / 2) + (1 - (1 + u) / 2) * (-(1 - (1 + u) / 2)⁻¹)) ((1 + u) / 2) at hmul
      convert hmul using 1
      have hne1 : 1 - (1 + u) / 2 ≠ 0 := (sub_pos.mpr hp1).ne'
      rw [mul_neg, mul_inv_cancel₀ hne1]; ring
    convert (d1.neg.sub d2).div_const (Real.log 2) using 1
    rw [Real.log_div (sub_pos.mpr hp1).ne' hp0.ne']; ring
  have haff : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) u := by
    simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).div_const 2
  have hd : HasDerivAt Jfunc (-(Real.log ((1 - (1 + u) / 2) / ((1 + u) / 2)) / Real.log 2 * (1 / 2))) u := by
    have h := (hd_be.comp u haff).const_sub (1 : ℝ)
    change HasDerivAt Jfunc _ u at h; exact h
  convert hd using 1
  unfold myAtanh
  have hfrac : (1 - (1 + u) / 2) / ((1 + u) / 2) = ((1 + u) / (1 - u))⁻¹ := by
    have h1p : 1 + u ≠ 0 := by linarith
    have h1m : 1 - u ≠ 0 := by linarith
    field_simp [h1p, h1m]; ring
  rw [hfrac, Real.log_inv]; ring

lemma Jfunc_continuous : Continuous Jfunc := by
  have hneg : Continuous negPLogP := by
    have heq : negPLogP = fun t => -(max t 0 * Real.log (max t 0)) / Real.log 2 := by
      funext t; unfold negPLogP log2
      by_cases h : t ≤ 0
      · rw [if_pos h, max_eq_right h]; simp
      · rw [if_neg h, max_eq_left (le_of_not_ge h)]; ring
    rw [heq]; exact ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const _
  have hbe : Continuous binaryEntropy := hneg.add (hneg.comp (continuous_const.sub continuous_id))
  exact continuous_const.sub (hbe.comp ((continuous_const.add continuous_id).div_const 2))

/-- **Core Lemma for Theorem 3(b)(i)**: For any `r ∈ (0, 1)` and `q ∈ (0, r^2)`,
    `ψ(z) := Jfunc (r * z) - q * Jfunc z` has a UNIQUE maximizer `zStar ∈ (0, 1)` on `[0, 1]`,
    with `ψ(zStar) > 0`, and `zStar` is strictly increasing in `r`! -/
theorem j_erasure_unique_max {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q) (hqr : q < r ^ 2) :
    ∃ zStar ∈ Set.Ioo (0 : ℝ) 1,
      0 < Jfunc (r * zStar) - q * Jfunc zStar ∧
      r * myAtanh (r * zStar) = q * myAtanh zStar ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ zStar →
        Jfunc (r * z) - q * Jfunc z < Jfunc (r * zStar) - q * Jfunc zStar := by
  -- Step 1: Ratio ρ(z) := r * myAtanh (r * z) / myAtanh z is strictly decreasing on (0, 1)!
  let ρ : ℝ → ℝ := fun z => r * myAtanh (r * z) / myAtanh z
  have hρ_anti : StrictAntiOn ρ (Set.Ioo (0 : ℝ) 1) := by
    -- Numerator of ρ'(z) has sign of h(z) := r * (1 - z^2) * myAtanh z - (1 - r^2 z^2) * myAtanh (r * z) < 0!
    let h : ℝ → ℝ := fun z => r * (1 - z ^ 2) * myAtanh z - (1 - (r * z) ^ 2) * myAtanh (r * z)
    have hh_neg : ∀ z ∈ Set.Ioo (0 : ℝ) 1, h z < 0 := by
      intro z ⟨hz0, hz1⟩
      have hh0 : h 0 = 0 := by simp [h, myAtanh_zero]
      rw [← hh0]
      have hcont : ContinuousOn h (Set.Icc 0 z) := by
        have hcA : ContinuousOn myAtanh (Set.Icc 0 z) :=
          ((((continuous_const.add continuous_id : Continuous (fun t : ℝ => 1 + t)).continuousOn.div
            (continuous_const.sub continuous_id : Continuous (fun t : ℝ => 1 - t)).continuousOn
            (fun t ht => ne_of_gt (show 0 < 1 - t by linarith [ht.2, hz1]))).log
            (fun t ht => ne_of_gt (div_pos (show 0 < 1 + t by linarith [ht.1]) (show 0 < 1 - t by linarith [ht.2, hz1]))))).const_mul _
        have hcAr : ContinuousOn (fun t => myAtanh (r * t)) (Set.Icc 0 z) := by
          have hmap : Set.MapsTo (fun t => r * t) (Set.Icc 0 z) (Set.Icc 0 z) := fun t ht =>
            ⟨mul_nonneg hr0.le ht.1, by nlinarith [ht.1, ht.2]⟩
          exact hcA.comp (continuous_const.mul continuous_id).continuousOn hmap
        exact ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn.mul hcA).sub
          ((continuous_const.sub ((continuous_const.mul continuous_id).pow 2)).continuousOn.mul hcAr)
      have hhd : ∀ t ∈ Set.Ioo 0 z, HasDerivAt h (2 * r * t * (r * myAtanh (r * t) - myAtanh t)) t := by
        intro t ⟨ht0, htz⟩
        have ht1 : t < 1 := lt_trans htz hz1
        have hrt0 : 0 < r * t := mul_pos hr0 ht0
        have hrt1 : r * t < 1 := by nlinarith
        have hne1 : 1 - t ^ 2 ≠ 0 := by nlinarith
        have hne2 : 1 - (r * t) ^ 2 ≠ 0 := by nlinarith
        have d1 : HasDerivAt (fun x => r * (1 - x ^ 2) * myAtanh x)
            (-2 * r * t * myAtanh t + r) t := by
          have da : HasDerivAt (fun x : ℝ => r * (1 - x ^ 2)) (-2 * r * t) t := by
            convert ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).const_mul r using 1; ring
          convert da.mul (myAtanh_deriv (by linarith) ht1) using 1
          field_simp [hne1]
        have d2 : HasDerivAt (fun x => (1 - (r * x) ^ 2) * myAtanh (r * x))
            (-2 * r ^ 2 * t * myAtanh (r * t) + r) t := by
          have hrx : HasDerivAt (fun x : ℝ => r * x) r t := by
            simpa using (hasDerivAt_id t).const_mul r
          have da : HasDerivAt (fun x : ℝ => 1 - (r * x) ^ 2) (-2 * r ^ 2 * t) t := by
            have h := ((hasDerivAt_pow 2 (r * t)).comp t hrx).const_sub (1 : ℝ)
            change HasDerivAt (fun x : ℝ => 1 - (r * x) ^ 2) _ t at h
            convert h using 1; ring
          have db : HasDerivAt (fun x => myAtanh (r * x)) (r / (1 - (r * t) ^ 2)) t := by
            have h := (myAtanh_deriv (by linarith) hrt1).comp t hrx
            change HasDerivAt (fun x => myAtanh (r * x)) _ t at h
            convert h using 1; ring
          have hmul := da.mul db
          change HasDerivAt (fun x => (1 - (r * x) ^ 2) * myAtanh (r * x))
            ((-2 * r ^ 2 * t) * myAtanh (r * t) + (1 - (r * t) ^ 2) * (r / (1 - (r * t) ^ 2))) t at hmul
          convert hmul using 1
          rw [mul_div_cancel₀ _ hne2]
        convert d1.sub d2 using 1; ring
      exact strictAntiOn_of_deriv_neg (convex_Icc 0 z) hcont
        (fun t ht => by
          have ht' : t ∈ Set.Ioo 0 z := by simpa [interior_Icc] using ht
          rw [(hhd t ht').deriv]
          have ht1 : t < 1 := lt_trans ht'.2 hz1
          have hrt_lt : r * t < t := by nlinarith [ht'.1]
          have ha_lt : myAtanh (r * t) < myAtanh t :=
            myAtanh_strictMonoOn ⟨by nlinarith [ht'.1], by nlinarith⟩ ⟨ht'.1.le, ht1⟩ hrt_lt
          have ha_pos : 0 < myAtanh (r * t) := myAtanh_pos (mul_pos hr0 ht'.1) (by nlinarith)
          have hneg : r * myAtanh (r * t) - myAtanh t < 0 := by nlinarith
          have hpos2 : 0 < 2 * r * t := mul_pos (mul_pos two_pos hr0) ht'.1
          exact mul_neg_of_pos_of_neg hpos2 hneg)
        (Set.left_mem_Icc.mpr hz0.le) (Set.right_mem_Icc.mpr hz0.le) hz0
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
    · have hcA : ContinuousOn myAtanh (Set.Ioo 0 1) :=
        ((((continuous_const.add continuous_id : Continuous (fun t : ℝ => 1 + t)).continuousOn.div
          (continuous_const.sub continuous_id : Continuous (fun t : ℝ => 1 - t)).continuousOn
          (fun t ht => ne_of_gt (show 0 < 1 - t by linarith [ht.2]))).log
          (fun t ht => ne_of_gt (div_pos (show 0 < 1 + t by linarith [ht.1]) (show 0 < 1 - t by linarith [ht.2]))))).const_mul _
      have hcAr : ContinuousOn (fun t => myAtanh (r * t)) (Set.Ioo 0 1) :=
        hcA.comp (continuous_const.mul continuous_id).continuousOn (fun t ht => ⟨mul_pos hr0 ht.1, by nlinarith [ht.2]⟩)
      exact (hcAr.const_mul r).div hcA (fun t ht => (myAtanh_pos ht.1 ht.2).ne')
    · intro z hz
      rw [interior_Ioo] at hz
      have hrt1 : r * z < 1 := by nlinarith [hz.2]
      have ha_pos : 0 < myAtanh z := myAtanh_pos hz.1 hz.2
      have dnum : HasDerivAt (fun x => r * myAtanh (r * x)) (r ^ 2 / (1 - (r * z) ^ 2)) z := by
        have hrx : HasDerivAt (fun x : ℝ => r * x) r z := by simpa using (hasDerivAt_id z).const_mul r
        have h := ((myAtanh_deriv (by nlinarith [hz.1]) hrt1).comp z hrx).const_mul r
        change HasDerivAt (fun x => r * myAtanh (r * x)) _ z at h
        convert h using 1; ring
      have hdρ := dnum.div (myAtanh_deriv (by linarith [hz.1]) hz.2) ha_pos.ne'
      change HasDerivAt (fun x => r * myAtanh (r * x) / myAtanh x) _ z at hdρ
      change deriv (fun x => r * myAtanh (r * x) / myAtanh x) z < 0
      rw [hdρ.deriv]
      have hnum_eq : r ^ 2 / (1 - (r * z) ^ 2) * myAtanh z - r * myAtanh (r * z) * (1 / (1 - z ^ 2)) =
          r * h z / ((1 - (r * z) ^ 2) * (1 - z ^ 2)) := by
        have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
        have h2 : 1 - (r * z) ^ 2 ≠ 0 := by nlinarith [mul_pos hr0 hz.1, hrt1]
        rw [eq_div_iff (mul_ne_zero h2 h1), sub_mul]
        have ha1 : r ^ 2 / (1 - (r * z) ^ 2) * myAtanh z * ((1 - (r * z) ^ 2) * (1 - z ^ 2)) =
            r ^ 2 * (1 - z ^ 2) * myAtanh z := by
          rw [show r ^ 2 / (1 - (r * z) ^ 2) * myAtanh z * ((1 - (r * z) ^ 2) * (1 - z ^ 2)) =
            (r ^ 2 / (1 - (r * z) ^ 2) * (1 - (r * z) ^ 2)) * ((1 - z ^ 2) * myAtanh z) by ring,
            div_mul_cancel₀ _ h2]; ring
        have ha2 : r * myAtanh (r * z) * (1 / (1 - z ^ 2)) * ((1 - (r * z) ^ 2) * (1 - z ^ 2)) =
            r * (1 - (r * z) ^ 2) * myAtanh (r * z) := by
          rw [show r * myAtanh (r * z) * (1 / (1 - z ^ 2)) * ((1 - (r * z) ^ 2) * (1 - z ^ 2)) =
            (1 / (1 - z ^ 2) * (1 - z ^ 2)) * (r * (1 - (r * z) ^ 2) * myAtanh (r * z)) by ring,
            div_mul_cancel₀ _ h1]; ring
        rw [ha1, ha2]; dsimp only [h]; ring
      rw [hnum_eq]
      have hpos1 : 0 < (1 - (r * z) ^ 2) * (1 - z ^ 2) := mul_pos (by nlinarith [mul_pos hr0 hz.1, hrt1]) (by nlinarith [hz.1, hz.2])
      exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr0 (hh_neg z hz)) hpos1) (sq_pos_of_pos ha_pos)
  -- Step 2: Find z₁ ∈ (0, 1) with ρ(z₁) > q and z₂ ∈ (0, 1) with ρ(z₂) < q, then apply IVT!
  -- Near 0: ρ(z) ≥ r^2 * (1 - z^2), so pick z₁ := min (1/2) (√((r^2 - q) / (2 * r^2)))!
  let z₁ : ℝ := min (1 / 2) (Real.sqrt ((r ^ 2 - q) / (2 * r ^ 2)))
  have hz₁_pos : 0 < z₁ := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity)))
  have hz₁_lt1 : z₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hρ_z₁ : q < ρ z₁ := by
    have hz₁_sq : z₁ ^ 2 ≤ (r ^ 2 - q) / (2 * r ^ 2) := by
      have hle : z₁ ≤ Real.sqrt ((r ^ 2 - q) / (2 * r ^ 2)) := min_le_right _ _
      calc z₁ ^ 2 ≤ (Real.sqrt ((r ^ 2 - q) / (2 * r ^ 2))) ^ 2 := by nlinarith
        _ = (r ^ 2 - q) / (2 * r ^ 2) := Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    have h1 : r * z₁ ≤ myAtanh (r * z₁) := myAtanh_ge_self (mul_nonneg hr0.le hz₁_pos.le) (by nlinarith)
    have h2 : myAtanh z₁ ≤ z₁ / (1 - z₁ ^ 2) := myAtanh_le_div hz₁_pos.le hz₁_lt1
    have ha_pos : 0 < myAtanh z₁ := myAtanh_pos hz₁_pos hz₁_lt1
    have h1m : 0 < 1 - z₁ ^ 2 := by nlinarith
    have hlb : r ^ 2 * (1 - z₁ ^ 2) ≤ ρ z₁ := by
      dsimp only [ρ]; rw [le_div_iff₀ ha_pos]
      have h3 : r ^ 2 * (1 - z₁ ^ 2) * myAtanh z₁ ≤ r ^ 2 * z₁ := by
        calc r ^ 2 * (1 - z₁ ^ 2) * myAtanh z₁
            ≤ r ^ 2 * (1 - z₁ ^ 2) * (z₁ / (1 - z₁ ^ 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = r ^ 2 * z₁ := by field_simp [h1m.ne']
      nlinarith
    have hstrict : q < r ^ 2 * (1 - z₁ ^ 2) := by
      have : r ^ 2 * z₁ ^ 2 ≤ (r ^ 2 - q) / 2 := by
        have := mul_le_mul_of_nonneg_left hz₁_sq (sq_nonneg r)
        have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr0).ne'
        convert this using 1; field_simp [hr2_ne]
      linarith
    linarith
  -- Near 1: myAtanh (r * z) ≤ myAtanh r while myAtanh z = (1/2) log((1+z)/(1-z)) → ∞!
  -- Specifically, pick z₂ := (exp(2 M) - 1) / (exp(2 M) + 1) where M := r * myAtanh r / q + 1!
  let M : ℝ := r * myAtanh r / q + 1
  have hM_pos : 0 < M := by have := myAtanh_pos hr0 hr1; positivity
  let z₂ : ℝ := (Real.exp (2 * M) - 1) / (Real.exp (2 * M) + 1)
  have hexp_gt1 : 1 < Real.exp (2 * M) := Real.one_lt_exp_iff.mpr (by linarith)
  have hz₂_pos : 0 < z₂ := div_pos (by linarith) (by linarith)
  have hz₂_lt1 : z₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hAtanh_z₂ : myAtanh z₂ = M := by
    unfold myAtanh
    have hfrac : (1 + z₂) / (1 - z₂) = Real.exp (2 * M) := by
      dsimp only [z₂]
      have hne : Real.exp (2 * M) + 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hfrac, Real.log_exp]; ring
  have hρ_z₂ : ρ z₂ < q := by
    dsimp only [ρ]
    rw [hAtanh_z₂, div_lt_iff₀ hM_pos]
    have hle : myAtanh (r * z₂) < myAtanh r :=
      myAtanh_strictMonoOn ⟨mul_nonneg hr0.le hz₂_pos.le, by nlinarith⟩ ⟨hr0.le, hr1⟩ (by nlinarith)
    have hqM : r * myAtanh r < q * M := by dsimp only [M]; field_simp [hq0.ne']; linarith
    nlinarith
  have hz₁_lt_z₂ : z₁ < z₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hρ_z₂; linarith
    · have := hρ_anti ⟨hz₂_pos, hz₂_lt1⟩ ⟨hz₁_pos, hz₁_lt1⟩ hlt; linarith
  -- Apply IVT to ρ on [z₁, z₂]!
  have hρ_cont : ContinuousOn ρ (Set.Icc z₁ z₂) := by
    have hcA : ContinuousOn myAtanh (Set.Ioo 0 1) :=
      ((((continuous_const.add continuous_id : Continuous (fun t : ℝ => 1 + t)).continuousOn.div
        (continuous_const.sub continuous_id : Continuous (fun t : ℝ => 1 - t)).continuousOn
        (fun t ht => ne_of_gt (show 0 < 1 - t by linarith [ht.2]))).log
        (fun t ht => ne_of_gt (div_pos (show 0 < 1 + t by linarith [ht.1]) (show 0 < 1 - t by linarith [ht.2]))))).const_mul _
    have hsub : Set.Icc z₁ z₂ ⊆ Set.Ioo 0 1 := fun t ht => ⟨lt_of_lt_of_le hz₁_pos ht.1, lt_of_le_of_lt ht.2 hz₂_lt1⟩
    have hcAr : ContinuousOn (fun t => myAtanh (r * t)) (Set.Icc z₁ z₂) :=
      hcA.comp (continuous_const.mul continuous_id).continuousOn (fun t ht => ⟨mul_pos hr0 (hsub ht).1, by nlinarith [(hsub ht).2]⟩)
    exact (hcAr.const_mul r).div (hcA.mono hsub) (fun t ht => (myAtanh_pos (hsub ht).1 (hsub ht).2).ne')
  have hq_mem : q ∈ Set.Icc (ρ z₂) (ρ z₁) := ⟨hρ_z₂.le, hρ_z₁.le⟩
  obtain ⟨zStar, hzStar_Icc, hzStar_eq⟩ := intermediate_value_Icc' hz₁_lt_z₂.le hρ_cont hq_mem
  have hzStar_Ioo : zStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hz₁_pos hzStar_Icc.1, lt_of_le_of_lt hzStar_Icc.2 hz₂_lt1⟩
  have hstat : r * myAtanh (r * zStar) = q * myAtanh zStar := by
    have ha := (myAtanh_pos hzStar_Ioo.1 hzStar_Ioo.2).ne'
    dsimp only [ρ] at hzStar_eq
    exact (div_eq_iff ha).mp hzStar_eq
  -- Step 3: Show ψ(z) = Jfunc (r * z) - q * Jfunc z is strictly increasing on [0, zStar] and strictly decreasing on [zStar, 1]!
  let ψ : ℝ → ℝ := fun z => Jfunc (r * z) - q * Jfunc z
  have hψ_cont : Continuous ψ :=
    (Jfunc_continuous.comp (continuous_const.mul continuous_id)).sub (Jfunc_continuous.const_mul q)
  have hψ_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ψ ((r * myAtanh (r * z) - q * myAtanh z) / Real.log 2) z := by
    intro z ⟨hz0, hz1⟩
    have d1 : HasDerivAt (fun x => Jfunc (r * x)) (r * (myAtanh (r * z) / Real.log 2)) z := by
      have hrx : HasDerivAt (fun x : ℝ => r * x) r z := by simpa using (hasDerivAt_id z).const_mul r
      have h := (Jfunc_hasDerivAt (by nlinarith) (by nlinarith)).comp z hrx
      change HasDerivAt (fun x => Jfunc (r * x)) _ z at h
      convert h using 1; ring
    have d2 := (Jfunc_hasDerivAt (by linarith) hz1).const_mul q
    convert d1.sub d2 using 1; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinc : StrictMonoOn ψ (Set.Icc 0 zStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 zStar) hψ_cont.continuousOn fun z hz => ?_
    rw [interior_Icc] at hz
    have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz.1, lt_trans hz.2 hzStar_Ioo.2⟩
    rw [(hψ_deriv z hz_Ioo).deriv]
    have hρ_gt : q < ρ z := by rw [← hzStar_eq]; exact hρ_anti hz_Ioo hzStar_Ioo hz.2
    have ha_pos : 0 < myAtanh z := myAtanh_pos hz_Ioo.1 hz_Ioo.2
    dsimp only [ρ] at hρ_gt; rw [lt_div_iff₀ ha_pos] at hρ_gt
    exact div_pos (by linarith) hlog2_pos
  have hdec : StrictAntiOn ψ (Set.Icc zStar 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc zStar 1) hψ_cont.continuousOn fun z hz => ?_
    rw [interior_Icc] at hz
    have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hzStar_Ioo.1 hz.1, hz.2⟩
    rw [(hψ_deriv z hz_Ioo).deriv]
    have hρ_lt : ρ z < q := by rw [← hzStar_eq]; exact hρ_anti hzStar_Ioo hz_Ioo hz.1
    have ha_pos : 0 < myAtanh z := myAtanh_pos hz_Ioo.1 hz_Ioo.2
    dsimp only [ρ] at hρ_lt; rw [div_lt_iff₀ ha_pos] at hρ_lt
    exact div_neg_of_neg_of_pos (by linarith) hlog2_pos
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ, Jfunc]
    have hbe_half : binaryEntropy (1 / 2) = 1 := by
      unfold binaryEntropy negPLogP log2
      rw [if_neg (by norm_num), if_neg (by norm_num)]
      have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_one]
      field_simp [hlog2_ne]; ring
    rw [mul_zero, add_zero, hbe_half]; ring
  refine ⟨zStar, hzStar_Ioo, ?_, hstat, fun z hz hne => ?_⟩
  · rw [← hψ0]; exact hinc ⟨le_rfl, hzStar_Ioo.1.le⟩ ⟨hzStar_Ioo.1.le, le_rfl⟩ hzStar_Ioo.1
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hinc ⟨hz.1, hlt.le⟩ ⟨hzStar_Ioo.1.le, le_rfl⟩ hlt
    · exact hdec ⟨le_rfl, hzStar_Ioo.2.le⟩ ⟨hgt.le, hz.2⟩ hgt

/-- Strict monotonicity of the unique maximizer `z*(r)` in `r`: if `0 < r₁ < r₂ < 1` and
    `0 < q < r₁^2`, then `zStar(r₁) < zStar(r₂)`. -/
lemma j_erasure_max_strictMono {r₁ r₂ q z₁ z₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂1 : r₂ < 1) (hq0 : 0 < q)
    (hz₁ : z₁ ∈ Set.Ioo (0 : ℝ) 1) (hz₂ : z₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hstat₁ : r₁ * myAtanh (r₁ * z₁) = q * myAtanh z₁)
    (hstat₂ : r₂ * myAtanh (r₂ * z₂) = q * myAtanh z₂)
    (hmax₂ : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z₂ →
      Jfunc (r₂ * z) - q * Jfunc z < Jfunc (r₂ * z₂) - q * Jfunc z₂) :
    z₁ < z₂ := by
  -- At z₁, r₂ * myAtanh (r₂ * z₁) > r₁ * myAtanh (r₁ * z₁) = q * myAtanh z₁,
  -- so the derivative of J(r₂ z) - q J(z) at z₁ is strictly positive!
  -- If z₂ ≤ z₁, then by strict decrease of ρ₂(z) on (0, 1), at z₁ we would have ρ₂(z₁) ≤ ρ₂(z₂) = q, contradiction!
  by_contra hle; push Not at hle
  -- Actually simpler: compare J(r₂ z) - q J(z) at z₁ + ε vs z₁? No, just check: if z₂ ≤ z₁,
  -- we already know from j_erasure_unique_max that for r₂, r₂ * myAtanh (r₂ * z) ≤ q * myAtanh z for all z ≥ z₂!
  -- Wait: if z₂ = z₁, then r₂ * myAtanh (r₂ * z₁) = q * myAtanh z₁ = r₁ * myAtanh (r₁ * z₁), impossible since r₁ < r₂!
  -- If z₂ < z₁, then on [z₂, z₁], ψ₂(z) = J(r₂ z) - q J(z) is maximized at z₂, so ψ₂'(z₂) = 0;
  -- let's just use the direct derivative check on ρ₂(z)!
  have hgt : r₁ * myAtanh (r₁ * z₁) < r₂ * myAtanh (r₂ * z₁) := by
    have h1 : myAtanh (r₁ * z₁) < myAtanh (r₂ * z₁) :=
      myAtanh_strictMonoOn ⟨by nlinarith [hz₁.1], by nlinarith [hz₁.2]⟩
        ⟨by nlinarith [hz₁.1], by nlinarith [hz₁.2]⟩ (by nlinarith [hz₁.1])
    have hpos : 0 < myAtanh (r₁ * z₁) := myAtanh_pos (mul_pos hr₁0 hz₁.1) (by nlinarith [hz₁.2])
    nlinarith
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith
  · -- z₂ < z₁: at z₁, ψ₂'(z₁) = (r₂ * myAtanh (r₂ * z₁) - q * myAtanh z₁) / log 2 > 0,
    -- which means ψ₂(z₁ + ε) > ψ₂(z₁) for small ε > 0; wait, that doesn't directly contradict ψ₂(z₁) < ψ₂(z₂)!
    -- Instead, prove ρ₂(z₁) < ρ₂(z₂) = q directly from the 5-line h(z) < 0 argument!
    have hlt_ρ : r₂ * myAtanh (r₂ * z₁) / myAtanh z₁ < r₂ * myAtanh (r₂ * z₂) / myAtanh z₂ := by
      -- Reuse strictAntiOn of ρ₂ on (0, 1) via the same 1-derivative proof on h₂!
      let h₂ : ℝ → ℝ := fun z => r₂ * (1 - z ^ 2) * myAtanh z - (1 - (r₂ * z) ^ 2) * myAtanh (r₂ * z)
      have hh₂_neg : ∀ z ∈ Set.Ioo (0 : ℝ) 1, h₂ z < 0 := by
        intro z ⟨hz0, hz1⟩
        have hh0 : h₂ 0 = 0 := by simp [h₂, myAtanh_zero]
        rw [← hh0]
        have hcont : ContinuousOn h₂ (Set.Icc 0 z) := by
          have hcA : ContinuousOn myAtanh (Set.Icc 0 z) :=
            ((((continuous_const.add continuous_id : Continuous (fun t : ℝ => 1 + t)).continuousOn.div
              (continuous_const.sub continuous_id : Continuous (fun t : ℝ => 1 - t)).continuousOn
              (fun t ht => ne_of_gt (show 0 < 1 - t by linarith [ht.2, hz1]))).log
              (fun t ht => ne_of_gt (div_pos (show 0 < 1 + t by linarith [ht.1]) (show 0 < 1 - t by linarith [ht.2, hz1]))))).const_mul _
          have hcAr : ContinuousOn (fun t => myAtanh (r₂ * t)) (Set.Icc 0 z) :=
            hcA.comp (continuous_const.mul continuous_id).continuousOn
              (fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩)
          exact ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn.mul hcA).sub
            ((continuous_const.sub ((continuous_const.mul continuous_id).pow 2)).continuousOn.mul hcAr)
        have hhd : ∀ t ∈ Set.Ioo 0 z, HasDerivAt h₂ (2 * r₂ * t * (r₂ * myAtanh (r₂ * t) - myAtanh t)) t := by
          intro t ⟨ht0, htz⟩
          have ht1 : t < 1 := lt_trans htz hz1
          have hr₂0 : 0 < r₂ := lt_trans hr₁0 hr₁₂
          have hrt0 : 0 < r₂ * t := mul_pos hr₂0 ht0
          have hrt1 : r₂ * t < 1 := by nlinarith
          have hne1 : 1 - t ^ 2 ≠ 0 := by nlinarith
          have hne2 : 1 - (r₂ * t) ^ 2 ≠ 0 := by nlinarith
          have d1 : HasDerivAt (fun x => r₂ * (1 - x ^ 2) * myAtanh x) (-2 * r₂ * t * myAtanh t + r₂) t := by
            have da : HasDerivAt (fun x : ℝ => r₂ * (1 - x ^ 2)) (-2 * r₂ * t) t := by
              convert ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).const_mul r₂ using 1; ring
            convert da.mul (myAtanh_deriv (by linarith) ht1) using 1; field_simp [hne1]
          have d2 : HasDerivAt (fun x => (1 - (r₂ * x) ^ 2) * myAtanh (r₂ * x))
              (-2 * r₂ ^ 2 * t * myAtanh (r₂ * t) + r₂) t := by
            have hrx : HasDerivAt (fun x : ℝ => r₂ * x) r₂ t := by simpa using (hasDerivAt_id t).const_mul r₂
            have da : HasDerivAt (fun x : ℝ => 1 - (r₂ * x) ^ 2) (-2 * r₂ ^ 2 * t) t := by
              have h := ((hasDerivAt_pow 2 (r₂ * t)).comp t hrx).const_sub (1 : ℝ)
              change HasDerivAt (fun x : ℝ => 1 - (r₂ * x) ^ 2) _ t at h
              convert h using 1; ring
            have db : HasDerivAt (fun x => myAtanh (r₂ * x)) (r₂ / (1 - (r₂ * t) ^ 2)) t := by
              have h := (myAtanh_deriv (by linarith) hrt1).comp t hrx
              change HasDerivAt (fun x => myAtanh (r₂ * x)) _ t at h
              convert h using 1; ring
            have hmul := da.mul db
            change HasDerivAt (fun x => (1 - (r₂ * x) ^ 2) * myAtanh (r₂ * x))
              ((-2 * r₂ ^ 2 * t) * myAtanh (r₂ * t) + (1 - (r₂ * t) ^ 2) * (r₂ / (1 - (r₂ * t) ^ 2))) t at hmul
            convert hmul using 1; rw [mul_div_cancel₀ _ hne2]
          convert d1.sub d2 using 1; ring
        exact strictAntiOn_of_deriv_neg (convex_Icc 0 z) hcont
          (fun t ht => by
            have ht' : t ∈ Set.Ioo 0 z := by simpa [interior_Icc] using ht
            rw [(hhd t ht').deriv]
            have ht1 : t < 1 := lt_trans ht'.2 hz1
            have ha_lt : myAtanh (r₂ * t) < myAtanh t :=
              myAtanh_strictMonoOn ⟨by nlinarith [ht'.1], by nlinarith⟩ ⟨ht'.1.le, ht1⟩ (by nlinarith [ht'.1])
            have ha_pos : 0 < myAtanh (r₂ * t) := myAtanh_pos (by nlinarith [ht'.1]) (by nlinarith)
            have hneg : r₂ * myAtanh (r₂ * t) - myAtanh t < 0 := by nlinarith
            exact mul_neg_of_pos_of_neg (by nlinarith [ht'.1, hr₁0, hr₁₂]) hneg)
          (Set.left_mem_Icc.mpr hz0.le) (Set.right_mem_Icc.mpr hz0.le) hz0
      have hρ_anti : StrictAntiOn (fun z => r₂ * myAtanh (r₂ * z) / myAtanh z) (Set.Ioo (0 : ℝ) 1) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
        · have hcA : ContinuousOn myAtanh (Set.Ioo 0 1) :=
            ((((continuous_const.add continuous_id : Continuous (fun t : ℝ => 1 + t)).continuousOn.div
              (continuous_const.sub continuous_id : Continuous (fun t : ℝ => 1 - t)).continuousOn
              (fun t ht => ne_of_gt (show 0 < 1 - t by linarith [ht.2]))).log
              (fun t ht => ne_of_gt (div_pos (show 0 < 1 + t by linarith [ht.1]) (show 0 < 1 - t by linarith [ht.2]))))).const_mul _
          have hcAr : ContinuousOn (fun t => myAtanh (r₂ * t)) (Set.Ioo 0 1) :=
            hcA.comp (continuous_const.mul continuous_id).continuousOn (fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
          exact (hcAr.const_mul r₂).div hcA (fun t ht => (myAtanh_pos ht.1 ht.2).ne')
        · intro z hz; rw [interior_Ioo] at hz
          have hrt1 : r₂ * z < 1 := by nlinarith [hz.2]
          have ha_pos : 0 < myAtanh z := myAtanh_pos hz.1 hz.2
          have dnum : HasDerivAt (fun x => r₂ * myAtanh (r₂ * x)) (r₂ ^ 2 / (1 - (r₂ * z) ^ 2)) z := by
            have hrx : HasDerivAt (fun x : ℝ => r₂ * x) r₂ z := by simpa using (hasDerivAt_id z).const_mul r₂
            have h := ((myAtanh_deriv (by nlinarith [hz.1]) hrt1).comp z hrx).const_mul r₂
            change HasDerivAt (fun x => r₂ * myAtanh (r₂ * x)) _ z at h
            convert h using 1; ring
          have hdρ := dnum.div (myAtanh_deriv (by linarith [hz.1]) hz.2) ha_pos.ne'
          change HasDerivAt (fun x => r₂ * myAtanh (r₂ * x) / myAtanh x) _ z at hdρ
          change deriv (fun x => r₂ * myAtanh (r₂ * x) / myAtanh x) z < 0
          rw [hdρ.deriv]
          have hnum_eq : r₂ ^ 2 / (1 - (r₂ * z) ^ 2) * myAtanh z - r₂ * myAtanh (r₂ * z) * (1 / (1 - z ^ 2)) =
              r₂ * h₂ z / ((1 - (r₂ * z) ^ 2) * (1 - z ^ 2)) := by
            have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
            have h2 : 1 - (r₂ * z) ^ 2 ≠ 0 := by nlinarith [mul_pos (lt_trans hr₁0 hr₁₂) hz.1, hrt1]
            rw [eq_div_iff (mul_ne_zero h2 h1), sub_mul]
            have ha1 : r₂ ^ 2 / (1 - (r₂ * z) ^ 2) * myAtanh z * ((1 - (r₂ * z) ^ 2) * (1 - z ^ 2)) =
                r₂ ^ 2 * (1 - z ^ 2) * myAtanh z := by
              rw [show r₂ ^ 2 / (1 - (r₂ * z) ^ 2) * myAtanh z * ((1 - (r₂ * z) ^ 2) * (1 - z ^ 2)) =
                (r₂ ^ 2 / (1 - (r₂ * z) ^ 2) * (1 - (r₂ * z) ^ 2)) * ((1 - z ^ 2) * myAtanh z) by ring,
                div_mul_cancel₀ _ h2]; ring
            have ha2 : r₂ * myAtanh (r₂ * z) * (1 / (1 - z ^ 2)) * ((1 - (r₂ * z) ^ 2) * (1 - z ^ 2)) =
                r₂ * (1 - (r₂ * z) ^ 2) * myAtanh (r₂ * z) := by
              rw [show r₂ * myAtanh (r₂ * z) * (1 / (1 - z ^ 2)) * ((1 - (r₂ * z) ^ 2) * (1 - z ^ 2)) =
                (1 / (1 - z ^ 2) * (1 - z ^ 2)) * (r₂ * (1 - (r₂ * z) ^ 2) * myAtanh (r₂ * z)) by ring,
                div_mul_cancel₀ _ h1]; ring
            rw [ha1, ha2]; dsimp only [h₂]; ring
          rw [hnum_eq]
          have hpos1 : 0 < (1 - (r₂ * z) ^ 2) * (1 - z ^ 2) :=
            mul_pos (by nlinarith [mul_pos (lt_trans hr₁0 hr₁₂) hz.1, hrt1]) (by nlinarith [hz.1, hz.2])
          exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (hh₂_neg z hz)) hpos1) (sq_pos_of_pos ha_pos)
      exact hρ_anti hz₂ hz₁ hlt
    have ha1 := myAtanh_pos hz₁.1 hz₁.2
    have ha2 := myAtanh_pos hz₂.1 hz₂.2
    rw [hstat₂, mul_div_cancel_right₀ _ ha2.ne'] at hlt_ρ
    rw [div_lt_iff₀ ha1] at hlt_ρ
    linarith

/-! ### 2. Binary Mutual Information Formulas for `E_q` and `B_r` -/

/-- For uniform binary `X` and `Y = E_q(X)`, `I(U; Y) = q * I(U; X)` for every `U - X - Y`. -/
lemma binary_erasure_mutualInfo {U : Type} [Fintype U]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (Q : Channel Bool U) :
    let P := jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0 hq1)
    let J : ProbDist (U × Bool × Option Bool) :=
      { pmf := fun t => P.pmf (t.2.1, t.2.2) * (Q t.2.1).pmf t.1
        nonneg := fun t => mul_nonneg (P.nonneg _) ((Q _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (Q _).sum_one, mul_one]; exact P.sum_one }
    mutualInfo (J.map (fun t => (t.1, t.2.2))) = q * mutualInfo (J.map (fun t => (t.1, t.2.1))) := by
  intro P J
  classical
  -- Compute H(Y | U) = h₂(q) + q * H(X | U) and H(Y) = h₂(q) + q * H(X)!
  -- Actually directly: for any distribution p on Bool, H(pushforward p E_q) = h₂(q) + q * H(p)!
  have hH_erasure : ∀ p : ProbDist Bool,
      shannonEntropy (pushforward p (erasureChannel q hq0 hq1)) = binaryEntropy q + q * shannonEntropy p := by
    intro p
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_option, Fintype.sum_bool, Fintype.sum_bool]
    have hnone : (pushforward p (erasureChannel q hq0 hq1)).pmf none = 1 - q := by
      dsimp only [pushforward, ProbDist.snd, jointOfChannel, erasureChannel]
      rw [Fintype.sum_bool, ← add_mul]; have h1 := p.sum_one; rw [Fintype.sum_bool] at h1; rw [h1, one_mul]
    have hsome : ∀ b : Bool, (pushforward p (erasureChannel q hq0 hq1)).pmf (some b) = q * p.pmf b := by
      intro b; dsimp only [pushforward, ProbDist.snd, jointOfChannel, erasureChannel]; rw [Fintype.sum_bool]; cases b <;> simp <;> ring
    rw [hnone, hsome true, hsome false]
    have hneg_mul : ∀ a : ℝ, 0 ≤ a → negPLogP (q * a) = q * negPLogP a + a * negPLogP q := by
      intro a ha
      unfold negPLogP log2
      by_cases hq : q ≤ 0
      · have hq0' : q = 0 := le_antisymm hq hq0; simp [hq0']
      · by_cases ha0 : a ≤ 0
        · have ha0' : a = 0 := le_antisymm ha0 ha; simp [ha0']
        · have hqp : 0 < q := lt_of_not_ge hq
          have hap : 0 < a := lt_of_not_ge ha0
          rw [if_neg (not_le.mpr (mul_pos hqp hap)), if_neg hq, if_neg ha0, Real.log_mul hqp.ne' hap.ne']
          ring
    rw [hneg_mul (p.pmf true) (p.nonneg true), hneg_mul (p.pmf false) (p.nonneg false)]
    have h1 := p.sum_one; rw [Fintype.sum_bool] at h1
    have hsum_q : p.pmf true * negPLogP q + p.pmf false * negPLogP q = negPLogP q := by
      rw [← add_mul, h1, one_mul]
    linarith
  -- Apply condEntropy_eq_sum_slice_joint to (Y, U) and (X, U)
  have hce : condEntropy (J.map (fun t => (t.2.2, t.1))) =
      binaryEntropy q + q * condEntropy (J.map (fun t => (t.2.1, t.1))) := by
    obtain ⟨slY, hslY, hceY⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.2, t.1)))
    obtain ⟨slX, hslX, hceX⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.1, t.1)))
    have hsndY : (J.map (fun t => (t.2.2, t.1))).snd = J.map Prod.fst := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hsndX : (J.map (fun t => (t.2.1, t.1))).snd = J.map Prod.fst := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hceY, hceX, hsndY, hsndX]
    have hslice : ∀ u : U, 0 < (J.map Prod.fst).pmf u →
        slY u = pushforward (slX u) (erasureChannel q hq0 hq1) := by
      intro u hu
      apply ProbDist.ext_pmf; funext y
      rw [hslY u y (by rwa [hsndY]), hsndY]
      dsimp only [pushforward, jointOfChannel]
      have hsub : ∑ x : Bool, (slX u).pmf x * (erasureChannel q hq0 hq1 x).pmf y =
          (∑ x : Bool, (J.map (fun t => (t.2.1, t.1))).pmf (x, u) * (erasureChannel q hq0 hq1 x).pmf y) / (J.map Prod.fst).pmf u := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [hslX u x (by rwa [hsndX]), hsndX, div_mul_eq_mul_div]
      change _ = ∑ x : Bool, (slX u).pmf x * (erasureChannel q hq0 hq1 x).pmf y
      rw [hsub]; congr 1
      change (J.map (fun t => (t.2.2, t.1))).pmf (y, u) =
        ∑ x : Bool, (J.map (fun t => (t.2.1, t.1))).pmf (x, u) * (erasureChannel q hq0 hq1 x).pmf y
      simp only [ProbDist.map, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte, J, P, jointOfChannel]
          rw [Finset.sum_mul, Finset.sum_eq_single u]
          · rw [Finset.sum_mul, Finset.sum_eq_single x]
            · simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (erasureChannel q hq0 hq1 x).sum_one, mul_one]; ring
            · intro x' _ hne; exact mul_eq_zero.mpr (Or.inl (Finset.sum_eq_zero fun _ _ => by simp [hne]))
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact mul_eq_zero.mpr (Or.inl (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]))
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum : ∑ u : U, (J.map Prod.fst).pmf u * shannonEntropy (slY u) =
        ∑ u : U, (J.map Prod.fst).pmf u * (binaryEntropy q + q * shannonEntropy (slX u)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : 0 < (J.map Prod.fst).pmf u
      · rw [hslice u hu, hH_erasure]
      · have hu0 : (J.map Prod.fst).pmf u = 0 := le_antisymm (not_lt.mp hu) ((J.map Prod.fst).nonneg u)
        simp [hu0]
    rw [hsum]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (J.map Prod.fst).sum_one, one_mul]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  have hHY : shannonEntropy (J.map (fun t => t.2.2)) = binaryEntropy q + q * shannonEntropy (J.map (fun t => t.2.1)) := by
    have hm1 : J.map (fun t => t.2.1) = ProbDist.uniform (α := Bool) := by
      apply ProbDist.ext_pmf; funext x
      dsimp only [ProbDist.map, J, jointOfChannel]; rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        have : ∀ y, ∑ u : U, (ProbDist.uniform (α := Bool)).pmf x * (erasureChannel q hq0 hq1 x).pmf y * (Q x).pmf u =
            (ProbDist.uniform (α := Bool)).pmf x * (erasureChannel q hq0 hq1 x).pmf y := fun y => by
          rw [← Finset.mul_sum, (Q x).sum_one, mul_one]
        change (∑ y : Option Bool, ∑ u : U, (ProbDist.uniform (α := Bool)).pmf x * (erasureChannel q hq0 hq1 x).pmf y * (Q x).pmf u) = _
        simp_rw [this, ← Finset.mul_sum, (erasureChannel q hq0 hq1 x).sum_one, mul_one]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hm2 : J.map (fun t => t.2.2) = pushforward (ProbDist.uniform (α := Bool)) (erasureChannel q hq0 hq1) := by
      apply ProbDist.ext_pmf; funext y
      dsimp only [ProbDist.map, pushforward, ProbDist.snd, J, P, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, ← Finset.mul_sum, (Q x).sum_one, mul_one]
      · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hm1, hm2, hH_erasure]
  rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
    mutualInfo_comm' (J.map (fun t => (t.1, t.2.1))), mutualInfo_eq_shannon_sub_cond']
  have hsw1 : (J.map (fun t => (t.1, t.2.2))).map Prod.swap = J.map (fun t => (t.2.2, t.1)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have hsw2 : (J.map (fun t => (t.1, t.2.1))).map Prod.swap = J.map (fun t => (t.2.1, t.1)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have hf1 : (J.map (fun t => (t.2.2, t.1))).fst = J.map (fun t => t.2.2) := by
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have hf2 : (J.map (fun t => (t.2.1, t.1))).fst = J.map (fun t => t.2.1) := by
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hsw1, hsw2, hf1, hf2, hHY, hce]; ring

/-- For uniform binary `X` and `Y = B_r(X)` (`bscChannel r`), `I(U; B_r) = ∑_u P(u) Jfunc (r * |2 P(X=true|u) - 1|)`. -/
lemma binary_bsc_mutualInfo {U : Type} [Fintype U]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (Q : Channel Bool U) :
    let P := jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel r hr0 hr1)
    let J : ProbDist (U × Bool × Bool) :=
      { pmf := fun t => P.pmf (t.2.1, t.2.2) * (Q t.2.1).pmf t.1
        nonneg := fun t => mul_nonneg (P.nonneg _) ((Q _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (Q _).sum_one, mul_one]; exact P.sum_one }
    ∃ post : U → ProbDist Bool,
      (∀ u x, 0 < (J.map Prod.fst).pmf u →
        (post u).pmf x = (J.map (fun t => (t.2.1, t.1))).pmf (x, u) / (J.map Prod.fst).pmf u) ∧
      mutualInfo (J.map (fun t => (t.1, t.2.1))) =
        ∑ u : U, (J.map Prod.fst).pmf u * Jfunc |2 * (post u).pmf true - 1| ∧
      mutualInfo (J.map (fun t => (t.1, t.2.2))) =
        ∑ u : U, (J.map Prod.fst).pmf u * Jfunc (r * |2 * (post u).pmf true - 1|) := by
  intro P J
  classical
  obtain ⟨post, hpost, hceX⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.1, t.1)))
  have hsndX : (J.map (fun t => (t.2.1, t.1))).snd = J.map Prod.fst := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have hH_bool : shannonEntropy (ProbDist.uniform (α := Bool)) = 1 := by
    unfold shannonEntropy ProbDist.uniform
    simp only [Fintype.card_bool, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold negPLogP log2
    rw [if_neg (by norm_num : ¬ ((1 : ℝ) / 2 ≤ 0)), Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2_ne]; ring
  have hbe_sym : ∀ t : ℝ, binaryEntropy ((1 + |t|) / 2) = binaryEntropy ((1 + t) / 2) := by
    intro t; rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; unfold binaryEntropy
      have h1 : 1 - (1 + -t) / 2 = (1 + t) / 2 := by ring
      have h2 : 1 - (1 + t) / 2 = (1 + -t) / 2 := by ring
      rw [h1, h2]; ring
  refine ⟨post, fun u x hu => by rw [hpost u x (by rwa [hsndX]), hsndX], ?_, ?_⟩
  · -- I(U; X) = 1 - H(X | U) = ∑_u P(u) J(|2 p_u - 1|)
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
    have hsw : (J.map (fun t => (t.1, t.2.1))).map Prod.swap = J.map (fun t => (t.2.1, t.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : (J.map (fun t => (t.2.1, t.1))).fst = ProbDist.uniform (α := Bool) := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      apply ProbDist.ext_pmf; funext x
      dsimp only [ProbDist.map, J, P, jointOfChannel, Function.comp_def]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        have : ∀ y, ∑ u : U, (ProbDist.uniform (α := Bool)).pmf x * (bscChannel r hr0 hr1 x).pmf y * (Q x).pmf u =
            (ProbDist.uniform (α := Bool)).pmf x * (bscChannel r hr0 hr1 x).pmf y := fun y => by
          rw [← Finset.mul_sum, (Q x).sum_one, mul_one]
        simp_rw [this, ← Finset.mul_sum, (bscChannel r hr0 hr1 x).sum_one, mul_one]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsw, hfst, hH_bool, hceX, hsndX]
    have h1 : (1 : ℝ) = ∑ u : U, (J.map Prod.fst).pmf u * 1 := by
      rw [← Finset.sum_mul, (J.map Prod.fst).sum_one, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← mul_sub]; congr 1
    unfold Jfunc; rw [hbe_sym]
    have hEq : (1 + (2 * (post u).pmf true - 1)) / 2 = (post u).pmf true := by ring
    rw [hEq]; congr 1
    unfold shannonEntropy binaryEntropy
    have hs := (post u).sum_one; rw [Fintype.sum_bool] at hs ⊢
    have hf : (post u).pmf false = 1 - (post u).pmf true := by linarith
    rw [hf]
  · -- I(U; B_r) = 1 - H(B_r | U) = ∑_u P(u) J(r * |2 p_u - 1|)
    obtain ⟨slY, hslY, hceY⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.2, t.1)))
    have hsndY : (J.map (fun t => (t.2.2, t.1))).snd = J.map Prod.fst := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
    have hsw : (J.map (fun t => (t.1, t.2.2))).map Prod.swap = J.map (fun t => (t.2.2, t.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : (J.map (fun t => (t.2.2, t.1))).fst = ProbDist.uniform (α := Bool) := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      apply ProbDist.ext_pmf; funext y
      dsimp only [ProbDist.map, J, jointOfChannel, bscChannel, bscProbChannel, ProbDist.uniform]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
      have hinner : ∀ x : Bool, ∑ y' : Bool, ∑ u : U,
          (if y' = y then (1 / (Fintype.card Bool : ℝ)) * (if y' = x then 1 - (1 - r) / 2 else (1 - r) / 2) * (Q x).pmf u else 0) =
          (1 / 2 : ℝ) * (if y = x then 1 - (1 - r) / 2 else (1 - r) / 2) := fun x => by
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte, ← Finset.mul_sum, (Q x).sum_one, mul_one, Fintype.card_bool, Nat.cast_ofNat]
        · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      trans (∑ x : Bool, (1 / 2 : ℝ) * (if y = x then 1 - (1 - r) / 2 else (1 - r) / 2))
      · refine Finset.sum_congr rfl fun x _ => (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr).trans (hinner x)
      rw [Fintype.sum_bool]; cases y <;> simp <;> ring
    rw [hsw, hfst, hH_bool, hceY, hsndY]
    have h1 : (1 : ℝ) = ∑ u : U, (J.map Prod.fst).pmf u * 1 := by
      rw [← Finset.sum_mul, (J.map Prod.fst).sum_one, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : 0 < (J.map Prod.fst).pmf u
    · rw [← mul_sub]; congr 1
      have hsl_true : (slY u).pmf true = (1 + r * (2 * (post u).pmf true - 1)) / 2 := by
        rw [hslY u true (by rwa [hsndY]), hsndY]
        have hnum : (J.map (fun t => (t.2.2, t.1))).pmf (true, u) =
            (1 - (1 - r) / 2) * (J.map (fun t => (t.2.1, t.1))).pmf (true, u) +
            ((1 - r) / 2) * (J.map (fun t => (t.2.1, t.1))).pmf (false, u) := by
          simp only [ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single u]
          · rw [Fintype.sum_bool]
            have hterm : ∀ x : Bool, ∑ y' : Bool,
                (if (y', u) = (true, u) then J.pmf (u, x, y') else 0) =
                (if x = true then 1 - (1 - r) / 2 else (1 - r) / 2) *
                  (∑ u' : U, ∑ x' : Bool, ∑ y' : Bool, if (x', u') = (x, u) then J.pmf (u', x', y') else 0) := by
              intro x
              rw [Finset.sum_eq_single true]
              · simp only [↓reduceIte]
                rw [Finset.sum_eq_single u]
                · rw [Finset.sum_eq_single x]
                  · simp only [↓reduceIte, J, jointOfChannel, bscChannel, bscProbChannel]
                    have hsum1 : ∑ y' : Bool, J.pmf (u, x, y') =
                        (ProbDist.uniform (α := Bool)).pmf x * (Q x).pmf u := by
                      dsimp only [J, P, jointOfChannel, bscChannel, bscProbChannel]
                      rw [Fintype.sum_bool]; cases x <;> simp <;> ring
                    rw [hsum1]; dsimp only [J, P, jointOfChannel, bscChannel, bscProbChannel]
                    cases x <;> simp <;> ring
                  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro y' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            trans ((∑ y' : Bool, if (y', u) = (true, u) then J.pmf (u, true, y') else 0) +
              ∑ y' : Bool, if (y', u) = (true, u) then J.pmf (u, false, y') else 0)
            · exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by congr) (Finset.sum_congr rfl fun _ _ => by congr)
            rw [hterm true, hterm false]
            simp only [↓reduceIte, Bool.false_eq_true]
            exact congrArg₂ (· + ·)
              (congrArg ((1 - (1 - r) / 2) * ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr))
              (congrArg (((1 - r) / 2) * ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr))
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hnum, add_div, mul_div_assoc, mul_div_assoc]
        have hpT := hpost u true (by rwa [hsndX]); rw [hsndX] at hpT
        have hpF := hpost u false (by rwa [hsndX]); rw [hsndX] at hpF
        have hs := (post u).sum_one; rw [Fintype.sum_bool] at hs
        rw [← hpT, ← hpF]; nlinarith
      unfold Jfunc
      have habs : r * |2 * (post u).pmf true - 1| = |r * (2 * (post u).pmf true - 1)| := by
        rw [abs_mul, abs_of_nonneg hr0]
      rw [habs, hbe_sym]; congr 1
      unfold shannonEntropy binaryEntropy
      have hs := (slY u).sum_one; rw [Fintype.sum_bool] at hs ⊢
      have hf : (slY u).pmf false = 1 - (slY u).pmf true := by linarith
      rw [hf, hsl_true]
    · have hu0 : (J.map Prod.fst).pmf u = 0 := le_antisymm (not_lt.mp hu) ((J.map Prod.fst).nonneg u)
      simp [hu0]

end InfoTheory.PaperProofs.FourSourceEntropyBinning
