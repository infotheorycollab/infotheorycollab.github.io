import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryLaplace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Negative Zeros of the Airy Function and Orthonormal Eigenfunctions

This module establishes the spectral properties of the Airy function `Ai`:
1. Energy functional `airyEnergy x := Ai' x ^ 2 - x * Ai x ^ 2`, monotonicity, `Ai' x < 0` on
   `[0, ∞)`, and `-Ai' x ≥ √x * Ai x` on `[0, ∞)`.
2. Sturm comparison on `(-∞, 0)` giving existence and strict enumeration of all negative zeros
   `0 > airyZero 0 > airyZero 1 > ...` (`a_1 = airyZero 0`, `a_k = airyZero (k - 1)`),
   exhausting `{x : ℝ | Ai x = 0}`.
3. Quantitative growth bound `|airyZero k| ≥ c₁ * (k + 1)^(2/3)` and uniform derivative lower
   bound `Ai' (airyZero k) ^ 2 ≥ Ai' 0 ^ 2 > 0`.
4. Exact normalization `∫_0^∞ Ai(t + a_k)^2 dt = Ai'(a_k)^2` and orthogonality
   `∫_0^∞ Ai(t + a_k) Ai(t + a_m) dt = 0` (`k ≠ m`).
-/

open MeasureTheory Real Filter Topology Set

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### Part 1: Energy functional and half-line decay of `Ai'` -/

/-- The Airy energy functional `E(x) = Ai'(x)^2 - x * Ai(x)^2`. -/
noncomputable def airyEnergy (x : ℝ) : ℝ := Ai' x ^ 2 - x * Ai x ^ 2

lemma continuous_Ai : Continuous Ai :=
  Complex.continuous_re.comp (differentiable_AiC.continuous.comp Complex.continuous_ofReal)

lemma continuous_Ai' : Continuous Ai' := fun_prop_or_deriv where
  fun_prop_or_deriv :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Ai' x).continuousAt

lemma hasDerivAt_airyEnergy (x : ℝ) : HasDerivAt airyEnergy (-(Ai x ^ 2)) x := by
  have h1 : HasDerivAt (fun t => Ai' t ^ 2) (2 * Ai' x ^ 1 * (x * Ai x)) x :=
    (hasDerivAt_Ai' x).pow 2
  have h2 : HasDerivAt (fun t => t * Ai t ^ 2)
      (1 * Ai x ^ 2 + x * (2 * Ai x ^ 1 * Ai' x)) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_Ai x).pow 2)
  exact (h1.sub h2).congr_deriv (by ring)

lemma airyEnergy_antitone : Antitone airyEnergy := by
  apply antitone_of_deriv_nonpos
  · exact fun x => (hasDerivAt_airyEnergy x).differentiableAt
  · intro x
    rw [(hasDerivAt_airyEnergy x).deriv]
    exact neg_nonpos.mpr (sq_nonneg _)

/-- `Ai(x)` tends to `0` as `x → +∞`. -/
lemma tendsto_Ai_atTop : Tendsto Ai atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun x => Real.exp (-(2 / 3 : ℝ) * x)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs]
    have h1 := abs_Ai_le_exp_of_one_le hx
    have hsr : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
    exact le_trans h1 (Real.exp_le_exp.mpr (by nlinarith))
  · exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(2 / 3 : ℝ) < 0))

/-- `x * Ai(x)^2 → 0` as `x → +∞`. -/
lemma tendsto_mul_Ai_sq_atTop : Tendsto (fun x : ℝ => x * Ai x ^ 2) atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun x => x * Real.exp (-(4 / 3 : ℝ) * x)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith), abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_Ai_le_exp_of_one_le hx
    have hsr : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
    have h2 : |Ai x| ≤ Real.exp (-(2 / 3 : ℝ) * x) :=
      le_trans h1 (Real.exp_le_exp.mpr (by nlinarith))
    have hsq : Ai x ^ 2 ≤ Real.exp (-(4 / 3 : ℝ) * x) := by
      rw [← sq_abs]
      calc |Ai x| ^ 2 ≤ Real.exp (-(2 / 3 : ℝ) * x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = Real.exp (-(4 / 3 : ℝ) * x) := by rw [sq, ← Real.exp_add]; congr 1; ring
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  · have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simp only [pow_one] at h
    have h' : Tendsto (fun x : ℝ => ((4 / 3 : ℝ) * x) * Real.exp (-((4 / 3 : ℝ) * x))) atTop (nhds 0) :=
      h.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 3))
    have h'' := h'.const_mul (3 / 4 : ℝ)
    simp only [mul_zero] at h''
    refine h''.congr fun x => ?_
    ring_nf

/-- `Ai'(x) < 0` for all `x ≥ 0`. -/
lemma Ai'_neg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Ai' x < 0 := by
  have hmono : MonotoneOn Ai' (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact continuous_Ai'.continuousOn
    · exact fun t _ => (hasDerivAt_Ai' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_Ai' t).deriv]
      exact mul_nonneg ht.le (Ai_pos_of_nonneg ht.le).le
  by_contra hge
  push Not at hge
  -- Then `Ai' t ≥ 0` for all `t ≥ x`, so `Ai t ≥ Ai x > 0` for all `t ≥ x`, contradicting `Ai t → 0`.
  have hAi_mono : MonotoneOn Ai (Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici x)
    · exact continuous_Ai.continuousOn
    · exact fun t _ => (hasDerivAt_Ai t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_Ai t).deriv]
      exact le_trans hge (hmono hx (le_trans hx ht.le) ht.le)
  have hpos : 0 < Ai x := Ai_pos_of_nonneg hx
  have hev := tendsto_Ai_atTop.eventually (Iio_mem_nhds hpos)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  let u := max T x
  have h1 : Ai x ≤ Ai u := hAi_mono self_mem_Ici (le_max_right T x) (le_max_right T x)
  have h2 : Ai u < Ai x := hT u (le_max_left T x)
  linarith

/-- `Ai'(x) → 0` as `x → +∞`. -/
lemma tendsto_Ai'_atTop : Tendsto Ai' atTop (nhds 0) := by
  -- For `x ≥ 1`, `Ai'(x) < 0` and `Ai'` is increasing on `[0, ∞)`.
  -- By MVT on `[x - 1, x]`, `Ai(x) - Ai(x - 1) = Ai'(c) ≤ Ai'(x)` for some `c ∈ (x - 1, x)`.
  refine squeeze_zero_norm' (a := fun x => Ai (x - 1)) ?_
    (tendsto_Ai_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_of_neg (Ai'_neg_of_nonneg (by linarith))]
  have hmono : MonotoneOn Ai' (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact continuous_Ai'.continuousOn
    · exact fun t _ => (hasDerivAt_Ai' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hasDerivAt_Ai' t).deriv]
      exact mul_nonneg ht.le (Ai_pos_of_nonneg ht.le).le
  obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Ai Ai' (by linarith : x - 1 < x)
    continuous_Ai.continuousOn (fun t _ => hasDerivAt_Ai t)
  have hc0 : c ∈ Ici (0 : ℝ) := by change 0 ≤ c; linarith [hc.1]
  have hx0 : x ∈ Ici (0 : ℝ) := by change 0 ≤ x; linarith
  have hle : Ai' c ≤ Ai' x := hmono hc0 hx0 hc.2.le
  have hAi0 : 0 < Ai x := Ai_pos_of_nonneg (by linarith)
  have hslope : Ai' c = Ai x - Ai (x - 1) := by
    rw [hderiv]; ring
  linarith

/-- `airyEnergy x → 0` as `x → +∞`. -/
lemma tendsto_airyEnergy_atTop : Tendsto airyEnergy atTop (nhds 0) := by
  unfold airyEnergy
  have h1 : Tendsto (fun x => Ai' x ^ 2) atTop (nhds (0 ^ 2)) := tendsto_Ai'_atTop.pow 2
  simpa using h1.sub tendsto_mul_Ai_sq_atTop

/-- `airyEnergy x ≥ 0` for all `x : ℝ`. -/
lemma airyEnergy_nonneg (x : ℝ) : 0 ≤ airyEnergy x := by
  by_contra hlt
  push Not at hlt
  have hev := tendsto_airyEnergy_atTop.eventually (Ioi_mem_nhds hlt)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  let u := max T x
  have h1 : airyEnergy u ≤ airyEnergy x := airyEnergy_antitone (le_max_right T x)
  have h2 : airyEnergy x < airyEnergy u := hT u (le_max_left T x)
  linarith

/-- `Ai'(0)^2 > 0`, and in fact `airyEnergy x ≥ Ai'(0)^2 > 0` for all `x ≤ 0`. -/
lemma Ai'_zero_sq_pos : 0 < Ai' 0 ^ 2 := by
  have hneg := Ai'_neg_of_nonneg (le_refl 0)
  exact sq_pos_of_ne_zero hneg.ne

lemma airyEnergy_ge_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : Ai' 0 ^ 2 ≤ airyEnergy x := by
  have h := airyEnergy_antitone hx
  simpa [airyEnergy] using h

/-- For all `x ≥ 0`, `-Ai'(x) ≥ √x * Ai(x)`. -/
lemma neg_Ai'_ge_sqrt_mul_Ai {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x * Ai x ≤ -Ai' x := by
  have hE := airyEnergy_nonneg x
  unfold airyEnergy at hE
  have hsq : (Real.sqrt x * Ai x) ^ 2 ≤ (-Ai' x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hx, neg_sq]
    linarith
  have hnonneg1 : 0 ≤ Real.sqrt x * Ai x := mul_nonneg (Real.sqrt_nonneg _) (Ai_pos_of_nonneg hx).le
  have hnonneg2 : 0 ≤ -Ai' x := by linarith [Ai'_neg_of_nonneg hx]
  nlinarith

/-- `Ai(x)^2` is integrable on `[a, ∞)` with integral equal to `airyEnergy a`. -/
lemma integrableOn_Ai_sq_Ioi (a : ℝ) : IntegrableOn (fun t => Ai t ^ 2) (Ioi a) volume := by
  have hdom : IntegrableOn (fun t => Ai t ^ 2) (Ioi (max a 1)) volume := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(4 / 3 : ℝ) * t)) (Ioi (max a 1)) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -(4 / 3 : ℝ)) (by norm_num) (max a 1)
    refine h1.mono' (continuous_Ai.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have ht1 : 1 ≤ t := le_trans (le_max_right a 1) ht.le
    have hsup := abs_Ai_le_exp_of_one_le ht1
    have hsr : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht1
    have h2 : |Ai t| ≤ Real.exp (-(2 / 3 : ℝ) * t) :=
      le_trans hsup (Real.exp_le_exp.mpr (by nlinarith))
    rw [← sq_abs]
    calc |Ai t| ^ 2 ≤ Real.exp (-(2 / 3 : ℝ) * t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = Real.exp (-(4 / 3 : ℝ) * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hcomp : IntegrableOn (fun t => Ai t ^ 2) (Ioc a (max a 1)) volume :=
    (continuous_Ai.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hunion : Ioi a = Ioc a (max a 1) ∪ Ioi (max a 1) := (Ioc_union_Ioi_eq_Ioi (le_max_left a 1)).symm
  rw [hunion]
  exact hcomp.union hdom

lemma integral_Ai_sq_Ioi (a : ℝ) : ∫ t in Ioi a, Ai t ^ 2 = airyEnergy a := by
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a (integrableOn_Ai_sq_Ioi a) tendsto_id
  have hval : ∀ b : ℝ, ∫ t in a..b, Ai t ^ 2 = airyEnergy a - airyEnergy b := by
    intro b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -airyEnergy t) (f' := fun t => Ai t ^ 2)
      (fun t _ => (hasDerivAt_airyEnergy t).neg.congr_deriv (neg_neg _))
      ((continuous_Ai.pow 2).intervalIntegrable a b)
    linarith
  have hlim2 : Tendsto (fun b => ∫ t in a..b, Ai t ^ 2) atTop (nhds (airyEnergy a)) := by
    simp_rw [hval]
    simpa using tendsto_const_nhds.sub tendsto_airyEnergy_atTop
  exact tendsto_nhds_unique hlim hlim2

/-! ### Part 2: Sturm comparison and enumeration of negative zeros of `Ai` -/

/-- No non-empty interval `[a, b]` with `b ≤ -R < 0` and `b - a ≥ π / √R` can be zero-free for `Ai`. -/
lemma exists_Ai_zero_in_Icc {R a b : ℝ} (hR : 0 < R) (hb : b ≤ -R) (hlen : Real.pi / Real.sqrt R ≤ b - a) :
    ∃ x ∈ Icc a b, Ai x = 0 := by
  by_contra hno
  push Not at hno
  let a' := b - Real.pi / Real.sqrt R
  have ha' : a ≤ a' := by unfold a'; linarith
  have ha'_lt : a' < b := by
    unfold a'
    have : 0 < Real.pi / Real.sqrt R := div_pos Real.pi_pos (Real.sqrt_pos.mpr hR)
    linarith
  -- By IVT, `Ai` has constant sign on `[a', b]`; WLOG `Ai > 0` (by sign `σ ∈ {1, -1}`).
  have hsign : (∀ t ∈ Icc a' b, 0 < Ai t) ∨ (∀ t ∈ Icc a' b, Ai t < 0) := by
    by_cases hpos : 0 < Ai a'
    · left
      intro t ht
      by_contra hle
      push Not at hle
      have hlt : Ai t < 0 := lt_of_le_of_ne hle (hno t ⟨le_trans ha' ht.1, ht.2⟩)
      obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc' ht.1 continuous_Ai.continuousOn ⟨hlt.le, hpos.le⟩
      exact hno c ⟨le_trans ha' (le_trans hc.1 (le_refl _)), le_trans hc.2 ht.2⟩ hzc
    · right
      push Not at hpos
      have hneg : Ai a' < 0 := lt_of_le_of_ne hpos (hno a' ⟨ha', ha'_lt.le⟩)
      intro t ht
      by_contra hge
      push Not at hge
      have hgt : 0 < Ai t := lt_of_le_of_ne hge (hno t ⟨le_trans ha' ht.1, ht.2⟩).symm
      obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc ht.1 continuous_Ai.continuousOn ⟨hneg.le, hgt.le⟩
      exact hno c ⟨le_trans ha' hc.1, le_trans hc.2 ht.2⟩ hzc
  -- Let `ω = √R` and `v(t) = sin(ω (t - a'))`.
  let ω := Real.sqrt R
  have hω : 0 < ω := Real.sqrt_pos.mpr hR
  have hω2 : ω ^ 2 = R := Real.sq_sqrt hR.le
  let v : ℝ → ℝ := fun t => Real.sin (ω * (t - a'))
  let v' : ℝ → ℝ := fun t => ω * Real.cos (ω * (t - a'))
  have hv_deriv : ∀ t, HasDerivAt v (v' t) t := fun t => by
    have h1 : HasDerivAt (fun s => ω * (s - a')) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a').const_mul ω
    simpa [v, v', mul_comm] using h1.sin
  have hv'_deriv : ∀ t, HasDerivAt v' (-R * v t) t := fun t => by
    have h1 : HasDerivAt (fun s => ω * (s - a')) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a').const_mul ω
    have h2 : HasDerivAt v' (ω * (-Real.sin (ω * (t - a')) * ω)) t := h1.cos.const_mul ω
    exact h2.congr_deriv (by dsimp only [v]; rw [← hω2]; ring)
  have hva' : v a' = 0 := by simp [v]
  have hvb : v b = 0 := by
    have : ω * (b - a') = Real.pi := by
      unfold a' ω
      have hne : Real.sqrt R ≠ 0 := hω.ne'
      field_simp [hne]; ring
    simp [v, this]
  have hv'a' : v' a' = ω := by simp [v']
  have hv'b : v' b = -ω := by
    have : ω * (b - a') = Real.pi := by
      unfold a' ω
      have hne : Real.sqrt R ≠ 0 := hω.ne'
      field_simp [hne]; ring
    simp [v', this]
  have hv_pos : ∀ t ∈ Ioo a' b, 0 < v t := by
    intro t ht
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hω (sub_pos.mpr ht.1)
    · have : ω * (b - a') = Real.pi := by
        unfold a' ω
        have hne : Real.sqrt R ≠ 0 := hω.ne'
        field_simp [hne]; ring
      nlinarith [ht.2]
  -- Wronskian `W(t) = Ai(t) v'(t) - Ai'(t) v(t)` satisfies `W'(t) = (-R - t) Ai(t) v(t)`.
  let W : ℝ → ℝ := fun t => Ai t * v' t - Ai' t * v t
  have hW_deriv : ∀ t, HasDerivAt W ((-R - t) * Ai t * v t) t := fun t => by
    have h1 := (hasDerivAt_Ai t).mul (hv'_deriv t)
    have h2 := (hasDerivAt_Ai' t).mul (hv_deriv t)
    convert h1.sub h2 using 1
    ring
  have hW_cont : Continuous W :=
    (continuous_Ai.mul (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))))).sub
      (continuous_Ai'.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  rcases hsign with hpos | hneg
  · -- `Ai > 0` on `[a', b]`, so `W' ≥ 0` on `[a', b]`, hence `W(a') ≤ W(b)`, contradicting `W(a') > 0 > W(b)`.
    have hW_mono : MonotoneOn W (Icc a' b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a' b) hW_cont.continuousOn
      · exact fun t _ => (hW_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hW_deriv t).deriv]
        have h1 : 0 ≤ -R - t := by linarith [ht.2]
        exact mul_nonneg (mul_nonneg h1 (hpos t ⟨ht.1.le, ht.2.le⟩).le) (hv_pos t ht).le
    have hWa' : 0 < W a' := by
      dsimp only [W]; rw [hva', hv'a', mul_zero, sub_zero]
      exact mul_pos (hpos a' ⟨le_refl _, ha'_lt.le⟩) hω
    have hWb : W b < 0 := by
      dsimp only [W]; rw [hvb, hv'b, mul_zero, sub_zero]
      nlinarith [hpos b ⟨ha'_lt.le, le_refl _⟩]
    have hle := hW_mono ⟨le_refl _, ha'_lt.le⟩ ⟨ha'_lt.le, le_refl _⟩ ha'_lt.le
    linarith
  · -- `Ai < 0` on `[a', b]`, so `W' ≤ 0` on `[a', b]`, hence `W(b) ≤ W(a')`, contradicting `W(a') < 0 < W(b)`.
    have hW_anti : AntitoneOn W (Icc a' b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a' b) hW_cont.continuousOn
      · exact fun t _ => (hW_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hW_deriv t).deriv]
        have h1 : 0 ≤ -R - t := by linarith [ht.2]
        have h2 : (-R - t) * Ai t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (hneg t ⟨ht.1.le, ht.2.le⟩).le
        exact mul_nonpos_of_nonpos_of_nonneg h2 (hv_pos t ht).le
    have hWa' : W a' < 0 := by
      dsimp only [W]; rw [hva', hv'a', mul_zero, sub_zero]
      nlinarith [hneg a' ⟨le_refl _, ha'_lt.le⟩]
    have hWb : 0 < W b := by
      dsimp only [W]; rw [hvb, hv'b, mul_zero, sub_zero]
      nlinarith [hneg b ⟨ha'_lt.le, le_refl _⟩]
    have hle := hW_anti ⟨le_refl _, ha'_lt.le⟩ ⟨ha'_lt.le, le_refl _⟩ ha'_lt.le
    linarith

/-- Lower bound on the gap between consecutive zeros `a < b ≤ 0`: `π / √(-a) ≤ b - a`. -/
lemma zero_gap_lower {a b : ℝ} (hab : a < b) (hb0 : b ≤ 0)
    (ha : Ai a = 0) (hb : Ai b = 0) (hno : ∀ t ∈ Ioo a b, Ai t ≠ 0) :
    Real.pi / Real.sqrt (-a) ≤ b - a := by
  by_contra hlt
  push Not at hlt
  have ha_neg : a < 0 := lt_of_lt_of_le hab hb0
  have hpos_a : 0 < -a := by linarith
  let ω := Real.pi / (b - a)
  have hω : 0 < ω := div_pos Real.pi_pos (sub_pos.mpr hab)
  have hω_gt : Real.sqrt (-a) < ω := by
    have hsr : 0 < Real.sqrt (-a) := Real.sqrt_pos.mpr hpos_a
    unfold ω
    rw [lt_div_iff₀ hsr] at hlt
    rw [lt_div_iff₀ (sub_pos.mpr hab)]
    linarith
  have hω2_gt : -a < ω ^ 2 := by
    calc -a = Real.sqrt (-a) ^ 2 := (Real.sq_sqrt hpos_a.le).symm
      _ < ω ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (-a)]) hω_gt
  -- `Ai` has constant sign on `(a, b)`.
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hsign : (∀ t ∈ Ioo a b, 0 < Ai t) ∨ (∀ t ∈ Ioo a b, Ai t < 0) := by
    by_cases hpos : 0 < Ai ((a + b) / 2)
    · left
      intro t ht
      by_contra hle
      push Not at hle
      have hneg : Ai t < 0 := lt_of_le_of_ne hle (hno t ht)
      by_cases htm : t ≤ (a + b) / 2
      · obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc htm continuous_Ai.continuousOn ⟨hneg.le, hpos.le⟩
        exact hno c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 hmid.2⟩ hzc
      · push Not at htm
        obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc' htm.le continuous_Ai.continuousOn ⟨hneg.le, hpos.le⟩
        exact hno c ⟨lt_of_lt_of_le hmid.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hzc
    · right
      push Not at hpos
      have hneg : Ai ((a + b) / 2) < 0 := lt_of_le_of_ne hpos (hno _ hmid)
      intro t ht
      by_contra hge
      push Not at hge
      have hgt : 0 < Ai t := lt_of_le_of_ne hge (hno t ht).symm
      by_cases htm : t ≤ (a + b) / 2
      · obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc' htm continuous_Ai.continuousOn ⟨hneg.le, hgt.le⟩
        exact hno c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 hmid.2⟩ hzc
      · push Not at htm
        obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc htm.le continuous_Ai.continuousOn ⟨hneg.le, hgt.le⟩
        exact hno c ⟨lt_of_lt_of_le hmid.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hzc
  let v : ℝ → ℝ := fun t => Real.sin (ω * (t - a))
  let v' : ℝ → ℝ := fun t => ω * Real.cos (ω * (t - a))
  have hv_deriv : ∀ t, HasDerivAt v (v' t) t := fun t => by
    have h1 : HasDerivAt (fun s => ω * (s - a)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
    simpa [v, v', mul_comm] using h1.sin
  have hv'_deriv : ∀ t, HasDerivAt v' (-(ω ^ 2) * v t) t := fun t => by
    have h1 : HasDerivAt (fun s => ω * (s - a)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ω
    have h2 := h1.cos.const_mul ω
    convert h2 using 1
    dsimp only [v]; ring
  have hva : v a = 0 := by simp [v]
  have hvb : v b = 0 := by
    have : ω * (b - a) = Real.pi := by unfold ω; field_simp [(sub_pos.mpr hab).ne']
    simp [v, this]
  have hv_pos : ∀ t ∈ Ioo a b, 0 < v t := by
    intro t ht
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hω (sub_pos.mpr ht.1)
    · have : ω * (b - a) = Real.pi := by unfold ω; field_simp [(sub_pos.mpr hab).ne']
      nlinarith [ht.2]
  let W : ℝ → ℝ := fun t => Ai t * v' t - Ai' t * v t
  have hW_deriv : ∀ t, HasDerivAt W ((-(ω ^ 2) - t) * Ai t * v t) t := fun t => by
    have h1 := (hasDerivAt_Ai t).mul (hv'_deriv t)
    have h2 := (hasDerivAt_Ai' t).mul (hv_deriv t)
    convert h1.sub h2 using 1; ring
  have hWa : W a = 0 := by simp [W, ha, hva]
  have hWb : W b = 0 := by simp [W, hb, hvb]
  -- By Rolle's theorem, `W'(c) = 0` for some `c ∈ (a, b)`, impossible!
  have hW_cont : Continuous W :=
    (continuous_Ai.mul (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))))).sub
      (continuous_Ai'.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  obtain ⟨c, hc, hWc⟩ := exists_hasDerivAt_eq_zero hab hW_cont.continuousOn (by rw [hWa, hWb])
    (fun t _ => hW_deriv t)
  have h1 : -(ω ^ 2) - c < 0 := by linarith [hc.1]
  have h2 : 0 < v c := hv_pos c hc
  rcases hsign with hpos | hneg
  · have h3 : 0 < Ai c := hpos c hc
    nlinarith [mul_pos h3 h2]
  · have h3 : Ai c < 0 := hneg c hc
    nlinarith [mul_neg_of_neg_of_pos h3 h2]

/-- Every compact set `[a, b]` contains only finitely many zeros of `Ai`. -/
lemma finite_Ai_zeros_in_Icc (a b : ℝ) : ({x ∈ Icc a b | Ai x = 0}).Finite := by
  by_contra hinf
  have hinf' : Set.Infinite {x ∈ Icc a b | Ai x = 0} := hinf
  obtain ⟨x₀, hx₀_mem, hx₀_acc⟩ := hinf'.exists_accPt_of_subset_isCompact isCompact_Icc
    (fun x hx => hx.1)
  -- Then `AiC` vanishes frequently in `nhdsWithin (x₀ : ℂ) {(x₀ : ℂ)}ᶜ`, so `AiC ≡ 0`!
  have hfreq : ∃ᶠ z in nhdsWithin (x₀ : ℂ) {(x₀ : ℂ)}ᶜ, AiC z = (0 : ℂ) := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin] at hs
    obtain ⟨t, ht_open, hxt, hsub⟩ := hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ht_open _ hxt
    rw [accPt_iff_frequently] at hx₀_acc
    have hball_r : Metric.ball x₀ ε ∈ nhds x₀ := Metric.ball_mem_nhds x₀ hε
    have hex := hx₀_acc.and_eventually hball_r
    obtain ⟨y, hy_mem, hy_ball⟩ := hex.exists
    refine ⟨(y : ℂ), hsub ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have : (y : ℂ) - (x₀ : ℂ) = ((y - x₀ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      simpa [Real.dist_eq] using hy_ball
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re] at hre
      exact hy_mem.1 hre
    · rw [← ofReal_Ai, hy_mem.2.2, Complex.ofReal_zero]
  have hAn : AnalyticOnNhd ℂ AiC Set.univ := differentiable_AiC.differentiableOn.analyticOnNhd isOpen_univ
  have hEq := hAn.eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ _) hfreq
  have h0 : Ai 0 = 0 := by
    have := congrArg Complex.re (hEq (Set.mem_univ (0 : ℂ)))
    simpa [Ai] using this
  linarith [Ai_pos_of_nonneg (le_refl 0)]

/-- For any `b ≤ 0`, the set `{x < b | Ai x = 0}` is nonempty and has a greatest element. -/
lemma exists_greatest_Ai_zero_lt {b : ℝ} (hb : b ≤ 0) :
    ∃ a < b, Ai a = 0 ∧ ∀ t ∈ Ioo a b, Ai t ≠ 0 := by
  let R := max 1 (-b + 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb' : -R < b := by
    have : -b + 1 ≤ R := le_max_right _ _
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := exists_Ai_zero_in_Icc hR (le_refl (-R))
    (by linarith : Real.pi / Real.sqrt R ≤ -R - (-R - Real.pi / Real.sqrt R))
  have hx₀_lt : x₀ < b := lt_of_le_of_lt hx₀_mem.2 hb'
  let S : Set ℝ := {x ∈ Icc x₀ b | Ai x = 0 ∧ x < b}
  have hS_fin : S.Finite := (finite_Ai_zeros_in_Icc x₀ b).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
  have hS_ne : S.Nonempty := ⟨x₀, ⟨le_refl _, hx₀_lt.le⟩, hx₀_zero, hx₀_lt⟩
  let a := hS_fin.toFinset.max' (hS_fin.toFinset_nonempty.mpr hS_ne)
  have ha_mem : a ∈ S := hS_fin.mem_toFinset.mp (Finset.max'_mem _ _)
  refine ⟨a, ha_mem.2.2, ha_mem.2.1, fun t ht hzt => ?_⟩
  have ht_mem : t ∈ S := ⟨⟨le_trans ha_mem.1.1 ht.1.le, ht.2.le⟩, hzt, ht.2⟩
  have hle : t ≤ a := Finset.le_max' _ _ (hS_fin.mem_toFinset.mpr ht_mem)
  linarith [ht.1]

/-- Recursive enumeration of all negative zeros of `Ai`: `0 > airyZero 0 > airyZero 1 > ...`.
Here `airyZero 0 = a_1`, `airyZero 1 = a_2`, etc. -/
noncomputable def airyZero : ℕ → ℝ
  | 0 => Classical.choose (exists_greatest_Ai_zero_lt (le_refl 0))
  | k + 1 => Classical.choose (exists_greatest_Ai_zero_lt (by
      -- We show `airyZero k ≤ 0` by a separate lemma below; actually we can just pass `min (airyZero k) 0`!
      exact min_le_right (airyZero k) 0))

lemma airyZero_zero_spec :
    airyZero 0 < 0 ∧ Ai (airyZero 0) = 0 ∧ ∀ t ∈ Ioo (airyZero 0) 0, Ai t ≠ 0 :=
  Classical.choose_spec (exists_greatest_Ai_zero_lt (le_refl 0))

lemma airyZero_neg : ∀ k : ℕ, airyZero k < 0
  | 0 => airyZero_zero_spec.1
  | k + 1 => by
    have h := (Classical.choose_spec (exists_greatest_Ai_zero_lt (min_le_right (airyZero k) 0))).1
    exact lt_of_lt_of_le h (min_le_right _ _)

lemma airyZero_succ_spec (k : ℕ) :
    airyZero (k + 1) < airyZero k ∧ Ai (airyZero (k + 1)) = 0 ∧
      ∀ t ∈ Ioo (airyZero (k + 1)) (airyZero k), Ai t ≠ 0 := by
  have h := Classical.choose_spec (exists_greatest_Ai_zero_lt (min_le_right (airyZero k) 0))
  have hmin : min (airyZero k) 0 = airyZero k := min_eq_left (airyZero_neg k).le
  refine ⟨?_, ?_, ?_⟩
  · exact lt_of_lt_of_eq h.1 hmin
  · exact h.2.1
  · intro t ht
    rw [← hmin] at ht
    exact h.2.2 t ht

theorem Ai_airyZero (k : ℕ) : Ai (airyZero k) = 0 := by
  cases k with
  | zero => exact airyZero_zero_spec.2.1
  | succ k => exact (airyZero_succ_spec k).2.1

theorem airyZero_strictAnti : StrictAnti airyZero :=
  strictAnti_nat_of_succ_lt fun k => (airyZero_succ_spec k).1

/-- Every zero of `Ai` is negative and equals `airyZero k` for a unique `k : ℕ`. -/
lemma airyZero_tendsto_atBot : Tendsto airyZero atTop atBot := by
  -- First show `|airyZero k|` grows at least like `c * (k + 1)^(2/3)`.
  have hstep : ∀ k : ℕ,
      Real.pi / Real.sqrt (-airyZero (k + 1)) ≤ airyZero k - airyZero (k + 1) := by
    intro k
    have hs := airyZero_succ_spec k
    exact zero_gap_lower hs.1 (airyZero_neg k).le hs.2.1 (Ai_airyZero k) hs.2.2
  -- Show `(-airyZero (k+1))^(3/2) - (-airyZero k)^(3/2) ≥ c₀ > 0`!
  let r : ℕ → ℝ := fun k => -airyZero k
  have hr_pos : ∀ k, 0 < r k := fun k => neg_pos.mpr (airyZero_neg k)
  have hr_inc : ∀ k, r k < r (k + 1) := fun k => neg_lt_neg (airyZero_succ_spec k).1
  have hr0_le : ∀ k, r 0 ≤ r k := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ m ih => exact le_trans ih (hr_inc m).le
  let c₀ : ℝ := min (r 0 * Real.sqrt (r 0)) (Real.pi / Real.sqrt 2)
  have hc₀ : 0 < c₀ := lt_min (mul_pos (hr_pos 0) (Real.sqrt_pos.mpr (hr_pos 0)))
    (div_pos Real.pi_pos (Real.sqrt_pos.mpr zero_lt_two))
  have hdiff : ∀ k, c₀ ≤ r (k + 1) * Real.sqrt (r (k + 1)) - r k * Real.sqrt (r k) := by
    intro k
    have hrk : 0 < r k := hr_pos k
    have hrk1 : 0 < r (k + 1) := hr_pos (k + 1)
    have hlt : r k < r (k + 1) := hr_inc k
    have hgap : Real.pi / Real.sqrt (r (k + 1)) ≤ r (k + 1) - r k := by
      have hs := hstep k
      have heq : r (k + 1) - r k = airyZero k - airyZero (k + 1) := by dsimp only [r]; ring
      rw [heq]; exact hs
    by_cases h2 : 2 * r k ≤ r (k + 1)
    · have hsr : Real.sqrt (r k) ≤ Real.sqrt (r (k + 1)) := Real.sqrt_le_sqrt hlt.le
      have hsr0 : Real.sqrt (r 0) ≤ Real.sqrt (r k) := Real.sqrt_le_sqrt (hr0_le k)
      have h1 : r 0 * Real.sqrt (r 0) ≤ r k * Real.sqrt (r k) :=
        mul_le_mul (hr0_le k) hsr0 (Real.sqrt_nonneg _) hrk.le
      have h2' : 2 * (r k * Real.sqrt (r k)) ≤ r (k + 1) * Real.sqrt (r (k + 1)) := by
        nlinarith [Real.sqrt_nonneg (r k)]
      exact le_trans (min_le_left _ _) (by linarith)
    · push Not at h2
      have hsr_ratio : Real.sqrt (r (k + 1)) ≤ Real.sqrt 2 * Real.sqrt (r k) := by
        rw [← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt h2.le
      have hident : r (k + 1) * Real.sqrt (r (k + 1)) - r k * Real.sqrt (r k) ≥
          (r (k + 1) - r k) * Real.sqrt (r k) := by
        have hsr : Real.sqrt (r k) ≤ Real.sqrt (r (k + 1)) := Real.sqrt_le_sqrt hlt.le
        nlinarith
      have hprod : Real.pi / Real.sqrt 2 ≤ (r (k + 1) - r k) * Real.sqrt (r k) := by
        have hsr1 : 0 < Real.sqrt (r (k + 1)) := Real.sqrt_pos.mpr hrk1
        have hsr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        have hmul : Real.pi ≤ (r (k + 1) - r k) * Real.sqrt (r (k + 1)) :=
          (div_le_iff₀ hsr1).mp hgap
        rw [div_le_iff₀ hsr2]
        nlinarith [sub_pos.mpr hlt]
      exact le_trans (min_le_right _ _) (le_trans hprod hident)
  have hlin : ∀ k : ℕ, r 0 * Real.sqrt (r 0) + (k : ℝ) * c₀ ≤ r k * Real.sqrt (r k) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      push_cast
      linarith [hdiff m]
  rw [tendsto_atBot]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt ((max 0 (-B) * Real.sqrt (max 0 (-B))) / c₀)
  refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  have hk_real : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hbig : max 0 (-B) * Real.sqrt (max 0 (-B)) < r k * Real.sqrt (r k) := by
    have h1 : max 0 (-B) * Real.sqrt (max 0 (-B)) < (N : ℝ) * c₀ := (div_lt_iff₀ hc₀).mp hN
    have h2 : (N : ℝ) * c₀ ≤ (k : ℝ) * c₀ := mul_le_mul_of_nonneg_right hk_real hc₀.le
    have h3 : 0 < r 0 * Real.sqrt (r 0) := mul_pos (hr_pos 0) (Real.sqrt_pos.mpr (hr_pos 0))
    linarith [hlin k]
  have hle_r : max 0 (-B) ≤ r k := by
    by_contra hlt
    push Not at hlt
    have hsr : Real.sqrt (r k) ≤ Real.sqrt (max 0 (-B)) := Real.sqrt_le_sqrt hlt.le
    have : r k * Real.sqrt (r k) ≤ max 0 (-B) * Real.sqrt (max 0 (-B)) :=
      mul_le_mul hlt.le hsr (Real.sqrt_nonneg _) (le_max_left _ _)
    linarith
  have : -B ≤ -airyZero k := le_trans (le_max_right 0 (-B)) hle_r
  linarith

theorem airyZero_growth :
    ∃ c₁ > 0, ∀ k : ℕ, c₁ * ((k + 1 : ℝ) ^ (2 / 3 : ℝ)) ≤ -airyZero k := by
  let r : ℕ → ℝ := fun k => -airyZero k
  have hr_pos : ∀ k, 0 < r k := fun k => neg_pos.mpr (airyZero_neg k)
  have hr_inc : ∀ k, r k < r (k + 1) := fun k => neg_lt_neg (airyZero_succ_spec k).1
  have hr0_le : ∀ k, r 0 ≤ r k := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ m ih => exact le_trans ih (hr_inc m).le
  let c₀ : ℝ := min (r 0 * Real.sqrt (r 0)) (Real.pi / Real.sqrt 2)
  have hc₀ : 0 < c₀ := lt_min (mul_pos (hr_pos 0) (Real.sqrt_pos.mpr (hr_pos 0)))
    (div_pos Real.pi_pos (Real.sqrt_pos.mpr zero_lt_two))
  have hstep : ∀ k : ℕ,
      Real.pi / Real.sqrt (r (k + 1)) ≤ r (k + 1) - r k := by
    intro k
    have hs := airyZero_succ_spec k
    have hgap := zero_gap_lower hs.1 (airyZero_neg k).le hs.2.1 (Ai_airyZero k) hs.2.2
    have heq : r (k + 1) - r k = airyZero k - airyZero (k + 1) := by dsimp only [r]; ring
    rw [heq]; exact hgap
  have hdiff : ∀ k, c₀ ≤ r (k + 1) * Real.sqrt (r (k + 1)) - r k * Real.sqrt (r k) := by
    intro k
    have hrk : 0 < r k := hr_pos k
    have hrk1 : 0 < r (k + 1) := hr_pos (k + 1)
    have hlt : r k < r (k + 1) := hr_inc k
    by_cases h2 : 2 * r k ≤ r (k + 1)
    · have hsr : Real.sqrt (r k) ≤ Real.sqrt (r (k + 1)) := Real.sqrt_le_sqrt hlt.le
      have hsr0 : Real.sqrt (r 0) ≤ Real.sqrt (r k) := Real.sqrt_le_sqrt (hr0_le k)
      have h1 : r 0 * Real.sqrt (r 0) ≤ r k * Real.sqrt (r k) :=
        mul_le_mul (hr0_le k) hsr0 (Real.sqrt_nonneg _) hrk.le
      have h2' : 2 * (r k * Real.sqrt (r k)) ≤ r (k + 1) * Real.sqrt (r (k + 1)) := by
        nlinarith [Real.sqrt_nonneg (r k)]
      exact le_trans (min_le_left _ _) (by linarith)
    · push Not at h2
      have hsr_ratio : Real.sqrt (r (k + 1)) ≤ Real.sqrt 2 * Real.sqrt (r k) := by
        rw [← Real.sqrt_mul zero_le_two]
        exact Real.sqrt_le_sqrt h2.le
      have hident : r (k + 1) * Real.sqrt (r (k + 1)) - r k * Real.sqrt (r k) ≥
          (r (k + 1) - r k) * Real.sqrt (r k) := by
        have hsr : Real.sqrt (r k) ≤ Real.sqrt (r (k + 1)) := Real.sqrt_le_sqrt hlt.le
        nlinarith
      have hprod : Real.pi / Real.sqrt 2 ≤ (r (k + 1) - r k) * Real.sqrt (r k) := by
        have hsr1 : 0 < Real.sqrt (r (k + 1)) := Real.sqrt_pos.mpr hrk1
        have hsr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        have hmul : Real.pi ≤ (r (k + 1) - r k) * Real.sqrt (r (k + 1)) :=
          (div_le_iff₀ hsr1).mp (hstep k)
        rw [div_le_iff₀ hsr2]
        nlinarith [sub_pos.mpr hlt]
      exact le_trans (min_le_right _ _) (le_trans hprod hident)
  have hlin : ∀ k : ℕ, c₀ * (k + 1 : ℝ) ≤ r k * Real.sqrt (r k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one]
      exact min_le_left _ _
    | succ m ih =>
      push_cast
      linarith [hdiff m]
  refine ⟨c₀ ^ (2 / 3 : ℝ), Real.rpow_pos_of_pos hc₀ _, fun k => ?_⟩
  have hpow : r k * Real.sqrt (r k) = r k ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (hr_pos k).le (by norm_num)]
    norm_num
  have hle : (c₀ * (k + 1 : ℝ)) ^ (2 / 3 : ℝ) ≤ (r k ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity)
    · rw [← hpow]; exact hlin k
    · norm_num
  rw [Real.mul_rpow hc₀.le (by positivity), ← Real.rpow_mul (hr_pos k).le] at hle
  norm_num at hle
  exact hle

theorem exists_airyZero_of_Ai_eq_zero {x : ℝ} (hx : Ai x = 0) : ∃ k : ℕ, x = airyZero k := by
  have hx_neg : x < 0 := by
    by_contra hge
    push Not at hge
    linarith [Ai_pos_of_nonneg hge]
  -- Find `N` such that `airyZero N < x`.
  obtain ⟨N, hN⟩ := eventually_atTop.mp (airyZero_tendsto_atBot.eventually (eventually_lt_atBot x))
  -- Inductively, `x` cannot lie in any open gap `(airyZero (k+1), airyZero k)` or `(airyZero 0, 0)`.
  have hfind : ∀ n : ℕ, airyZero n ≤ x → ∃ k ≤ n, x = airyZero k := by
    intro n
    induction n with
    | zero =>
      intro hle
      by_cases heq : x = airyZero 0
      · exact ⟨0, le_refl 0, heq⟩
      · exfalso
        exact airyZero_zero_spec.2.2 x ⟨lt_of_le_of_ne hle (Ne.symm heq), hx_neg⟩ hx
    | succ m ih =>
      intro hle
      by_cases hle' : airyZero m ≤ x
      · obtain ⟨k, hk, heq⟩ := ih hle'
        exact ⟨k, Nat.le_succ_of_le hk, heq⟩
      · push Not at hle'
        by_cases heq : x = airyZero (m + 1)
        · exact ⟨m + 1, le_refl _, heq⟩
        · exfalso
          exact (airyZero_succ_spec m).2.2 x ⟨lt_of_le_of_ne hle (Ne.symm heq), hle'⟩ hx
  obtain ⟨k, _, heq⟩ := hfind N (hN N (le_refl N)).le
  exact ⟨k, heq⟩

/-- Uniform lower bound on `Ai'(airyZero k)^2`: `0 < Ai'(0)^2 ≤ Ai'(airyZero k)^2`. -/
theorem Ai'_airyZero_sq_ge (k : ℕ) : Ai' 0 ^ 2 ≤ Ai' (airyZero k) ^ 2 := by
  have h := airyEnergy_ge_zero_of_nonpos (airyZero_neg k).le
  simpa [airyEnergy, Ai_airyZero k] using h

theorem Ai'_airyZero_ne_zero (k : ℕ) : Ai' (airyZero k) ≠ 0 := by
  have h := lt_of_lt_of_le Ai'_zero_sq_pos (Ai'_airyZero_sq_ge k)
  exact fun h0 => by rw [h0, zero_pow two_ne_zero] at h; exact lt_irrefl 0 h

/-! ### Part 3: Orthonormality of the Dirichlet Airy eigenfunctions on `(0, ∞)` -/

/-- The `k`-th normalized Dirichlet Airy eigenfunction on `(0, ∞)`. -/
noncomputable def airyEig (k : ℕ) (t : ℝ) : ℝ :=
  Ai (t + airyZero k) / |Ai' (airyZero k)|

/-- Normalization: `∫_0^∞ Ai(t + a_k)^2 dt = Ai'(a_k)^2`. -/
theorem integral_Ai_shift_airyZero_sq (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), Ai (t + airyZero k) ^ 2 = Ai' (airyZero k) ^ 2 := by
  have hshift : ∫ t in Ioi (0 : ℝ), Ai (t + airyZero k) ^ 2 =
      ∫ u in Ioi (airyZero k), Ai u ^ 2 := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have h := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      ((Ioi (airyZero k)).indicator (fun u => Ai u ^ 2)) (airyZero k)
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : 0 < t
    · have ht' : airyZero k < t + airyZero k := by linarith
      simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr ht')]
    · have ht' : ¬ (airyZero k < t + airyZero k) := by linarith
      simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        Set.indicator_of_notMem (show t + airyZero k ∉ Ioi (airyZero k) from ht')]
  rw [hshift, integral_Ai_sq_Ioi]
  simp [airyEnergy, Ai_airyZero k]

/-- Orthogonality: for `k ≠ m`, `∫_0^∞ Ai(t + a_k) Ai(t + a_m) dt = 0`. -/
theorem integral_Ai_shift_airyZero_mul_of_ne {k m : ℕ} (hkm : k ≠ m) :
    ∫ t in Ioi (0 : ℝ), Ai (t + airyZero k) * Ai (t + airyZero m) = 0 := by
  have hne : airyZero k - airyZero m ≠ 0 :=
    sub_ne_zero.mpr (airyZero_strictAnti.injective.ne hkm)
  -- Integrability of `Ai(t + a_k) * Ai(t + a_m)` on `Ioi 0`:
  have hshift_int : ∀ j : ℕ, IntegrableOn (fun t => Ai (t + airyZero j) ^ 2) (Ioi 0) volume := by
    intro j
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have h1 : Integrable ((Ioi (airyZero j)).indicator (fun u => Ai u ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ai_sq_Ioi (airyZero j))
    have h2 := h1.comp_add_right (airyZero j)
    refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : 0 < t
    · have ht' : airyZero j < t + airyZero j := by linarith
      simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr ht')]
    · have ht' : ¬ (airyZero j < t + airyZero j) := by linarith
      simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        Set.indicator_of_notMem (show t + airyZero j ∉ Ioi (airyZero j) from ht')]
  have hint : IntegrableOn (fun t => Ai (t + airyZero k) * Ai (t + airyZero m)) (Ioi 0) volume := by
    have hk := hshift_int k
    have hm := hshift_int m
    refine ((hk.add hm).const_mul (1 / 2 : ℝ)).mono' ?_ ?_
    · exact ((continuous_Ai.comp (continuous_id.add continuous_const)).mul
        (continuous_Ai.comp (continuous_id.add continuous_const))).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs]
      dsimp only [Pi.add_apply]
      have hsq : 0 ≤ (|Ai (t + airyZero k)| - |Ai (t + airyZero m)|) ^ 2 := sq_nonneg _
      have : |Ai (t + airyZero k) * Ai (t + airyZero m)| =
          |Ai (t + airyZero k)| * |Ai (t + airyZero m)| := abs_mul _ _
      rw [this]
      nlinarith [sq_abs (Ai (t + airyZero k)), sq_abs (Ai (t + airyZero m))]
  -- Wronskian `W(t) = Ai'(t + a_k) Ai(t + a_m) - Ai(t + a_k) Ai'(t + a_m)`.
  let W : ℝ → ℝ := fun t => Ai' (t + airyZero k) * Ai (t + airyZero m) -
    Ai (t + airyZero k) * Ai' (t + airyZero m)
  have hW_deriv : ∀ t, HasDerivAt W ((airyZero k - airyZero m) * (Ai (t + airyZero k) * Ai (t + airyZero m))) t := by
    intro t
    have h1 : HasDerivAt (fun s => Ai' (s + airyZero k)) ((t + airyZero k) * Ai (t + airyZero k)) t :=
      (hasDerivAt_Ai' (t + airyZero k)).comp_add_const t (airyZero k)
    have h2 : HasDerivAt (fun s => Ai (s + airyZero m)) (Ai' (t + airyZero m)) t :=
      (hasDerivAt_Ai (t + airyZero m)).comp_add_const t (airyZero m)
    have h3 : HasDerivAt (fun s => Ai (s + airyZero k)) (Ai' (t + airyZero k)) t :=
      (hasDerivAt_Ai (t + airyZero k)).comp_add_const t (airyZero k)
    have h4 : HasDerivAt (fun s => Ai' (s + airyZero m)) ((t + airyZero m) * Ai (t + airyZero m)) t :=
      (hasDerivAt_Ai' (t + airyZero m)).comp_add_const t (airyZero m)
    exact ((h1.mul h2).sub (h3.mul h4)).congr_deriv (by ring)
  have hW0 : W 0 = 0 := by simp [W, Ai_airyZero]
  have hW_lim : Tendsto W atTop (nhds 0) := by
    have hk1 := tendsto_Ai'_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := airyZero k)))
    have hm1 := tendsto_Ai_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := airyZero m)))
    have hk2 := tendsto_Ai_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := airyZero k)))
    have hm2 := tendsto_Ai'_atTop.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := airyZero m)))
    simpa [W] using (hk1.mul hm1).sub (hk2.mul hm2)
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have hval : ∀ b : ℝ,
      (airyZero k - airyZero m) * ∫ t in (0 : ℝ)..b, Ai (t + airyZero k) * Ai (t + airyZero m) = W b := by
    intro b
    rw [← intervalIntegral.integral_const_mul]
    have hcont : Continuous (fun t => (airyZero k - airyZero m) * (Ai (t + airyZero k) * Ai (t + airyZero m))) :=
      continuous_const.mul ((continuous_Ai.comp (continuous_id.add continuous_const)).mul
        (continuous_Ai.comp (continuous_id.add continuous_const)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := W)
      (fun t _ => hW_deriv t) (hcont.intervalIntegrable 0 b)
    rw [hW0, sub_zero] at hftc
    exact hftc
  have hlim2 : Tendsto (fun b => (airyZero k - airyZero m) * ∫ t in (0 : ℝ)..b, Ai (t + airyZero k) * Ai (t + airyZero m))
      atTop (nhds ((airyZero k - airyZero m) * ∫ t in Ioi (0 : ℝ), Ai (t + airyZero k) * Ai (t + airyZero m))) :=
    hlim.const_mul _
  simp_rw [hval] at hlim2
  have hprod0 : (airyZero k - airyZero m) * ∫ t in Ioi (0 : ℝ), Ai (t + airyZero k) * Ai (t + airyZero m) = 0 :=
    tendsto_nhds_unique hlim2 hW_lim
  exact (mul_eq_zero.mp hprod0).resolve_left hne

/-- Orthonormality of `airyEig` on `(0, ∞)`. -/
theorem integral_airyEig_mul (k m : ℕ) :
    ∫ t in Ioi (0 : ℝ), airyEig k t * airyEig m t = if k = m then 1 else 0 := by
  unfold airyEig
  have hrew : (fun t => Ai (t + airyZero k) / |Ai' (airyZero k)| * (Ai (t + airyZero m) / |Ai' (airyZero m)|)) =
      fun t => (|Ai' (airyZero k)| * |Ai' (airyZero m)|)⁻¹ * (Ai (t + airyZero k) * Ai (t + airyZero m)) := by
    ext t; ring
  rw [hrew, integral_const_mul]
  split_ifs with h
  · subst h
    have hsq : (fun t => Ai (t + airyZero k) * Ai (t + airyZero k)) = fun t => Ai (t + airyZero k) ^ 2 := by
      ext t; ring
    rw [hsq, integral_Ai_shift_airyZero_sq k, ← sq, sq_abs]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (Ai'_airyZero_ne_zero k))
  · rw [integral_Ai_shift_airyZero_mul_of_ne h, mul_zero]

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
