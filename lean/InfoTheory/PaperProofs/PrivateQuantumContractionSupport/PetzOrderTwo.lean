import InfoTheory.PaperProofs.PrivateQuantumContractionSupport.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Jensen

/-!
# Theorem 3: The Petz Order-Two Nonlinear Privacy Curve

Formalizes Section V (Theorem 3) of the manuscript:
1. Definition and concavity of the optimal curve `gCurve r x` on `[0, ∞)`.
2. Binary randomized response calculation and exact attainment for all `x ≥ 0`.
3. Quantum-to-classical preparation preserving `C(ρ, σ) = Re Tr((ρ - σ) σ⁺ (ρ - σ))`.
4. Elementary 2-support polytope decomposition (`polytope_two_support_decomp`).
5. Variational formula for `C(A, B)` yielding joint convexity and preparation DPI.
6. Private-pair comparison via `(h A - B)/(h - 1)` and `(h B - A)/(h - 1)`.
7. `petzChiSq_contraction_purePrivate`: `C(T ρ, T σ) ≤ gCurve (tanh^2(ε/2)) (C(ρ, σ))`.
8. Tangency analysis: unique stationary point `x_* > 1` of `log(1 + g_r(x)) / log(1 + x)`,
   strict inequality `> r`, and exact universal Petz order-2 contraction coefficient.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

namespace InfoTheory.PaperProofs.PrivateQuantumContraction

noncomputable section

/-! ### 1. The Optimal Curve `g_r(x)` and its Concavity -/

/-- Optimal output Petz chi-square curve `g_r(x)` (eq. (4) of Section I). -/
def gCurve (r x : ℝ) : ℝ :=
  if x ≤ 1 then r * x else (4 * r * x ^ 2) / ((1 - r) * (1 + x) ^ 2 + 4 * r * x)

/-- Derivative `g_r'(x)` on `[0, ∞)` (continuous across `x = 1`). -/
def gCurveDeriv (r x : ℝ) : ℝ :=
  if x ≤ 1 then r
  else (8 * r * x * ((1 - r) + (1 + r) * x)) / ((1 - r) * (1 + x) ^ 2 + 4 * r * x) ^ 2

lemma gCurve_denom_pos {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx : 0 ≤ x) :
    0 < (1 - r) * (1 + x) ^ 2 + 4 * r * x := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 0 < (1 + x) ^ 2 := by positivity
  nlinarith

lemma gCurve_nonneg {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx : 0 ≤ x) :
    0 ≤ gCurve r x := by
  unfold gCurve
  split_ifs
  · exact mul_nonneg hr0 hx
  · exact div_nonneg (by positivity) (gCurve_denom_pos hr0 hr1 hx).le

lemma gCurve_zero (r : ℝ) : gCurve r 0 = 0 := by
  simp [gCurve]

lemma gCurve_one (r : ℝ) : gCurve r 1 = r := by
  simp [gCurve]

lemma gCurve_branch2_at_one (r : ℝ) :
    (4 * r * (1 : ℝ) ^ 2) / ((1 - r) * (1 + 1) ^ 2 + 4 * r * 1) = r := by
  have hden : (1 - r) * (1 + (1 : ℝ)) ^ 2 + 4 * r * 1 = 4 := by ring
  rw [hden]; ring

lemma gCurveDeriv_branch2_at_one (r : ℝ) :
    (8 * r * (1 : ℝ) * ((1 - r) + (1 + r) * 1)) /
      ((1 - r) * (1 + 1) ^ 2 + 4 * r * 1) ^ 2 = r := by
  have hden : (1 - r) * (1 + (1 : ℝ)) ^ 2 + 4 * r * 1 = 4 := by ring
  rw [hden]; ring

lemma hasDerivAt_gCurve_branch2 {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx : 0 ≤ x) :
    HasDerivAt (fun t => (4 * r * t ^ 2) / ((1 - r) * (1 + t) ^ 2 + 4 * r * t))
      ((8 * r * x * ((1 - r) + (1 + r) * x)) / ((1 - r) * (1 + x) ^ 2 + 4 * r * x) ^ 2) x := by
  have hden : (1 - r) * (1 + x) ^ 2 + 4 * r * x ≠ 0 := (gCurve_denom_pos hr0 hr1 hx).ne'
  have hnum : HasDerivAt (fun t : ℝ => 4 * r * t ^ 2) (8 * r * x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul (4 * r)
    convert h using 1; ring
  have hden_d : HasDerivAt (fun t : ℝ => (1 - r) * (1 + t) ^ 2 + 4 * r * t)
      (2 * (1 - r) * (1 + x) + 4 * r) x := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + x) ^ 1 * 1) x := h1.pow 2
    have h3 := h2.const_mul (1 - r)
    have h4 : HasDerivAt (fun t : ℝ => 4 * r * t) (4 * r * 1) x := (hasDerivAt_id x).const_mul (4 * r)
    convert h3.add h4 using 1; ring
  convert hnum.div hden_d hden using 1
  field_simp [hden]
  ring

lemma hasDerivAt_gCurve {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hx : 0 ≤ x) :
    HasDerivAt (gCurve r) (gCurveDeriv r x) x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hev : gCurve r =ᶠ[nhds x] fun t => r * t := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      simp [gCurve, ht.le]
    have hd : HasDerivAt (fun t => r * t) r x := by
      simpa using (hasDerivAt_id x).const_mul r
    simpa [gCurveDeriv, hlt.le] using hd.congr_of_eventuallyEq hev
  · -- At x = 1, both left and right derivatives equal r
    rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT, Filter.tendsto_sup]
    constructor
    · have hd : HasDerivWithinAt (fun t => r * t) r (Set.Iio 1) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_mul r).hasDerivWithinAt
      have hd' : HasDerivWithinAt (gCurve r) r (Set.Iio 1) 1 := by
        refine hd.congr (fun t ht => ?_) (by simp [gCurve])
        simp [gCurve, (Set.mem_Iio.mp ht).le]
      simpa [gCurveDeriv] using (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (1 : ℝ))).mp hd'
    · have hd := (hasDerivAt_gCurve_branch2 hr0 hr1 zero_le_one).hasDerivWithinAt (s := Set.Ioi 1)
      rw [gCurveDeriv_branch2_at_one] at hd
      have hd' : HasDerivWithinAt (gCurve r) r (Set.Ioi 1) 1 := by
        refine hd.congr (fun t ht => ?_) (by rw [gCurve_one, gCurve_branch2_at_one])
        simp [gCurve, not_le.mpr (Set.mem_Ioi.mp ht)]
      simpa [gCurveDeriv] using (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (1 : ℝ))).mp hd'
  · have hev : gCurve r =ᶠ[nhds x]
        fun t => (4 * r * t ^ 2) / ((1 - r) * (1 + t) ^ 2 + 4 * r * t) := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      simp [gCurve, not_le.mpr ht]
    have hd := hasDerivAt_gCurve_branch2 hr0 hr1 hx
    simpa [gCurveDeriv, not_le.mpr hgt] using hd.congr_of_eventuallyEq hev

lemma gCurveDeriv_antitoneOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    AntitoneOn (gCurveDeriv r) (Set.Ici 0) := by
  -- Show branch 2 derivative is antitone on [1, ∞) via its derivative ≤ 0
  let f2 : ℝ → ℝ := fun x =>
    (8 * r * x * ((1 - r) + (1 + r) * x)) / ((1 - r) * (1 + x) ^ 2 + 4 * r * x) ^ 2
  have hf2_anti : AntitoneOn f2 (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · intro x hx
      have hden : (1 - r) * (1 + x) ^ 2 + 4 * r * x ≠ 0 :=
        (gCurve_denom_pos hr0 hr1 (le_trans zero_le_one (Set.mem_Ici.mp hx))).ne'
      exact ((continuousAt_id.const_mul (8 * r)).mul
        (continuousAt_const.add (continuousAt_id.const_mul (1 + r)))).div
        ((((continuousAt_const.add continuousAt_id).pow 2).const_mul (1 - r)).add
          (continuousAt_id.const_mul (4 * r)) |>.pow 2) (pow_ne_zero 2 hden) |>.continuousWithinAt
    · intro x hx
      have hx1 : 1 < x := by simpa [interior_Ici] using hx
      have hden : (1 - r) * (1 + x) ^ 2 + 4 * r * x ≠ 0 :=
        (gCurve_denom_pos hr0 hr1 (by linarith)).ne'
      have hnum_d : HasDerivAt (fun t : ℝ => 8 * r * t * ((1 - r) + (1 + r) * t))
          (8 * r * (1 - r) + 16 * r * (1 + r) * x) x := by
        have h1 : HasDerivAt (fun t : ℝ => 8 * r * t) (8 * r) x := by
          simpa using (hasDerivAt_id x).const_mul (8 * r)
        have h2 : HasDerivAt (fun t : ℝ => (1 - r) + (1 + r) * t) (1 + r) x := by
          simpa using ((hasDerivAt_id x).const_mul (1 + r)).const_add (1 - r)
        convert h1.mul h2 using 1; ring
      have hD_d : HasDerivAt (fun t : ℝ => (1 - r) * (1 + t) ^ 2 + 4 * r * t)
          (2 * (1 - r) * (1 + x) + 4 * r) x := by
        have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + x)) x := by
          have h0 := ((hasDerivAt_id x).const_add 1).mul ((hasDerivAt_id x).const_add 1)
          convert h0 using 1
          · funext t; simp [sq]
          · simp only [id_eq]; ring
        convert (h1.const_mul (1 - r)).add ((hasDerivAt_id x).const_mul (4 * r)) using 1
        · funext t; simp
        · ring
      have hden_d := hD_d.pow 2
      exact (hnum_d.div hden_d (pow_ne_zero 2 hden)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx1 : 1 < x := by simpa [interior_Ici] using hx
      have hD_pos : 0 < (1 - r) * (1 + x) ^ 2 + 4 * r * x := gCurve_denom_pos hr0 hr1 (by linarith)
      have hnum_d : HasDerivAt (fun t : ℝ => 8 * r * t * ((1 - r) + (1 + r) * t))
          (8 * r * (1 - r) + 16 * r * (1 + r) * x) x := by
        have h1 : HasDerivAt (fun t : ℝ => 8 * r * t) (8 * r) x := by
          simpa using (hasDerivAt_id x).const_mul (8 * r)
        have h2 : HasDerivAt (fun t : ℝ => (1 - r) + (1 + r) * t) (1 + r) x := by
          simpa using ((hasDerivAt_id x).const_mul (1 + r)).const_add (1 - r)
        convert h1.mul h2 using 1; ring
      have hD_d : HasDerivAt (fun t : ℝ => (1 - r) * (1 + t) ^ 2 + 4 * r * t)
          (2 * (1 - r) * (1 + x) + 4 * r) x := by
        have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + x)) x := by
          have h0 := ((hasDerivAt_id x).const_add 1).mul ((hasDerivAt_id x).const_add 1)
          convert h0 using 1
          · funext t; simp [sq]
          · simp only [id_eq]; ring
        convert (h1.const_mul (1 - r)).add ((hasDerivAt_id x).const_mul (4 * r)) using 1
        · funext t; simp
        · ring
      have hdiv_d : HasDerivAt f2
          (((8 * r * (1 - r) + 16 * r * (1 + r) * x) * ((1 - r) * (1 + x) ^ 2 + 4 * r * x) ^ 2 -
            8 * r * x * (1 - r + (1 + r) * x) *
              (2 * ((1 - r) * (1 + x) ^ 2 + 4 * r * x) ^ (2 - 1) * (2 * (1 - r) * (1 + x) + 4 * r))) /
          (((1 - r) * (1 + x) ^ 2 + 4 * r * x) ^ 2) ^ 2) x := by
        convert hnum_d.div (hD_d.pow 2) (pow_ne_zero 2 hD_pos.ne') using 1
      rw [hdiv_d.deriv]
      -- Simplify numerator: equals 8 r (1 - r) D(x) * ((1 - r)(1 - 3 x^2) - 2(1 + r) x^3) / D(x)^4
      have hsimp :
          ((8 * r * (1 - r) + 16 * r * (1 + r) * x) * ((1 - r) * (1 + x) ^ 2 + 4 * r * x) ^ 2 -
            8 * r * x * (1 - r + (1 + r) * x) *
              (2 * ((1 - r) * (1 + x) ^ 2 + 4 * r * x) ^ (2 - 1) * (2 * (1 - r) * (1 + x) + 4 * r))) /
          (((1 - r) * (1 + x) ^ 2 + 4 * r * x) ^ 2) ^ 2 =
          8 * r * (1 - r) * ((1 - r) * (1 - 3 * x ^ 2) - 2 * (1 + r) * x ^ 3) /
            ((1 - r) * (1 + x) ^ 2 + 4 * r * x) ^ 3 := by
        field_simp [hD_pos.ne']
        ring
      rw [hsimp]
      apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg hD_pos.le 3)
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      have hneg : (1 - r) * (1 - 3 * x ^ 2) - 2 * (1 + r) * x ^ 3 ≤ 0 := by
        have hx2 : 1 < x ^ 2 := by nlinarith
        have hx3 : 1 < x ^ 3 := by nlinarith
        nlinarith
      nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hr0) h1r.le]
  intro x hx y hy hxy
  by_cases hy1 : y ≤ 1
  · have hx1 : x ≤ 1 := le_trans hxy hy1
    simp [gCurveDeriv, hx1, hy1]
  · by_cases hx1 : x ≤ 1
    · have h1y : (1 : ℝ) ≤ y := le_of_not_ge hy1
      have h := hf2_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h1y) h1y
      rw [show f2 1 = r from gCurveDeriv_branch2_at_one r] at h
      simpa [gCurveDeriv, hx1, hy1] using h
    · have h1x : (1 : ℝ) ≤ x := le_of_not_ge hx1
      have h1y : (1 : ℝ) ≤ y := le_trans h1x hxy
      have h := hf2_anti (Set.mem_Ici.mpr h1x) (Set.mem_Ici.mpr h1y) hxy
      simpa [gCurveDeriv, hx1, hy1] using h

/-- `g_r` is concave on `[0, ∞)` for every `0 ≤ r < 1`. -/
theorem gCurve_concaveOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ConcaveOn ℝ (Set.Ici 0) (gCurve r) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  by_cases ha0 : a = 0
  · subst ha0; have hb1 : b = 1 := by linarith
    subst hb1; simp
  by_cases hb0 : b = 0
  · subst hb0; have ha1 : a = 1 := by linarith
    subst ha1; simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  suffices hgen : ∀ u v : ℝ, 0 ≤ u → u < v → ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ → t₁ + t₂ = 1 →
      t₁ * gCurve r u + t₂ * gCurve r v ≤ gCurve r (t₁ * u + t₂ * v) by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hgen x y hx0 hlt a b ha_pos hb_pos hab
    · rw [← add_smul, hab, one_smul, ← add_smul, hab, one_smul]
    · have := hgen y x hy0 hgt b a hb_pos ha_pos (by linarith)
      simpa only [smul_eq_mul, add_comm] using this
  intro u v hu huv t₁ t₂ ht₁ ht₂ ht12
  set c := t₁ * u + t₂ * v
  have huc : u < c := by nlinarith
  have hcv : c < v := by nlinarith
  have hcont : ∀ p q : ℝ, 0 ≤ p → p < q → ContinuousOn (gCurve r) (Set.Icc p q) := fun p q hp _ =>
    fun z hz => (hasDerivAt_gCurve hr0 hr1 (le_trans hp hz.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ p q : ℝ, 0 ≤ p → p < q →
      ∀ z ∈ Set.Ioo p q, HasDerivAt (gCurve r) (gCurveDeriv r z) z := fun p q hp _ z hz =>
    hasDerivAt_gCurve hr0 hr1 (le_trans hp hz.1.le)
  obtain ⟨ξ₁, hξ₁, hmv1⟩ := exists_hasDerivAt_eq_slope (gCurve r) (gCurveDeriv r) huc
    (hcont u c hu huc) (hdiff u c hu huc)
  obtain ⟨ξ₂, hξ₂, hmv2⟩ := exists_hasDerivAt_eq_slope (gCurve r) (gCurveDeriv r) hcv
    (hcont c v (by linarith) hcv) (hdiff c v (by linarith) hcv)
  have hanti : gCurveDeriv r ξ₂ ≤ gCurveDeriv r ξ₁ :=
    gCurveDeriv_antitoneOn hr0 hr1 (Set.mem_Ici.mpr (by linarith [hξ₁.1]))
      (Set.mem_Ici.mpr (by linarith [hξ₂.1])) (by linarith [hξ₁.2, hξ₂.1])
  rw [hmv1, hmv2] at hanti
  have hcu : c - u = t₂ * (v - u) := by dsimp [c]; nlinarith
  have hvc : v - c = t₁ * (v - u) := by dsimp [c]; nlinarith
  have hvu : 0 < v - u := sub_pos.mpr huv
  rw [hcu, hvc] at hanti
  have hmul := (div_le_div_iff₀ (mul_pos ht₁ hvu) (mul_pos ht₂ hvu)).mp hanti
  have hmul' : (gCurve r v - gCurve r c) * t₂ ≤ (gCurve r c - gCurve r u) * t₁ := by nlinarith
  have h1c : (t₁ + t₂) * gCurve r c = gCurve r c := by rw [ht12, one_mul]
  linarith

/-! ### 2. Binary Randomized Response Curve and Attainment -/

/-- Classical binary chi-square bound under binary RR: for `0 < q < 1`, `0 ≤ p ≤ 1`,
    with `r = tanh^2(ε/2)`, the output chi-square is at most `g_r((p - q)^2 / (q (1 - q)))`. -/
lemma binaryRR_classical_chiSq_le {ε p q : ℝ} (hε : 0 ≤ ε)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    let a := Real.tanh (ε / 2)
    let r := a ^ 2
    let p' := (1 - a) / 2 + a * p
    let q' := (1 - a) / 2 + a * q
    (p' - q') ^ 2 / (q' * (1 - q')) ≤ gCurve r ((p - q) ^ 2 / (q * (1 - q))) := by
  intro a r p' q'
  have ha0 : 0 ≤ a := tanh_nonneg_of_nonneg (by linarith)
  have ha1 : a < 1 := Real.tanh_lt_one (ε / 2)
  have hr0 : 0 ≤ r := sq_nonneg a
  have hr1 : r < 1 := by nlinarith
  set x := (p - q) ^ 2 / (q * (1 - q))
  have hx0 : 0 ≤ x := div_nonneg (sq_nonneg _) (mul_pos hq0 (sub_pos.mpr hq1)).le
  have hq'1q' : q' * (1 - q') = (1 - r + 4 * r * (q * (1 - q))) / 4 := by
    dsimp [q', r]; ring
  have hden_pos : 0 < 1 - r + 4 * r * (q * (1 - q)) := by
    have : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
    nlinarith
  have hq'prod_pos : 0 < q' * (1 - q') := by rw [hq'1q']; linarith
  have hformula : (p' - q') ^ 2 / (q' * (1 - q')) =
      (4 * r * x * (q * (1 - q))) / (1 - r + 4 * r * (q * (1 - q))) := by
    have hdiff : p' - q' = a * (p - q) := by dsimp [p', q']; ring
    have hxq : x * (q * (1 - q)) = (p - q) ^ 2 :=
      div_mul_cancel₀ _ (mul_pos hq0 (sub_pos.mpr hq1)).ne'
    rw [hdiff, mul_pow, hq'1q']
    change (r * (p - q) ^ 2) / ((1 - r + 4 * r * (q * (1 - q))) / 4) = _
    rw [mul_assoc (4 * r) x (q * (1 - q)), hxq]
    field_simp [hden_pos.ne']
  rw [hformula]
  -- Monotonicity of t ↦ (4 r x t) / (1 - r + 4 r t) for t ≥ 0
  have hmono : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      (4 * r * x * t₁) / (1 - r + 4 * r * t₁) ≤ (4 * r * x * t₂) / (1 - r + 4 * r * t₂) := by
    intro t₁ t₂ ht₁ h12
    have hd1 : 0 < 1 - r + 4 * r * t₁ := by nlinarith
    have hd2 : 0 < 1 - r + 4 * r * t₂ := by nlinarith
    rw [div_le_div_iff₀ hd1 hd2]
    have hdiff : 4 * r * x * t₂ * (1 - r + 4 * r * t₁) - 4 * r * x * t₁ * (1 - r + 4 * r * t₂) =
        4 * r * x * (1 - r) * (t₂ - t₁) := by ring
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hr0) hx0)
      (mul_nonneg (sub_pos.mpr hr1).le (sub_nonneg.mpr h12))]
  unfold gCurve
  split_ifs with hx1
  · have hq_le : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
    calc (4 * r * x * (q * (1 - q))) / (1 - r + 4 * r * (q * (1 - q)))
        ≤ (4 * r * x * (1 / 4)) / (1 - r + 4 * r * (1 / 4)) :=
          hmono _ _ (mul_pos hq0 (sub_pos.mpr hq1)).le hq_le
      _ = r * x := by ring
  · have hxgt : 1 < x := lt_of_not_ge hx1
    -- Show q(1 - q) ≤ x / (1 + x)^2
    have hq_le : q * (1 - q) ≤ x / (1 + x) ^ 2 := by
      -- Either q ≤ 1 / (1 + x) (when p ≥ q) or 1 - q ≤ 1 / (1 + x) (when p ≤ q)
      have hmin_le : min q (1 - q) ≤ 1 / (1 + x) := by
        by_cases hpq : q ≤ p
        · have h1 : (p - q) ^ 2 ≤ (1 - q) ^ 2 := by nlinarith
          have h2 : x ≤ (1 - q) / q := by
            dsimp [x]
            rw [div_le_div_iff₀ (mul_pos hq0 (sub_pos.mpr hq1)) hq0]
            nlinarith
          have h3 : q * (1 + x) ≤ 1 := by
            have := (le_div_iff₀ hq0).mp h2
            linarith
          exact le_trans (min_le_left _ _) ((le_div_iff₀ (by linarith)).mpr (by linarith))
        · have h1 : (p - q) ^ 2 ≤ q ^ 2 := by nlinarith
          have h2 : x ≤ q / (1 - q) := by
            dsimp [x]
            rw [div_le_div_iff₀ (mul_pos hq0 (sub_pos.mpr hq1)) (sub_pos.mpr hq1)]
            nlinarith
          have h3 : (1 - q) * (1 + x) ≤ 1 := by
            have := (le_div_iff₀ (sub_pos.mpr hq1)).mp h2
            linarith
          exact le_trans (min_le_right _ _) ((le_div_iff₀ (by linarith)).mpr (by linarith))
      set m := min q (1 - q)
      have hm_prod : m * (1 - m) = q * (1 - q) := by
        dsimp [m]; rcases le_total q (1 - q) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h]; ring
      rw [← hm_prod]
      have h1x_lt : 1 / (1 + x) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
      have hm_le : m ≤ 1 / (1 + x) := hmin_le
      have hdiff : (1 / (1 + x)) * (1 - 1 / (1 + x)) - m * (1 - m) =
          (1 / (1 + x) - m) * (1 - 1 / (1 + x) - m) := by ring
      have hnn : 0 ≤ (1 / (1 + x) - m) * (1 - 1 / (1 + x) - m) :=
        mul_nonneg (by linarith) (by linarith)
      have hval : (1 / (1 + x)) * (1 - 1 / (1 + x)) = x / (1 + x) ^ 2 := by
        field_simp [(by linarith : 1 + x ≠ 0)]; ring
      linarith
    calc (4 * r * x * (q * (1 - q))) / (1 - r + 4 * r * (q * (1 - q)))
        ≤ (4 * r * x * (x / (1 + x) ^ 2)) / (1 - r + 4 * r * (x / (1 + x) ^ 2)) :=
          hmono _ _ (mul_pos hq0 (sub_pos.mpr hq1)).le hq_le
      _ = (4 * r * x ^ 2) / ((1 - r) * (1 + x) ^ 2 + 4 * r * x) := by
          have h1x : (1 + x) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
          have hd : (1 - r) * (1 + x) ^ 2 + 4 * r * x ≠ 0 := (gCurve_denom_pos hr0 hr1 hx0).ne'
          field_simp [h1x, hd]

/-- Helper: `petzChiSq` for diagonal `2 × 2` states `diag(p, 1-p)` and `diag(q, 1-q)` with `0 < q < 1`. -/
lemma petzChiSq_diag_two {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ρ σ : DensityMatrix 2)
    (hρ : ρ.mat = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)])
    (hσ : σ.mat = Matrix.diagonal ![(q : ℂ), ((1 - q : ℝ) : ℂ)]) :
    petzChiSq ρ σ = (p - q) ^ 2 / (q * (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hσ_pd : σ.mat.PosDef := by
    rw [hσ, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i
    · exact Complex.zero_lt_real.mpr hq0
    · exact Complex.zero_lt_real.mpr h1q
  -- Show matPseudoInv σ.mat = Matrix.diagonal ![(q⁻¹ : ℂ), ((1 - q)⁻¹ : ℂ)]
  have hpinv : matPseudoInv σ.mat = Matrix.diagonal ![((q⁻¹ : ℝ) : ℂ), (((1 - q)⁻¹ : ℝ) : ℂ)] := by
    have hσh := σ.posSemidef.isHermitian
    have hmul_id : σ.mat * matPseudoInv σ.mat = 1 := by
      unfold matPseudoInv matRealFunc
      rw [dif_pos hσh]
      conv_lhs => arg 1; rw [hermitian_spectral_eq hσh]
      rw [unitary_conj_mul (hermitian_eigenvector_unitary_left hσh), Matrix.diagonal_mul_diagonal]
      have hdiag : Matrix.diagonal (fun i : Fin 2 =>
          (hσh.eigenvalues i : ℂ) * ((if 0 < hσh.eigenvalues i then (hσh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij
          have hp := hσ_pd.eigenvalues_pos i
          simp [hp, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne']
        · simp [hij]
      rw [hdiag, Matrix.mul_one, hermitian_eigenvector_unitary_right hσh]
    have hdiag_inv : Matrix.diagonal ![((q⁻¹ : ℝ) : ℂ), (((1 - q)⁻¹ : ℝ) : ℂ)] * σ.mat = 1 := by
      rw [hσ, Matrix.diagonal_mul_diagonal]
      have h1q_c : (1 : ℂ) - (q : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr h1q.ne'
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hq0.ne', h1q_c]
    calc matPseudoInv σ.mat = 1 * matPseudoInv σ.mat := (Matrix.one_mul _).symm
      _ = (Matrix.diagonal ![((q⁻¹ : ℝ) : ℂ), (((1 - q)⁻¹ : ℝ) : ℂ)] * σ.mat) * matPseudoInv σ.mat := by
          rw [hdiag_inv]
      _ = Matrix.diagonal ![((q⁻¹ : ℝ) : ℂ), (((1 - q)⁻¹ : ℝ) : ℂ)] * (σ.mat * matPseudoInv σ.mat) := by
          rw [Matrix.mul_assoc]
      _ = Matrix.diagonal ![((q⁻¹ : ℝ) : ℂ), (((1 - q)⁻¹ : ℝ) : ℂ)] := by rw [hmul_id, Matrix.mul_one]
  unfold petzChiSq
  rw [hpinv, hρ, hσ]
  have hsub : Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] -
      Matrix.diagonal ![(q : ℂ), ((1 - q : ℝ) : ℂ)] =
      Matrix.diagonal ![((p - q : ℝ) : ℂ), ((q - p : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply] <;> push_cast <;> ring
  rw [hsub, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp [hq0.ne', h1q.ne']
  ring

/-- **Theorem 3 (attainment):** For every `ε ≥ 0` and `x ≥ 0`, binary randomized response
    attains `C(T ρ, T σ) = gCurve (tanh^2(ε/2)) x` at an input pair with `C(ρ, σ) = x`. -/
theorem petzChiSq_attains_gCurve {ε x : ℝ} (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    ∃ (ρ σ : DensityMatrix 2),
      SuppIncluded ρ.mat σ.mat ∧
      petzChiSq ρ σ = x ∧
      petzChiSq (applyDensity (binaryRRChannel ε) ρ) (applyDensity (binaryRRChannel ε) σ) =
        gCurve ((Real.tanh (ε / 2)) ^ 2) x := by
  let q : ℝ := if x ≤ 1 then 1 / 2 else 1 / (1 + x)
  let p : ℝ := if x ≤ 1 then (1 + Real.sqrt x) / 2 else 1
  have hq0 : 0 < q := by
    dsimp [q]; split_ifs <;> positivity
  have hq1 : q < 1 := by
    dsimp [q]; split_ifs with h
    · norm_num
    · rw [div_lt_one (by linarith)]; linarith
  have hp0 : 0 ≤ p := by
    dsimp [p]; split_ifs
    · linarith [Real.sqrt_nonneg x]
    · norm_num
  have hp1 : p ≤ 1 := by
    dsimp [p]; split_ifs with h
    · have : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr h
      linarith
    · exact le_rfl
  let fρ : Fin 2 → ℝ := ![p, 1 - p]
  let fσ : Fin 2 → ℝ := ![q, 1 - q]
  let ρ : DensityMatrix 2 := ⟨Matrix.diagonal (fun i => (fρ i : ℂ)),
    diagonal_real_posSemidef fρ (fun i => by fin_cases i <;> simp [fρ] <;> linarith),
    by simp [Matrix.trace_diagonal, fρ]⟩
  let σ : DensityMatrix 2 := ⟨Matrix.diagonal (fun i => (fσ i : ℂ)),
    diagonal_real_posSemidef fσ (fun i => by fin_cases i <;> simp [fσ] <;> linarith),
    by simp [Matrix.trace_diagonal, fσ]⟩
  have hρ_eq : ρ.mat = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, fρ, Matrix.diagonal_apply]
  have hσ_eq : σ.mat = Matrix.diagonal ![(q : ℂ), ((1 - q : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ, fσ, Matrix.diagonal_apply]
  have hsupp : SuppIncluded ρ.mat σ.mat := by
    intro v hv
    have h0 : v 0 = 0 := by
      have h := congrFun hv 0
      rw [hσ_eq] at h
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply] at h
      exact h.resolve_left hq0.ne'
    have h1 : v 1 = 0 := by
      have h := congrFun hv 1
      rw [hσ_eq] at h
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply] at h
      refine h.resolve_left fun h0 => (sub_pos.mpr hq1).ne' ?_
      have h' : ((1 - q : ℝ) : ℂ) = 0 := by push_cast; exact h0
      exact Complex.ofReal_eq_zero.mp h'
    have hv0 : v = 0 := by funext i; fin_cases i <;> assumption
    rw [hv0, Matrix.mulVec_zero]
  have hCin : petzChiSq ρ σ = x := by
    rw [petzChiSq_diag_two hq0 hq1 ρ σ hρ_eq hσ_eq]
    dsimp [p, q]
    split_ifs with h
    · have h1 : (1 + Real.sqrt x) / 2 - 1 / 2 = Real.sqrt x / 2 := by ring
      rw [h1, div_pow, Real.sq_sqrt hx]; ring
    · have h1x : 1 + x ≠ 0 := by linarith
      field_simp [h1x]; ring
  set a := Real.tanh (ε / 2)
  set r := a ^ 2
  have ha0 : 0 ≤ a := tanh_nonneg_of_nonneg (by linarith)
  have ha1 : a < 1 := Real.tanh_lt_one (ε / 2)
  let p' := (1 - a) / 2 + a * p
  let q' := (1 - a) / 2 + a * q
  have hq'0 : 0 < q' := by dsimp [q']; nlinarith
  have hq'1 : q' < 1 := by dsimp [q']; nlinarith
  have hTρ : (applyDensity (binaryRRChannel ε) ρ).mat =
      Matrix.diagonal ![(p' : ℂ), ((1 - p' : ℝ) : ℂ)] := by
    change (binaryRRChannel ε).applyMat ρ.mat = _
    rw [binaryRRChannel_apply, hρ_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply, p', a] <;> push_cast <;> ring
  have hTσ : (applyDensity (binaryRRChannel ε) σ).mat =
      Matrix.diagonal ![(q' : ℂ), ((1 - q' : ℝ) : ℂ)] := by
    change (binaryRRChannel ε).applyMat σ.mat = _
    rw [binaryRRChannel_apply, hσ_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply, q', a] <;> push_cast <;> ring
  refine ⟨ρ, σ, hsupp, hCin, ?_⟩
  rw [petzChiSq_diag_two hq'0 hq'1 _ _ hTρ hTσ]
  have hq'1q' : q' * (1 - q') = (1 - r + 4 * r * (q * (1 - q))) / 4 := by dsimp [q', r]; ring
  have hdiff : p' - q' = a * (p - q) := by dsimp [p', q']; ring
  rw [hdiff, mul_pow, hq'1q']
  change (r * (p - q) ^ 2) / ((1 - r + 4 * r * (q * (1 - q))) / 4) = gCurve r x
  unfold gCurve
  dsimp [p, q]
  split_ifs with h
  · have h1 : (1 + Real.sqrt x) / 2 - 1 / 2 = Real.sqrt x / 2 := by ring
    rw [h1, div_pow, Real.sq_sqrt hx]; ring
  · have h1x : 1 + x ≠ 0 := by linarith
    have hd : (1 - r) * (1 + x) ^ 2 + 4 * r * x ≠ 0 :=
      (gCurve_denom_pos (sq_nonneg a) (by nlinarith) hx).ne'
    field_simp [h1x, hd]
    ring

/-! ### 3. Elementary 2-Support Polytope Decomposition -/

/-- Every probability vector `q` on `Fin m` satisfying `∑ q_i λ_i = 1` is a finite convex
    combination of probability vectors `q^{(j)}` each having support of size at most 2 and
    satisfying `∑ q^{(j)}_i λ_i = 1`. -/
theorem polytope_two_support_decomp {m : ℕ} (q lam : Fin m → ℝ)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i, q i = 1) (hlam_sum : ∑ i, q i * lam i = 1) :
    ∃ (K : ℕ) (w : Fin K → ℝ) (Q : Fin K → Fin m → ℝ),
      (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧
      (∀ j i, 0 ≤ Q j i) ∧ (∀ j, ∑ i, Q j i = 1) ∧
      (∀ j, ∑ i, Q j i * lam i = 1) ∧
      (∀ j, (Finset.univ.filter fun i => 0 < Q j i).card ≤ 2) ∧
      (∀ i, q i = ∑ j, w j * Q j i) := by
  classical
  -- Strong induction on the support size n = |{i : q i > 0}|
  suffices hind : ∀ n : ℕ, ∀ q : Fin m → ℝ,
      (Finset.univ.filter fun i => 0 < q i).card ≤ n →
      (∀ i, 0 ≤ q i) → (∑ i, q i = 1) → (∑ i, q i * lam i = 1) →
      ∃ (K : ℕ) (w : Fin K → ℝ) (Q : Fin K → Fin m → ℝ),
        (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧
        (∀ j i, 0 ≤ Q j i) ∧ (∀ j, ∑ i, Q j i = 1) ∧
        (∀ j, ∑ i, Q j i * lam i = 1) ∧
        (∀ j, (Finset.univ.filter fun i => 0 < Q j i).card ≤ 2) ∧
        (∀ i, q i = ∑ j, w j * Q j i) by
    exact hind m q (by simpa using Finset.card_le_univ (Finset.univ.filter fun i => 0 < q i)) hq_nn hq_sum hlam_sum
  intro n
  induction n with
  | zero =>
    intro q hcard hnn hsum _
    have h0 : ∀ i, q i = 0 := by
      intro i
      by_contra hne
      have hpos : 0 < q i := lt_of_le_of_ne (hnn i) (Ne.symm hne)
      have hmem : i ∈ Finset.univ.filter fun i => 0 < q i := by simp [hpos]
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    simp [h0] at hsum
  | succ n ih =>
    intro q hcard hnn hsum hlsum
    let S := Finset.univ.filter fun i => 0 < q i
    by_cases hle2 : S.card ≤ 2
    · refine ⟨1, fun _ => 1, fun _ => q, fun _ => zero_lt_one, by simp, fun _ => hnn,
        fun _ => hsum, fun _ => hlsum, fun _ => hle2, fun i => by simp⟩
    · -- S.card ≥ 3: pick 3 distinct elements i₁, i₂, i₃ ∈ S
      have hge3 : 3 ≤ S.card := by omega
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hcard1 : 2 ≤ (S.erase i₁).card := by rw [Finset.card_erase_of_mem hi₁]; omega
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase i₁).card)
      have hcard2 : 1 ≤ ((S.erase i₁).erase i₂).card := by
        rw [Finset.card_erase_of_mem hi₂]; omega
      obtain ⟨i₃, hi₃⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase i₁).erase i₂).card)
      have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
      have h13 : i₁ ≠ i₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃).2).1.symm
      have h23 : i₂ ≠ i₃ := (Finset.mem_erase.mp hi₃).1.symm
      have hi₂S : i₂ ∈ S := (Finset.mem_erase.mp hi₂).2
      have hi₃S : i₃ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃).2).2
      -- Construct nonzero direction d supported on {i₁, i₂, i₃} with ∑ d = 0 and ∑ d * lam = 0
      let d : Fin m → ℝ :=
        if lam i₁ = lam i₂ ∧ lam i₂ = lam i₃ then
          fun i => if i = i₁ then 1 else if i = i₂ then -1 else 0
        else
          fun i => if i = i₁ then lam i₂ - lam i₃
            else if i = i₂ then lam i₃ - lam i₁
            else if i = i₃ then lam i₁ - lam i₂ else 0
      have hd_supp : ∀ i, d i ≠ 0 → i ∈ S := by
        intro i hdi
        dsimp [d] at hdi
        by_cases h0 : lam i₁ = lam i₂ ∧ lam i₂ = lam i₃
        · rw [if_pos h0] at hdi
          by_cases h1 : i = i₁
          · subst h1; exact hi₁
          · rw [if_neg h1] at hdi
            by_cases h2 : i = i₂
            · subst h2; exact hi₂S
            · rw [if_neg h2] at hdi; exact absurd rfl hdi
        · rw [if_neg h0] at hdi
          by_cases h1 : i = i₁
          · subst h1; exact hi₁
          · rw [if_neg h1] at hdi
            by_cases h2 : i = i₂
            · subst h2; exact hi₂S
            · rw [if_neg h2] at hdi
              by_cases h3 : i = i₃
              · subst h3; exact hi₃S
              · rw [if_neg h3] at hdi; exact absurd rfl hdi
      have hd_sum : ∑ i, d i = 0 := by
        dsimp [d]
        split_ifs
        · have hsub : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              i ∉ ({i₁, i₂} : Finset (Fin m)) →
              (if i = i₁ then (1 : ℝ) else if i = i₂ then -1 else 0) = 0 := by
            intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2]
          rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) hsub,
            Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
          simp [h12, h12.symm]
        · have hsub : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              i ∉ ({i₁, i₂, i₃} : Finset (Fin m)) →
              (if i = i₁ then lam i₂ - lam i₃ else if i = i₂ then lam i₃ - lam i₁
                else if i = i₃ then lam i₁ - lam i₂ else 0) = 0 := by
            intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2.1, hi.2.2]
          rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂, i₃}) hsub,
            Finset.sum_insert (by simp [h12, h13]),
            Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
          simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
      have hd_lsum : ∑ i, d i * lam i = 0 := by
        dsimp [d]
        split_ifs with h
        · have hsub : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              i ∉ ({i₁, i₂} : Finset (Fin m)) →
              (if i = i₁ then (1 : ℝ) else if i = i₂ then -1 else 0) * lam i = 0 := by
            intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2]
          rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) hsub,
            Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
          simp [h12, h12.symm, h.1]
        · have hsub : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              i ∉ ({i₁, i₂, i₃} : Finset (Fin m)) →
              (if i = i₁ then lam i₂ - lam i₃ else if i = i₂ then lam i₃ - lam i₁
                else if i = i₃ then lam i₁ - lam i₂ else 0) * lam i = 0 := by
            intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2.1, hi.2.2]
          rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂, i₃}) hsub,
            Finset.sum_insert (by simp [h12, h13]),
            Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
          simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]; ring
      have hd_ne : ∃ i, d i ≠ 0 := by
        dsimp [d]
        split_ifs with h
        · exact ⟨i₁, by simp⟩
        · by_contra hall
          push Not at hall
          have h1 := hall i₁; simp at h1
          have h2 := hall i₂; simp [h12.symm] at h2
          exact h ⟨by linarith, by linarith⟩
      -- Since ∑ d = 0 and d ≠ 0, d has both a positive and a negative entry
      have hex_pos : (Finset.univ.filter fun i => 0 < d i).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hle0 : ∀ i, d i ≤ 0 := fun i => by
          by_contra hgt; push Not at hgt
          have : i ∈ Finset.univ.filter fun i => 0 < d i := by simp [hgt]
          rw [hempty] at this; exact Finset.notMem_empty i this
        obtain ⟨i0, hi0⟩ := hd_ne
        have hlt0 : d i0 < 0 := lt_of_le_of_ne (hle0 i0) hi0
        have hsum_neg : ∑ i, d i < 0 := by
          have := Finset.sum_lt_sum (fun i _ => hle0 i) ⟨i0, Finset.mem_univ i0, hlt0⟩
          simpa using this
        linarith
      have hex_neg : (Finset.univ.filter fun i => d i < 0).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hge0 : ∀ i, 0 ≤ d i := fun i => by
          by_contra hlt; push Not at hlt
          have : i ∈ Finset.univ.filter fun i => d i < 0 := by simp [hlt]
          rw [hempty] at this; exact Finset.notMem_empty i this
        obtain ⟨i0, hi0⟩ := hd_ne
        have hgt0 : 0 < d i0 := lt_of_le_of_ne (hge0 i0) (Ne.symm hi0)
        have hsum_pos : 0 < ∑ i, d i :=
          Finset.sum_pos' (fun i _ => hge0 i) ⟨i0, Finset.mem_univ i0, hgt0⟩
        linarith
      let Spos := Finset.univ.filter fun i => 0 < d i
      let Sneg := Finset.univ.filter fun i => d i < 0
      let tpos := (Sneg.image fun i => -q i / d i).min' (hex_neg.image _)
      let tneg := (Spos.image fun i => q i / d i).min' (hex_pos.image _)
      obtain ⟨jneg, hjneg_mem, hjneg_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (Sneg.image fun i => -q i / d i) (hex_neg.image _))
      obtain ⟨jpos, hjpos_mem, hjpos_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (Spos.image fun i => q i / d i) (hex_pos.image _))
      have hjneg_d : d jneg < 0 := (Finset.mem_filter.mp hjneg_mem).2
      have hjpos_d : 0 < d jpos := (Finset.mem_filter.mp hjpos_mem).2
      have htpos_pos : 0 < tpos := by
        dsimp [tpos]; rw [← hjneg_eq]
        have hqpos : 0 < q jneg := (Finset.mem_filter.mp (hd_supp jneg hjneg_d.ne)).2
        exact div_pos_of_neg_of_neg (neg_neg_of_pos hqpos) hjneg_d
      have htneg_pos : 0 < tneg := by
        dsimp [tneg]; rw [← hjpos_eq]
        have hqpos : 0 < q jpos := (Finset.mem_filter.mp (hd_supp jpos hjpos_d.ne')).2
        exact div_pos hqpos hjpos_d
      let qp : Fin m → ℝ := fun i => q i + tpos * d i
      let qm : Fin m → ℝ := fun i => q i - tneg * d i
      have hqp_nn : ∀ i, 0 ≤ qp i := by
        intro i; dsimp [qp]
        by_cases hd0 : d i < 0
        · have hle : tpos ≤ -q i / d i :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd0⟩))
          have := (le_div_iff_of_neg hd0).mp hle
          linarith
        · nlinarith [hnn i, not_lt.mp hd0]
      have hqm_nn : ∀ i, 0 ≤ qm i := by
        intro i; dsimp [qm]
        by_cases hd0 : 0 < d i
        · have hle : tneg ≤ q i / d i :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd0⟩))
          have := (le_div_iff₀ hd0).mp hle
          linarith
        · nlinarith [hnn i, not_lt.mp hd0]
      have hqp_card : (Finset.univ.filter fun i => 0 < qp i).card ≤ n := by
        have hsub : (Finset.univ.filter fun i => 0 < qp i) ⊆ S.erase jneg := by
          intro i hi
          have hpos : 0 < qp i := (Finset.mem_filter.mp hi).2
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hEq
            rw [hEq] at hpos
            have h0 : qp jneg = 0 := by
              dsimp [qp, tpos]; rw [← hjneg_eq, div_mul_cancel₀ _ hjneg_d.ne]; ring
            linarith
          · by_cases hdi : d i = 0
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
              dsimp [qp] at hpos; rw [hdi, mul_zero, add_zero] at hpos; exact hpos
            · exact hd_supp i hdi
        have hjneg_S : jneg ∈ S := hd_supp jneg hjneg_d.ne
        have hle_c := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hjneg_S] at hle_c
        have hSc : S.card ≤ n + 1 := hcard
        omega
      have hqm_card : (Finset.univ.filter fun i => 0 < qm i).card ≤ n := by
        have hsub : (Finset.univ.filter fun i => 0 < qm i) ⊆ S.erase jpos := by
          intro i hi
          have hpos : 0 < qm i := (Finset.mem_filter.mp hi).2
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hEq
            rw [hEq] at hpos
            have h0 : qm jpos = 0 := by
              dsimp [qm, tneg]; rw [← hjpos_eq, div_mul_cancel₀ _ hjpos_d.ne']; ring
            linarith
          · by_cases hdi : d i = 0
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
              dsimp [qm] at hpos; rw [hdi, mul_zero, sub_zero] at hpos; exact hpos
            · exact hd_supp i hdi
        have hjpos_S : jpos ∈ S := hd_supp jpos hjpos_d.ne'
        have hle_c := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hjpos_S] at hle_c
        have hSc : S.card ≤ n + 1 := hcard
        omega
      have hqp_sum : ∑ i, qp i = 1 := by
        simp only [qp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hd_sum, mul_zero, add_zero]
      have hqm_sum : ∑ i, qm i = 1 := by
        simp only [qm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hd_sum, mul_zero, sub_zero]
      have hqp_lsum : ∑ i, qp i * lam i = 1 := by
        have : ∀ i, qp i * lam i = q i * lam i + tpos * (d i * lam i) := fun i => by dsimp [qp]; ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hlsum, hd_lsum, mul_zero, add_zero]
      have hqm_lsum : ∑ i, qm i * lam i = 1 := by
        have : ∀ i, qm i * lam i = q i * lam i - tneg * (d i * lam i) := fun i => by dsimp [qm]; ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hlsum, hd_lsum, mul_zero, sub_zero]
      obtain ⟨Kp, wp, Qp, hwp_pos, hwp_sum, hQp_nn, hQp_sum, hQp_lsum, hQp_card, hqp_eq⟩ :=
        ih qp hqp_card hqp_nn hqp_sum hqp_lsum
      obtain ⟨Km, wm, Qm, hwm_pos, hwm_sum, hQm_nn, hQm_sum, hQm_lsum, hQm_card, hqm_eq⟩ :=
        ih qm hqm_card hqm_nn hqm_sum hqm_lsum
      let α := tneg / (tpos + tneg)
      let β := tpos / (tpos + tneg)
      have hα_pos : 0 < α := div_pos htneg_pos (add_pos htpos_pos htneg_pos)
      have hβ_pos : 0 < β := div_pos htpos_pos (add_pos htpos_pos htneg_pos)
      have hαβ : α + β = 1 := by
        dsimp [α, β]; field_simp [(add_pos htpos_pos htneg_pos).ne']; ring
      have hq_comb : ∀ i, q i = α * qp i + β * qm i := by
        intro i; dsimp [α, β, qp, qm]
        field_simp [(add_pos htpos_pos htneg_pos).ne']; ring
      refine ⟨Kp + Km,
        fun j => if h : j.1 < Kp then α * wp ⟨j.1, h⟩ else β * wm ⟨j.1 - Kp, by omega⟩,
        fun j => if h : j.1 < Kp then Qp ⟨j.1, h⟩ else Qm ⟨j.1 - Kp, by omega⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only; split_ifs with h
        · exact mul_pos hα_pos (hwp_pos _)
        · exact mul_pos hβ_pos (hwm_pos _)
      · rw [Fin.sum_univ_add]
        have h1 : ∑ j : Fin Kp, (if h : (Fin.castAdd Km j).1 < Kp then α * wp ⟨(Fin.castAdd Km j).1, h⟩
            else β * wm ⟨(Fin.castAdd Km j).1 - Kp, by omega⟩) = α := by
          have : ∀ j : Fin Kp, (if h : (Fin.castAdd Km j).1 < Kp then α * wp ⟨(Fin.castAdd Km j).1, h⟩
              else β * wm ⟨(Fin.castAdd Km j).1 - Kp, by omega⟩) = α * wp j := fun j => by
            simp [Fin.castAdd, j.2]
          simp_rw [this, ← Finset.mul_sum, hwp_sum, mul_one]
        have h2 : ∑ j : Fin Km, (if h : (Fin.natAdd Kp j).1 < Kp then α * wp ⟨(Fin.natAdd Kp j).1, h⟩
            else β * wm ⟨(Fin.natAdd Kp j).1 - Kp, by omega⟩) = β := by
          have : ∀ j : Fin Km, (if h : (Fin.natAdd Kp j).1 < Kp then α * wp ⟨(Fin.natAdd Kp j).1, h⟩
              else β * wm ⟨(Fin.natAdd Kp j).1 - Kp, by omega⟩) = β * wm j := fun j => by
            have hnot : ¬ (Kp + j.1 < Kp) := by omega
            simp [Fin.natAdd, hnot]
          simp_rw [this, ← Finset.mul_sum, hwm_sum, mul_one]
        rw [h1, h2, hαβ]
      · intro j i; dsimp only; split_ifs; exact hQp_nn _ _; exact hQm_nn _ _
      · intro j; dsimp only; split_ifs; exact hQp_sum _; exact hQm_sum _
      · intro j; dsimp only; split_ifs; exact hQp_lsum _; exact hQm_lsum _
      · intro j; dsimp only; split_ifs; exact hQp_card _; exact hQm_card _
      · intro i
        rw [hq_comb i, hqp_eq i, hqm_eq i, Fin.sum_univ_add]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only; simp [Fin.castAdd, j.2, mul_assoc]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hnot : ¬ (Kp + j.1 < Kp) := by omega
          dsimp only; simp [Fin.natAdd, hnot, mul_assoc]

/-! ### 4. Variational Formula for `C(A, B)` (Joint Convexity and Preparation DPI) -/

/-- Variational characterization of `petzChiSq` on positive definite `B`:
    for all `Z`, `2 Re Tr(Zᴴ (A - B)) - Re Tr(Zᴴ B Z) ≤ C(A, B)`, with equality at `Z = B⁻¹ (A - B)`. -/
lemma petzChiSq_variational_le {d : ℕ} (A B : DensityMatrix d) (hB : B.mat.PosDef)
    (Z : Matrix (Fin d) (Fin d) ℂ) :
    2 * (Zᴴ * (A.mat - B.mat)).trace.re - (Zᴴ * B.mat * Z).trace.re ≤ petzChiSq A B := by
  let Binv := matPseudoInv B.mat
  have hBh := B.posSemidef.isHermitian
  have hBinv_h : Binv.IsHermitian := by
    dsimp [Binv, matPseudoInv, matRealFunc]
    rw [dif_pos hBh]
    dsimp [Matrix.IsHermitian]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hdiag : Matrix.diagonal (star fun i : Fin d => ((if 0 < hBh.eigenvalues i then (hBh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Fin d => ((if 0 < hBh.eigenvalues i then (hBh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
  have hBBinv : B.mat * Binv = 1 := by
    dsimp [Binv, matPseudoInv, matRealFunc]
    rw [dif_pos hBh]
    conv_lhs => arg 1; rw [hermitian_spectral_eq hBh]
    rw [unitary_conj_mul (hermitian_eigenvector_unitary_left hBh), Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i : Fin d =>
        (hBh.eigenvalues i : ℂ) * ((if 0 < hBh.eigenvalues i then (hBh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hp := hB.eigenvalues_pos i
        simp [hp, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne']
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hermitian_eigenvector_unitary_right hBh]
  have hBinvB : Binv * B.mat = 1 := by
    have := congrArg Matrix.conjTranspose hBBinv
    rw [Matrix.conjTranspose_mul, hBinv_h.eq, hBh.eq, Matrix.conjTranspose_one] at this
    exact this
  let W := Z - Binv * (A.mat - B.mat)
  have hW_psd : (Wᴴ * B.mat * W).PosSemidef := B.posSemidef.conjTranspose_mul_mul_same W
  have hW_tr_nn : 0 ≤ (Wᴴ * B.mat * W).trace.re := by
    rw [hW_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by simpa using hW_psd.eigenvalues_nonneg i
  have hAB_h : (A.mat - B.mat).IsHermitian := by
    dsimp [Matrix.IsHermitian]; rw [Matrix.conjTranspose_sub, A.posSemidef.isHermitian.eq, hBh.eq]
  have hexpand : (Wᴴ * B.mat * W).trace.re =
      (Zᴴ * B.mat * Z).trace.re - 2 * (Zᴴ * (A.mat - B.mat)).trace.re + petzChiSq A B := by
    have hW_mul : Wᴴ * B.mat * W =
        Zᴴ * B.mat * Z - Zᴴ * (A.mat - B.mat) - (A.mat - B.mat) * Z +
        (A.mat - B.mat) * Binv * (A.mat - B.mat) := by
      have hconjW : Wᴴ = Zᴴ - (A.mat - B.mat) * Binv := by
        dsimp [W]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hBinv_h.eq, hAB_h.eq]
      have hexp : ∀ (M1 M2 N1 N2 B0 : Matrix (Fin d) (Fin d) ℂ),
          (M1 - M2) * B0 * (N1 - N2) = M1 * B0 * N1 - M1 * B0 * N2 - M2 * B0 * N1 + M2 * B0 * N2 := by
        intro M1 M2 N1 N2 B0
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]; abel
      have h1 : Zᴴ * B.mat * (Binv * (A.mat - B.mat)) = Zᴴ * (A.mat - B.mat) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc B.mat Binv, hBBinv, Matrix.one_mul]
      have h2 : (A.mat - B.mat) * Binv * B.mat * Z = (A.mat - B.mat) * Z := by
        rw [Matrix.mul_assoc (A.mat - B.mat) Binv B.mat, hBinvB, Matrix.mul_one]
      have h3 : (A.mat - B.mat) * Binv * B.mat * (Binv * (A.mat - B.mat)) =
          (A.mat - B.mat) * Binv * (A.mat - B.mat) := by
        rw [Matrix.mul_assoc (A.mat - B.mat) Binv B.mat, hBinvB, Matrix.mul_one, ← Matrix.mul_assoc]
      rw [hconjW]; dsimp [W]
      rw [hexp Zᴴ ((A.mat - B.mat) * Binv) Z (Binv * (A.mat - B.mat)) B.mat, h1, h2, h3]
    have hconj : ((A.mat - B.mat) * Z).trace.re = (Zᴴ * (A.mat - B.mat)).trace.re := by
      have h : ((Zᴴ * (A.mat - B.mat))ᴴ).trace = star (Zᴴ * (A.mat - B.mat)).trace :=
        Matrix.trace_conjTranspose _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAB_h.eq] at h
      simpa using congrArg Complex.re h
    rw [hW_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re, Complex.sub_re, hconj]
    unfold petzChiSq
    ring
  linarith

/-- Variational equality at `Z = B⁻¹ (A - B)` for `B > 0`. -/
lemma petzChiSq_variational_eq {d : ℕ} (A B : DensityMatrix d) (hB : B.mat.PosDef) :
    let Z := matPseudoInv B.mat * (A.mat - B.mat)
    2 * (Zᴴ * (A.mat - B.mat)).trace.re - (Zᴴ * B.mat * Z).trace.re = petzChiSq A B := by
  intro Z
  let Binv := matPseudoInv B.mat
  have hBh := B.posSemidef.isHermitian
  have hBinv_h : Binv.IsHermitian := by
    dsimp [Binv, matPseudoInv, matRealFunc]
    rw [dif_pos hBh]
    dsimp [Matrix.IsHermitian]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hdiag : Matrix.diagonal (star fun i : Fin d => ((if 0 < hBh.eigenvalues i then (hBh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Fin d => ((if 0 < hBh.eigenvalues i then (hBh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
  have hBBinv : B.mat * Binv = 1 := by
    dsimp [Binv, matPseudoInv, matRealFunc]
    rw [dif_pos hBh]
    conv_lhs => arg 1; rw [hermitian_spectral_eq hBh]
    rw [unitary_conj_mul (hermitian_eigenvector_unitary_left hBh), Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i : Fin d =>
        (hBh.eigenvalues i : ℂ) * ((if 0 < hBh.eigenvalues i then (hBh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hp := hB.eigenvalues_pos i
        simp [hp, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne']
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hermitian_eigenvector_unitary_right hBh]
  have hAB_h : (A.mat - B.mat).IsHermitian := by
    dsimp [Matrix.IsHermitian]; rw [Matrix.conjTranspose_sub, A.posSemidef.isHermitian.eq, hBh.eq]
  have h1 : Zᴴ * (A.mat - B.mat) = (A.mat - B.mat) * Binv * (A.mat - B.mat) := by
    dsimp [Z, Binv]; rw [Matrix.conjTranspose_mul, hBinv_h.eq, hAB_h.eq]
  have h2 : Zᴴ * B.mat * Z = (A.mat - B.mat) * Binv * (A.mat - B.mat) := by
    dsimp [Z, Binv]; rw [Matrix.conjTranspose_mul, hBinv_h.eq, hAB_h.eq]
    calc (A.mat - B.mat) * Binv * B.mat * (Binv * (A.mat - B.mat))
        = (A.mat - B.mat) * Binv * (B.mat * Binv) * (A.mat - B.mat) := by simp [Matrix.mul_assoc]
      _ = (A.mat - B.mat) * Binv * (A.mat - B.mat) := by rw [hBBinv, Matrix.mul_one]
  rw [h1, h2]; unfold petzChiSq; ring

/-- Preparation DPI for `petzChiSq`: if `A = ∑ p_k ω_k` and `B = ∑ q_k ω_k` with `B > 0` and
    `q_k > 0`, then `C(A, B) ≤ ∑ (p_k - q_k)^2 / q_k`. -/
lemma petzChiSq_preparation_le {d m : ℕ} (p q : Fin m → ℝ) (ω : Fin m → DensityMatrix d)
    (hq : ∀ k, 0 < q k) (A B : DensityMatrix d) (hB : B.mat.PosDef)
    (hA_eq : A.mat = ∑ k, (p k : ℂ) • (ω k).mat)
    (hB_eq : B.mat = ∑ k, (q k : ℂ) • (ω k).mat) :
    petzChiSq A B ≤ ∑ k, (p k - q k) ^ 2 / q k := by
  rw [← petzChiSq_variational_eq A B hB]
  set Z := matPseudoInv B.mat * (A.mat - B.mat)
  have hAB : A.mat - B.mat = ∑ k, ((p k - q k : ℝ) : ℂ) • (ω k).mat := by
    rw [hA_eq, hB_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [← sub_smul]; push_cast; rfl
  have hterm1 : (Zᴴ * (A.mat - B.mat)).trace.re =
      ∑ k, (p k - q k) * (Zᴴ * (ω k).mat).trace.re := by
    rw [hAB, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hterm2 : (Zᴴ * B.mat * Z).trace.re = ∑ k, q k * (Zᴴ * (ω k).mat * Z).trace.re := by
    rw [hB_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hterm1, hterm2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  -- Show (Re Tr(Zᴴ ω_k))^2 ≤ Re Tr(Zᴴ ω_k Z) via Cauchy–Schwarz on √ω_k and Z √ω_k
  have hcs : ((Zᴴ * (ω k).mat).trace.re) ^ 2 ≤ (Zᴴ * (ω k).mat * Z).trace.re := by
    let t := (Zᴴ * (ω k).mat).trace.re
    let W := Z - (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
    have hW_psd : (Wᴴ * (ω k).mat * W).PosSemidef := (ω k).posSemidef.conjTranspose_mul_mul_same W
    have hW_nn : 0 ≤ (Wᴴ * (ω k).mat * W).trace.re := by
      rw [hW_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hW_psd.eigenvalues_nonneg i
    have hexp : (Wᴴ * (ω k).mat * W).trace.re = (Zᴴ * (ω k).mat * Z).trace.re - t ^ 2 := by
      have hmul : Wᴴ * (ω k).mat * W =
          Zᴴ * (ω k).mat * Z - (t : ℂ) • (Zᴴ * (ω k).mat) - (t : ℂ) • ((ω k).mat * Z) +
          ((t ^ 2 : ℝ) : ℂ) • (ω k).mat := by
        dsimp [W]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Complex.real_smul, star_trivial, smul_eq_mul]; push_cast; ring
      have hconj : ((ω k).mat * Z).trace.re = t := by
        have h : ((Zᴴ * (ω k).mat)ᴴ).trace = star (Zᴴ * (ω k).mat).trace :=
          Matrix.trace_conjTranspose _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (ω k).posSemidef.isHermitian.eq] at h
        simpa [t] using congrArg Complex.re h
      rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, (ω k).trace_one]
      simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hconj]
      dsimp [t]; ring
    linarith
  have hqpos := hq k
  have hsq : 0 ≤ ((p k - q k) - q k * (Zᴴ * (ω k).mat).trace.re) ^ 2 := sq_nonneg _
  rw [le_div_iff₀ hqpos]
  nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg (q k))]

/-- Joint convexity of `petzChiSq` for positive definite second arguments. -/
lemma petzChiSq_joint_convex {d K : ℕ} (w : Fin K → ℝ) (hw_nn : ∀ j, 0 ≤ w j)
    (A B : DensityMatrix d) (Aj Bj : Fin K → DensityMatrix d)
    (hB : B.mat.PosDef) (hBj : ∀ j, (Bj j).mat.PosDef)
    (hA_eq : A.mat = ∑ j, (w j : ℂ) • (Aj j).mat)
    (hB_eq : B.mat = ∑ j, (w j : ℂ) • (Bj j).mat) :
    petzChiSq A B ≤ ∑ j, w j * petzChiSq (Aj j) (Bj j) := by
  rw [← petzChiSq_variational_eq A B hB]
  set Z := matPseudoInv B.mat * (A.mat - B.mat)
  have hAB : A.mat - B.mat = ∑ j, (w j : ℂ) • ((Aj j).mat - (Bj j).mat) := by
    rw [hA_eq, hB_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [smul_sub]
  have h1 : (Zᴴ * (A.mat - B.mat)).trace.re =
      ∑ j, w j * (Zᴴ * ((Aj j).mat - (Bj j).mat)).trace.re := by
    rw [hAB, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have h2 : (Zᴴ * B.mat * Z).trace.re = ∑ j, w j * (Zᴴ * (Bj j).mat * Z).trace.re := by
    rw [hB_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hle := petzChiSq_variational_le (Aj j) (Bj j) (hBj j) Z
  nlinarith [hw_nn j]

/-! ### 5. Main Petz Order-Two Contraction Theorem (Theorem 3, Part 1) -/

/-- `petzChiSq` is invariant under isometric embedding `V` (`Vᴴ V = 1`). -/
lemma petzChiSq_isometry_conj {k d : ℕ} (V : Matrix (Fin d) (Fin k) ℂ) (hV : Vᴴ * V = 1)
    (ρ σ : DensityMatrix k) (hσ_pd : σ.mat.PosDef)
    (ρ' σ' : DensityMatrix d)
    (hρ : ρ'.mat = V * ρ.mat * Vᴴ) (hσ : σ'.mat = V * σ.mat * Vᴴ) :
    petzChiSq ρ' σ' = petzChiSq ρ σ := by
  -- Show matPseudoInv (V σ Vᴴ) = V * matPseudoInv σ * Vᴴ
  have hσh := σ.posSemidef.isHermitian
  have hσ'h := σ'.posSemidef.isHermitian
  have hpinv : matPseudoInv σ'.mat = V * matPseudoInv σ.mat * Vᴴ := by
    -- Both are Hermitian, vanish on ker(σ'), and satisfy σ' * X = V * Vᴴ = P_supp
    have hBinv_h : (matPseudoInv σ.mat).IsHermitian := by
      unfold matPseudoInv matRealFunc; rw [dif_pos hσh]
      dsimp [Matrix.IsHermitian]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      have hdiag : Matrix.diagonal (star fun i : Fin k => ((if 0 < hσh.eigenvalues i then (hσh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) =
          Matrix.diagonal (fun i : Fin k => ((if 0 < hσh.eigenvalues i then (hσh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag]
    have hσσinv : σ.mat * matPseudoInv σ.mat = 1 := by
      unfold matPseudoInv matRealFunc; rw [dif_pos hσh]
      conv_lhs => arg 1; rw [hermitian_spectral_eq hσh]
      rw [unitary_conj_mul (hermitian_eigenvector_unitary_left hσh), Matrix.diagonal_mul_diagonal]
      have hdiag : Matrix.diagonal (fun i : Fin k =>
          (hσh.eigenvalues i : ℂ) * ((if 0 < hσh.eigenvalues i then (hσh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij
          have hp := hσ_pd.eigenvalues_pos i
          simp [hp, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne']
        · simp [hij]
      rw [hdiag, Matrix.mul_one, hermitian_eigenvector_unitary_right hσh]
    have hσinvσ : matPseudoInv σ.mat * σ.mat = 1 := by
      have := congrArg Matrix.conjTranspose hσσinv
      rw [Matrix.conjTranspose_mul, hBinv_h.eq, hσh.eq, Matrix.conjTranspose_one] at this
      exact this
    let P := V * Vᴴ
    have hσ'P : σ'.mat * P = σ'.mat := by
      rw [hσ]; dsimp [P]
      calc V * σ.mat * Vᴴ * (V * Vᴴ) = V * σ.mat * (Vᴴ * V) * Vᴴ := by simp [Matrix.mul_assoc]
        _ = V * σ.mat * Vᴴ := by rw [hV, Matrix.mul_one]
    have hPσ' : P * σ'.mat = σ'.mat := by
      rw [hσ]; dsimp [P]
      calc (V * Vᴴ) * (V * σ.mat * Vᴴ) = V * (Vᴴ * V) * σ.mat * Vᴴ := by simp [Matrix.mul_assoc]
        _ = V * σ.mat * Vᴴ := by rw [hV, Matrix.mul_one]
    -- Use spectral characterization of matPseudoInv σ':
    -- On every eigenvector u_i of σ' with eigenvalue λ_i:
    -- if λ_i > 0, then (V σ⁻¹ Vᴴ) u_i = λ_i⁻¹ u_i; if λ_i = 0, then Vᴴ u_i = 0 so (V σ⁻¹ Vᴴ) u_i = 0.
    let U' : Matrix (Fin d) (Fin d) ℂ := hσ'h.eigenvectorUnitary
    have hU'R := hermitian_eigenvector_unitary_right hσ'h
    have hmul_eq : (matPseudoInv σ'.mat) * U' = (V * matPseudoInv σ.mat * Vᴴ) * U' := by
      ext r i
      have hcol : ∀ (M : Matrix (Fin d) (Fin d) ℂ), (M * U') r i = M.mulVec (fun c => U' c i) r := by
        intro M; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hcol, hcol]
      suffices hvec : (matPseudoInv σ'.mat).mulVec (fun c => U' c i) =
          (V * matPseudoInv σ.mat * Vᴴ).mulVec (fun c => U' c i) by
        exact congrFun hvec r
      let u : Fin d → ℂ := fun c => U' c i
      have hev := hermitian_eigenvec_mulVec hσ'h i
      have hLHS : (matPseudoInv σ'.mat).mulVec u =
          ((if 0 < hσ'h.eigenvalues i then (hσ'h.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ) • u := by
        unfold matPseudoInv matRealFunc; rw [dif_pos hσ'h]
        change (U' * Matrix.diagonal (fun j : Fin d =>
          ((if 0 < hσ'h.eigenvalues j then (hσ'h.eigenvalues j)⁻¹ else 0 : ℝ) : ℂ)) * U'ᴴ).mulVec u = _
        have h1 : U'ᴴ.mulVec u = Pi.single i 1 := by
          ext j
          have h := congrFun (congrFun (hermitian_eigenvector_unitary_left hσ'h) j) i
          simp only [Matrix.mul_apply, Matrix.one_apply] at h
          simp only [Matrix.mulVec, dotProduct, u, Pi.single_apply]
          by_cases hji : j = i
          · subst hji; rw [if_pos rfl] at h; rw [if_pos rfl]; exact h
          · rw [if_neg hji] at h; rw [if_neg hji]; exact h
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
        have h2 : (Matrix.diagonal (fun j : Fin d =>
            ((if 0 < hσ'h.eigenvalues j then (hσ'h.eigenvalues j)⁻¹ else 0 : ℝ) : ℂ))).mulVec (Pi.single i 1) =
            ((if 0 < hσ'h.eigenvalues i then (hσ'h.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ) • Pi.single i 1 := by
          ext j; simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        have h3 : U'.mulVec (Pi.single i 1) = u := by
          ext c
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rfl
        rw [h2, Matrix.mulVec_smul, h3]
      change (matPseudoInv σ'.mat).mulVec u = (V * matPseudoInv σ.mat * Vᴴ).mulVec u
      rw [hLHS]
      by_cases hpos : 0 < hσ'h.eigenvalues i
      · simp only [hpos, ↓reduceIte]
        have hPu : P.mulVec u = u := by
          have h1 : P.mulVec (σ'.mat.mulVec u) = σ'.mat.mulVec u := by
            rw [Matrix.mulVec_mulVec, hPσ']
          rw [hev.1, Matrix.mulVec_smul] at h1
          have hne : (hσ'h.eigenvalues i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
          exact smul_right_injective _ hne h1
        have hinv_act : (V * matPseudoInv σ.mat * Vᴴ).mulVec (σ'.mat.mulVec u) = u := by
          rw [Matrix.mulVec_mulVec, hσ]
          have hprod : (V * matPseudoInv σ.mat * Vᴴ) * (V * σ.mat * Vᴴ) = P := by
            dsimp [P]
            calc V * matPseudoInv σ.mat * Vᴴ * (V * σ.mat * Vᴴ)
                = V * matPseudoInv σ.mat * (Vᴴ * V) * σ.mat * Vᴴ := by simp [Matrix.mul_assoc]
              _ = V * (matPseudoInv σ.mat * σ.mat) * Vᴴ := by rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]
              _ = V * Vᴴ := by rw [hσinvσ, Matrix.mul_one]
          rw [hprod, hPu]
        rw [hev.1, Matrix.mulVec_smul] at hinv_act
        have h2 := congrArg (((hσ'h.eigenvalues i)⁻¹ : ℂ) • ·) hinv_act
        rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
          Complex.ofReal_one, one_smul] at h2
        exact h2.symm
      · simp only [hpos, ↓reduceIte, Complex.ofReal_zero, zero_smul]
        have hlam0 : hσ'h.eigenvalues i = 0 :=
          le_antisymm (not_lt.mp hpos) (σ'.posSemidef.eigenvalues_nonneg i)
        have hσ'u : σ'.mat.mulVec u = 0 := by rw [hev.1, hlam0]; simp
        -- Show Vᴴ u = 0 because σ_pd is PosDef and (Vᴴ u)ᴴ σ (Vᴴ u) = uᴴ σ' u = 0
        have hVu : Vᴴ.mulVec u = 0 := by
          by_contra hne
          have hpos_val := (Matrix.posDef_iff_dotProduct_mulVec.mp hσ_pd).2 hne
          have heq : star (Vᴴ.mulVec u) ⬝ᵥ σ.mat.mulVec (Vᴴ.mulVec u) = 0 := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec, Matrix.conjTranspose_conjTranspose, ← hσ, hσ'u, dotProduct_zero]
          rw [heq] at hpos_val
          exact lt_irrefl _ hpos_val
        rw [← Matrix.mulVec_mulVec, hVu, Matrix.mulVec_zero]
    calc matPseudoInv σ'.mat = matPseudoInv σ'.mat * (U' * U'ᴴ) := by rw [hU'R, Matrix.mul_one]
      _ = (matPseudoInv σ'.mat * U') * U'ᴴ := by rw [Matrix.mul_assoc]
      _ = ((V * matPseudoInv σ.mat * Vᴴ) * U') * U'ᴴ := by rw [hmul_eq]
      _ = (V * matPseudoInv σ.mat * Vᴴ) * (U' * U'ᴴ) := by rw [Matrix.mul_assoc]
      _ = V * matPseudoInv σ.mat * Vᴴ := by rw [hU'R, Matrix.mul_one]
  unfold petzChiSq
  rw [hpinv, hρ, hσ]
  have hsub : V * ρ.mat * Vᴴ - V * σ.mat * Vᴴ = V * (ρ.mat - σ.mat) * Vᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have hmul : (V * (ρ.mat - σ.mat) * Vᴴ) * (V * matPseudoInv σ.mat * Vᴴ) * (V * (ρ.mat - σ.mat) * Vᴴ) =
      V * ((ρ.mat - σ.mat) * matPseudoInv σ.mat * (ρ.mat - σ.mat)) * Vᴴ := by
    calc (V * (ρ.mat - σ.mat) * Vᴴ) * (V * matPseudoInv σ.mat * Vᴴ) * (V * (ρ.mat - σ.mat) * Vᴴ)
        = V * (ρ.mat - σ.mat) * (Vᴴ * V) * matPseudoInv σ.mat * (Vᴴ * V) * (ρ.mat - σ.mat) * Vᴴ := by
          simp [Matrix.mul_assoc]
      _ = V * ((ρ.mat - σ.mat) * matPseudoInv σ.mat * (ρ.mat - σ.mat)) * Vᴴ := by
          rw [hV, Matrix.mul_one, Matrix.mul_one]; simp [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

set_option maxHeartbeats 600000 in
/-- **Theorem 3 (pointwise upper bound):** Under pure `ε`-local differential privacy,
    for every pair of states `ρ, σ` with `SuppIncluded ρ σ`,
    `C(T ρ, T σ) ≤ gCurve (tanh^2(ε/2)) (C(ρ, σ))`. -/
theorem petzChiSq_contraction_purePrivate {d₁ d₂ : ℕ}
    (T : QuantumChannel d₁ d₂) {ε : ℝ} (hT : IsPurePrivate T ε)
    (ρ σ : DensityMatrix d₁) (hsupp : SuppIncluded ρ.mat σ.mat) :
    petzChiSq (applyDensity T ρ) (applyDensity T σ) ≤
      gCurve ((Real.tanh (ε / 2)) ^ 2) (petzChiSq ρ σ) := by
  have hd₁ : 0 < d₁ := by
    by_contra h0
    have hd0 : d₁ = 0 := by omega
    subst hd0
    have := ρ.trace_one; simp at this
  -- Handle ε = 0 separately: T is constant, so C(T ρ, T σ) = 0 = g_0(C(ρ, σ))
  by_cases hε0 : ε = 0
  · subst hε0
    have hconst : T.applyMat ρ.mat = T.applyMat σ.mat := by
      have h1 := hT.2 ρ σ
      rw [Real.exp_zero, Complex.ofReal_one, one_smul] at h1
      -- Both T σ - T ρ ≥ 0 and T ρ - T σ ≥ 0 → T ρ = T σ
      have hsub0 : T.applyMat σ.mat - T.applyMat ρ.mat = 0 := by
        have htr : (T.applyMat σ.mat - T.applyMat ρ.mat).trace = 0 := by
          rw [Matrix.trace_sub, applyMat_trace, applyMat_trace, σ.trace_one, ρ.trace_one, sub_self]
        rw [hermitian_spectral_eq h1.isHermitian]
        have hev0 : ∀ i, h1.isHermitian.eigenvalues i = 0 := by
          have hsum := h1.isHermitian.trace_eq_sum_eigenvalues
          rw [htr] at hsum
          have hre := congrArg Complex.re hsum
          rw [Complex.zero_re, Complex.re_sum] at hre
          intro i
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by simpa using h1.eigenvalues_nonneg j)).mp
            hre.symm i (Finset.mem_univ i)
        have hdiag : Matrix.diagonal (fun i => (h1.isHermitian.eigenvalues i : ℂ)) = 0 := by
          ext i j; by_cases hij : i = j <;> simp [hij, hev0]
        rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
      exact (sub_eq_zero.mp hsub0).symm
    have hC0 : petzChiSq (applyDensity T ρ) (applyDensity T σ) = 0 := by
      unfold petzChiSq
      change ((T.applyMat ρ.mat - T.applyMat σ.mat) * _ * _).trace.re = 0
      rw [hconst, sub_self, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    rw [hC0]
    have hnn : 0 ≤ petzChiSq ρ σ := by
      -- Since matPseudoInv σ is PSD, (ρ - σ) σ⁺ (ρ - σ) is PSD
      have hpinv_psd : (matPseudoInv σ.mat).PosSemidef := by
        unfold matPseudoInv matRealFunc; rw [dif_pos σ.posSemidef.isHermitian]
        exact (diagonal_real_posSemidef _ (fun i => by dsimp only; split_ifs with h <;> [exact (inv_pos.mpr h).le; exact le_rfl])).mul_mul_conjTranspose_same _
      have hAB_h : (ρ.mat - σ.mat).IsHermitian := by
        dsimp [Matrix.IsHermitian]; rw [Matrix.conjTranspose_sub, ρ.posSemidef.isHermitian.eq, σ.posSemidef.isHermitian.eq]
      have hprod_psd : ((ρ.mat - σ.mat) * matPseudoInv σ.mat * (ρ.mat - σ.mat)).PosSemidef := by
        rw [show (ρ.mat - σ.mat) * matPseudoInv σ.mat * (ρ.mat - σ.mat) =
            (ρ.mat - σ.mat) * matPseudoInv σ.mat * (ρ.mat - σ.mat)ᴴ by rw [hAB_h.eq]]
        exact hpinv_psd.mul_mul_conjTranspose_same _
      unfold petzChiSq
      rw [hprod_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hprod_psd.eigenvalues_nonneg i
    simp [gCurve]
  have hε_pos : 0 < ε := lt_of_le_of_ne hT.1 (Ne.symm hε0)
  -- Restrict output to common support via restrict_to_output_support
  obtain ⟨k_out, Vout, TS, hVout, hTS_apply, hVout_eq, hTS_pd, _⟩ :=
    restrict_to_output_support hd₁ T (isPurePrivate_imp_projDiameter hT)
  have hTS_priv : IsPurePrivate TS ε := by
    refine ⟨hT.1, fun ω₁ ω₂ => ?_⟩
    rw [hTS_apply, hTS_apply]
    have h := (hT.2 ω₁ ω₂).conjTranspose_mul_mul_same Vout
    simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] using h
  have hCout_eq : petzChiSq (applyDensity T ρ) (applyDensity T σ) =
      petzChiSq (applyDensity TS ρ) (applyDensity TS σ) :=
    petzChiSq_isometry_conj Vout hVout (applyDensity TS ρ) (applyDensity TS σ) (hTS_pd σ)
      (applyDensity T ρ) (applyDensity T σ) (hVout_eq ρ).symm (hVout_eq σ).symm
  rw [hCout_eq]
  -- Step 1: Restrict input to supp(σ) via exists_support_isometry
  obtain ⟨m, Vin, hVin, hσS_pd, hVin_σ, hVin_all⟩ := exists_support_isometry σ.posSemidef
  have hVin_ρ : Vin * (Vinᴴ * ρ.mat * Vin) * Vinᴴ = ρ.mat := hVin_all ρ.mat ρ.posSemidef hsupp
  let ρS : DensityMatrix m :=
    ⟨Vinᴴ * ρ.mat * Vin, ρ.posSemidef.conjTranspose_mul_mul_same Vin, by
      calc (Vinᴴ * ρ.mat * Vin).trace = (Vin * (Vinᴴ * ρ.mat * Vin) * Vinᴴ).trace := by
            symm; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVin, Matrix.one_mul]
        _ = ρ.mat.trace := by rw [hVin_ρ]
        _ = 1 := ρ.trace_one⟩
  let σS : DensityMatrix m :=
    ⟨Vinᴴ * σ.mat * Vin, σ.posSemidef.conjTranspose_mul_mul_same Vin, by
      calc (Vinᴴ * σ.mat * Vin).trace = (Vin * (Vinᴴ * σ.mat * Vin) * Vinᴴ).trace := by
            symm; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVin, Matrix.one_mul]
        _ = σ.mat.trace := by rw [hVin_σ]
        _ = 1 := σ.trace_one⟩
  have hCin_eq : petzChiSq ρ σ = petzChiSq ρS σS :=
    petzChiSq_isometry_conj Vin hVin ρS σS hσS_pd ρ σ hVin_ρ.symm hVin_σ.symm
  rw [hCin_eq]
  -- Step 2: Diagonalize M = σS^{-1/2} ρS σS^{-1/2}
  have hσSh := hσS_pd.isHermitian
  let Uσ : Matrix (Fin m) (Fin m) ℂ := hσSh.eigenvectorUnitary
  let sqrtσ : Matrix (Fin m) (Fin m) ℂ :=
    Uσ * Matrix.diagonal (fun i => (Real.sqrt (hσSh.eigenvalues i) : ℂ)) * Uσᴴ
  let invSqrtσ : Matrix (Fin m) (Fin m) ℂ :=
    Uσ * Matrix.diagonal (fun i => (((Real.sqrt (hσSh.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uσᴴ
  have hUσL := hermitian_eigenvector_unitary_left hσSh
  have hUσR := hermitian_eigenvector_unitary_right hσSh
  have hsqrtσ_h : sqrtσ.IsHermitian := by
    change (Uσ * Matrix.diagonal (fun i => (Real.sqrt (hσSh.eigenvalues i) : ℂ)) * Uσᴴ)ᴴ =
      Uσ * Matrix.diagonal (fun i => (Real.sqrt (hσSh.eigenvalues i) : ℂ)) * Uσᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
    have hdiag : Matrix.diagonal (star fun i : Fin m => (Real.sqrt (hσSh.eigenvalues i) : ℂ)) =
        Matrix.diagonal (fun i : Fin m => (Real.sqrt (hσSh.eigenvalues i) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
  have hinvσ_h : invSqrtσ.IsHermitian := by
    change (Uσ * Matrix.diagonal (fun i => (((Real.sqrt (hσSh.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uσᴴ)ᴴ =
      Uσ * Matrix.diagonal (fun i => (((Real.sqrt (hσSh.eigenvalues i))⁻¹ : ℝ) : ℂ)) * Uσᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc]
    have hdiag : Matrix.diagonal (star fun i : Fin m => (((Real.sqrt (hσSh.eigenvalues i))⁻¹ : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Fin m => (((Real.sqrt (hσSh.eigenvalues i))⁻¹ : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
  have hsqrt_inv : sqrtσ * invSqrtσ = 1 := by
    dsimp [sqrtσ, invSqrtσ]
    rw [unitary_conj_mul hUσL, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i : Fin m =>
        (Real.sqrt (hσSh.eigenvalues i) : ℂ) * (((Real.sqrt (hσSh.eigenvalues i))⁻¹ : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hp : Real.sqrt (hσSh.eigenvalues i) ≠ 0 :=
          (Real.sqrt_pos.mpr (hσS_pd.eigenvalues_pos i)).ne'
        simp [Complex.ofReal_ne_zero.mpr hp]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hUσR]
  have hinv_sqrt : invSqrtσ * sqrtσ = 1 := by
    have := congrArg Matrix.conjTranspose hsqrt_inv
    rw [Matrix.conjTranspose_mul, hinvσ_h.eq, hsqrtσ_h.eq, Matrix.conjTranspose_one] at this
    exact this
  have hsqrt_sq : sqrtσ * sqrtσ = σS.mat := by
    dsimp [sqrtσ]
    rw [unitary_conj_mul hUσL, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i : Fin m =>
        (Real.sqrt (hσSh.eigenvalues i) : ℂ) * (Real.sqrt (hσSh.eigenvalues i) : ℂ)) =
        Matrix.diagonal (fun i => (hσSh.eigenvalues i : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hσS_pd.eigenvalues_pos i).le]
      · simp [hij]
    rw [hdiag]; exact (hermitian_spectral_eq hσSh).symm
  have hinv_sq : invSqrtσ * invSqrtσ = matPseudoInv σS.mat := by
    dsimp [invSqrtσ, matPseudoInv, matRealFunc]
    rw [dif_pos hσSh, unitary_conj_mul hUσL, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i : Fin m =>
        (((Real.sqrt (hσSh.eigenvalues i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (hσSh.eigenvalues i))⁻¹ : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Fin m => ((if 0 < hσSh.eigenvalues i then (hσSh.eigenvalues i)⁻¹ else 0 : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hp := hσS_pd.eigenvalues_pos i
        simp [hp, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hp.le]
      · simp [hij]
    rw [hdiag]
  let M : Matrix (Fin m) (Fin m) ℂ := invSqrtσ * ρS.mat * invSqrtσ
  have hM_psd : M.PosSemidef := by
    rw [show M = invSqrtσ * ρS.mat * invSqrtσᴴ by rw [hinvσ_h.eq]]
    exact ρS.posSemidef.mul_mul_conjTranspose_same invSqrtσ
  have hMh := hM_psd.isHermitian
  let UM : Matrix (Fin m) (Fin m) ℂ := hMh.eigenvectorUnitary
  let v : Fin m → Fin m → ℂ := fun i r => UM r i
  let lam : Fin m → ℝ := fun i => hMh.eigenvalues i
  let q : Fin m → ℝ := fun i => (star (v i) ⬝ᵥ σS.mat.mulVec (v i)).re
  let p : Fin m → ℝ := fun i => q i * lam i
  have hq_pos : ∀ i, 0 < q i := by
    intro i
    have hev := hermitian_eigenvec_mulVec hMh i
    have hne : v i ≠ 0 := by
      intro h0; have h2 : vecNormSq (v i) = 1 := hev.2; rw [h0] at h2; simp [vecNormSq] at h2
    exact (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hσS_pd).2 hne)).1
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => hM_psd.eigenvalues_nonneg i
  have hq_eq_tr : ∀ i, (vecOuter (v i) (v i) * σS.mat).trace = (q i : ℂ) := by
    intro i
    have htr : (vecOuter (v i) (v i) * σS.mat).trace = star (v i) ⬝ᵥ σS.mat.mulVec (v i) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecOuter, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rw [htr]
    have him := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp σS.posSemidef).2 (v i))).2
    exact Complex.ext rfl (by simp [him.symm])
  have hPv_sum : ∑ i : Fin m, vecOuter (v i) (v i) = 1 := by
    have hUR := hermitian_eigenvector_unitary_right hMh
    ext r c
    have h := congrFun (congrFun hUR r) c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    simpa only [v, vecOuter, Matrix.sum_apply, Matrix.of_apply] using h
  have hPv_lam_sum : ∑ i : Fin m, (lam i : ℂ) • vecOuter (v i) (v i) = M := by
    rw [hermitian_spectral_eq hMh]
    ext r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecOuter, Matrix.of_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, v, lam]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Construct preparation states τ_i in d₁: τ_i = Vin * (sqrtσ * |v_i⟩⟨v_i| * sqrtσ / q_i) * Vinᴴ
  let τ : Fin m → DensityMatrix d₁ := fun i =>
    { mat := (((q i)⁻¹ : ℝ) : ℂ) • (Vin * (sqrtσ * vecOuter (v i) (v i) * sqrtσ) * Vinᴴ)
      posSemidef := by
        have h1 : (sqrtσ * vecOuter (v i) (v i) * sqrtσ).PosSemidef := by
          rw [show sqrtσ * vecOuter (v i) (v i) * sqrtσ =
              sqrtσ * vecOuter (v i) (v i) * sqrtσᴴ by rw [hsqrtσ_h.eq]]
          exact (vecOuter_posSemidef (v i)).mul_mul_conjTranspose_same sqrtσ
        exact (h1.mul_mul_conjTranspose_same Vin).smul (Complex.zero_le_real.mpr (inv_pos.mpr (hq_pos i)).le)
      trace_one := by
        rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVin,
          Matrix.one_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hsqrt_sq,
          Matrix.trace_mul_comm, hq_eq_tr i, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (hq_pos i).ne', Complex.ofReal_one] }
  have hq_sum : ∑ i, q i = 1 := by
    have h1 : ∑ i, (q i : ℂ) = 1 := by
      simp_rw [← hq_eq_tr]
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, hPv_sum, Matrix.one_mul, σS.trace_one]
    exact_mod_cast congrArg Complex.re h1
  have hp_sum : ∑ i, q i * lam i = 1 := by
    have h1 : ∑ i, ((q i * lam i : ℝ) : ℂ) = 1 := by
      have hterm : ∀ i, ((q i * lam i : ℝ) : ℂ) = ((lam i : ℂ) • vecOuter (v i) (v i) * σS.mat).trace := by
        intro i
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hq_eq_tr i]; push_cast; ring
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Matrix.sum_mul, hPv_lam_sum]
      calc (M * σS.mat).trace = (invSqrtσ * ρS.mat * invSqrtσ * (sqrtσ * sqrtσ)).trace := by rw [hsqrt_sq]
        _ = (invSqrtσ * ρS.mat * (invSqrtσ * sqrtσ) * sqrtσ).trace := by simp [Matrix.mul_assoc]
        _ = (invSqrtσ * ρS.mat * sqrtσ).trace := by rw [hinv_sqrt, Matrix.mul_one]
        _ = (sqrtσ * (invSqrtσ * ρS.mat)).trace := Matrix.trace_mul_comm _ _
        _ = ((sqrtσ * invSqrtσ) * ρS.mat).trace := by rw [← Matrix.mul_assoc]
        _ = ρS.mat.trace := by rw [hsqrt_inv, Matrix.one_mul]
        _ = 1 := ρS.trace_one
    exact_mod_cast congrArg Complex.re h1
  have hσ_decomp : σ.mat = ∑ i, (q i : ℂ) • (τ i).mat := by
    have h1 : ∑ i, (q i : ℂ) • (τ i).mat = Vin * (sqrtσ * (∑ i, vecOuter (v i) (v i)) * sqrtσ) * Vinᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [τ]
      rw [smul_smul, mul_inv_cancel₀ (hq_pos i).ne', one_smul]
    rw [h1, hPv_sum, Matrix.mul_one, hsqrt_sq, hVin_σ]
  have hρ_decomp : ρ.mat = ∑ i, (p i : ℂ) • (τ i).mat := by
    have h1 : ∑ i, (p i : ℂ) • (τ i).mat =
        Vin * (sqrtσ * (∑ i, (lam i : ℂ) • vecOuter (v i) (v i)) * sqrtσ) * Vinᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [τ, p]
      rw [smul_smul, mul_right_comm, mul_inv_cancel₀ (hq_pos i).ne', one_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, hPv_lam_sum]
    have hM_rec : sqrtσ * M * sqrtσ = ρS.mat := by
      dsimp [M]
      calc sqrtσ * (invSqrtσ * ρS.mat * invSqrtσ) * sqrtσ
          = (sqrtσ * invSqrtσ) * ρS.mat * (invSqrtσ * sqrtσ) := by simp [Matrix.mul_assoc]
        _ = ρS.mat := by rw [hsqrt_inv, hinv_sqrt, Matrix.one_mul, Matrix.mul_one]
    rw [hM_rec, hVin_ρ]
  have hC_formula : petzChiSq ρS σS = ∑ i, q i * (lam i - 1) ^ 2 := by
    have h1 : ((ρS.mat - σS.mat) * matPseudoInv σS.mat * (ρS.mat - σS.mat)).trace =
        ((M - 1) * σS.mat * (M - 1)).trace := by
      have hM_rec : ρS.mat - σS.mat = sqrtσ * (M - 1) * sqrtσ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hsqrt_sq]
        have : sqrtσ * M * sqrtσ = ρS.mat := by
          dsimp [M]
          calc sqrtσ * (invSqrtσ * ρS.mat * invSqrtσ) * sqrtσ
              = (sqrtσ * invSqrtσ) * ρS.mat * (invSqrtσ * sqrtσ) := by simp [Matrix.mul_assoc]
            _ = ρS.mat := by rw [hsqrt_inv, hinv_sqrt, Matrix.one_mul, Matrix.mul_one]
        rw [this]
      rw [hM_rec, ← hinv_sq]
      calc (sqrtσ * (M - 1) * sqrtσ * (invSqrtσ * invSqrtσ) * (sqrtσ * (M - 1) * sqrtσ)).trace
          = (sqrtσ * (M - 1) * (sqrtσ * invSqrtσ) * (invSqrtσ * sqrtσ) * (M - 1) * sqrtσ).trace := by
            simp [Matrix.mul_assoc]
        _ = (sqrtσ * (M - 1) * (M - 1) * sqrtσ).trace := by rw [hsqrt_inv, hinv_sqrt]; simp [Matrix.mul_assoc]
        _ = (sqrtσ * (sqrtσ * (M - 1) * (M - 1))).trace := Matrix.trace_mul_comm _ _
        _ = ((sqrtσ * sqrtσ) * (M - 1) * (M - 1)).trace := by simp [Matrix.mul_assoc]
        _ = (σS.mat * (M - 1) * (M - 1)).trace := by rw [hsqrt_sq]
        _ = ((M - 1) * (σS.mat * (M - 1))).trace := Matrix.trace_mul_comm _ _
        _ = ((M - 1) * σS.mat * (M - 1)).trace := by rw [← Matrix.mul_assoc]
    have hM1_sq : (M - 1) * (M - 1) = ∑ i, (((lam i - 1) ^ 2 : ℝ) : ℂ) • vecOuter (v i) (v i) := by
      rw [hermitian_spectral_eq hMh]
      have h1_eq : (1 : Matrix (Fin m) (Fin m) ℂ) = UM * Matrix.diagonal (fun _ => (1 : ℂ)) * UMᴴ := by
        have hdiag1 : Matrix.diagonal (fun _ : Fin m => (1 : ℂ)) = 1 := by
          ext r c; by_cases h : r = c
          · subst h; simp
          · simp [h]
        rw [hdiag1, Matrix.mul_one, hermitian_eigenvector_unitary_right hMh]
      rw [h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hDsub : Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) -
          Matrix.diagonal (fun _ => (1 : ℂ)) =
          Matrix.diagonal (fun i => ((lam i - 1 : ℝ) : ℂ)) := by
        ext r c; by_cases h : r = c <;> simp [h, lam]
      rw [hDsub, unitary_conj_mul (hermitian_eigenvector_unitary_left hMh), Matrix.diagonal_mul_diagonal]
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecOuter, Matrix.of_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, v]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    unfold petzChiSq
    rw [h1, Matrix.trace_mul_comm ((M - 1) * σS.mat) (M - 1), ← Matrix.mul_assoc, hM1_sq,
      Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hq_eq_tr i, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]
  -- Step 3: Polytope 2-support decomposition of q
  obtain ⟨K, w, Q, hw_pos, hw_sum, hQ_nn, hQ_sum, hQ_lsum, hQ_card, hq_eq⟩ :=
    polytope_two_support_decomp q lam (fun i => (hq_pos i).le) hq_sum hp_sum
  -- Define output states Aj, Bj for each j : Fin K
  let Aj : Fin K → DensityMatrix k_out := fun j =>
    applyDensity TS
      { mat := ∑ i, ((Q j i * lam i : ℝ) : ℂ) • (τ i).mat
        posSemidef := by
          have hsum : ∀ s : Finset (Fin m),
              (∑ i ∈ s, ((Q j i * lam i : ℝ) : ℂ) • (τ i).mat).PosSemidef := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using Matrix.PosSemidef.zero
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha]
              exact ((τ a).posSemidef.smul (Complex.zero_le_real.mpr (mul_nonneg (hQ_nn j a) (hlam_nn a)))).add ih
          exact hsum Finset.univ
        trace_one := by
          rw [Matrix.trace_sum]
          simp_rw [Matrix.trace_smul, (τ _).trace_one, smul_eq_mul, mul_one, ← Complex.ofReal_sum,
            hQ_lsum j, Complex.ofReal_one] }
  let Bj : Fin K → DensityMatrix k_out := fun j =>
    applyDensity TS
      { mat := ∑ i, (Q j i : ℂ) • (τ i).mat
        posSemidef := by
          have hsum : ∀ s : Finset (Fin m),
              (∑ i ∈ s, (Q j i : ℂ) • (τ i).mat).PosSemidef := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using Matrix.PosSemidef.zero
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha]
              exact ((τ a).posSemidef.smul (Complex.zero_le_real.mpr (hQ_nn j a))).add ih
          exact hsum Finset.univ
        trace_one := by
          rw [Matrix.trace_sum]
          simp_rw [Matrix.trace_smul, (τ _).trace_one, smul_eq_mul, mul_one, ← Complex.ofReal_sum,
            hQ_sum j, Complex.ofReal_one] }
  have hA_mix : (applyDensity TS ρ).mat = ∑ j, (w j : ℂ) • (Aj j).mat := by
    change TS.applyMat ρ.mat = ∑ j, (w j : ℂ) • TS.applyMat (∑ i, ((Q j i * lam i : ℝ) : ℂ) • (τ i).mat)
    rw [hρ_decomp, applyMat_sum]
    simp_rw [applyMat_sum, applyMat_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    dsimp [p]
    rw [hq_eq i, Finset.sum_mul, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hB_mix : (applyDensity TS σ).mat = ∑ j, (w j : ℂ) • (Bj j).mat := by
    change TS.applyMat σ.mat = ∑ j, (w j : ℂ) • TS.applyMat (∑ i, (Q j i : ℂ) • (τ i).mat)
    rw [hσ_decomp, applyMat_sum]
    simp_rw [applyMat_sum, applyMat_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [smul_smul, ← Finset.sum_smul]
    congr 1
    rw [hq_eq i, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  -- Step 4: Bound each 2-supported term j by g_r(x_j) via private-pair comparison
  let xj : Fin K → ℝ := fun j => ∑ i, Q j i * (lam i - 1) ^ 2
  have hxj_nn : ∀ j, 0 ≤ xj j := fun j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hQ_nn j i) (sq_nonneg _)
  have hxj_avg : ∑ j, w j * xj j = petzChiSq ρS σS := by
    rw [hC_formula]
    simp_rw [xj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← hq_eq i]
  set r := (Real.tanh (ε / 2)) ^ 2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := by
    have ha0 := tanh_nonneg_of_nonneg (by linarith [hT.1] : 0 ≤ ε / 2)
    have ha1 := Real.tanh_lt_one (ε / 2)
    nlinarith
  have hterm_le : ∀ j : Fin K, petzChiSq (Aj j) (Bj j) ≤ gCurve r (xj j) := by
    intro j
    let Sj := Finset.univ.filter fun i => 0 < Q j i
    have hSj_ne : Sj.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∀ i, Q j i = 0 := fun i => by
        by_contra hne
        have hp : 0 < Q j i := lt_of_le_of_ne (hQ_nn j i) (Ne.symm hne)
        have : i ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
        rw [hempty] at this; exact Finset.notMem_empty i this
      have := hQ_sum j; simp [h0] at this
    by_cases hcard1 : Sj.card ≤ 1
    · -- Singleton support: Q j i = 1 for a single i0, so lam i0 = 1, Aj = Bj, C = 0
      obtain ⟨i0, hi0⟩ := hSj_ne
      have hSj_eq : Sj = {i0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi0, fun x hx => by
          by_contra hne
          have h2 : ({i0, x} : Finset (Fin m)) ⊆ Sj := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption
          have := Finset.card_le_card h2
          rw [Finset.card_pair (Ne.symm hne)] at this
          omega⟩
      have hQ0 : ∀ i, i ≠ i0 → Q j i = 0 := fun i hi => by
        by_contra hne
        have hp : 0 < Q j i := lt_of_le_of_ne (hQ_nn j i) (Ne.symm hne)
        have hmem : i ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
        rw [hSj_eq, Finset.mem_singleton] at hmem
        exact hi hmem
      have hQi0 : Q j i0 = 1 := by
        have := hQ_sum j
        rw [Finset.sum_eq_single i0 (fun i _ hi => hQ0 i hi) (fun h => absurd (Finset.mem_univ _) h)] at this
        exact this
      have hlami0 : lam i0 = 1 := by
        have := hQ_lsum j
        rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [hQ0 i hi, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
          hQi0, one_mul] at this
        exact this
      have hAB_eq : (Aj j).mat = (Bj j).mat := by
        change TS.applyMat (∑ i, ((Q j i * lam i : ℝ) : ℂ) • (τ i).mat) =
          TS.applyMat (∑ i, (Q j i : ℂ) • (τ i).mat)
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = i0
        · subst hi; rw [hlami0, mul_one]
        · rw [hQ0 i hi]; simp
      have hC0 : petzChiSq (Aj j) (Bj j) = 0 := by
        unfold petzChiSq; rw [hAB_eq, sub_self, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
      rw [hC0]
      exact gCurve_nonneg hr0 hr1 (hxj_nn j)
    · -- Two-point support Sj = {i₁, i₂}
      have hcard2 : Sj.card = 2 := by have hle := hQ_card j; change Sj.card ≤ 2 at hle; omega
      obtain ⟨i₁, i₂, h12, hSj_eq⟩ := Finset.card_eq_two.mp hcard2
      have hQ0 : ∀ i, i ≠ i₁ → i ≠ i₂ → Q j i = 0 := fun i h1 h2 => by
        by_contra hne
        have hp : 0 < Q j i := lt_of_le_of_ne (hQ_nn j i) (Ne.symm hne)
        have hmem : i ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
        rw [hSj_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> contradiction
      have hq1_pos : 0 < Q j i₁ :=
        (Finset.mem_filter.mp (show i₁ ∈ Sj by rw [hSj_eq]; exact Finset.mem_insert_self i₁ {i₂})).2
      have hq2_pos : 0 < Q j i₂ :=
        (Finset.mem_filter.mp (show i₂ ∈ Sj by rw [hSj_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂))).2
      have hq12 : Q j i₁ + Q j i₂ = 1 := by
        have := hQ_sum j
        rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          exact hQ0 i hi.1 hi.2),
          Finset.sum_insert (Finset.notMem_singleton.mpr h12), Finset.sum_singleton] at this
        exact this
      have hp12 : Q j i₁ * lam i₁ + Q j i₂ * lam i₂ = 1 := by
        have := hQ_lsum j
        rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [hQ0 i hi.1 hi.2, zero_mul]),
          Finset.sum_insert (Finset.notMem_singleton.mpr h12), Finset.sum_singleton] at this
        exact this
      set q1 := Q j i₁
      set p1 := Q j i₁ * lam i₁
      have hq1_lt : q1 < 1 := by linarith
      have hp1_nn : 0 ≤ p1 := mul_nonneg hq1_pos.le (hlam_nn i₁)
      have hp1_le : p1 ≤ 1 := by nlinarith [mul_nonneg hq2_pos.le (hlam_nn i₂)]
      -- Private-pair comparison: let A1 = TS(τ i₁), A2 = TS(τ i₂), h = e^ε > 1
      let A1 := applyDensity TS (τ i₁)
      let A2 := applyDensity TS (τ i₂)
      set h := Real.exp ε
      have hh1 : 1 < h := Real.one_lt_exp_iff.mpr hε_pos
      have hh_sub : 0 < h - 1 := sub_pos.mpr hh1
      let ω1 : DensityMatrix k_out :=
        { mat := (((h - 1)⁻¹ : ℝ) : ℂ) • ((h : ℂ) • A1.mat - A2.mat)
          posSemidef := (hTS_priv.2 (τ i₂) (τ i₁)).smul (Complex.zero_le_real.mpr (inv_pos.mpr hh_sub).le)
          trace_one := by
            rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, A1.trace_one, A2.trace_one]
            simp only [smul_eq_mul, mul_one]
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
              inv_mul_cancel₀ hh_sub.ne', Complex.ofReal_one] }
      let ω2 : DensityMatrix k_out :=
        { mat := (((h - 1)⁻¹ : ℝ) : ℂ) • ((h : ℂ) • A2.mat - A1.mat)
          posSemidef := (hTS_priv.2 (τ i₁) (τ i₂)).smul (Complex.zero_le_real.mpr (inv_pos.mpr hh_sub).le)
          trace_one := by
            rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, A1.trace_one, A2.trace_one]
            simp only [smul_eq_mul, mul_one]
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
              inv_mul_cancel₀ hh_sub.ne', Complex.ofReal_one] }
      set a := Real.tanh (ε / 2)
      have hratio : (1 + a) / (1 - a) = h := by
        have := one_add_tanh_div_one_sub_tanh (ε / 2)
        simpa [a, h, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using this
      have ha1 : a < 1 := Real.tanh_lt_one (ε / 2)
      have h1a : 0 < 1 - a := sub_pos.mpr ha1
      have ha_pos : 0 < a := by
        have h1 : 1 < (1 + a) / (1 - a) := by rw [hratio]; exact hh1
        have h2 := (one_lt_div h1a).mp h1
        linarith
      have hh_sub_eq : h - 1 = 2 * a / (1 - a) := by
        rw [← hratio]; field_simp [h1a.ne']; ring
      have hc1_r : (1 + a) / 2 * (h - 1)⁻¹ * h - (1 - a) / 2 * (h - 1)⁻¹ = 1 := by
        rw [hh_sub_eq, ← hratio]; field_simp [ha_pos.ne', h1a.ne']; ring
      have hc2_r : (1 - a) / 2 * (h - 1)⁻¹ * h - (1 + a) / 2 * (h - 1)⁻¹ = 0 := by
        rw [hh_sub_eq, ← hratio]; field_simp [ha_pos.ne', h1a.ne']; ring
      have hA1_prep : A1.mat = (((1 + a) / 2 : ℝ) : ℂ) • ω1.mat + (((1 - a) / 2 : ℝ) : ℂ) • ω2.mat := by
        ext r c
        simp only [ω1, ω2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have h1c : (((1 + a) / 2 : ℝ) : ℂ) * ((((h - 1)⁻¹ : ℝ) : ℂ) * (h : ℂ)) -
            (((1 - a) / 2 : ℝ) : ℂ) * (((h - 1)⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
            ← mul_assoc, hc1_r, Complex.ofReal_one]
        have h2c : (((1 - a) / 2 : ℝ) : ℂ) * ((((h - 1)⁻¹ : ℝ) : ℂ) * (h : ℂ)) -
            (((1 + a) / 2 : ℝ) : ℂ) * (((h - 1)⁻¹ : ℝ) : ℂ) = 0 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
            ← mul_assoc, hc2_r, Complex.ofReal_zero]
        linear_combination -(A1.mat r c) * h1c - (A2.mat r c) * h2c
      have hA2_prep : A2.mat = (((1 - a) / 2 : ℝ) : ℂ) • ω1.mat + (((1 + a) / 2 : ℝ) : ℂ) • ω2.mat := by
        ext r c
        simp only [ω1, ω2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have h1c : (((1 + a) / 2 : ℝ) : ℂ) * ((((h - 1)⁻¹ : ℝ) : ℂ) * (h : ℂ)) -
            (((1 - a) / 2 : ℝ) : ℂ) * (((h - 1)⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
            ← mul_assoc, hc1_r, Complex.ofReal_one]
        have h2c : (((1 - a) / 2 : ℝ) : ℂ) * ((((h - 1)⁻¹ : ℝ) : ℂ) * (h : ℂ)) -
            (((1 + a) / 2 : ℝ) : ℂ) * (((h - 1)⁻¹ : ℝ) : ℂ) = 0 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
            ← mul_assoc, hc2_r, Complex.ofReal_zero]
        linear_combination -(A2.mat r c) * h1c - (A1.mat r c) * h2c
      -- Express Aj j and Bj j as preparations of ω1, ω2 with binary RR probabilities p', q'
      let p' := (1 - a) / 2 + a * p1
      let q' := (1 - a) / 2 + a * q1
      have hA1m : TS.applyMat (τ i₁).mat = A1.mat := rfl
      have hA2m : TS.applyMat (τ i₂).mat = A2.mat := rfl
      have hAj_prep : (Aj j).mat = ∑ k : Fin 2, (![p', 1 - p'] k : ℂ) • (![ω1, ω2] k).mat := by
        change TS.applyMat (∑ i, ((Q j i * lam i : ℝ) : ℂ) • (τ i).mat) = _
        have hp2_eq : Q j i₂ * lam i₂ = 1 - p1 := by linarith
        rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [hQ0 i hi.1 hi.2]; simp),
          Finset.sum_insert (Finset.notMem_singleton.mpr h12), Finset.sum_singleton,
          applyMat_add, applyMat_smul TS _ (τ i₁).mat, applyMat_smul TS _ (τ i₂).mat,
          hA1m, hA2m, hp2_eq, hA1_prep, hA2_prep, Fin.sum_univ_two]
        change (p1 : ℂ) • _ + _ = _
        ext r c
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        dsimp [p']; push_cast; ring
      have hBj_prep : (Bj j).mat = ∑ k : Fin 2, (![q', 1 - q'] k : ℂ) • (![ω1, ω2] k).mat := by
        change TS.applyMat (∑ i, (Q j i : ℂ) • (τ i).mat) = _
        have hq2_eq : Q j i₂ = 1 - q1 := by linarith
        rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [hQ0 i hi.1 hi.2]; simp),
          Finset.sum_insert (Finset.notMem_singleton.mpr h12), Finset.sum_singleton,
          applyMat_add, applyMat_smul TS _ (τ i₁).mat, applyMat_smul TS _ (τ i₂).mat,
          hA1m, hA2m, hq2_eq, hA1_prep, hA2_prep, Fin.sum_univ_two]
        change (q1 : ℂ) • _ + _ = _
        ext r c
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        dsimp [q']; push_cast; ring
      have hq'0 : 0 < q' := by
        have ha0 := tanh_nonneg_of_nonneg (by linarith [hT.1] : 0 ≤ ε / 2)
        dsimp [q']; nlinarith
      have hq'1 : q' < 1 := by
        have ha0 := tanh_nonneg_of_nonneg (by linarith [hT.1] : 0 ≤ ε / 2)
        dsimp [q']; nlinarith
      have hBj_pd : (Bj j).mat.PosDef := hTS_pd _
      have hprep := petzChiSq_preparation_le ![p', 1 - p'] ![q', 1 - q'] ![ω1, ω2]
        (fun k => by fin_cases k <;> simp [hq'0, sub_pos.mpr hq'1]) (Aj j) (Bj j) hBj_pd hAj_prep hBj_prep
      rw [Fin.sum_univ_two] at hprep
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hprep
      have hsum_simp : (p' - q') ^ 2 / q' + (1 - p' - (1 - q')) ^ 2 / (1 - q') =
          (p' - q') ^ 2 / (q' * (1 - q')) := by
        field_simp [hq'0.ne', (sub_pos.mpr hq'1).ne']; ring
      rw [hsum_simp] at hprep
      have hbin := binaryRR_classical_chiSq_le hT.1 hp1_nn hp1_le hq1_pos hq1_lt
      have hxj_eq : xj j = (p1 - q1) ^ 2 / (q1 * (1 - q1)) := by
        dsimp [xj]
        rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂}) (fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [hQ0 i hi.1 hi.2, zero_mul]),
          Finset.sum_insert (Finset.notMem_singleton.mpr h12), Finset.sum_singleton]
        have hq2_eq : Q j i₂ = 1 - q1 := by linarith
        have hl1 : lam i₁ = p1 / q1 := by dsimp [p1, q1]; rw [mul_div_cancel_left₀ _ hq1_pos.ne']
        have hl2 : lam i₂ = (1 - p1) / (1 - q1) := by
          have : Q j i₂ * lam i₂ = 1 - p1 := by linarith
          rw [hq2_eq] at this
          field_simp [(sub_pos.mpr hq1_lt).ne']
          linarith
        rw [hq2_eq, hl1, hl2]
        field_simp [hq1_pos.ne', (sub_pos.mpr hq1_lt).ne']
        ring
      rw [hxj_eq]
      exact le_trans hprep hbin
  -- Step 5: Joint convexity + Jensen's inequality on concave g_r
  have hjc := petzChiSq_joint_convex w (fun j => (hw_pos j).le)
    (applyDensity TS ρ) (applyDensity TS σ) Aj Bj (hTS_pd σ) (fun j => hTS_pd _) hA_mix hB_mix
  have hjensen := (gCurve_concaveOn hr0 hr1).le_map_sum (t := Finset.univ)
    (fun j _ => (hw_pos j).le) hw_sum (fun j _ => Set.mem_Ici.mpr (hxj_nn j))
  simp only [smul_eq_mul] at hjensen
  rw [hxj_avg] at hjensen
  calc petzChiSq (applyDensity TS ρ) (applyDensity TS σ)
      ≤ ∑ j, w j * petzChiSq (Aj j) (Bj j) := hjc
    _ ≤ ∑ j, w j * gCurve r (xj j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm_le j) (hw_pos j).le
    _ ≤ gCurve r (petzChiSq ρS σS) := hjensen

/-! ### 6. Tangency Equation and Universal Petz Order-Two Ratio (Theorem 3, Part 2) -/

/-- Transformed curve `H_r(t) = log(1 + g_r(e^t - 1))` for `t ≥ 0`. -/
def hLogCurve (r t : ℝ) : ℝ :=
  Real.log (1 + gCurve r (Real.exp t - 1))

/-- Derivative `H_r'(t)` for `t ≥ 0`. -/
def hLogCurveDeriv (r t : ℝ) : ℝ :=
  let x := Real.exp t - 1
  if t ≤ Real.log 2 then (r * Real.exp t) / (1 - r + r * Real.exp t)
  else (8 * r * x * ((1 - r) + (1 + r) * x)) /
    (((1 - r) + (1 + 3 * r) * x) * ((1 - r) * (1 + x) ^ 2 + 4 * r * x))

lemma hasDerivAt_hLogCurve {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ht : 0 ≤ t) :
    HasDerivAt (hLogCurve r) (hLogCurveDeriv r t) t := by
  set x := Real.exp t - 1
  have hx0 : 0 ≤ x := by dsimp [x]; linarith [Real.one_le_exp ht]
  have h1g : 0 < 1 + gCurve r x := by linarith [gCurve_nonneg hr0.le hr1 hx0]
  have hcomp : HasDerivAt (fun s => 1 + gCurve r (Real.exp s - 1))
      (gCurveDeriv r x * Real.exp t) t := by
    have h1 : HasDerivAt (fun s => Real.exp s - 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).sub_const 1
    have h2 : HasDerivAt (gCurve r) (gCurveDeriv r x) x := hasDerivAt_gCurve hr0.le hr1 hx0
    exact (h2.comp t h1).const_add 1
  have hlog := hcomp.log h1g.ne'
  change HasDerivAt (fun s => Real.log (1 + gCurve r (Real.exp s - 1))) _ t
  convert hlog using 1
  unfold hLogCurveDeriv
  have h1x : 1 + x = Real.exp t := by dsimp [x]; ring
  have hiff : t ≤ Real.log 2 ↔ x ≤ 1 := by
    constructor
    · intro h; linarith [Real.exp_le_exp.mpr h, Real.exp_log two_pos]
    · intro h
      have hle : Real.exp t ≤ Real.exp (Real.log 2) := by rw [Real.exp_log two_pos]; linarith
      exact Real.exp_le_exp.mp hle
  split_ifs with htl
  · have hx1 : x ≤ 1 := hiff.mp htl
    rw [show Real.exp t - 1 = x from rfl]
    simp only [gCurve, gCurveDeriv, hx1, ↓reduceIte]
    rw [← h1x]; ring_nf
  · have hx1 : ¬ x ≤ 1 := fun h => htl (hiff.mpr h)
    rw [show Real.exp t - 1 = x from rfl]
    simp only [gCurve, gCurveDeriv, hx1, ↓reduceIte]
    have hD_pos : 0 < (1 - r) * (1 + x) ^ 2 + 4 * r * x := gCurve_denom_pos hr0.le hr1 hx0
    have hF_pos : 0 < (1 - r) + (1 + 3 * r) * x := by nlinarith
    have h1g_eq : 1 + 4 * r * x ^ 2 / ((1 - r) * (1 + x) ^ 2 + 4 * r * x) =
        (1 + x) * ((1 - r) + (1 + 3 * r) * x) / ((1 - r) * (1 + x) ^ 2 + 4 * r * x) := by
      field_simp [hD_pos.ne']; ring
    rw [h1g_eq, ← h1x]
    field_simp [hD_pos.ne', hF_pos.ne', (by linarith : 1 + x ≠ 0)]

/-- For `0 < r < 1`, `H_r'` is strictly decreasing on `[log 2, ∞)`. -/
lemma hLogCurveDeriv_strictAntiOn {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictAntiOn (hLogCurveDeriv r) (Set.Ici (Real.log 2)) := by
  -- Express H_r'(t) for t ≥ log 2 (x = e^t - 1 ≥ 1) as 8 r * F1(x) * F2(x)
  -- where F1(x) = ((1-r) + (1+r)x) / ((1-r) + (1+3r)x) and F2(x) = x / ((1-r)(1+x)^2 + 4 r x).
  have hformula : ∀ t : ℝ, Real.log 2 ≤ t →
      hLogCurveDeriv r t =
        8 * r * (((1 - r) + (1 + r) * (Real.exp t - 1)) / ((1 - r) + (1 + 3 * r) * (Real.exp t - 1))) *
        ((Real.exp t - 1) / ((1 - r) * (Real.exp t) ^ 2 + 4 * r * (Real.exp t - 1))) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp only [hLogCurveDeriv, le_rfl, ↓reduceIte, Real.exp_log two_pos]
      have h1 : (1 - r) + (1 + 3 * r) * (2 - 1) = 2 * (1 + r) := by ring
      have h2 : (1 - r) * (2 : ℝ) ^ 2 + 4 * r * (2 - 1) = 4 := by ring
      rw [h1, h2]
      field_simp [(by linarith : 1 + r ≠ 0)]
      ring
    · simp only [hLogCurveDeriv, not_le.mpr hlt, ↓reduceIte]
      have h1x : 1 + (Real.exp t - 1) = Real.exp t := by ring
      rw [h1x]
      have hpos1 : 0 < 1 - r + (1 + 3 * r) * (Real.exp t - 1) := by
        have := Real.exp_lt_exp.mpr hlt; rw [Real.exp_log two_pos] at this; nlinarith
      have hpos2 : 0 < (1 - r) * (Real.exp t) ^ 2 + 4 * r * (Real.exp t - 1) := by
        have := Real.exp_lt_exp.mpr hlt; rw [Real.exp_log two_pos] at this; nlinarith
      field_simp [hpos1.ne', hpos2.ne']
  intro t₁ ht₁ t₂ ht₂ h12
  rw [hformula t₁ ht₁, hformula t₂ ht₂]
  set x₁ := Real.exp t₁ - 1
  set x₂ := Real.exp t₂ - 1
  have hx₁ : 1 ≤ x₁ := by
    dsimp [x₁]; have := Real.exp_le_exp.mpr (Set.mem_Ici.mp ht₁); rw [Real.exp_log two_pos] at this; linarith
  have hx12 : x₁ < x₂ := by dsimp [x₁, x₂]; linarith [Real.exp_lt_exp.mpr h12]
  have hx₂ : 1 < x₂ := lt_of_le_of_lt hx₁ hx12
  have hF1_lt : ((1 - r) + (1 + r) * x₂) / ((1 - r) + (1 + 3 * r) * x₂) <
      ((1 - r) + (1 + r) * x₁) / ((1 - r) + (1 + 3 * r) * x₁) := by
    have hd1 : 0 < (1 - r) + (1 + 3 * r) * x₁ := by nlinarith
    have hd2 : 0 < (1 - r) + (1 + 3 * r) * x₂ := by nlinarith
    rw [div_lt_div_iff₀ hd2 hd1]
    have hdiff : ((1 - r) + (1 + r) * x₁) * ((1 - r) + (1 + 3 * r) * x₂) -
        ((1 - r) + (1 + r) * x₂) * ((1 - r) + (1 + 3 * r) * x₁) =
        2 * r * (1 - r) * (x₂ - x₁) := by ring
    nlinarith [mul_pos (mul_pos (mul_pos two_pos hr0) (sub_pos.mpr hr1)) (sub_pos.mpr hx12)]
  have hF2_lt : x₂ / ((1 - r) * (1 + x₂) ^ 2 + 4 * r * x₂) <
      x₁ / ((1 - r) * (1 + x₁) ^ 2 + 4 * r * x₁) := by
    have hd1 : 0 < (1 - r) * (1 + x₁) ^ 2 + 4 * r * x₁ := gCurve_denom_pos hr0.le hr1 (by linarith)
    have hd2 : 0 < (1 - r) * (1 + x₂) ^ 2 + 4 * r * x₂ := gCurve_denom_pos hr0.le hr1 (by linarith)
    rw [div_lt_div_iff₀ hd2 hd1]
    have hdiff : x₁ * ((1 - r) * (1 + x₂) ^ 2 + 4 * r * x₂) -
        x₂ * ((1 - r) * (1 + x₁) ^ 2 + 4 * r * x₁) =
        (1 - r) * (x₂ - x₁) * (x₁ * x₂ - 1) := by ring
    have h12_gt : 1 < x₁ * x₂ := by nlinarith
    nlinarith [mul_pos (mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hx12)) (sub_pos.mpr h12_gt)]
  have h1x1 : 1 + x₁ = Real.exp t₁ := by dsimp [x₁]; ring
  have h1x2 : 1 + x₂ = Real.exp t₂ := by dsimp [x₂]; ring
  rw [← h1x1, ← h1x2]
  have hF1_pos : 0 < ((1 - r) + (1 + r) * x₂) / ((1 - r) + (1 + 3 * r) * x₂) :=
    div_pos (by nlinarith) (by nlinarith)
  have hF2_pos : 0 < x₂ / ((1 - r) * (1 + x₂) ^ 2 + 4 * r * x₂) :=
    div_pos (by linarith) (gCurve_denom_pos hr0.le hr1 (by linarith))
  have hprod : (((1 - r) + (1 + r) * x₂) / ((1 - r) + (1 + 3 * r) * x₂)) *
      (x₂ / ((1 - r) * (1 + x₂) ^ 2 + 4 * r * x₂)) <
      (((1 - r) + (1 + r) * x₁) / ((1 - r) + (1 + 3 * r) * x₁)) *
      (x₁ / ((1 - r) * (1 + x₁) ^ 2 + 4 * r * x₁)) :=
    mul_lt_mul'' hF1_lt hF2_lt hF1_pos.le hF2_pos.le
  nlinarith

set_option maxHeartbeats 600000 in
/-- **Theorem 3 (uniqueness of tangency point `x_* > 1` and exact universal Petz order-2 ratio):**
    For `0 < ε < ∞` (`r = tanh^2(ε/2) ∈ (0, 1)`):
    1. There exists exactly one `x_* > 1` solving the tangency equation
       (uniqueness is among all `x > 1` that satisfy this equation):
       `((1 + x) * gCurveDeriv r x) / (1 + gCurve r x) = log(1 + gCurve r x) / log(1 + x)`.
    2. `r < log(1 + gCurve r x_*) / log(1 + x_*)`.
    3. For every pure `ε`-private channel `T` and pair `(ρ, σ)` with `SuppIncluded ρ σ` and
       `0 < D_2(ρ ‖ σ)`, `D_2(T ρ ‖ T σ) / D_2(ρ ‖ σ) ≤ log(1 + gCurve r x_*) / log(1 + x_*)`.
    4. Equality is attained by `binaryRRChannel ε` at input chi-square `x_*`. -/
theorem petzRenyiTwo_universal_coeff_pos {ε : ℝ} (hε : 0 < ε) :
    let r := (Real.tanh (ε / 2)) ^ 2
    ∃ xstar : ℝ, (1 < xstar ∧
      ((1 + xstar) * gCurveDeriv r xstar) / (1 + gCurve r xstar) =
        Real.log (1 + gCurve r xstar) / Real.log (1 + xstar) ∧
      r < Real.log (1 + gCurve r xstar) / Real.log (1 + xstar) ∧
      (∀ {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) (ρ σ : DensityMatrix d₁),
        IsPurePrivate T ε → SuppIncluded ρ.mat σ.mat → 0 < petzRenyiTwo ρ σ →
        petzRenyiTwo (applyDensity T ρ) (applyDensity T σ) / petzRenyiTwo ρ σ ≤
          Real.log (1 + gCurve r xstar) / Real.log (1 + xstar)) ∧
      (∃ ρ σ : DensityMatrix 2, SuppIncluded ρ.mat σ.mat ∧ 0 < petzRenyiTwo ρ σ ∧
        petzRenyiTwo (applyDensity (binaryRRChannel ε) ρ) (applyDensity (binaryRRChannel ε) σ) /
          petzRenyiTwo ρ σ = Real.log (1 + gCurve r xstar) / Real.log (1 + xstar))) ∧
      ∀ y : ℝ, 1 < y →
        ((1 + y) * gCurveDeriv r y) / (1 + gCurve r y) =
          Real.log (1 + gCurve r y) / Real.log (1 + y) →
        y = xstar := by
  intro r
  have ha_pos : 0 < Real.tanh (ε / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    apply div_pos _ (Real.cosh_pos _)
    rw [Real.sinh_eq]
    have : Real.exp (-(ε / 2)) < Real.exp (ε / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have ha1 : Real.tanh (ε / 2) < 1 := Real.tanh_lt_one (ε / 2)
  have hr0 : 0 < r := sq_pos_of_pos ha_pos
  have hr1 : r < 1 := by dsimp [r]; nlinarith
  let φ : ℝ → ℝ := fun t => t * hLogCurveDeriv r t - hLogCurve r t
  -- Step 1: On (0, log 2], H_r' is strictly increasing, so φ(t) > 0 for all t ∈ (0, log 2]
  have hH'_inc : StrictMonoOn (hLogCurveDeriv r) (Set.Icc 0 (Real.log 2)) := by
    intro t₁ ht₁ t₂ ht₂ h12
    simp only [hLogCurveDeriv, Set.mem_Icc.mp ht₁ |>.2, Set.mem_Icc.mp ht₂ |>.2, ↓reduceIte]
    have he1 : 0 < Real.exp t₁ := Real.exp_pos _
    have he2 : 0 < Real.exp t₂ := Real.exp_pos _
    have he12 : Real.exp t₁ < Real.exp t₂ := Real.exp_lt_exp.mpr h12
    have hd1 : 0 < 1 - r + r * Real.exp t₁ := by nlinarith
    have hd2 : 0 < 1 - r + r * Real.exp t₂ := by nlinarith
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith [mul_pos (mul_pos hr0 (sub_pos.mpr hr1)) (sub_pos.mpr he12)]
  have hφ_pos_le : ∀ t : ℝ, 0 < t → t ≤ Real.log 2 → 0 < φ t := by
    intro t ht0 ht2
    have hcont : ContinuousOn (hLogCurve r) (Set.Icc 0 t) := fun s hs =>
      (hasDerivAt_hLogCurve hr0 hr1 hs.1).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (hLogCurve r) (hLogCurveDeriv r s) s := fun s hs =>
      hasDerivAt_hLogCurve hr0 hr1 hs.1.le
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (hLogCurve r) (hLogCurveDeriv r) ht0 hcont hdiff
    have hH0 : hLogCurve r 0 = 0 := by simp [hLogCurve, gCurve]
    rw [hH0, sub_zero, sub_zero] at hmv
    have hlt : hLogCurveDeriv r ξ < hLogCurveDeriv r t :=
      hH'_inc ⟨hξ.1.le, le_trans hξ.2.le ht2⟩ ⟨ht0.le, ht2⟩ hξ.2
    have hHeq : hLogCurve r t = t * hLogCurveDeriv r ξ := by
      rw [hmv]; field_simp [ht0.ne']
    dsimp [φ]; nlinarith
  have hratio_gt_r_at_log2 : r < hLogCurve r (Real.log 2) / Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hcont : ContinuousOn (hLogCurve r) (Set.Icc 0 (Real.log 2)) := fun s hs =>
      (hasDerivAt_hLogCurve hr0 hr1 hs.1).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo 0 (Real.log 2), HasDerivAt (hLogCurve r) (hLogCurveDeriv r s) s := fun s hs =>
      hasDerivAt_hLogCurve hr0 hr1 hs.1.le
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (hLogCurve r) (hLogCurveDeriv r) hlog2_pos hcont hdiff
    have hH0 : hLogCurve r 0 = 0 := by simp [hLogCurve, gCurve]
    rw [hH0, sub_zero, sub_zero] at hmv
    have hH'0 : hLogCurveDeriv r 0 = r := by
      simp [hLogCurveDeriv, Real.log_nonneg one_le_two]
    have hlt : hLogCurveDeriv r 0 < hLogCurveDeriv r ξ :=
      hH'_inc ⟨le_rfl, Real.log_nonneg one_le_two⟩ ⟨hξ.1.le, hξ.2.le⟩ hξ.1
    rw [hH'0, hmv] at hlt
    exact hlt
  -- Step 2: On [log 2, ∞), φ is strictly decreasing and continuous
  have hφ_anti : StrictAntiOn φ (Set.Ici (Real.log 2)) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (Real.log_pos one_lt_two) (Set.mem_Ici.mp ht₁)
    have hcont : ContinuousOn (hLogCurve r) (Set.Icc t₁ t₂) := fun s hs =>
      (hasDerivAt_hLogCurve hr0 hr1 (le_trans ht₁_pos.le hs.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (hLogCurve r) (hLogCurveDeriv r s) s := fun s hs =>
      hasDerivAt_hLogCurve hr0 hr1 (le_trans ht₁_pos.le hs.1.le)
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (hLogCurve r) (hLogCurveDeriv r) h12 hcont hdiff
    have hHdiff : hLogCurve r t₂ - hLogCurve r t₁ = (t₂ - t₁) * hLogCurveDeriv r ξ := by
      rw [hmv]; field_simp [(sub_pos.mpr h12).ne']
    have hlt1 : hLogCurveDeriv r t₂ < hLogCurveDeriv r ξ :=
      hLogCurveDeriv_strictAntiOn hr0 hr1 (Set.mem_Ici.mpr (le_trans (Set.mem_Ici.mp ht₁) hξ.1.le)) ht₂ hξ.2
    have hlt2 : hLogCurveDeriv r t₂ < hLogCurveDeriv r t₁ :=
      hLogCurveDeriv_strictAntiOn hr0 hr1 ht₁ ht₂ h12
    dsimp [φ]
    nlinarith
  have hφ_cont : ContinuousOn φ (Set.Ici (Real.log 2)) := by
    have hH_cont : ContinuousOn (hLogCurve r) (Set.Ici (Real.log 2)) := fun s hs =>
      (hasDerivAt_hLogCurve hr0 hr1 (le_trans (Real.log_nonneg one_le_two) hs)).continuousAt.continuousWithinAt
    have hH'_cont : ContinuousOn (hLogCurveDeriv r) (Set.Ici (Real.log 2)) := by
      let g : ℝ → ℝ := fun t =>
        (8 * r * (Real.exp t - 1) * ((1 - r) + (1 + r) * (Real.exp t - 1))) /
        (((1 - r) + (1 + 3 * r) * (Real.exp t - 1)) * ((1 - r) * (Real.exp t) ^ 2 + 4 * r * (Real.exp t - 1)))
      have heq : Set.EqOn (hLogCurveDeriv r) g (Set.Ici (Real.log 2)) := by
        intro t ht
        rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt
        · simp only [hLogCurveDeriv, g, le_rfl, ↓reduceIte, Real.exp_log two_pos]
          have h1 : (1 - r) + (1 + 3 * r) * (2 - 1) = 2 * (1 + r) := by ring
          have h2 : (1 - r) * (2 : ℝ) ^ 2 + 4 * r * (2 - 1) = 4 := by ring
          rw [h1, h2]; field_simp [(by linarith : 1 + r ≠ 0)]; ring
        · simp only [hLogCurveDeriv, g, not_le.mpr hlt, ↓reduceIte, show 1 + (Real.exp t - 1) = Real.exp t by ring]
      refine ContinuousOn.congr ?_ heq
      intro t ht
      have het : 2 ≤ Real.exp t := by rw [← Real.exp_log two_pos]; exact Real.exp_le_exp.mpr ht
      have hden1 : (1 - r) + (1 + 3 * r) * (Real.exp t - 1) ≠ 0 := by nlinarith
      have hden2 : (1 - r) * (Real.exp t) ^ 2 + 4 * r * (Real.exp t - 1) ≠ 0 := by nlinarith
      refine (((Real.continuous_exp.continuousAt.sub continuousAt_const).const_mul (8 * r)).mul
        (continuousAt_const.add ((Real.continuous_exp.continuousAt.sub continuousAt_const).const_mul (1 + r)))).div
        ((continuousAt_const.add ((Real.continuous_exp.continuousAt.sub continuousAt_const).const_mul (1 + 3 * r))).mul
          (((Real.continuous_exp.continuousAt.pow 2).const_mul (1 - r)).add
            ((Real.continuous_exp.continuousAt.sub continuousAt_const).const_mul (4 * r))))
        (mul_ne_zero hden1 hden2) |>.continuousWithinAt
    exact (continuousOn_id.mul hH'_cont).sub hH_cont
  -- Step 3: Find T > log 2 where φ(T) < 0
  have hex_neg : ∃ T : ℝ, Real.log 2 < T ∧ φ T < 0 := by
    have hH2_pos : 0 < hLogCurve r (Real.log 2) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlt := (lt_div_iff₀ hlog2_pos).mp hratio_gt_r_at_log2
      nlinarith
    -- For t > log 2, H_r(t) ≥ H_r(log 2) > 0, and t * H_r'(t) ≤ (8 r / (1 - r)) * (t / e^t) → 0.
    -- Use elementary bound e^t ≥ 1 + t + t^2 / 2, so t / e^t ≤ 2 / t!
    let C := 8 * r / (1 - r)
    let T := max (Real.log 2 + 1) (2 * C / hLogCurve r (Real.log 2) + 1)
    have hT_gt : Real.log 2 < T := lt_of_lt_of_le (lt_add_one (Real.log 2)) (le_max_left _ _)
    have hT_pos : 0 < T := lt_trans (Real.log_pos one_lt_two) hT_gt
    have hHT_ge : hLogCurve r (Real.log 2) ≤ hLogCurve r T := by
      have hcont : ContinuousOn (hLogCurve r) (Set.Icc (Real.log 2) T) := fun s hs =>
        (hasDerivAt_hLogCurve hr0 hr1 (le_trans (Real.log_nonneg one_le_two) hs.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo (Real.log 2) T, HasDerivAt (hLogCurve r) (hLogCurveDeriv r s) s := fun s hs =>
        hasDerivAt_hLogCurve hr0 hr1 (le_trans (Real.log_nonneg one_le_two) hs.1.le)
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (hLogCurve r) (hLogCurveDeriv r) hT_gt hcont hdiff
      have hH'_nn : 0 ≤ hLogCurveDeriv r ξ := by
        simp only [hLogCurveDeriv, not_le.mpr hξ.1, ↓reduceIte]
        have h1 : 1 < Real.exp ξ - 1 := by
          have := Real.exp_lt_exp.mpr hξ.1; rw [Real.exp_log two_pos] at this; linarith
        have h1r : 0 < 1 - r := sub_pos.mpr hr1
        have hnum_nn : 0 ≤ 8 * r * (Real.exp ξ - 1) * ((1 - r) + (1 + r) * (Real.exp ξ - 1)) := by
          have hA : 0 ≤ Real.exp ξ - 1 := by linarith
          have hB : 0 ≤ (1 - r) + (1 + r) * (Real.exp ξ - 1) := by nlinarith
          positivity
        exact div_nonneg hnum_nn (mul_nonneg (by nlinarith) (gCurve_denom_pos hr0.le hr1 (by linarith)).le)
      have := (div_nonneg_iff.mp (hmv ▸ hH'_nn))
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    have hH'T_le : hLogCurveDeriv r T ≤ C / Real.exp T := by
      simp only [hLogCurveDeriv, not_le.mpr hT_gt, ↓reduceIte]
      set x := Real.exp T - 1
      have hx1 : 1 < x := by
        dsimp [x]; have := Real.exp_lt_exp.mpr hT_gt; rw [Real.exp_log two_pos] at this; linarith
      have h1x : 1 + x = Real.exp T := by dsimp [x]; ring
      rw [← h1x]
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      have hF1 : ((1 - r) + (1 + r) * x) / ((1 - r) + (1 + 3 * r) * x) ≤ 1 :=
        (div_le_one (by nlinarith)).mpr (by nlinarith)
      have hF2 : x / ((1 - r) * (1 + x) ^ 2 + 4 * r * x) ≤ 1 / ((1 - r) * (1 + x)) := by
        rw [div_le_div_iff₀ (gCurve_denom_pos hr0.le hr1 (by linarith)) (by nlinarith)]
        nlinarith
      have hprod : (8 * r * x * ((1 - r) + (1 + r) * x)) /
          (((1 - r) + (1 + 3 * r) * x) * ((1 - r) * (1 + x) ^ 2 + 4 * r * x)) =
          8 * r * (((1 - r) + (1 + r) * x) / ((1 - r) + (1 + 3 * r) * x)) *
            (x / ((1 - r) * (1 + x) ^ 2 + 4 * r * x)) := by
        have hd1 : (1 - r) + (1 + 3 * r) * x ≠ 0 := by nlinarith
        have hd2 : (1 - r) * (1 + x) ^ 2 + 4 * r * x ≠ 0 := (gCurve_denom_pos hr0.le hr1 (by linarith)).ne'
        field_simp [hd1, hd2]
      rw [hprod]
      have h1 : 8 * r * (((1 - r) + (1 + r) * x) / ((1 - r) + (1 + 3 * r) * x)) *
          (x / ((1 - r) * (1 + x) ^ 2 + 4 * r * x)) ≤
          8 * r * 1 * (1 / ((1 - r) * (1 + x))) := by
        have h1r : 0 < 1 - r := sub_pos.mpr hr1
        have hF1_nn : 0 ≤ ((1 - r) + (1 + r) * x) / ((1 - r) + (1 + 3 * r) * x) :=
          div_nonneg (by nlinarith) (by nlinarith)
        have hF2_nn : 0 ≤ x / ((1 - r) * (1 + x) ^ 2 + 4 * r * x) :=
          div_nonneg (by linarith) (gCurve_denom_pos hr0.le hr1 (by linarith)).le
        have := mul_le_mul hF1 hF2 hF2_nn zero_le_one
        nlinarith
      have h2 : 8 * r * 1 * (1 / ((1 - r) * (1 + x))) = C / (1 + x) := by
        dsimp [C]; field_simp [(sub_pos.mpr hr1).ne', (by linarith : 1 + x ≠ 0)]
      linarith
    have hexp_ge : T ^ 2 / 2 < Real.exp T := by
      have h := Real.sum_le_exp_of_nonneg hT_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hTH'_lt : T * hLogCurveDeriv r T < hLogCurve r (Real.log 2) := by
      have h1 : T * hLogCurveDeriv r T ≤ T * (C / Real.exp T) :=
        mul_le_mul_of_nonneg_left hH'T_le hT_pos.le
      have h2 : T * (C / Real.exp T) < 2 * C / T := by
        rw [mul_div_assoc', div_lt_div_iff₀ (Real.exp_pos T) hT_pos]
        have hC_pos : 0 < C := div_pos (by linarith) (sub_pos.mpr hr1)
        nlinarith
      have h3 : 2 * C / T < hLogCurve r (Real.log 2) := by
        rw [div_lt_iff₀ hT_pos]
        have hT_ge : 2 * C / hLogCurve r (Real.log 2) + 1 ≤ T := le_max_right _ _
        have hmul := (div_lt_iff₀ hH2_pos).mp (lt_of_lt_of_le (by linarith) hT_ge)
        linarith
      linarith
    exact ⟨T, hT_gt, by dsimp [φ]; linarith⟩
  -- Step 4: IVT on [log 2, T] gives a unique tstar > log 2 with φ(tstar) = 0
  obtain ⟨T, hT_gt, hφT_neg⟩ := hex_neg
  have hφ2_pos : 0 < φ (Real.log 2) := hφ_pos_le (Real.log 2) (Real.log_pos one_lt_two) le_rfl
  have h0_mem : (0 : ℝ) ∈ Set.Icc (φ T) (φ (Real.log 2)) := ⟨hφT_neg.le, hφ2_pos.le⟩
  obtain ⟨tstar, htstar_mem, hφ_zero⟩ :=
    intermediate_value_Icc' hT_gt.le (hφ_cont.mono (fun s hs => hs.1)) h0_mem
  have htstar_gt : Real.log 2 < tstar := by
    rcases eq_or_lt_of_le htstar_mem.1 with rfl | hgt
    · linarith
    · exact hgt
  have htstar_pos : 0 < tstar := lt_trans (Real.log_pos one_lt_two) htstar_gt
  -- Step 5: Show H_r(t) / t achieves its global maximum on (0, ∞) at tstar
  have hratio_max : ∀ t : ℝ, 0 < t → hLogCurve r t / t ≤ hLogCurve r tstar / tstar := by
    -- Derivative of q(t) = H_r(t) / t is φ(t) / t^2
    let q : ℝ → ℝ := fun t => hLogCurve r t / t
    have hq_deriv : ∀ t : ℝ, 0 < t → HasDerivAt q (φ t / t ^ 2) t := by
      intro t ht
      have h := (hasDerivAt_hLogCurve hr0 hr1 ht.le).div (hasDerivAt_id t) ht.ne'
      change HasDerivAt (fun s => hLogCurve r s / s) _ t
      convert h using 1
      · funext s; rfl
      · dsimp [φ]; ring
    have hq_mono_left : MonotoneOn q (Set.Ioc 0 tstar) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 tstar)
      · exact fun s hs => (hq_deriv s hs.1).continuousAt.continuousWithinAt
      · exact fun s hs => (hq_deriv s (by rw [interior_Ioc] at hs; exact hs.1)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ioc] at hs
        rw [(hq_deriv s hs.1).deriv]
        apply div_nonneg _ (sq_nonneg s)
        by_cases hs2 : s ≤ Real.log 2
        · exact (hφ_pos_le s hs.1 hs2).le
        · have := hφ_anti (Set.mem_Ici.mpr (le_of_not_ge hs2)) (Set.mem_Ici.mpr htstar_gt.le) hs.2
          linarith
    have hq_anti_right : AntitoneOn q (Set.Ici tstar) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici tstar)
      · exact fun s hs => (hq_deriv s (lt_of_lt_of_le htstar_pos hs)).continuousAt.continuousWithinAt
      · exact fun s hs => (hq_deriv s (lt_trans htstar_pos (by simpa [interior_Ici] using hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hq_deriv s (lt_trans htstar_pos hs)).deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg s)
        have := hφ_anti (Set.mem_Ici.mpr htstar_gt.le) (Set.mem_Ici.mpr (le_trans htstar_gt.le hs.le)) hs
        linarith
    intro t ht
    rcases le_total t tstar with hle | hge
    · exact hq_mono_left ⟨ht, hle⟩ ⟨htstar_pos, le_rfl⟩ hle
    · exact hq_anti_right (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hge) hge
  -- Translate tstar to xstar = exp(tstar) - 1 > 1
  set xstar := Real.exp tstar - 1
  have hxstar_gt : 1 < xstar := by
    dsimp [xstar]; have := Real.exp_lt_exp.mpr htstar_gt; rw [Real.exp_log two_pos] at this; linarith
  have h1xstar : 1 + xstar = Real.exp tstar := by dsimp [xstar]; ring
  have hlog_xstar : Real.log (1 + xstar) = tstar := by rw [h1xstar, Real.log_exp]
  have hH_xstar : hLogCurve r tstar = Real.log (1 + gCurve r xstar) := rfl
  have hH'_xstar : hLogCurveDeriv r tstar = ((1 + xstar) * gCurveDeriv r xstar) / (1 + gCurve r xstar) := by
    have h1 := hasDerivAt_hLogCurve hr0 hr1 htstar_pos.le
    have hcomp : HasDerivAt (hLogCurve r)
        (((1 + xstar) * gCurveDeriv r xstar) / (1 + gCurve r xstar)) tstar := by
      have hxstar_nn : 0 ≤ xstar := by linarith
      have h1g : 0 < 1 + gCurve r xstar := by linarith [gCurve_nonneg hr0.le hr1 hxstar_nn]
      have hc : HasDerivAt (fun s => 1 + gCurve r (Real.exp s - 1))
          (gCurveDeriv r xstar * Real.exp tstar) tstar := by
        have h1 : HasDerivAt (fun s => Real.exp s - 1) (Real.exp tstar) tstar :=
          (Real.hasDerivAt_exp tstar).sub_const 1
        have h2 : HasDerivAt (gCurve r) (gCurveDeriv r xstar) (Real.exp tstar - 1) :=
          hasDerivAt_gCurve hr0.le hr1 hxstar_nn
        exact (h2.comp tstar h1).const_add 1
      have h2 := hc.log h1g.ne'
      change HasDerivAt (fun s => Real.log (1 + gCurve r (Real.exp s - 1))) _ tstar
      convert h2 using 1
      rw [h1xstar]; ring
    exact h1.unique hcomp
  refine ⟨xstar, ⟨hxstar_gt, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Tangency equation
    rw [← hH'_xstar, ← hH_xstar, hlog_xstar]
    dsimp [φ] at hφ_zero
    rw [eq_div_iff htstar_pos.ne']
    linarith
  · -- Strict inequality r < H(tstar) / tstar
    rw [← hH_xstar, hlog_xstar]
    exact lt_of_lt_of_le hratio_gt_r_at_log2 (hratio_max (Real.log 2) (Real.log_pos one_lt_two))
  · -- Universal upper bound
    intro d₁ d₂ T ρ σ hTpriv hsupp hD2_pos
    have hC_pos : 0 < petzChiSq ρ σ := by
      unfold petzRenyiTwo at hD2_pos
      by_contra hle; push Not at hle
      have h1 : 1 + petzChiSq ρ σ ≤ 1 := by linarith
      have : Real.log (1 + petzChiSq ρ σ) ≤ 0 := Real.log_nonpos (by
        -- Wait: if 1 + C ≤ 0 then log ≤ 0 too? Actually C ≥ 0 always!
        have hC_nn : 0 ≤ petzChiSq ρ σ := by
          have hpinv_psd : (matPseudoInv σ.mat).PosSemidef := by
            unfold matPseudoInv matRealFunc; rw [dif_pos σ.posSemidef.isHermitian]
            exact (diagonal_real_posSemidef _ (fun i => by dsimp only; split_ifs with h <;> [exact (inv_pos.mpr h).le; exact le_rfl])).mul_mul_conjTranspose_same _
          have hAB_h : (ρ.mat - σ.mat).IsHermitian := by
            dsimp [Matrix.IsHermitian]; rw [Matrix.conjTranspose_sub, ρ.posSemidef.isHermitian.eq, σ.posSemidef.isHermitian.eq]
          have hprod_psd : ((ρ.mat - σ.mat) * matPseudoInv σ.mat * (ρ.mat - σ.mat)).PosSemidef := by
            rw [show (ρ.mat - σ.mat) * matPseudoInv σ.mat * (ρ.mat - σ.mat) =
                (ρ.mat - σ.mat) * matPseudoInv σ.mat * (ρ.mat - σ.mat)ᴴ by rw [hAB_h.eq]]
            exact hpinv_psd.mul_mul_conjTranspose_same _
          unfold petzChiSq
          rw [hprod_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
          exact Finset.sum_nonneg fun i _ => by simpa using hprod_psd.eigenvalues_nonneg i
        linarith) h1
      linarith
    have hC_bound := petzChiSq_contraction_purePrivate T hTpriv ρ σ hsupp
    set x := petzChiSq ρ σ
    set t := Real.log (1 + x)
    have ht_pos : 0 < t := Real.log_pos (by linarith)
    have het : Real.exp t - 1 = x := by dsimp [t]; rw [Real.exp_log (by linarith)]; ring
    have hCout_nn : 0 ≤ petzChiSq (applyDensity T ρ) (applyDensity T σ) := by
      have hpinv_psd : (matPseudoInv (applyDensity T σ).mat).PosSemidef := by
        unfold matPseudoInv matRealFunc; rw [dif_pos (applyDensity T σ).posSemidef.isHermitian]
        exact (diagonal_real_posSemidef _ (fun i => by dsimp only; split_ifs with h <;> [exact (inv_pos.mpr h).le; exact le_rfl])).mul_mul_conjTranspose_same _
      have hAB_h : ((applyDensity T ρ).mat - (applyDensity T σ).mat).IsHermitian := by
        dsimp [Matrix.IsHermitian]
        rw [Matrix.conjTranspose_sub, (applyDensity T ρ).posSemidef.isHermitian.eq,
          (applyDensity T σ).posSemidef.isHermitian.eq]
      have hprod_psd : (((applyDensity T ρ).mat - (applyDensity T σ).mat) *
          matPseudoInv (applyDensity T σ).mat *
          ((applyDensity T ρ).mat - (applyDensity T σ).mat)).PosSemidef := by
        rw [show ((applyDensity T ρ).mat - (applyDensity T σ).mat) *
            matPseudoInv (applyDensity T σ).mat *
            ((applyDensity T ρ).mat - (applyDensity T σ).mat) =
            ((applyDensity T ρ).mat - (applyDensity T σ).mat) *
            matPseudoInv (applyDensity T σ).mat *
            ((applyDensity T ρ).mat - (applyDensity T σ).mat)ᴴ by rw [hAB_h.eq]]
        exact hpinv_psd.mul_mul_conjTranspose_same _
      unfold petzChiSq
      rw [hprod_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hprod_psd.eigenvalues_nonneg i
    have hlog_le : petzRenyiTwo (applyDensity T ρ) (applyDensity T σ) ≤ hLogCurve r t := by
      unfold petzRenyiTwo hLogCurve
      rw [het]
      exact Real.log_le_log (by linarith) (by linarith)
    rw [← hH_xstar, hlog_xstar]
    calc petzRenyiTwo (applyDensity T ρ) (applyDensity T σ) / petzRenyiTwo ρ σ
        ≤ hLogCurve r t / t := div_le_div_of_nonneg_right hlog_le ht_pos.le
      _ ≤ hLogCurve r tstar / tstar := hratio_max t ht_pos
  · -- Attainment by binaryRRChannel ε
    obtain ⟨ρ, σ, hsupp, hCin, hCout⟩ := petzChiSq_attains_gCurve hε.le (by linarith : 0 ≤ xstar)
    refine ⟨ρ, σ, hsupp, ?_, ?_⟩
    · unfold petzRenyiTwo; rw [hCin]; exact Real.log_pos (by linarith)
    · unfold petzRenyiTwo; rw [hCin, hCout]
  · -- Uniqueness of x > 1 solving the tangency equation
    intro y hy_gt htan
    set ty := Real.log (1 + y)
    have hty_gt : Real.log 2 < ty := Real.log_lt_log two_pos (by linarith)
    have hty_pos : 0 < ty := lt_trans (Real.log_pos one_lt_two) hty_gt
    have hey : Real.exp ty - 1 = y := by dsimp [ty]; rw [Real.exp_log (by linarith)]; ring
    have hH'_y : hLogCurveDeriv r ty = ((1 + y) * gCurveDeriv r y) / (1 + gCurve r y) := by
      have h1 := hasDerivAt_hLogCurve hr0 hr1 hty_pos.le
      have hcomp : HasDerivAt (hLogCurve r)
          (((1 + y) * gCurveDeriv r y) / (1 + gCurve r y)) ty := by
        have hy_nn : 0 ≤ y := by linarith
        have h1g : 0 < 1 + gCurve r y := by linarith [gCurve_nonneg hr0.le hr1 hy_nn]
        have hc : HasDerivAt (fun s => 1 + gCurve r (Real.exp s - 1))
            (gCurveDeriv r y * Real.exp ty) ty := by
          have h1 : HasDerivAt (fun s => Real.exp s - 1) (Real.exp ty) ty :=
            (Real.hasDerivAt_exp ty).sub_const 1
          have h2 : HasDerivAt (gCurve r) (gCurveDeriv r y) (Real.exp ty - 1) := by
            rw [hey]; exact hasDerivAt_gCurve hr0.le hr1 hy_nn
          exact (h2.comp ty h1).const_add 1
        have h2 := hc.log (by simpa [hey] using h1g.ne')
        change HasDerivAt (fun s => Real.log (1 + gCurve r (Real.exp s - 1))) _ ty
        convert h2 using 1
        rw [hey, show Real.exp ty = 1 + y by linarith]; ring
      exact h1.unique hcomp
    have hφy : φ ty = 0 := by
      dsimp [φ]
      rw [hH'_y, htan]
      have hHy : hLogCurve r ty = Real.log (1 + gCurve r y) := by unfold hLogCurve; rw [hey]
      rw [hHy]
      field_simp [hty_pos.ne']
      ring
    have hty_eq : ty = tstar := by
      rcases lt_trichotomy ty tstar with hlt | heq | hgt
      · have := hφ_anti (Set.mem_Ici.mpr hty_gt.le) (Set.mem_Ici.mpr htstar_gt.le) hlt
        linarith
      · exact heq
      · have := hφ_anti (Set.mem_Ici.mpr htstar_gt.le) (Set.mem_Ici.mpr hty_gt.le) hgt
        linarith
    have : Real.exp ty = Real.exp tstar := congrArg Real.exp hty_eq
    rw [Real.exp_log (by linarith)] at this
    linarith

/-- **Theorem 3 (zero privacy parameter):** For `ε = 0`, every pure `0`-private channel is
    constant and has Petz order-2 divergence ratio `0`. -/
theorem petzRenyiTwo_universal_coeff_zero {d₁ d₂ : ℕ}
    (T : QuantumChannel d₁ d₂) (hT : IsPurePrivate T 0)
    (ρ σ : DensityMatrix d₁) (hsupp : SuppIncluded ρ.mat σ.mat) :
    petzRenyiTwo (applyDensity T ρ) (applyDensity T σ) = 0 := by
  have hle := petzChiSq_contraction_purePrivate T hT ρ σ hsupp
  have hr0 : Real.tanh (0 / 2) ^ 2 = 0 := by simp
  rw [hr0] at hle
  have hg0 : gCurve 0 (petzChiSq ρ σ) = 0 := by unfold gCurve; split_ifs <;> simp
  rw [hg0] at hle
  have hnn : 0 ≤ petzChiSq (applyDensity T ρ) (applyDensity T σ) := by
    have hpinv_psd : (matPseudoInv (applyDensity T σ).mat).PosSemidef := by
      unfold matPseudoInv matRealFunc; rw [dif_pos (applyDensity T σ).posSemidef.isHermitian]
      exact (diagonal_real_posSemidef _ (fun i => by dsimp only; split_ifs with h <;> [exact (inv_pos.mpr h).le; exact le_rfl])).mul_mul_conjTranspose_same _
    have hAB_h : ((applyDensity T ρ).mat - (applyDensity T σ).mat).IsHermitian := by
      dsimp [Matrix.IsHermitian]
      rw [Matrix.conjTranspose_sub, (applyDensity T ρ).posSemidef.isHermitian.eq,
        (applyDensity T σ).posSemidef.isHermitian.eq]
    have hprod_psd : (((applyDensity T ρ).mat - (applyDensity T σ).mat) *
        matPseudoInv (applyDensity T σ).mat *
        ((applyDensity T ρ).mat - (applyDensity T σ).mat)).PosSemidef := by
      rw [show ((applyDensity T ρ).mat - (applyDensity T σ).mat) *
          matPseudoInv (applyDensity T σ).mat *
          ((applyDensity T ρ).mat - (applyDensity T σ).mat) =
          ((applyDensity T ρ).mat - (applyDensity T σ).mat) *
          matPseudoInv (applyDensity T σ).mat *
          ((applyDensity T ρ).mat - (applyDensity T σ).mat)ᴴ by rw [hAB_h.eq]]
      exact hpinv_psd.mul_mul_conjTranspose_same _
    unfold petzChiSq
    rw [hprod_psd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by simpa using hprod_psd.eigenvalues_nonneg i
  have h0 : petzChiSq (applyDensity T ρ) (applyDensity T σ) = 0 := le_antisymm hle hnn
  unfold petzRenyiTwo; rw [h0]; simp

end

end InfoTheory.PaperProofs.PrivateQuantumContraction
