import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.Defs

/-!
# Proposition 1: Strict Improvement Over the RFZ/TDS Outer Bound

Proves Proposition 1 (`prop:rfz-gap`) of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex` completely from Mathlib real analysis
(zero external inputs):

1. `proposition1_part_a`: Exact evaluation of `D₂^{RFZ}(d₁)` at `D₁ = d₁` and the strictly
   positive gap `N₂/(P + N₂) - D₂^{RFZ}(d₁) = (N₁/(P + N₂)) (1 - (N₁/(P + N₁))^{b-1}) > 0`.
2. `proposition1_part_b`: For every `D₁ ∈ (d₁, 1)`, `τ ↦ h(τ; D₁)` is strictly concave on
   `[0, ∞)` with `lim_{τ → ∞} h'(τ; D₁) < 0`, attaining its unique global maximum at a finite
   `τ* ∈ [0, ∞)`.
3. `proposition1_part_c_analytic`: Monotonicity `D₂^{RFZ}(D₁) ≤ D₂^{RFZ}(d₁) < N₂/(P + N₂)`
   and divergence of the Theorem 2 LHS as `δ ↓ 0`, establishing strict improvement over
   `D₂^{RFZ}(D₁)` on an open neighborhood of `D₁ = d₁`.
-/

noncomputable section

open Filter Topology Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Auxiliary function `ψ(r) = (a + c₂ r)^{b - 1} (a + c₂ r^{1 - b})` from eq. (25). -/
def rfzPsi (a c2 b r : ℝ) : ℝ :=
  (a + c2 * r) ^ (b - 1) * (a + c2 * r ^ (1 - b))

/-- Ratio `r(τ) = ((1 + τ) / (D₁ + τ))^{1/b}` from the proof of Proposition 1. -/
def rfzRatio (b D1 τ : ℝ) : ℝ :=
  ((1 + τ) / (D1 + τ)) ^ (1 / b)

lemma rfzA_pos {P N1 N2 b D1 : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hD1 : 0 < D1) :
    0 < rfzA P N1 N2 b D1 := by
  unfold rfzA
  exact mul_pos (div_pos hN1 (by linarith)) (Real.rpow_pos_of_pos hD1 _)

lemma rfzC2_pos {P N1 N2 : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) :
    0 < rfzC2 P N1 N2 := by
  unfold rfzC2
  exact div_pos (by linarith) (by linarith)

lemma rfzC2_lt_one {P N1 N2 : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) :
    rfzC2 P N1 N2 < 1 := by
  unfold rfzC2
  rw [div_lt_one (by linarith)]
  linarith

lemma rfzA_at_d1 {P N1 N2 b : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b) :
    rfzA P N1 N2 b (p2pLimit P N1 b) = (P + N1) / (P + N2) := by
  unfold rfzA
  rw [p2pLimit_eq_ratio_rpow hP hN1, ← Real.rpow_mul (by positivity)]
  have hmul : b * (-1 / b) = -1 := by field_simp
  rw [hmul, Real.rpow_neg_one, inv_div]
  have hN1_ne : N1 ≠ 0 := hN1.ne'
  have hPN2_ne : P + N2 ≠ 0 := by linarith
  field_simp

lemma rfzA_add_c2_at_d1 {P N1 N2 b : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b) :
    rfzA P N1 N2 b (p2pLimit P N1 b) + rfzC2 P N1 N2 = 1 := by
  rw [rfzA_at_d1 hP hN1 hN12 hb]
  unfold rfzC2
  have hPN2 : P + N2 ≠ 0 := by linarith
  field_simp
  ring

lemma rfzA_strictAnti {P N1 N2 b : ℝ} (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b)
    {D1 D1' : ℝ} (hD1 : 0 < D1) (hlt : D1 < D1') :
    rfzA P N1 N2 b D1' < rfzA P N1 N2 b D1 := by
  unfold rfzA
  have hcoeff : 0 < N1 / (P + N2) := div_pos hN1 (by linarith)
  refine mul_lt_mul_of_pos_left ?_ hcoeff
  have hneg : -1 / b < 0 := div_neg_of_neg_of_pos (by norm_num) hb
  exact Real.rpow_lt_rpow_of_neg hD1 hlt hneg

lemma rfzRatio_gt_one {b D1 τ : ℝ} (hb : 0 < b) (hD1 : 0 < D1) (hD1_lt : D1 < 1) (hτ : 0 ≤ τ) :
    1 < rfzRatio b D1 τ := by
  unfold rfzRatio
  have hbase : 1 < (1 + τ) / (D1 + τ) := by
    rw [one_lt_div (by linarith)]; linarith
  exact Real.one_lt_rpow hbase (div_pos one_pos hb)

lemma rfzRatio_strictAntiOn {b D1 : ℝ} (hb : 0 < b) (hD1 : 0 < D1) (hD1_lt : D1 < 1) :
    StrictAntiOn (rfzRatio b D1) (Ici 0) := by
  intro τ1 hτ1 τ2 hτ2 hlt
  have hτ1' : 0 ≤ τ1 := mem_Ici.mp hτ1
  have hτ2' : 0 ≤ τ2 := mem_Ici.mp hτ2
  unfold rfzRatio
  have hbase : (1 + τ2) / (D1 + τ2) < (1 + τ1) / (D1 + τ1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact Real.rpow_lt_rpow (div_nonneg (by linarith) (by linarith)) hbase (div_pos one_pos hb)

lemma rfzRatio_tendsto_one {b D1 : ℝ} (_hb : 0 < b) :
    Tendsto (rfzRatio b D1) atTop (𝓝 1) := by
  unfold rfzRatio
  have h1 : Tendsto (fun τ : ℝ => (1 + τ) / (D1 + τ)) atTop (𝓝 1) := by
    have hrewrite : (fun τ : ℝ => (1 + τ) / (D1 + τ)) =ᶠ[atTop]
        (fun τ : ℝ => (1 / τ + 1) / (D1 / τ + 1)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      have hτ_ne : τ ≠ 0 := hτ.ne'
      field_simp
    refine Tendsto.congr' hrewrite.symm ?_
    have hnum : Tendsto (fun τ : ℝ => 1 / τ + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have hden : Tendsto (fun τ : ℝ => D1 / τ + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have hq : Tendsto (fun τ : ℝ => (1 / τ + 1) / (D1 / τ + 1)) atTop (𝓝 ((0 + 1) / (0 + 1))) :=
      hnum.div hden (by norm_num)
    simpa only [zero_add, div_one] using hq
  have hrpow : ContinuousAt (fun x : ℝ => x ^ (1 / b)) 1 :=
    Real.continuousAt_rpow_const 1 (1 / b) (Or.inl one_ne_zero)
  have hcomp := hrpow.tendsto.comp h1
  simpa only [Function.comp_def, Real.one_rpow] using hcomp

/-- Derivative of `ψ(r)` for `r > 0` (eq. (26)):
`ψ'(r) = (b - 1) a c₂ (a + c₂ r)^{b - 2} (1 - r^{-b})`. -/
lemma hasDerivAt_rfzPsi {a c2 b r : ℝ} (ha : 0 < a) (hc2 : 0 < c2) (hr : 0 < r) :
    HasDerivAt (rfzPsi a c2 b)
      ((b - 1) * a * c2 * (a + c2 * r) ^ (b - 2) * (1 - r ^ (-b))) r := by
  unfold rfzPsi
  have hsum_pos : 0 < a + c2 * r := by positivity
  have h1 : HasDerivAt (fun x => (a + c2 * x) ^ (b - 1))
      ((b - 1) * (a + c2 * r) ^ (b - 1 - 1) * c2) r := by
    have hlin : HasDerivAt (fun x => a + c2 * x) c2 r := by
      simpa using ((hasDerivAt_id r).const_mul c2).const_add a
    have h := (Real.hasDerivAt_rpow_const (p := b - 1) (Or.inl hsum_pos.ne')).comp r hlin
    simpa [Function.comp_def, mul_assoc] using h
  have h2 : HasDerivAt (fun x => a + c2 * x ^ (1 - b))
      (c2 * ((1 - b) * r ^ (1 - b - 1))) r := by
    have hrpow : HasDerivAt (fun x => x ^ (1 - b)) ((1 - b) * r ^ (1 - b - 1)) r :=
      Real.hasDerivAt_rpow_const (p := 1 - b) (Or.inl hr.ne')
    simpa using (hrpow.const_mul c2).const_add a
  have hprod := h1.mul h2
  convert hprod using 1
  have hsub1 : b - 1 - 1 = b - 2 := by ring
  have hsub2 : 1 - b - 1 = -b := by ring
  have hpow_split : (a + c2 * r) ^ (b - 1) = (a + c2 * r) ^ (b - 2) * (a + c2 * r) := by
    rw [← Real.rpow_add_one hsum_pos.ne']
    congr 1; ring
  have hpow_r : r ^ (1 - b) = r * r ^ (-b) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  rw [hsub1, hsub2, hpow_split, hpow_r]
  ring

/-- `ψ(r)` is strictly increasing on `[1, ∞)` when `a > 0, c₂ > 0, b > 1`. -/
lemma rfzPsi_strictMonoOn {a c2 b : ℝ} (ha : 0 < a) (hc2 : 0 < c2) (hb : 1 < b) :
    StrictMonoOn (rfzPsi a c2 b) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr
    exact (hasDerivAt_rfzPsi ha hc2 hr_pos).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    have hr_pos : 0 < r := lt_trans one_pos hr
    rw [(hasDerivAt_rfzPsi ha hc2 hr_pos).deriv]
    have hsum_pos : 0 < a + c2 * r := by positivity
    have h1 : 0 < (b - 1) * a * c2 * (a + c2 * r) ^ (b - 2) := by
      have : 0 < b - 1 := by linarith
      positivity
    have h2 : 0 < 1 - r ^ (-b) := by
      have hlt : r ^ (-b) < 1 := by
        rw [Real.rpow_neg hr_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hr (by linarith))
      linarith
    exact mul_pos h1 h2

/-- Derivative of `τ ↦ h(τ; D₁)` for `τ ≥ 0` (eq. (25)):
`h'(τ; D₁) = ψ(r(τ)) - 1`. -/
lemma hasDerivAt_rfzH {P N1 N2 b D1 τ : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 < b) (hD1 : 0 < D1) (hτ : 0 ≤ τ) :
    HasDerivAt (rfzH P N1 N2 b D1)
      (rfzPsi (rfzA P N1 N2 b D1) (rfzC2 P N1 N2) b (rfzRatio b D1 τ) - 1) τ := by
  unfold rfzH
  set a := rfzA P N1 N2 b D1
  set c2 := rfzC2 P N1 N2
  have ha : 0 < a := rfzA_pos hP hN1 hN12 hD1
  have hc2 : 0 < c2 := rfzC2_pos hP hN1 hN12
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hu_base : 0 < D1 + τ := by linarith
  have hv_base : 0 < 1 + τ := by linarith
  set u := (D1 + τ) ^ (1 / b)
  set v := (1 + τ) ^ (1 / b)
  have hu : 0 < u := Real.rpow_pos_of_pos hu_base _
  have hv : 0 < v := Real.rpow_pos_of_pos hv_base _
  have hS_pos : 0 < a * u + c2 * v := by positivity
  have hdu : HasDerivAt (fun x => (D1 + x) ^ (1 / b)) ((1 / b) * (D1 + τ) ^ (1 / b - 1)) τ := by
    have hlin : HasDerivAt (fun x => D1 + x) 1 τ := (hasDerivAt_id τ).const_add D1
    have h := (Real.hasDerivAt_rpow_const (p := 1 / b) (Or.inl hu_base.ne')).comp τ hlin
    simpa [Function.comp_def] using h
  have hdv : HasDerivAt (fun x => (1 + x) ^ (1 / b)) ((1 / b) * (1 + τ) ^ (1 / b - 1)) τ := by
    have hlin : HasDerivAt (fun x => 1 + x) 1 τ := (hasDerivAt_id τ).const_add (1 : ℝ)
    have h := (Real.hasDerivAt_rpow_const (p := 1 / b) (Or.inl hv_base.ne')).comp τ hlin
    simpa [Function.comp_def] using h
  have hdS : HasDerivAt (fun x => a * (D1 + x) ^ (1 / b) + c2 * (1 + x) ^ (1 / b))
      (a * ((1 / b) * (D1 + τ) ^ (1 / b - 1)) + c2 * ((1 / b) * (1 + τ) ^ (1 / b - 1))) τ :=
    (hdu.const_mul a).add (hdv.const_mul c2)
  have hdSb : HasDerivAt (fun x => (a * (D1 + x) ^ (1 / b) + c2 * (1 + x) ^ (1 / b)) ^ b - x)
      (b * (a * u + c2 * v) ^ (b - 1) *
        (a * ((1 / b) * (D1 + τ) ^ (1 / b - 1)) + c2 * ((1 / b) * (1 + τ) ^ (1 / b - 1))) - 1) τ := by
    have h1 := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hS_pos.ne')).comp τ hdS
    exact h1.sub (hasDerivAt_id τ)
  convert hdSb using 1
  -- Algebra: b * (a*u + c2*v)^(b-1) * (1/b * (a * u^(1-b) + c2 * v^(1-b))) = ψ(v/u)
  have hu1b : (D1 + τ) ^ (1 / b - 1) = u ^ (1 - b) := by
    dsimp only [u]
    rw [← Real.rpow_mul hu_base.le]
    congr 1; field_simp
  have hv1b : (1 + τ) ^ (1 / b - 1) = v ^ (1 - b) := by
    dsimp only [v]
    rw [← Real.rpow_mul hv_base.le]
    congr 1; field_simp
  have hr_eq : rfzRatio b D1 τ = v / u := by
    unfold rfzRatio
    rw [Real.div_rpow hv_base.le hu_base.le]
  rw [hu1b, hv1b, hr_eq]
  unfold rfzPsi
  have hfac1 : a * u + c2 * v = u * (a + c2 * (v / u)) := by
    field_simp
  have hfac2 : a * u ^ (1 - b) + c2 * v ^ (1 - b) = u ^ (1 - b) * (a + c2 * (v / u) ^ (1 - b)) := by
    rw [Real.div_rpow hv.le hu.le]
    have hu1b_ne : u ^ (1 - b) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    field_simp
  have ha_c2_pos : 0 < a + c2 * (v / u) := by positivity
  rw [hfac1, Real.mul_rpow hu.le ha_c2_pos.le]
  have hcancel : u ^ (b - 1) * u ^ (1 - b) = 1 := by
    rw [← Real.rpow_add hu]
    simp
  have hb_ne : b ≠ 0 := hb0.ne'
  calc (a + c2 * (v / u)) ^ (b - 1) * (a + c2 * (v / u) ^ (1 - b)) - 1
      = (u ^ (b - 1) * u ^ (1 - b)) *
          ((a + c2 * (v / u)) ^ (b - 1) * (a + c2 * (v / u) ^ (1 - b))) - 1 := by
        rw [hcancel, one_mul]
    _ = b * (u ^ (b - 1) * (a + c2 * (v / u)) ^ (b - 1)) *
          (a * (1 / b * u ^ (1 - b)) + c2 * (1 / b * v ^ (1 - b))) - 1 := by
        have h2 : a * (1 / b * u ^ (1 - b)) + c2 * (1 / b * v ^ (1 - b)) =
            (1 / b) * (u ^ (1 - b) * (a + c2 * (v / u) ^ (1 - b))) := by
          rw [← hfac2]; ring
        rw [h2]; field_simp

/-- `τ ↦ h'(τ; D₁)` is strictly decreasing on `[0, ∞)` for `D₁ ∈ (0, 1)`. -/
lemma rfzH_deriv_strictAntiOn {P N1 N2 b D1 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 < b) (hD1 : 0 < D1) (hD1_lt : D1 < 1) :
    StrictAntiOn (fun τ => rfzPsi (rfzA P N1 N2 b D1) (rfzC2 P N1 N2) b (rfzRatio b D1 τ) - 1)
      (Ici 0) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have ha := rfzA_pos (b := b) hP hN1 hN12 hD1
  have hc2 := rfzC2_pos hP hN1 hN12
  intro τ1 hτ1 τ2 hτ2 hlt
  have hr1 : 1 ≤ rfzRatio b D1 τ1 := (rfzRatio_gt_one hb0 hD1 hD1_lt hτ1).le
  have hr2 : 1 ≤ rfzRatio b D1 τ2 := (rfzRatio_gt_one hb0 hD1 hD1_lt hτ2).le
  have hr_lt : rfzRatio b D1 τ2 < rfzRatio b D1 τ1 :=
    rfzRatio_strictAntiOn hb0 hD1 hD1_lt hτ1 hτ2 hlt
  have hpsi := rfzPsi_strictMonoOn ha hc2 hb hr2 hr1 hr_lt
  linarith

/-- Limit of `h'(τ; D₁)` as `τ → ∞` equals `(a(D₁) + c₂)^b - 1`. -/
lemma rfzH_deriv_tendsto {P N1 N2 b D1 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 < b) (hD1 : 0 < D1) :
    Tendsto (fun τ => rfzPsi (rfzA P N1 N2 b D1) (rfzC2 P N1 N2) b (rfzRatio b D1 τ) - 1)
      atTop (𝓝 ((rfzA P N1 N2 b D1 + rfzC2 P N1 N2) ^ b - 1)) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have ha := rfzA_pos (b := b) hP hN1 hN12 hD1
  have hc2 := rfzC2_pos hP hN1 hN12
  have hcont : ContinuousAt (rfzPsi (rfzA P N1 N2 b D1) (rfzC2 P N1 N2) b) 1 :=
    (hasDerivAt_rfzPsi ha hc2 one_pos).continuousAt
  have hval : rfzPsi (rfzA P N1 N2 b D1) (rfzC2 P N1 N2) b 1 =
      (rfzA P N1 N2 b D1 + rfzC2 P N1 N2) ^ b := by
    unfold rfzPsi
    rw [mul_one, Real.one_rpow, mul_one]
    have hpos : 0 < rfzA P N1 N2 b D1 + rfzC2 P N1 N2 := by positivity
    rw [← Real.rpow_add_one hpos.ne']
    congr 1; ring
  have hlim := (hcont.tendsto.comp (rfzRatio_tendsto_one (b := b) (D1 := D1) hb0)).sub
    (tendsto_const_nhds (x := (1 : ℝ)))
  simpa only [Function.comp_def, Pi.sub_apply, hval] using hlim

/-- Strict concavity of `τ ↦ h(τ; D₁)` on `[0, ∞)` for `D₁ ∈ (0, 1)`. -/
lemma rfzH_strictConcaveOn {P N1 N2 b D1 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 < b) (hD1 : 0 < D1) (hD1_lt : D1 < 1) :
    StrictConcaveOn ℝ (Ici 0) (rfzH P N1 N2 b D1) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ ?_
  · intro τ hτ
    exact (hasDerivAt_rfzH hP hN1 hN12 hb hD1 hτ).continuousAt.continuousWithinAt
  · have hanti := rfzH_deriv_strictAntiOn hP hN1 hN12 hb hD1 hD1_lt
    intro τ1 hτ1 τ2 hτ2 hlt
    rw [interior_Ici] at hτ1 hτ2
    rw [(hasDerivAt_rfzH hP hN1 hN12 hb hD1 (le_of_lt hτ1)).deriv,
        (hasDerivAt_rfzH hP hN1 hN12 hb hD1 (le_of_lt hτ2)).deriv]
    exact hanti (mem_Ici.mpr (le_of_lt hτ1)) (mem_Ici.mpr (le_of_lt hτ2)) hlt

/-- Helper derivative of `F(x) = (a (1 + d₁ x)^{1/b} + c₂ (1 + x)^{1/b})^b` at `x = 0` when
`a + c₂ = 1`, stated over abstract reals to avoid `whnf` unfolding. -/
lemma hasDerivAt_rfzF (a c2 b d1 : ℝ) (hb0 : 0 < b) (hac : a + c2 = 1) :
    HasDerivAt (fun x => (a * (1 + d1 * x) ^ (1 / b) + c2 * (1 + x) ^ (1 / b)) ^ b)
      (a * d1 + c2) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => (1 + d1 * x) ^ (1 / b)) ((1 / b) * d1) 0 := by
    have hlin : HasDerivAt (fun x : ℝ => 1 + d1 * x) d1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d1).const_add (1 : ℝ)
    have h := hlin.rpow_const (p := 1 / b) (Or.inl (by norm_num))
    convert h using 1; simp; ring
  have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ (1 / b)) (1 / b) 0 := by
    have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have h := hlin.rpow_const (p := 1 / b) (Or.inl (by norm_num))
    convert h using 1; simp
  have hsum : HasDerivAt (fun x => a * (1 + d1 * x) ^ (1 / b) + c2 * (1 + x) ^ (1 / b))
      (a * ((1 / b) * d1) + c2 * (1 / b)) 0 := (h1.const_mul a).add (h2.const_mul c2)
  have hbase : a * (1 + d1 * (0 : ℝ)) ^ (1 / b) + c2 * (1 + (0 : ℝ)) ^ (1 / b) = 1 := by
    simpa using hac
  have hpow := hsum.rpow_const (p := b) (Or.inl (by rw [hbase]; exact one_ne_zero))
  convert hpow using 1
  rw [hbase, Real.one_rpow, mul_one]
  field_simp [hb0.ne']

/-- Limit of `h(τ; d₁)` as `τ → ∞` equals `((N₂ - N₁) + (P + N₁) d₁) / (P + N₂)`. -/
lemma rfzH_at_d1_tendsto {P N1 N2 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 < b) :
    Tendsto (rfzH P N1 N2 b (p2pLimit P N1 b)) atTop
      (𝓝 ((N2 - N1) / (P + N2) + ((P + N1) / (P + N2)) * p2pLimit P N1 b)) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  set d1 := p2pLimit P N1 b
  set a := rfzA P N1 N2 b d1
  set c2 := rfzC2 P N1 N2
  have ha_eq : a = (P + N1) / (P + N2) := rfzA_at_d1 hP hN1 hN12 hb0
  have hac : a + c2 = 1 := rfzA_add_c2_at_d1 hP hN1 hN12 hb0
  let F : ℝ → ℝ := fun x => (a * (1 + d1 * x) ^ (1 / b) + c2 * (1 + x) ^ (1 / b)) ^ b
  have hF0 : F 0 = 1 := by
    simp [F, hac]
  have hF_deriv : HasDerivAt F (a * d1 + c2) 0 := hasDerivAt_rfzF a c2 b d1 hb0 hac
  -- As τ → ∞, x = 1/τ → 0+ and h(τ; d1) = (F(1/τ) - F(0)) / (1/τ)
  have hslope : Tendsto (fun x => (F x - F 0) / x) (𝓝[≠] 0) (𝓝 (a * d1 + c2)) := by
    simpa [slope_def_field, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hF_deriv
  have hinv_tendsto : Tendsto (fun τ : ℝ => τ⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_inv_atTop_zero
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ; exact inv_ne_zero hτ.ne')
  have hlim := hslope.comp hinv_tendsto
  have hcongr : (fun τ : ℝ => (F τ⁻¹ - F 0) / τ⁻¹) =ᶠ[atTop] rfzH P N1 N2 b d1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [hF0, div_inv_eq_mul]
    unfold rfzH F
    have h1 : d1 + τ = τ * (1 + d1 * τ⁻¹) := by field_simp; ring
    have h2 : 1 + τ = τ * (1 + τ⁻¹) := by field_simp; ring
    have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
    have h1_pos : 0 ≤ 1 + d1 * τ⁻¹ := by positivity
    have h2_pos : 0 ≤ 1 + τ⁻¹ := by positivity
    rw [h1, h2, Real.mul_rpow hτ.le h1_pos, Real.mul_rpow hτ.le h2_pos]
    have hfac : a * (τ ^ (1 / b) * (1 + d1 * τ⁻¹) ^ (1 / b)) +
        c2 * (τ ^ (1 / b) * (1 + τ⁻¹) ^ (1 / b)) =
        τ ^ (1 / b) * (a * (1 + d1 * τ⁻¹) ^ (1 / b) + c2 * (1 + τ⁻¹) ^ (1 / b)) := by ring
    have hinner_nonneg : 0 ≤ a * (1 + d1 * τ⁻¹) ^ (1 / b) + c2 * (1 + τ⁻¹) ^ (1 / b) := by
      have ha_pos := rfzA_pos (b := b) hP hN1 hN12 hd1_pos
      have hc2_pos := rfzC2_pos hP hN1 hN12
      positivity
    rw [hfac, Real.mul_rpow (Real.rpow_nonneg hτ.le _) hinner_nonneg,
        ← Real.rpow_mul hτ.le, one_div_mul_cancel hb0.ne', Real.rpow_one]
    ring
  have hres := hlim.congr' hcongr
  convert hres using 2
  rw [ha_eq]; unfold c2 rfzC2; ring

/-- **Proposition 1, Part (a) (`prop:rfz-gap`, eqs. (23)–(24)):**
At `D₁ = d₁`, `D₂^{RFZ}(d₁) = (N₂ - N₁)/(P + N₂) + ((P + N₁)/(P + N₂)) d₁`, leaving a
strictly positive gap `(N₁/(P + N₂))(1 - (N₁/(P + N₁))^{b - 1}) > 0` below `N₂/(P + N₂)`. -/
theorem proposition1_part_a {P N1 N2 b : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 < b) :
    D2_RFZ P N1 N2 b (p2pLimit P N1 b) =
      (N2 - N1) / (P + N2) + ((P + N1) / (P + N2)) * p2pLimit P N1 b ∧
    N2 / (P + N2) - D2_RFZ P N1 N2 b (p2pLimit P N1 b) =
      (N1 / (P + N2)) * (1 - (N1 / (P + N1)) ^ (b - 1)) ∧
    0 < N2 / (P + N2) - D2_RFZ P N1 N2 b (p2pLimit P N1 b) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  set d1 := p2pLimit P N1 b
  have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
  have hd1_lt : d1 < 1 := p2pLimit_lt_one hP hN1 hb0
  have ha_pos := rfzA_pos (b := b) hP hN1 hN12 hd1_pos
  have hc2_pos := rfzC2_pos hP hN1 hN12
  have hac := rfzA_add_c2_at_d1 hP hN1 hN12 hb0
  -- h'(τ; d1) > 0 for all τ ≥ 0
  have hmono : StrictMonoOn (rfzH P N1 N2 b d1) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro τ hτ
      exact (hasDerivAt_rfzH hP hN1 hN12 hb hd1_pos hτ).continuousAt.continuousWithinAt
    · intro τ hτ
      rw [interior_Ici] at hτ
      rw [(hasDerivAt_rfzH hP hN1 hN12 hb hd1_pos hτ.le).deriv]
      have hr : 1 < rfzRatio b d1 τ := rfzRatio_gt_one hb0 hd1_pos hd1_lt (le_of_lt hτ)
      have hpsi_gt : rfzPsi (rfzA P N1 N2 b d1) (rfzC2 P N1 N2) b 1 <
          rfzPsi (rfzA P N1 N2 b d1) (rfzC2 P N1 N2) b (rfzRatio b d1 τ) :=
        rfzPsi_strictMonoOn ha_pos hc2_pos hb (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr
      have hpsi1 : rfzPsi (rfzA P N1 N2 b d1) (rfzC2 P N1 N2) b 1 = 1 := by
        unfold rfzPsi
        rw [mul_one, Real.one_rpow, mul_one, ← Real.rpow_add_one (by rw [hac]; exact one_ne_zero)]
        have : b - 1 + 1 = b := by ring
        rw [this, hac, Real.one_rpow]
      linarith
  set L := (N2 - N1) / (P + N2) + ((P + N1) / (P + N2)) * d1
  have hlim : Tendsto (rfzH P N1 N2 b d1) atTop (𝓝 L) := rfzH_at_d1_tendsto hP hN1 hN12 hb
  -- Every h(τ; d1) ≤ L for τ ≥ 0
  have hle_L : ∀ τ ≥ (0 : ℝ), rfzH P N1 N2 b d1 τ ≤ L := by
    intro τ hτ
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop τ] with s hs
    exact hmono.monotoneOn (mem_Ici.mpr hτ) (mem_Ici.mpr (hτ.trans hs)) hs
  -- Therefore sSup (h '' Ici 0) = L
  have hsup : D2_RFZ P N1 N2 b d1 = L := by
    unfold D2_RFZ
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨rfzH P N1 N2 b d1 0, 0, mem_Ici.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      exact hle_L τ hτ
    · refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
      refine le_csSup ?_ ⟨τ, hτ, rfl⟩
      exact ⟨L, by rintro _ ⟨s, hs, rfl⟩; exact hle_L s hs⟩
  -- Gap identity and strict positivity
  have hgap : N2 / (P + N2) - L = (N1 / (P + N2)) * (1 - (N1 / (P + N1)) ^ (b - 1)) := by
    have hd1_eq : d1 = (N1 / (P + N1)) ^ b := p2pLimit_eq_ratio_rpow hP hN1
    have hsplit : (N1 / (P + N1)) ^ b = (N1 / (P + N1)) * (N1 / (P + N1)) ^ (b - 1) := by
      have hpos : 0 < N1 / (P + N1) := div_pos hN1 (by linarith)
      rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (b - 1) ≠ 0)]
      congr 1; ring
    have hPN1 : P + N1 ≠ 0 := by linarith
    have hPN2 : P + N2 ≠ 0 := by linarith
    change N2 / (P + N2) - ((N2 - N1) / (P + N2) + (P + N1) / (P + N2) * d1) = _
    rw [hd1_eq, hsplit]
    field_simp
    ring
  have hgap_pos : 0 < (N1 / (P + N2)) * (1 - (N1 / (P + N1)) ^ (b - 1)) := by
    have h1 : 0 < N1 / (P + N2) := div_pos hN1 (by linarith)
    have hbase : N1 / (P + N1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h2 : (N1 / (P + N1)) ^ (b - 1) < 1 :=
      Real.rpow_lt_one (by positivity) hbase (by linarith)
    exact mul_pos h1 (by linarith)
  exact ⟨hsup, by rw [hsup]; exact hgap, by rw [hsup, hgap]; exact hgap_pos⟩

/-- **Proposition 1, Part (b) (`prop:rfz-gap`):**
For every `D₁ ∈ (d₁, 1)`, `τ ↦ h(τ; D₁)` is strictly concave on `[0, ∞)`, satisfies
`lim_{τ → ∞} h'(τ; D₁) < 0`, and attains its unique global maximum on `[0, ∞)` at a finite
`τ* ∈ [0, ∞)`. -/
theorem proposition1_part_b {P N1 N2 b D1 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 < b)
    (hD1_gt : p2pLimit P N1 b < D1) (hD1_lt : D1 < 1) :
    StrictConcaveOn ℝ (Ici 0) (rfzH P N1 N2 b D1) ∧
    (∃ L < 0, Tendsto (deriv (rfzH P N1 N2 b D1)) atTop (𝓝 L)) ∧
    ∃! τStar : ℝ, τStar ∈ Ici (0 : ℝ) ∧
      ∀ τ ∈ Ici (0 : ℝ), rfzH P N1 N2 b D1 τ ≤ rfzH P N1 N2 b D1 τStar := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hd1_pos : 0 < p2pLimit P N1 b := p2pLimit_pos hP hN1
  have hD1_pos : 0 < D1 := lt_trans hd1_pos hD1_gt
  have hconc := rfzH_strictConcaveOn hP hN1 hN12 hb hD1_pos hD1_lt
  set L := (rfzA P N1 N2 b D1 + rfzC2 P N1 N2) ^ b - 1
  have hL_neg : L < 0 := by
    have ha_lt : rfzA P N1 N2 b D1 < rfzA P N1 N2 b (p2pLimit P N1 b) :=
      rfzA_strictAnti hP hN1 hN12 hb0 hd1_pos hD1_gt
    have hac_lt : rfzA P N1 N2 b D1 + rfzC2 P N1 N2 < 1 := by
      linarith [rfzA_add_c2_at_d1 hP hN1 hN12 hb0]
    have hac_pos : 0 < rfzA P N1 N2 b D1 + rfzC2 P N1 N2 :=
      add_pos (rfzA_pos hP hN1 hN12 hD1_pos) (rfzC2_pos hP hN1 hN12)
    have hpow_lt : (rfzA P N1 N2 b D1 + rfzC2 P N1 N2) ^ b < 1 :=
      Real.rpow_lt_one hac_pos.le hac_lt hb0
    linarith
  have hderiv_lim : Tendsto (deriv (rfzH P N1 N2 b D1)) atTop (𝓝 L) := by
    have h1 := rfzH_deriv_tendsto hP hN1 hN12 hb hD1_pos
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact (hasDerivAt_rfzH hP hN1 hN12 hb hD1_pos hτ).deriv.symm
  -- Existence of a finite global maximizer τ* ∈ [0, ∞)
  have hex_max : ∃ τStar ∈ Ici (0 : ℝ),
      ∀ τ ∈ Ici (0 : ℝ), rfzH P N1 N2 b D1 τ ≤ rfzH P N1 N2 b D1 τStar := by
    -- Since deriv h → L < 0, there exists R > 0 such that deriv h ≤ L/2 < 0 on [R, ∞)
    have hev := (tendsto_order.mp hderiv_lim).2 (L / 2) (by linarith)
    rw [eventually_atTop] at hev
    obtain ⟨R0, hR0⟩ := hev
    set R := max R0 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hcont : ContinuousOn (rfzH P N1 N2 b D1) (Icc 0 R) := by
      intro τ hτ
      exact (hasDerivAt_rfzH hP hN1 hN12 hb hD1_pos hτ.1).continuousAt.continuousWithinAt
    obtain ⟨τStar, hτStar_mem, hτStar_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hR_pos.le⟩ hcont
    refine ⟨τStar, hτStar_mem.1, fun τ hτ => ?_⟩
    by_cases hle : τ ≤ R
    · exact hτStar_max ⟨hτ, hle⟩
    · push Not at hle
      -- For τ > R, h is decreasing on [R, τ], so h(τ) ≤ h(R) ≤ h(τStar)
      have hanti : AntitoneOn (rfzH P N1 N2 b D1) (Ici R) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici R) ?_ ?_ ?_
        · intro x hx
          exact (hasDerivAt_rfzH hP hN1 hN12 hb hD1_pos (hR_pos.le.trans hx)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          exact (hasDerivAt_rfzH hP hN1 hN12 hb hD1_pos (hR_pos.le.trans hx.le)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hxR0 : R0 ≤ x := (le_max_left R0 1).trans hx.le
          linarith [hR0 x hxR0]
      exact (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_of_lt hle)) (le_of_lt hle)).trans (hτStar_max ⟨hR_pos.le, le_rfl⟩)
  -- Uniqueness from strict concavity
  obtain ⟨τStar, hτStar_mem, hτStar_max⟩ := hex_max
  refine ⟨hconc, ⟨L, hL_neg, hderiv_lim⟩, ⟨τStar, ⟨hτStar_mem, hτStar_max⟩, ?_⟩⟩
  rintro τ' ⟨hτ'_mem, hτ'_max⟩
  by_contra hne
  have hmid_gt : rfzH P N1 N2 b D1 τStar <
      rfzH P N1 N2 b D1 ((1 / 2 : ℝ) * τStar + (1 / 2 : ℝ) * τ') := by
    have hlt := hconc.2 hτStar_mem hτ'_mem (Ne.symm hne) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have heq : rfzH P N1 N2 b D1 τ' = rfzH P N1 N2 b D1 τStar :=
      le_antisymm (hτStar_max τ' hτ'_mem) (hτ'_max τStar hτStar_mem)
    simp only [smul_eq_mul] at hlt
    linarith
  have hmid_mem : (1 / 2 : ℝ) * τStar + (1 / 2 : ℝ) * τ' ∈ Ici (0 : ℝ) := by
    have h1 : 0 ≤ τStar := hτStar_mem
    have h2 : 0 ≤ τ' := hτ'_mem
    change 0 ≤ (1 / 2 : ℝ) * τStar + (1 / 2 : ℝ) * τ'
    linarith
  linarith [hτStar_max _ hmid_mem]

/-- Monotonicity of `D₂^{RFZ}(D₁)` in `D₁ ≥ d₁`: `D₂^{RFZ}(D₁) ≤ D₂^{RFZ}(d₁)`. -/
lemma D2_RFZ_le_at_d1 {P N1 N2 b D1 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 1 < b)
    (hD1_ge : p2pLimit P N1 b ≤ D1) :
    D2_RFZ P N1 N2 b D1 ≤ D2_RFZ P N1 N2 b (p2pLimit P N1 b) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  set d1 := p2pLimit P N1 b
  have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
  have hD1_pos : 0 < D1 := lt_of_lt_of_le hd1_pos hD1_ge
  have hpart_a := (proposition1_part_a hP hN1 hN12 hb).1
  -- For every τ ≥ 0, h(τ; D1) ≤ h(τ; d1) because a(D1) (D1 + τ)^{1/b} = (N1/(P+N2)) (1 + τ/D1)^{1/b}
  have hpointwise : ∀ τ ≥ (0 : ℝ), rfzH P N1 N2 b D1 τ ≤ rfzH P N1 N2 b d1 τ := by
    intro τ hτ
    unfold rfzH rfzA
    have hterm : (N1 / (P + N2)) * D1 ^ (-1 / b) * (D1 + τ) ^ (1 / b) ≤
        (N1 / (P + N2)) * d1 ^ (-1 / b) * (d1 + τ) ^ (1 / b) := by
      have hcoeff : 0 < N1 / (P + N2) := div_pos hN1 (by linarith)
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hcoeff.le
      have hrew : ∀ x > (0 : ℝ), x ^ (-1 / b) * (x + τ) ^ (1 / b) = (1 + τ / x) ^ (1 / b) := by
        intro x hx
        have h1 : x ^ (-1 / b) = (x⁻¹) ^ (1 / b) := by
          rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_div]
        rw [h1, ← Real.mul_rpow (inv_nonneg.mpr hx.le) (by linarith)]
        congr 1; field_simp
      rw [hrew D1 hD1_pos, hrew d1 hd1_pos]
      refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg zero_le_one hb0.le)
      have : τ / D1 ≤ τ / d1 := div_le_div_of_nonneg_left hτ hd1_pos hD1_ge
      linarith
    have hnonneg : 0 ≤ (N1 / (P + N2)) * D1 ^ (-1 / b) * (D1 + τ) ^ (1 / b) +
        rfzC2 P N1 N2 * (1 + τ) ^ (1 / b) := by
      have hc2 := rfzC2_pos hP hN1 hN12
      have ha := rfzA_pos (b := b) hP hN1 hN12 hD1_pos
      unfold rfzA at ha
      positivity
    have hpow := Real.rpow_le_rpow hnonneg (add_le_add_left hterm _) hb0.le
    linarith
  unfold D2_RFZ
  refine csSup_le ⟨rfzH P N1 N2 b D1 0, 0, mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have hle_sup : rfzH P N1 N2 b d1 τ ≤ D2_RFZ P N1 N2 b d1 := by
    rw [hpart_a]
    refine ge_of_tendsto (rfzH_at_d1_tendsto hP hN1 hN12 hb) ?_
    filter_upwards [eventually_ge_atTop τ] with s hs
    have hhd1_lt := p2pLimit_lt_one hP hN1 hb0
    have hmono : StrictMonoOn (rfzH P N1 N2 b d1) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun x hx => (hasDerivAt_rfzH hP hN1 hN12 hb hd1_pos hx).continuousAt.continuousWithinAt) ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_rfzH hP hN1 hN12 hb hd1_pos hx.le).deriv]
      have hr := rfzRatio_gt_one hb0 hd1_pos hhd1_lt (le_of_lt hx)
      have hpsi_gt := rfzPsi_strictMonoOn (rfzA_pos (b := b) hP hN1 hN12 hd1_pos)
        (rfzC2_pos hP hN1 hN12) hb (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr
      have hac := rfzA_add_c2_at_d1 hP hN1 hN12 hb0
      have hpsi1 : rfzPsi (rfzA P N1 N2 b d1) (rfzC2 P N1 N2) b 1 = 1 := by
        unfold rfzPsi
        rw [mul_one, Real.one_rpow, mul_one, ← Real.rpow_add_one (by rw [hac]; exact one_ne_zero)]
        have : b - 1 + 1 = b := by ring
        rw [this, hac, Real.one_rpow]
      linarith
    exact hmono.monotoneOn (mem_Ici.mpr hτ) (mem_Ici.mpr (hτ.trans hs)) hs
  exact (hpointwise τ hτ).trans hle_sup

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
