import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.MatrixPsd
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CitedInputs

/-!
# Lemma 2: Properties of `x_±(M, d)` and Rank-`n` Projected Variance Bounds

Proves Lemma 2 (`lem:rank-proj`) of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex`:

1. **Part (a) (Pure Mathlib real analysis):**
   - `xFeasible_iff_Mcurve`: exact characterization `x ∈ xFeasible b M d ↔ 0 < x ∧ Mcurve b d x ≤ M`;
   - `xPlus_homog`, `xMinus_homog`: degree-1 homogeneity `x_±(λ M, λ d) = λ x_±(M, d)`;
   - `xPlus_strictMono_M`, `xPlus_strictAnti_d`, `xMinus_strictAnti_M`, `xMinus_strictMono_d`;
   - `b_mul_xPlus_strictConcaveOn` and `hasDerivAt_b_mul_xPlus`: strict concavity of
     `M ↦ b x_+(M, d)` on `[d, ∞)` and exact derivative `(1 - (d / x_+(M, d))^{1/(1-b)})⁻¹ > 1`;
   - `xPlus_half_eq`, `xMinus_half_eq`: closed form `M ± √(M² - d²)` for `b = 1/2`.
2. **Part (b) (Fischer–AM–GM–Jensen projected variance inequalities):**
   - `lemma2_part_b_QA_upper`: `(1/k) E[Tr(Q A)] ≤ b x_+(m(t, s), d(s)/(1 + t))`;
   - `lemma2_part_b_QA1_lower`: `(1/k) E[Tr(Q A₁)] ≥ b x_-(D₁, d₁) / (1 + t D₁)`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-! ### 1. The Generating Curve `M(x) = b x + (1 - b) d^{1/(1-b)} x^{-b/(1-b)}` -/

/-- Generating curve `M(x) = b x + (1 - b) d^{1/(1-b)} x^{-b/(1-b)}` for `0 < b < 1`, `d > 0`, `x > 0`. -/
def Mcurve (b d x : ℝ) : ℝ :=
  b * x + (1 - b) * d ^ (1 / (1 - b)) * x ^ (-b / (1 - b))

lemma Mcurve_at_d {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    Mcurve b d d = d := by
  unfold Mcurve
  have h1b : 1 - b ≠ 0 := by linarith
  rw [mul_assoc, ← Real.rpow_add hd]
  have hexp : 1 / (1 - b) + -b / (1 - b) = 1 := by field_simp; ring
  rw [hexp, Real.rpow_one]
  ring

lemma Mcurve_homog {b d x lam : ℝ} (hb1 : b < 1) (hd : 0 < d) (hx : 0 < x) (hlam : 0 < lam) :
    Mcurve b (lam * d) (lam * x) = lam * Mcurve b d x := by
  unfold Mcurve
  have h1b : 1 - b ≠ 0 := by linarith
  rw [Real.mul_rpow hlam.le hd.le, Real.mul_rpow hlam.le hx.le]
  have hpow : lam ^ (1 / (1 - b)) * lam ^ (-b / (1 - b)) = lam := by
    rw [← Real.rpow_add hlam]
    have : 1 / (1 - b) + -b / (1 - b) = 1 := by field_simp; ring
    rw [this, Real.rpow_one]
  calc b * (lam * x) + (1 - b) * (lam ^ (1 / (1 - b)) * d ^ (1 / (1 - b))) *
        (lam ^ (-b / (1 - b)) * x ^ (-b / (1 - b)))
      = lam * (b * x) + (lam ^ (1 / (1 - b)) * lam ^ (-b / (1 - b))) *
          ((1 - b) * d ^ (1 / (1 - b)) * x ^ (-b / (1 - b))) := by ring
    _ = lam * (b * x + (1 - b) * d ^ (1 / (1 - b)) * x ^ (-b / (1 - b))) := by
        rw [hpow]; ring

/-- First derivative `M'(x) = b (1 - (d / x)^{1/(1-b)})`. -/
lemma hasDerivAt_Mcurve {b d x : ℝ} (hb1 : b < 1) (hd : 0 < d) (hx : 0 < x) :
    HasDerivAt (Mcurve b d) (b * (1 - (d / x) ^ (1 / (1 - b)))) x := by
  unfold Mcurve
  have h1b : 1 - b ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => b * t) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  have h2 : HasDerivAt (fun t => t ^ (-b / (1 - b)))
      ((-b / (1 - b)) * x ^ (-b / (1 - b) - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (p := -b / (1 - b)) (Or.inl hx.ne')
  have htot := h1.add (h2.const_mul ((1 - b) * d ^ (1 / (1 - b))))
  convert htot using 1
  have hexp : -b / (1 - b) - 1 = -(1 / (1 - b)) := by field_simp; ring
  rw [hexp, Real.div_rpow hd.le hx.le, Real.rpow_neg hx.le]
  field_simp
  ring

/-- Second derivative `M''(x) = (b / (1 - b)) d^{1/(1-b)} x^{-(2-b)/(1-b)} > 0`. -/
lemma hasDerivAt_Mcurve_deriv {b d x : ℝ} (hb1 : b < 1) (hd : 0 < d) (hx : 0 < x) :
    HasDerivAt (fun t => b * (1 - (d / t) ^ (1 / (1 - b))))
      ((b / (1 - b)) * d ^ (1 / (1 - b)) * x ^ (-(2 - b) / (1 - b))) x := by
  have h1b : 1 - b ≠ 0 := by linarith
  have hrew : (fun t => b * (1 - (d / t) ^ (1 / (1 - b)))) =ᶠ[𝓝 x]
      (fun t => b - b * d ^ (1 / (1 - b)) * t ^ (-(1 / (1 - b)))) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [Real.div_rpow hd.le ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]
    ring
  have hpow : HasDerivAt (fun t => t ^ (-(1 / (1 - b))))
      ((-(1 / (1 - b))) * x ^ (-(1 / (1 - b)) - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (p := -(1 / (1 - b))) (Or.inl hx.ne')
  have hderiv := ((hasDerivAt_const x b).sub (hpow.const_mul (b * d ^ (1 / (1 - b))))).congr_of_eventuallyEq hrew
  convert hderiv using 1
  have hexp : -(1 / (1 - b)) - 1 = -(2 - b) / (1 - b) := by field_simp; ring
  rw [hexp]
  field_simp
  ring

lemma Mcurve_strictMonoOn_right {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    StrictMonoOn (Mcurve b d) (Ici d) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici d) ?_ ?_
  · intro x hx
    exact (hasDerivAt_Mcurve hb1 hd (lt_of_lt_of_le hd hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans hd hx
    rw [(hasDerivAt_Mcurve hb1 hd hx_pos).deriv]
    have hlt : (d / x) ^ (1 / (1 - b)) < 1 :=
      Real.rpow_lt_one (div_nonneg hd.le hx_pos.le) ((div_lt_one hx_pos).mpr hx) (div_pos one_pos (by linarith))
    exact mul_pos hb0 (by linarith)

lemma Mcurve_strictAntiOn_left {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    StrictAntiOn (Mcurve b d) (Ioc 0 d) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 d) ?_ ?_
  · intro x hx
    exact (hasDerivAt_Mcurve hb1 hd hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_Mcurve hb1 hd hx.1).deriv]
    have hgt : 1 < (d / x) ^ (1 / (1 - b)) :=
      Real.one_lt_rpow ((one_lt_div hx.1).mpr hx.2) (div_pos one_pos (by linarith))
    exact mul_neg_of_pos_of_neg hb0 (by linarith)

lemma Mcurve_strictConvexOn {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    StrictConvexOn ℝ (Ioi 0) (Mcurve b d) := by
  have hmono : StrictMonoOn (deriv (Mcurve b d)) (interior (Ioi (0 : ℝ))) := by
    have hm : StrictMonoOn (fun t => b * (1 - (d / t) ^ (1 / (1 - b)))) (Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
      · intro x hx
        exact (hasDerivAt_Mcurve_deriv hb1 hd hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(hasDerivAt_Mcurve_deriv hb1 hd hx).deriv]
        have h1b : 0 < 1 - b := by linarith
        have hx0 : 0 < x := hx
        positivity
    intro x hx y hy hxy
    rw [interior_Ioi] at hx hy
    rw [(hasDerivAt_Mcurve hb1 hd hx).deriv, (hasDerivAt_Mcurve hb1 hd hy).deriv]
    exact hm hx hy hxy
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 0) fun x hx =>
    (hasDerivAt_Mcurve hb1 hd hx).continuousAt.continuousWithinAt

lemma Mcurve_tendsto_atTop {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    Tendsto (Mcurve b d) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hb0)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  unfold Mcurve
  have h1b : 0 < 1 - b := by linarith
  have h2 : 0 ≤ (1 - b) * d ^ (1 / (1 - b)) * x ^ (-b / (1 - b)) := by positivity
  simp only [id_eq]
  linarith

lemma Mcurve_tendsto_zero {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    Tendsto (Mcurve b d) (𝓝[>] 0) atTop := by
  have h1b : 0 < 1 - b := by linarith
  have hcoeff : 0 < (1 - b) * d ^ (1 / (1 - b)) := by positivity
  have hpow : Tendsto (fun x : ℝ => x ^ (-b / (1 - b))) (𝓝[>] 0) atTop := by
    have hrew : (fun x : ℝ => x ^ (-b / (1 - b))) =ᶠ[𝓝[>] 0]
        (fun x : ℝ => (x ^ (b / (1 - b)))⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [← Real.rpow_neg (le_of_lt hx), neg_div]
    refine Tendsto.congr' hrew.symm ?_
    refine Tendsto.inv_tendsto_nhdsGT_zero ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun x : ℝ => x ^ (b / (1 - b))) 0 :=
        (Real.continuous_rpow_const (by positivity : 0 ≤ b / (1 - b))).continuousAt
      have h0 : (0 : ℝ) ^ (b / (1 - b)) = 0 := Real.zero_rpow (div_pos hb0 h1b).ne'
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [h0] at h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.rpow_pos_of_pos hx _
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ (hpow.const_mul_atTop hcoeff)
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold Mcurve
  linarith [mul_pos hb0 hx]

/-- Exact equivalence between `x ∈ xFeasible b M d` and `0 < x ∧ Mcurve b d x ≤ M`. -/
lemma mem_xFeasible_iff {b M d x : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    x ∈ xFeasible b M d ↔ 0 < x ∧ Mcurve b d x ≤ M := by
  have h1b : 0 < 1 - b := by linarith
  constructor
  · rintro ⟨hx, y, hy, hlin, hgeom⟩
    refine ⟨hx, ?_⟩
    have hy_ge : d ^ (1 / (1 - b)) * x ^ (-b / (1 - b)) ≤ y := by
      have h1 : d / x ^ b ≤ y ^ (1 - b) := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hx b)]
        linarith
      have h2 := Real.rpow_le_rpow (div_nonneg hd.le (Real.rpow_nonneg hx.le b)) h1 (div_nonneg zero_le_one h1b.le)
      rw [← Real.rpow_mul hy.le, mul_one_div_cancel h1b.ne', Real.rpow_one] at h2
      rw [Real.div_rpow hd.le (Real.rpow_nonneg hx.le b), ← Real.rpow_mul hx.le] at h2
      have hdiv : d ^ (1 / (1 - b)) / x ^ (b * (1 / (1 - b))) =
          d ^ (1 / (1 - b)) * x ^ (-b / (1 - b)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx.le]
        congr 2; ring
      rwa [hdiv] at h2
    unfold Mcurve
    nlinarith
  · rintro ⟨hx, hM⟩
    refine ⟨hx, d ^ (1 / (1 - b)) * x ^ (-b / (1 - b)), by positivity, ?_, ?_⟩
    · unfold Mcurve at hM; linarith
    · rw [Real.mul_rpow (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hx.le _),
          ← Real.rpow_mul hd.le, ← Real.rpow_mul hx.le,
          one_div_mul_cancel h1b.ne', Real.rpow_one]
      have hneg : -b / (1 - b) * (1 - b) = -b := by field_simp
      rw [hneg, mul_comm (d) (x ^ (-b)), ← mul_assoc, ← Real.rpow_add hx, add_neg_cancel,
          Real.rpow_zero, one_mul]

/-! ### 2. Exact Root Characterization and Analytic Properties of `x_±(M, d)` -/

/-- Existence of the upper root `x_+ ≥ d` and lower root `x_- ∈ (0, d]` of `Mcurve b d x = M`. -/
lemma exists_xPlus_root {b M d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d ≤ M) :
    ∃ x : ℝ, d ≤ x ∧ Mcurve b d x = M := by
  have hcont : ContinuousOn (Mcurve b d) (Ici d) := fun x hx =>
    (hasDerivAt_Mcurve hb1 hd (lt_of_lt_of_le hd hx)).continuousAt.continuousWithinAt
  have himg := intermediate_value_Ici' (a := d) (f := Mcurve b d) hcont
  -- Since Mcurve b d x → ∞, there is some R ≥ d with M ≤ Mcurve b d R
  obtain ⟨R, hR⟩ := (tendsto_atTop.mp (Mcurve_tendsto_atTop hb0 hb1 hd) M).exists
  have hR' : ∃ y ≥ d, M ≤ Mcurve b d y := by
    obtain ⟨y, hy1, hy2⟩ := ((eventually_ge_atTop d).and (tendsto_atTop.mp (Mcurve_tendsto_atTop hb0 hb1 hd) M)).exists
    exact ⟨y, hy1, hy2⟩
  obtain ⟨y, hyd, hMy⟩ := hR'
  have hcont_Icc : ContinuousOn (Mcurve b d) (Icc d y) := hcont.mono Icc_subset_Ici_self
  have hmem : M ∈ Icc (Mcurve b d d) (Mcurve b d y) := by
    rw [Mcurve_at_d hb0 hb1 hd]; exact ⟨hMd, hMy⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hyd hcont_Icc hmem
  exact ⟨x, hx_mem.1, hx_eq⟩

lemma exists_xMinus_root {b M d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d ≤ M) :
    ∃ x : ℝ, 0 < x ∧ x ≤ d ∧ Mcurve b d x = M := by
  obtain ⟨a, ha_pos, ha_le, hMa⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ d ∧ M ≤ Mcurve b d a := by
    have h0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    have h1 := tendsto_atTop.mp (Mcurve_tendsto_zero hb0 hb1 hd) M
    have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ d := eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hd)
    obtain ⟨a, ha_pos, hMa, ha_le⟩ := (h0.and (h1.and h2)).exists
    exact ⟨a, ha_pos, ha_le, hMa⟩
  have hcont : ContinuousOn (Mcurve b d) (Icc a d) := fun x hx =>
    (hasDerivAt_Mcurve hb1 hd (lt_of_lt_of_le ha_pos hx.1)).continuousAt.continuousWithinAt
  have hmem : M ∈ Icc (Mcurve b d d) (Mcurve b d a) := by
    rw [Mcurve_at_d hb0 hb1 hd]; exact ⟨hMd, hMa⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' ha_le hcont hmem
  exact ⟨x, lt_of_lt_of_le ha_pos hx_mem.1, hx_mem.2, hx_eq⟩

/-- `xPlus b M d` satisfies `d ≤ xPlus b M d` and `Mcurve b d (xPlus b M d) = M`. -/
lemma xPlus_spec {b M d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d ≤ M) :
    d ≤ xPlus b M d ∧ Mcurve b d (xPlus b M d) = M := by
  obtain ⟨x0, hx0_ge, hx0_eq⟩ := exists_xPlus_root hb0 hb1 hd hMd
  have hx0_mem : x0 ∈ xFeasible b M d :=
    (mem_xFeasible_iff hb0 hb1 hd).mpr ⟨lt_of_lt_of_le hd hx0_ge, hx0_eq.le⟩
  have hupper : ∀ x ∈ xFeasible b M d, x ≤ x0 := by
    intro x hx
    rw [mem_xFeasible_iff hb0 hb1 hd] at hx
    by_contra hgt
    push_neg at hgt
    have hlt := Mcurve_strictMonoOn_right hb0 hb1 hd hx0_ge (hx0_ge.trans hgt.le) hgt
    linarith
  have hsup : xPlus b M d = x0 := by
    unfold xPlus
    exact le_antisymm (csSup_le ⟨x0, hx0_mem⟩ hupper) (le_csSup ⟨x0, hupper⟩ hx0_mem)
  rw [hsup]
  exact ⟨hx0_ge, hx0_eq⟩

/-- `xMinus b M d` satisfies `0 < xMinus b M d ≤ d` and `Mcurve b d (xMinus b M d) = M`. -/
lemma xMinus_spec {b M d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d ≤ M) :
    0 < xMinus b M d ∧ xMinus b M d ≤ d ∧ Mcurve b d (xMinus b M d) = M := by
  obtain ⟨x0, hx0_pos, hx0_le, hx0_eq⟩ := exists_xMinus_root hb0 hb1 hd hMd
  have hx0_mem : x0 ∈ xFeasible b M d :=
    (mem_xFeasible_iff hb0 hb1 hd).mpr ⟨hx0_pos, hx0_eq.le⟩
  have hlower : ∀ x ∈ xFeasible b M d, x0 ≤ x := by
    intro x hx
    rw [mem_xFeasible_iff hb0 hb1 hd] at hx
    by_contra hlt
    push_neg at hlt
    have hgt := Mcurve_strictAntiOn_left hb0 hb1 hd ⟨hx.1, hlt.le.trans hx0_le⟩ ⟨hx0_pos, hx0_le⟩ hlt
    linarith
  have hinf : xMinus b M d = x0 := by
    unfold xMinus
    exact le_antisymm (csInf_le ⟨x0, hlower⟩ hx0_mem) (le_csInf ⟨x0, hx0_mem⟩ hlower)
  rw [hinf]
  exact ⟨hx0_pos, hx0_le, hx0_eq⟩

lemma xPlus_eq_of_Mcurve {b M d x : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d)
    (hx_ge : d ≤ x) (hx_eq : Mcurve b d x = M) : xPlus b M d = x := by
  have hMd : d ≤ M := calc
    d = Mcurve b d d := (Mcurve_at_d hb0 hb1 hd).symm
    _ ≤ Mcurve b d x := (Mcurve_strictMonoOn_right hb0 hb1 hd).monotoneOn (mem_Ici.mpr le_rfl) hx_ge hx_ge
    _ = M := hx_eq
  obtain ⟨hge, heq⟩ := xPlus_spec hb0 hb1 hd hMd
  exact (Mcurve_strictMonoOn_right hb0 hb1 hd).injOn hge hx_ge (heq.trans hx_eq.symm)

lemma xMinus_eq_of_Mcurve {b M d x : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d)
    (hx_pos : 0 < x) (hx_le : x ≤ d) (hx_eq : Mcurve b d x = M) : xMinus b M d = x := by
  have hMd : d ≤ M := calc
    d = Mcurve b d d := (Mcurve_at_d hb0 hb1 hd).symm
    _ ≤ Mcurve b d x := (Mcurve_strictAntiOn_left hb0 hb1 hd).antitoneOn ⟨hx_pos, hx_le⟩ ⟨hd, le_rfl⟩ hx_le
    _ = M := hx_eq
  obtain ⟨hpos, hle, heq⟩ := xMinus_spec hb0 hb1 hd hMd
  exact (Mcurve_strictAntiOn_left hb0 hb1 hd).injOn ⟨hpos, hle⟩ ⟨hx_pos, hx_le⟩ (heq.trans hx_eq.symm)

lemma xPlus_self {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    xPlus b d d = d :=
  xPlus_eq_of_Mcurve hb0 hb1 hd le_rfl (Mcurve_at_d hb0 hb1 hd)

lemma xMinus_self {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    xMinus b d d = d :=
  xMinus_eq_of_Mcurve hb0 hb1 hd hd le_rfl (Mcurve_at_d hb0 hb1 hd)

lemma xPlus_gt_d {b M d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d < M) :
    d < xPlus b M d := by
  obtain ⟨hge, heq⟩ := xPlus_spec hb0 hb1 hd hMd.le
  refine lt_of_le_of_ne hge ?_
  intro h
  rw [← h, Mcurve_at_d hb0 hb1 hd] at heq
  linarith

lemma xPlus_le_M_div_b {b M d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d ≤ M) :
    xPlus b M d ≤ M / b := by
  obtain ⟨hge, heq⟩ := xPlus_spec hb0 hb1 hd hMd
  have hx_pos : 0 < xPlus b M d := lt_of_lt_of_le hd hge
  unfold Mcurve at heq
  have h1b : 0 < 1 - b := by linarith
  have hterm : 0 < (1 - b) * d ^ (1 / (1 - b)) * (xPlus b M d) ^ (-b / (1 - b)) := by positivity
  rw [le_div_iff₀ hb0]
  linarith

lemma xPlus_ge_M {b M d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d ≤ M) :
    M ≤ xPlus b M d := by
  obtain ⟨hge, heq⟩ := xPlus_spec hb0 hb1 hd hMd
  have hx_pos : 0 < xPlus b M d := lt_of_lt_of_le hd hge
  have h1b : 0 < 1 - b := by linarith
  have hle : d ^ (1 / (1 - b)) * (xPlus b M d) ^ (-b / (1 - b)) ≤ xPlus b M d := by
    have hpow : (d / xPlus b M d) ^ (1 / (1 - b)) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hd.le hx_pos.le) ((div_le_one hx_pos).mpr hge) (div_nonneg zero_le_one h1b.le)
    rw [Real.div_rpow hd.le hx_pos.le, div_le_one (Real.rpow_pos_of_pos hx_pos _)] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx_pos.le (-b / (1 - b)))
    rw [← Real.rpow_add hx_pos] at hmul
    have hexp : 1 / (1 - b) + -b / (1 - b) = 1 := by field_simp; ring
    rwa [hexp, Real.rpow_one] at hmul
  unfold Mcurve at heq
  nlinarith

lemma le_xPlus_of_mem {b M d x : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d ≤ M)
    (hx : x ∈ xFeasible b M d) : x ≤ xPlus b M d := by
  obtain ⟨hge, heq⟩ := xPlus_spec hb0 hb1 hd hMd
  have hupper : ∀ z ∈ xFeasible b M d, z ≤ xPlus b M d := by
    intro z hz
    rw [mem_xFeasible_iff hb0 hb1 hd] at hz
    by_contra hgt; push_neg at hgt
    have := Mcurve_strictMonoOn_right hb0 hb1 hd hge (hge.trans hgt.le) hgt
    linarith
  exact hupper x hx

lemma xMinus_le_of_mem {b M d x : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d ≤ M)
    (hx : x ∈ xFeasible b M d) : xMinus b M d ≤ x := by
  obtain ⟨hpos, hle, heq⟩ := xMinus_spec hb0 hb1 hd hMd
  rw [mem_xFeasible_iff hb0 hb1 hd] at hx
  by_contra hlt; push_neg at hlt
  have := Mcurve_strictAntiOn_left hb0 hb1 hd ⟨hx.1, hlt.le.trans hle⟩ ⟨hpos, hle⟩ hlt
  linarith

/-- **Lemma 2, Part (a) — Degree-1 homogeneity of `x_+` and `x_-`.** -/
lemma xPlus_homog {b M d lam : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d ≤ M)
    (hlam : 0 < lam) :
    xPlus b (lam * M) (lam * d) = lam * xPlus b M d := by
  obtain ⟨hge, heq⟩ := xPlus_spec hb0 hb1 hd hMd
  refine xPlus_eq_of_Mcurve hb0 hb1 (mul_pos hlam hd) (mul_le_mul_of_nonneg_left hge hlam.le) ?_
  rw [Mcurve_homog hb1 hd (lt_of_lt_of_le hd hge) hlam, heq]

lemma xMinus_homog {b M d lam : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d ≤ M)
    (hlam : 0 < lam) :
    xMinus b (lam * M) (lam * d) = lam * xMinus b M d := by
  obtain ⟨hpos, hle, heq⟩ := xMinus_spec hb0 hb1 hd hMd
  refine xMinus_eq_of_Mcurve hb0 hb1 (mul_pos hlam hd) (mul_pos hlam hpos)
    (mul_le_mul_of_nonneg_left hle hlam.le) ?_
  rw [Mcurve_homog hb1 hd hpos hlam, heq]

/-- **Lemma 2, Part (a) — Strict monotonicity of `x_±(M, d)` in `M` and `d`.** -/
lemma xPlus_strictMono_M {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    StrictMonoOn (fun M => xPlus b M d) (Ici d) := by
  intro M1 hM1 M2 hM2 hlt
  obtain ⟨hge1, heq1⟩ := xPlus_spec hb0 hb1 hd hM1
  obtain ⟨hge2, heq2⟩ := xPlus_spec hb0 hb1 hd hM2
  by_contra hle; push_neg at hle
  have := (Mcurve_strictMonoOn_right hb0 hb1 hd).monotoneOn hge2 hge1 hle
  linarith

lemma xPlus_strictAnti_d {b M d1 d2 : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hd1 : 0 < d1) (h12 : d1 < d2) (h2M : d2 ≤ M) :
    xPlus b M d2 < xPlus b M d1 := by
  obtain ⟨hge1, heq1⟩ := xPlus_spec hb0 hb1 hd1 (h12.le.trans h2M)
  obtain ⟨hge2, heq2⟩ := xPlus_spec hb0 hb1 (lt_trans hd1 h12) h2M
  have h1b : 0 < 1 - b := by linarith
  have hx2_pos : 0 < xPlus b M d2 := lt_of_lt_of_le (lt_trans hd1 h12) hge2
  -- Mcurve b d1 (xPlus b M d2) < Mcurve b d2 (xPlus b M d2) = M = Mcurve b d1 (xPlus b M d1)
  have hMlt : Mcurve b d1 (xPlus b M d2) < M := by
    refine lt_of_lt_of_eq ?_ heq2
    unfold Mcurve
    have hpow : d1 ^ (1 / (1 - b)) < d2 ^ (1 / (1 - b)) :=
      Real.rpow_lt_rpow hd1.le h12 (div_pos one_pos h1b)
    have hcoeff : 0 < (1 - b) * (xPlus b M d2) ^ (-b / (1 - b)) := by positivity
    have hmul := mul_lt_mul_of_pos_right hpow hcoeff
    have h1 : (1 - b) * d1 ^ (1 / (1 - b)) * (xPlus b M d2) ^ (-b / (1 - b)) =
        d1 ^ (1 / (1 - b)) * ((1 - b) * (xPlus b M d2) ^ (-b / (1 - b))) := by ring
    have h2 : (1 - b) * d2 ^ (1 / (1 - b)) * (xPlus b M d2) ^ (-b / (1 - b)) =
        d2 ^ (1 / (1 - b)) * ((1 - b) * (xPlus b M d2) ^ (-b / (1 - b))) := by ring
    rw [h1, h2]
    linarith
  by_contra hle; push_neg at hle
  have := (Mcurve_strictMonoOn_right hb0 hb1 hd1).monotoneOn hge1 (h12.le.trans hge2) hle
  linarith

lemma xMinus_strictAnti_M {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    StrictAntiOn (fun M => xMinus b M d) (Ici d) := by
  intro M1 hM1 M2 hM2 hlt
  obtain ⟨hpos1, hle1, heq1⟩ := xMinus_spec hb0 hb1 hd hM1
  obtain ⟨hpos2, hle2, heq2⟩ := xMinus_spec hb0 hb1 hd hM2
  by_contra hle; push_neg at hle
  have := (Mcurve_strictAntiOn_left hb0 hb1 hd).antitoneOn ⟨hpos1, hle1⟩ ⟨hpos2, hle2⟩ hle
  linarith

lemma xMinus_strictMono_d {b M d1 d2 : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hd1 : 0 < d1) (h12 : d1 < d2) (h2M : d2 ≤ M) :
    xMinus b M d1 < xMinus b M d2 := by
  obtain ⟨hpos1, hle1, heq1⟩ := xMinus_spec hb0 hb1 hd1 (h12.le.trans h2M)
  obtain ⟨hpos2, hle2, heq2⟩ := xMinus_spec hb0 hb1 (lt_trans hd1 h12) h2M
  have h1b : 0 < 1 - b := by linarith
  have hMlt : Mcurve b d1 (xMinus b M d2) < M := by
    refine lt_of_lt_of_eq ?_ heq2
    unfold Mcurve
    have hpow : d1 ^ (1 / (1 - b)) < d2 ^ (1 / (1 - b)) :=
      Real.rpow_lt_rpow hd1.le h12 (div_pos one_pos h1b)
    have hcoeff : 0 < (1 - b) * (xMinus b M d2) ^ (-b / (1 - b)) := by positivity
    have hmul := mul_lt_mul_of_pos_right hpow hcoeff
    have h1 : (1 - b) * d1 ^ (1 / (1 - b)) * (xMinus b M d2) ^ (-b / (1 - b)) =
        d1 ^ (1 / (1 - b)) * ((1 - b) * (xMinus b M d2) ^ (-b / (1 - b))) := by ring
    have h2 : (1 - b) * d2 ^ (1 / (1 - b)) * (xMinus b M d2) ^ (-b / (1 - b)) =
        d2 ^ (1 / (1 - b)) * ((1 - b) * (xMinus b M d2) ^ (-b / (1 - b))) := by ring
    rw [h1, h2]
    linarith
  by_contra hle; push_neg at hle
  have hx2_le_d1 : xMinus b M d2 ≤ d1 := hle.trans hle1
  have := (Mcurve_strictAntiOn_left hb0 hb1 hd1).antitoneOn ⟨hpos2, hx2_le_d1⟩ ⟨hpos1, hle1⟩ hle
  linarith

/-- **Lemma 2, Part (a) — Strict concavity of `M ↦ b x_+(M, d)` on `[d, ∞)`.** -/
theorem b_mul_xPlus_strictConcaveOn {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) :
    StrictConcaveOn ℝ (Ici d) (fun M => b * xPlus b M d) := by
  have hconv := Mcurve_strictConvexOn hb0 hb1 hd
  refine ⟨convex_Ici d, fun M1 hM1 M2 hM2 hne a1 a2 ha1 ha2 hsum => ?_⟩
  obtain ⟨hge1, heq1⟩ := xPlus_spec hb0 hb1 hd hM1
  obtain ⟨hge2, heq2⟩ := xPlus_spec hb0 hb1 hd hM2
  set x1 := xPlus b M1 d
  set x2 := xPlus b M2 d
  have hxne : x1 ≠ x2 := fun h => hne (by rw [← heq1, ← heq2, h])
  have hx1_pos : x1 ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hd hge1
  have hx2_pos : x2 ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hd hge2
  have hM_strict := hconv.2 hx1_pos hx2_pos hxne ha1 ha2 hsum
  simp only [smul_eq_mul] at hM_strict ⊢
  rw [heq1, heq2] at hM_strict
  set Mmid := a1 * M1 + a2 * M2
  have hMmid : d ≤ Mmid := by
    have h1 : d ≤ M1 := hM1
    have h2 : d ≤ M2 := hM2
    dsimp only [Mmid]; nlinarith
  obtain ⟨hgeM, heqM⟩ := xPlus_spec hb0 hb1 hd hMmid
  have hmid_ge : d ≤ a1 * x1 + a2 * x2 := by nlinarith
  have hx_lt : a1 * x1 + a2 * x2 < xPlus b Mmid d := by
    by_contra hle; push_neg at hle
    have := (Mcurve_strictMonoOn_right hb0 hb1 hd).monotoneOn hgeM hmid_ge hle
    linarith
  nlinarith

/-- **Lemma 2, Part (a) — Exact derivative of `M ↦ b x_+(M, d)` for `M > d` (eq. (28)).** -/
theorem hasDerivAt_b_mul_xPlus {b M d : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hd : 0 < d) (hMd : d < M) :
    HasDerivAt (fun M' => b * xPlus b M' d)
      ((1 - (d / xPlus b M d) ^ (1 / (1 - b)))⁻¹) M ∧
    1 < (1 - (d / xPlus b M d) ^ (1 / (1 - b)))⁻¹ := by
  obtain ⟨hge, heq⟩ := xPlus_spec hb0 hb1 hd hMd.le
  have hx_gt : d < xPlus b M d := xPlus_gt_d hb0 hb1 hd hMd
  have hx_pos : 0 < xPlus b M d := lt_trans hd hx_gt
  have h1b : 0 < 1 - b := by linarith
  have hpow_lt : (d / xPlus b M d) ^ (1 / (1 - b)) < 1 :=
    Real.rpow_lt_one (div_nonneg hd.le hx_pos.le) ((div_lt_one hx_pos).mpr hx_gt) (div_pos one_pos h1b)
  have hpow_pos : 0 < (d / xPlus b M d) ^ (1 / (1 - b)) :=
    Real.rpow_pos_of_pos (div_pos hd hx_pos) _
  have hden_pos : 0 < 1 - (d / xPlus b M d) ^ (1 / (1 - b)) := by linarith
  have hderiv_M := hasDerivAt_Mcurve hb1 hd hx_pos
  have hderiv_pos : 0 < b * (1 - (d / xPlus b M d) ^ (1 / (1 - b))) := mul_pos hb0 hden_pos
  -- Continuity of xPlus at M (inverse of strictly increasing continuous Mcurve)
  have hx_cont : ContinuousAt (fun M' => xPlus b M' d) M := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    set x0 := xPlus b M d
    set ε' := min ε ((x0 - d) / 2)
    have hε' : 0 < ε' := lt_min hε (by linarith)
    have hlo_ge : d ≤ x0 - ε' := by have := min_le_right ε ((x0 - d) / 2); linarith
    have hMlo : Mcurve b d (x0 - ε') < M := by
      rw [← heq]
      exact Mcurve_strictMonoOn_right hb0 hb1 hd hlo_ge hge (by linarith)
    have hhi_ge : d ≤ x0 + ε' := hge.trans (by linarith)
    have hMhi : M < Mcurve b d (x0 + ε') := by
      rw [← heq]
      exact Mcurve_strictMonoOn_right hb0 hb1 hd hge hhi_ge (by linarith)
    set δ := min (M - Mcurve b d (x0 - ε')) (Mcurve b d (x0 + ε') - M)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ, fun M' hM' => ?_⟩
    rw [Real.dist_eq] at hM' ⊢
    have hM'_lo : Mcurve b d (x0 - ε') < M' := by
      have := (abs_lt.mp hM').1; have := min_le_left (M - Mcurve b d (x0 - ε')) (Mcurve b d (x0 + ε') - M); linarith
    have hM'_hi : M' < Mcurve b d (x0 + ε') := by
      have := (abs_lt.mp hM').2; have := min_le_right (M - Mcurve b d (x0 - ε')) (Mcurve b d (x0 + ε') - M); linarith
    have hMlo_ge : d ≤ Mcurve b d (x0 - ε') := calc
      d = Mcurve b d d := (Mcurve_at_d hb0 hb1 hd).symm
      _ ≤ Mcurve b d (x0 - ε') := (Mcurve_strictMonoOn_right hb0 hb1 hd).monotoneOn (mem_Ici.mpr le_rfl) hlo_ge hlo_ge
    have hMhi_ge : d ≤ Mcurve b d (x0 + ε') := calc
      d = Mcurve b d d := (Mcurve_at_d hb0 hb1 hd).symm
      _ ≤ Mcurve b d (x0 + ε') := (Mcurve_strictMonoOn_right hb0 hb1 hd).monotoneOn (mem_Ici.mpr le_rfl) hhi_ge hhi_ge
    have hM'_ge : d ≤ M' := by linarith
    have hx'_gt : x0 - ε' < xPlus b M' d := by
      rw [← xPlus_eq_of_Mcurve hb0 hb1 hd hlo_ge rfl]
      exact xPlus_strictMono_M hb0 hb1 hd hMlo_ge hM'_ge hM'_lo
    have hx'_lt : xPlus b M' d < x0 + ε' := by
      rw [← xPlus_eq_of_Mcurve hb0 hb1 hd hhi_ge rfl]
      exact xPlus_strictMono_M hb0 hb1 hd hM'_ge hMhi_ge hM'_hi
    have hε'_le : ε' ≤ ε := min_le_left _ _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hleft_inv : ∀ᶠ M' in 𝓝 M, Mcurve b d (xPlus b M' d) = M' := by
    filter_upwards [eventually_gt_nhds hMd] with M' hM'
    exact (xPlus_spec hb0 hb1 hd hM'.le).2
  have hderiv_x : HasDerivAt (fun M' => xPlus b M' d)
      ((b * (1 - (d / xPlus b M d) ^ (1 / (1 - b))))⁻¹) M :=
    HasDerivAt.of_local_left_inverse hx_cont hderiv_M hderiv_pos.ne' hleft_inv
  have hderiv_bx := hderiv_x.const_mul b
  refine ⟨?_, ?_⟩
  · convert hderiv_bx using 1
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hb0.ne', one_mul]
  · exact one_lt_inv_iff₀.mpr ⟨hden_pos, by linarith⟩

/-- Closed form for `b = 1/2`: `x_+(M, d) = M + √(M² - d²)` and `x_-(M, d) = M - √(M² - d²)`. -/
lemma xPlus_half_eq {M d : ℝ} (hd : 0 < d) (hMd : d ≤ M) :
    xPlus (1 / 2) M d = M + Real.sqrt (M ^ 2 - d ^ 2) := by
  have hsq : 0 ≤ M ^ 2 - d ^ 2 := by nlinarith
  have hge : d ≤ M + Real.sqrt (M ^ 2 - d ^ 2) := by linarith [Real.sqrt_nonneg (M ^ 2 - d ^ 2)]
  refine xPlus_eq_of_Mcurve (by norm_num) (by norm_num) hd hge ?_
  unfold Mcurve
  have h1 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  have h2 : -(1 / 2 : ℝ) / (1 - 1 / 2) = -1 := by norm_num
  rw [h1, h2, Real.rpow_two, Real.rpow_neg_one]
  have hpos : 0 < M + Real.sqrt (M ^ 2 - d ^ 2) := lt_of_lt_of_le hd hge
  field_simp [hpos.ne']
  have hsqrt_sq : Real.sqrt (M ^ 2 - d ^ 2) ^ 2 = M ^ 2 - d ^ 2 := Real.sq_sqrt hsq
  nlinarith

lemma xMinus_half_eq {M d : ℝ} (hd : 0 < d) (hMd : d ≤ M) :
    xMinus (1 / 2) M d = M - Real.sqrt (M ^ 2 - d ^ 2) := by
  have hsq : 0 ≤ M ^ 2 - d ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (M ^ 2 - d ^ 2) < M := by
    rw [Real.sqrt_lt' (lt_of_lt_of_le hd hMd)]
    nlinarith
  have hpos : 0 < M - Real.sqrt (M ^ 2 - d ^ 2) := by linarith
  have hle : M - Real.sqrt (M ^ 2 - d ^ 2) ≤ d := by
    have hdiff : M - d ≤ Real.sqrt (M ^ 2 - d ^ 2) := by
      rw [Real.le_sqrt (by linarith) hsq]
      nlinarith
    linarith
  refine xMinus_eq_of_Mcurve (by norm_num) (by norm_num) hd hpos hle ?_
  unfold Mcurve
  have h1 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  have h2 : -(1 / 2 : ℝ) / (1 - 1 / 2) = -1 := by norm_num
  rw [h1, h2, Real.rpow_two, Real.rpow_neg_one]
  field_simp [hpos.ne']
  have hsqrt_sq : Real.sqrt (M ^ 2 - d ^ 2) ^ 2 = M ^ 2 - d ^ 2 := Real.sq_sqrt hsq
  nlinarith

/-! ### 3. Lemma 2, Part (b): Fischer–AM–GM–Jensen Projected Variance Inequalities -/

/-- General Jensen + Fischer–AM–GM projection bound on any positive definite random matrix `X`:
if `E[Tr(X)] / k ≤ M_val` and `log d_val ≤ E[log det(X)] / k`, then for any random rank-`n`
orthogonal projection `Q` (`0 < n < k`, `b = n / k`),
`b x_-(M_val, d_val) ≤ E[Tr(Q X)] / k ≤ b x_+(M_val, d_val)`. -/
lemma proj_variance_bounds_of_logdet {Ω' : Type*} [MeasurableSpace Ω'] {prob' : Measure Ω'}
    [IsProbabilityMeasure prob'] {k n : ℕ} (hn : 0 < n) (hnk : n < k)
    {X Q : Ω' → Matrix (Fin k) (Fin k) ℝ}
    (hX_pd : ∀ᵐ ω ∂prob', (X ω).PosDef)
    (hQ_proj : ∀ᵐ ω ∂prob', (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).trace = (n : ℝ))
    (hX_tr_int : Integrable (fun ω => (X ω).trace) prob')
    (hQX_tr_int : Integrable (fun ω => (Q ω * X ω).trace) prob')
    (hX_logdet_int : Integrable (fun ω => Real.log (X ω).det) prob')
    (hlogQX_int : Integrable (fun ω => Real.log ((Q ω * X ω).trace / (n : ℝ))) prob')
    (hlogIQX_int : Integrable (fun ω => Real.log (((1 - Q ω) * X ω).trace / ((k - n : ℕ) : ℝ))) prob')
    {M_val d_val : ℝ} (hd_pos : 0 < d_val) (hMd : d_val ≤ M_val)
    (hM_ub : (∫ ω, (X ω).trace ∂prob') / (k : ℝ) ≤ M_val)
    (hd_lb : Real.log d_val ≤ (∫ ω, Real.log (X ω).det ∂prob') / (k : ℝ)) :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    b * xMinus b M_val d_val ≤ (∫ ω, (Q ω * X ω).trace ∂prob') / (k : ℝ) ∧
    (∫ ω, (Q ω * X ω).trace ∂prob') / (k : ℝ) ≤ b * xPlus b M_val d_val := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_trans hn hnk)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkn_pos : (0 : ℝ) < ((k - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn_cast : ((k - n : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) := Nat.cast_sub hnk.le
  set b : ℝ := (n : ℝ) / (k : ℝ)
  have hb0 : 0 < b := div_pos hn_pos hk_pos
  have hb1 : b < 1 := (div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hnk)
  have h1b : 1 - b = ((k - n : ℕ) : ℝ) / (k : ℝ) := by
    rw [hkn_cast]; simp only [b]; field_simp
  -- Set x = E[Tr(Q X)] / n, y = E[Tr((1 - Q) X)] / (k - n)
  set x : ℝ := (∫ ω, (Q ω * X ω).trace ∂prob') / (n : ℝ)
  set y : ℝ := (∫ ω, ((1 - Q ω) * X ω).trace ∂prob') / ((k - n : ℕ) : ℝ)
  have hIQX_eq : ∀ ω, ((1 - Q ω) * X ω).trace = (X ω).trace - (Q ω * X ω).trace := fun ω => by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  have hIQX_tr_int : Integrable (fun ω => ((1 - Q ω) * X ω).trace) prob' :=
    (hX_tr_int.sub hQX_tr_int).congr (Eventually.of_forall fun ω => (hIQX_eq ω).symm)
  have hQX_pos_ae : ∀ᵐ ω ∂prob', 0 < (Q ω * X ω).trace := by
    filter_upwards [hX_pd, hQ_proj] with ω hX ⟨hQs, hQQ, hQtr⟩
    exact (fischer_amgm_proj hn hnk hX hQs hQQ hQtr).1
  have hIQX_pos_ae : ∀ᵐ ω ∂prob', 0 < ((1 - Q ω) * X ω).trace := by
    filter_upwards [hX_pd, hQ_proj] with ω hX ⟨hQs, hQQ, hQtr⟩
    exact (fischer_amgm_proj hn hnk hX hQs hQQ hQtr).2.1
  have hx_int_pos : 0 < ∫ ω, (Q ω * X ω).trace ∂prob' := by
    have hnn : 0 ≤ᵐ[prob'] fun ω => (Q ω * X ω).trace := hQX_pos_ae.mono fun _ h => h.le
    rw [integral_pos_iff_support_of_nonneg_ae hnn hQX_tr_int]
    have hsupp : prob' (Function.support fun ω => (Q ω * X ω).trace) = prob' Set.univ := by
      refine measure_congr ?_
      filter_upwards [hQX_pos_ae] with ω hω
      simp [Function.mem_support, hω.ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hy_int_pos : 0 < ∫ ω, ((1 - Q ω) * X ω).trace ∂prob' := by
    have hnn : 0 ≤ᵐ[prob'] fun ω => ((1 - Q ω) * X ω).trace := hIQX_pos_ae.mono fun _ h => h.le
    rw [integral_pos_iff_support_of_nonneg_ae hnn hIQX_tr_int]
    have hsupp : prob' (Function.support fun ω => ((1 - Q ω) * X ω).trace) = prob' Set.univ := by
      refine measure_congr ?_
      filter_upwards [hIQX_pos_ae] with ω hω
      simp [Function.mem_support, hω.ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hx_pos' : 0 < x := div_pos hx_int_pos hn_pos
  have hy_pos' : 0 < y := div_pos hy_int_pos hkn_pos
  -- Linear constraint: b x + (1 - b) y = E[Tr(X)] / k ≤ M_val
  have hlin : b * x + (1 - b) * y ≤ M_val := by
    have hsum : b * x + (1 - b) * y = (∫ ω, (X ω).trace ∂prob') / (k : ℝ) := by
      rw [h1b]
      have h1 : b * x = (∫ ω, (Q ω * X ω).trace ∂prob') / (k : ℝ) := by
        simp only [b, x]; field_simp
      have h2 : ((k - n : ℕ) : ℝ) / (k : ℝ) * y = (∫ ω, ((1 - Q ω) * X ω).trace ∂prob') / (k : ℝ) := by
        simp only [y]; field_simp
      rw [h1, h2, ← add_div, ← integral_add hQX_tr_int hIQX_tr_int]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hIQX_eq ω]; ring
    linarith
  -- Pointwise Fischer + AM–GM integrated + Jensen for log (via log(u/x) ≤ u/x - 1)
  have hjensen_x : ∫ ω, Real.log ((Q ω * X ω).trace / (n : ℝ)) ∂prob' ≤ Real.log x := by
    have hpt : ∀ᵐ ω ∂prob', Real.log ((Q ω * X ω).trace / (n : ℝ)) - Real.log x ≤
        ((Q ω * X ω).trace / (n : ℝ)) / x - 1 := by
      filter_upwards [hQX_pos_ae] with ω hω
      have hf : 0 < (Q ω * X ω).trace / (n : ℝ) := div_pos hω hn_pos
      rw [← Real.log_div hf.ne' hx_pos'.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hf hx_pos')
    have hint1 : Integrable (fun ω => Real.log ((Q ω * X ω).trace / (n : ℝ)) - Real.log x) prob' :=
      hlogQX_int.sub (integrable_const _)
    have hint2 : Integrable (fun ω => ((Q ω * X ω).trace / (n : ℝ)) / x - 1) prob' :=
      ((hQX_tr_int.div_const (n : ℝ)).div_const x).sub (integrable_const _)
    have h := integral_mono_ae hint1 hint2 hpt
    rw [integral_sub hlogQX_int (integrable_const _),
        integral_sub ((hQX_tr_int.div_const _).div_const _) (integrable_const _),
        integral_const, integral_const, probReal_univ, one_smul, one_smul,
        integral_div, integral_div] at h
    have hx_eq : (∫ ω, (Q ω * X ω).trace ∂prob') / (n : ℝ) / x = 1 := by
      simp only [x]; exact div_self hx_pos'.ne'
    linarith
  have hjensen_y : ∫ ω, Real.log (((1 - Q ω) * X ω).trace / ((k - n : ℕ) : ℝ)) ∂prob' ≤ Real.log y := by
    have hpt : ∀ᵐ ω ∂prob', Real.log (((1 - Q ω) * X ω).trace / ((k - n : ℕ) : ℝ)) - Real.log y ≤
        (((1 - Q ω) * X ω).trace / ((k - n : ℕ) : ℝ)) / y - 1 := by
      filter_upwards [hIQX_pos_ae] with ω hω
      have hf : 0 < ((1 - Q ω) * X ω).trace / ((k - n : ℕ) : ℝ) := div_pos hω hkn_pos
      rw [← Real.log_div hf.ne' hy_pos'.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hf hy_pos')
    have hint1 : Integrable (fun ω => Real.log (((1 - Q ω) * X ω).trace / ((k - n : ℕ) : ℝ)) - Real.log y) prob' :=
      hlogIQX_int.sub (integrable_const _)
    have hint2 : Integrable (fun ω => (((1 - Q ω) * X ω).trace / ((k - n : ℕ) : ℝ)) / y - 1) prob' :=
      ((hIQX_tr_int.div_const ((k - n : ℕ) : ℝ)).div_const y).sub (integrable_const _)
    have h := integral_mono_ae hint1 hint2 hpt
    rw [integral_sub hlogIQX_int (integrable_const _),
        integral_sub ((hIQX_tr_int.div_const _).div_const _) (integrable_const _),
        integral_const, integral_const, probReal_univ, one_smul, one_smul,
        integral_div, integral_div] at h
    have hy_eq : (∫ ω, ((1 - Q ω) * X ω).trace ∂prob') / ((k - n : ℕ) : ℝ) / y = 1 := by
      simp only [y]; exact div_self hy_pos'.ne'
    linarith
  have hlog_ineq : Real.log d_val ≤ b * Real.log x + (1 - b) * Real.log y := by
    have hpt : ∀ᵐ ω ∂prob', Real.log (X ω).det ≤
        (n : ℝ) * Real.log ((Q ω * X ω).trace / (n : ℝ)) +
        ((k - n : ℕ) : ℝ) * Real.log (((1 - Q ω) * X ω).trace / ((k - n : ℕ) : ℝ)) := by
      filter_upwards [hX_pd, hQ_proj] with ω hX ⟨hQs, hQQ, hQtr⟩
      exact (fischer_amgm_proj hn hnk hX hQs hQQ hQtr).2.2
    have hint_rhs : Integrable (fun ω => (n : ℝ) * Real.log ((Q ω * X ω).trace / (n : ℝ)) +
        ((k - n : ℕ) : ℝ) * Real.log (((1 - Q ω) * X ω).trace / ((k - n : ℕ) : ℝ))) prob' :=
      (hlogQX_int.const_mul (n : ℝ)).add (hlogIQX_int.const_mul ((k - n : ℕ) : ℝ))
    have hint_mono := integral_mono_ae hX_logdet_int hint_rhs hpt
    rw [integral_add (hlogQX_int.const_mul _) (hlogIQX_int.const_mul _),
        integral_const_mul, integral_const_mul] at hint_mono
    have hdiv := div_le_div_of_nonneg_right hint_mono hk_pos.le
    rw [add_div, mul_div_right_comm, mul_div_right_comm] at hdiv
    have hcomb : (n : ℝ) / (k : ℝ) * (∫ ω, Real.log ((Q ω * X ω).trace / (n : ℝ)) ∂prob') +
        ((k - n : ℕ) : ℝ) / (k : ℝ) *
          (∫ ω, Real.log (((1 - Q ω) * X ω).trace / ((k - n : ℕ) : ℝ)) ∂prob') ≤
        b * Real.log x + (1 - b) * Real.log y := by
      rw [h1b]
      exact add_le_add (mul_le_mul_of_nonneg_left hjensen_x hb0.le)
        (mul_le_mul_of_nonneg_left hjensen_y (by positivity))
    exact hd_lb.trans (hdiv.trans hcomb)
  have hgeom : d_val ≤ x ^ b * y ^ (1 - b) := by
    rw [← Real.exp_log hd_pos, ← Real.exp_log (mul_pos (Real.rpow_pos_of_pos hx_pos' b)
      (Real.rpow_pos_of_pos hy_pos' (1 - b)))]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_mul (Real.rpow_pos_of_pos hx_pos' b).ne' (Real.rpow_pos_of_pos hy_pos' (1 - b)).ne',
        Real.log_rpow hx_pos', Real.log_rpow hy_pos']
    exact hlog_ineq
  have hx_mem : x ∈ xFeasible b M_val d_val := ⟨hx_pos', y, hy_pos', hlin, hgeom⟩
  have hbx : b * x = (∫ ω, (Q ω * X ω).trace ∂prob') / (k : ℝ) := by
    simp only [b, x]; field_simp
  rw [← hbx]
  exact ⟨mul_le_mul_of_nonneg_left (xMinus_le_of_mem hb0 hb1 hd_pos hMd hx_mem) hb0.le,
         mul_le_mul_of_nonneg_left (le_xPlus_of_mem hb0 hb1 hd_pos hMd hx_mem) hb0.le⟩

/-- **Lemma 2, Part (b), eq. (29):**
For any radially bounded `(k, n)` code with `0 < n < k`, `t > 0`, `s > 0`, and any rank-`n`
orthogonal projection `Q`, `(1/k) E[Tr(Q A)] ≤ b x_+(m(t, s), d(s)/(1 + t))`. -/
theorem lemma2_part_b_QA_upper {P N1 N2 : ℝ} {k n : ℕ}
    (hP : 0 < P) (hN1 : 0 < N1) (hn : 0 < n) (hnk : n < k)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {Q : M.Ω' → Matrix (Fin k) (Fin k) ℝ}
    (hQ_proj : ∀ᵐ ω ∂M.prob', (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).trace = (n : ℝ))
    (hQA_tr_int : Integrable (fun ω => (Q ω * M.A t s ω).trace) M.prob')
    (hlogQA_int : Integrable (fun ω => Real.log ((Q ω * M.A t s ω).trace / (n : ℝ))) M.prob')
    (hlogIQA_int : Integrable (fun ω => Real.log (((1 - Q ω) * M.A t s ω).trace / ((k - n : ℕ) : ℝ))) M.prob') :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    (∫ ω, (Q ω * M.A t s ω).trace ∂M.prob') / (k : ℝ) ≤
      b * xPlus b (M.m t s) (dFn b (cParam P N1) s / (1 + t)) := by
  have hc1 := cParam_lt_one hP hN1
  have hd_pos : 0 < dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t) :=
    div_pos (dFn_pos hc1 hs.le) (by linarith)
  have hMd : dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t) ≤ M.m t s := by
    have h1 := M.m_ge_maxent t ht s hs
    have h2 : 1 + t * M.m0 s ≤ 1 + t := by nlinarith [M.m0_le_one s hs]
    have h3 : 0 < 1 + t * M.m0 s := by
      have hm0_nn : 0 ≤ M.m0 s := by
        refine ge_of_tendsto (M.m_tendsto_t0 s hs) (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
        refine div_nonneg (integral_nonneg_of_ae ?_) (Nat.cast_nonneg k)
        exact (M.A_posDef τ hτ s hs).mono fun _ hA => posSemidef_trace_nonneg hA.posSemidef
      nlinarith
    have hdiv : dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t) ≤
        dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t * M.m0 s) :=
      div_le_div_of_nonneg_left (dFn_pos hc1 hs.le).le h3 h2
    exact hdiv.trans h1
  exact (proj_variance_bounds_of_logdet hn hnk (M.A_posDef t ht s hs) hQ_proj
    (M.A_trace_int t ht s hs) hQA_tr_int (M.A_logdet_int t ht s hs) hlogQA_int hlogIQA_int
    hd_pos hMd le_rfl (M.logdet_A_ge t ht s hs)).2

/-- **Lemma 2, Part (b), eq. (30):**
For any radially bounded `(k, n)` code with `0 < n < k`, `d₁ ≤ D₁`, `t > 0`, and any rank-`n`
orthogonal projection `Q`, `(1/k) E[Tr(Q A₁)] ≥ b x_-(D₁, d₁) / (1 + t D₁)`. -/
theorem lemma2_part_b_QA1_lower {P N1 N2 : ℝ} {k n : ℕ}
    (hP : 0 < P) (hN1 : 0 < N1) (hn : 0 < n) (hnk : n < k)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code)
    (hD1_ge : p2pLimit P N1 ((n : ℝ) / (k : ℝ)) ≤ code.distortion 0)
    {t : ℝ} (ht : 0 < t)
    {Q : M.Ω' → Matrix (Fin k) (Fin k) ℝ}
    (hQ_proj : ∀ᵐ ω ∂M.prob', (Q ω).IsSymm ∧ Q ω * Q ω = Q ω ∧ (Q ω).trace = (n : ℝ))
    (hQA1_tr_int : Integrable (fun ω => (Q ω * M.A1 t ω).trace) M.prob')
    (hlogQA1_int : Integrable (fun ω => Real.log ((Q ω * M.A1 t ω).trace / (n : ℝ))) M.prob')
    (hlogIQA1_int : Integrable (fun ω => Real.log (((1 - Q ω) * M.A1 t ω).trace / ((k - n : ℕ) : ℝ))) M.prob') :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    b * xMinus b (code.distortion 0) (p2pLimit P N1 b) / (1 + t * code.distortion 0) ≤
      (∫ ω, (Q ω * M.A1 t ω).trace ∂M.prob') / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_trans hn hnk)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set b : ℝ := (n : ℝ) / (k : ℝ)
  have hb0 : 0 < b := div_pos hn_pos hk_pos
  have hb1 : b < 1 := (div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hnk)
  set D1 := code.distortion 0
  set d1 := p2pLimit P N1 b
  have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
  have hD1_pos : 0 < D1 := lt_of_lt_of_le hd1_pos hD1_ge
  have hden_pos : 0 < 1 + t * D1 := by positivity
  have hd_pos : 0 < d1 / (1 + t * D1) := div_pos hd1_pos hden_pos
  have hMd : d1 / (1 + t * D1) ≤ D1 / (1 + t * D1) :=
    div_le_div_of_nonneg_right hD1_ge hden_pos.le
  have hM_ub : (∫ ω, (M.A1 t ω).trace ∂M.prob') / (k : ℝ) ≤ D1 / (1 + t * D1) := by
    rw [← M.mInf_eq t ht]; exact M.mInf_le t ht
  have hbound := (proj_variance_bounds_of_logdet hn hnk (M.A1_posDef t ht) hQ_proj
    (M.A1_trace_int t ht) hQA1_tr_int (M.A1_logdet_int t ht) hlogQA1_int hlogIQA1_int
    hd_pos hMd hM_ub (M.logdet_A1_ge t ht)).1
  -- Apply degree-1 homogeneity of xMinus with λ = (1 + t D₁)⁻¹
  have hhom : xMinus b (D1 / (1 + t * D1)) (d1 / (1 + t * D1)) =
      xMinus b D1 d1 / (1 + t * D1) := by
    have h1 : D1 / (1 + t * D1) = (1 + t * D1)⁻¹ * D1 := by ring
    have h2 : d1 / (1 + t * D1) = (1 + t * D1)⁻¹ * d1 := by ring
    rw [h1, h2, xMinus_homog hb0 hb1 hd1_pos hD1_ge (inv_pos.mpr hden_pos)]
    ring
  rw [hhom, ← mul_div_assoc] at hbound
  exact hbound

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
