import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineExistence

/-! Removing the exponential tilt and the truncation in the Poisson edge limit. -/

open scoped BigOperators BoundedContinuousFunction ENNReal Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Multiplication by the inverse tilt preserves compact support. Testing a
tilted limit against the resulting bounded continuous function gives integrals
of the original compactly supported function. -/
theorem tendsto_compact_test_of_tilted {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    (h : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, f x * Real.exp (-x) ∂μ n)
      atTop (𝓝 (∫ x, f x * Real.exp (-x) ∂ν)))
    {f : ℝ → ℝ} (hf : Continuous f) (hcompact : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν)) := by
  let g (x : ℝ) := f x * Real.exp x
  have hg : Continuous g := hf.mul Real.continuous_exp
  have hgc : HasCompactSupport g := hcompact.mul_right
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ (2 * C)
    (fun x y => by
      change dist (g x) (g y) ≤ 2 * C
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hC x, hC y]))
  have hcancel (x : ℝ) : G x * Real.exp (-x) = f x := by
    change f x * Real.exp x * Real.exp (-x) = f x
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  simpa only [hcancel] using h G

/-- The full rescaled Poisson input, in the inward count coordinate, converges
vaguely to the same measure as the tilted, truncated formulation. -/
theorem peakMeasure_tendsto_compact_test {lam₀ A : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hS : Tendsto (fun n => A n / Real.sqrt (A n + lam₀ n)) atTop atTop)
    (opt : ∀ n, ShamaiOptimizer (lam₀ n) (A n)) {ν : Measure ℝ}
    (hconv : ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt n))
        atTop (𝓝 (∫ x, f x * Real.exp (-x) ∂ν)))
    {f : ℝ → ℝ} (hf : Continuous f) (hcompact : HasCompactSupport f) :
    Tendsto (fun n => ∫ x, f x ∂peakMeasure (opt n)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport f) from hcompact).bddAbove
  let B := fun n => A n + lam₀ n
  have hBpos (n : ℕ) : 0 < B n := by dsimp [B]; exact add_pos_of_pos_of_nonneg (hA n) (hlam n)
  have hroot : Tendsto (fun n => Real.sqrt (B n)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hS
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (hBpos n))).mpr
    rw [← pow_two, Real.sq_sqrt (hBpos n).le]
    dsimp [B]
    linarith [hlam n]
  have hcut : ∀ᶠ n in atTop, R < (Nat.floor (Real.sqrt (B n) / 2) : ℝ) := by
    filter_upwards [(hroot.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop
      (max (R + 2) 1)] with n hn
    have hle : R + 2 ≤ Real.sqrt (B n) / 2 := (le_max_left _ _).trans hn
    linarith [Nat.lt_floor_add_one (Real.sqrt (B n) / 2)]
  have htrunc := tendsto_compact_test_of_tilted hconv hf hcompact
  refine htrunc.congr' ?_
  filter_upwards [hcut] with n hn
  rw [truncPeakMeasure, ← integral_indicator measurableSet_Ico]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂peakMeasure (opt n), 0 ≤ x := by
    rw [ae_iff]
    rw [show {x : ℝ | ¬0 ≤ x} = Iio 0 by ext x; exact not_le]
    exact peakMeasure_Iio_zero (hlam n) (hA n) (opt n)
  filter_upwards [hae] with x hx
  by_cases hs : f x = 0
  · simp [hs]
  · have hxR : x ≤ R := hR (subset_closure hs)
    exact indicator_of_mem (show x ∈ Ico (0 : ℝ) _ from ⟨hx, hxR.trans_lt hn⟩) f

private lemma half_root_width_le_peak_scale {lam₀ A : ℝ}
    (hlam : 0 ≤ lam₀) (hA : 0 < A) :
    Real.sqrt (A + lam₀) - Real.sqrt lam₀ ≤ A / Real.sqrt (A + lam₀) := by
  have hroot := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hA hlam)
  apply (le_div_iff₀ hroot).mpr
  have hmono : Real.sqrt lam₀ ≤ Real.sqrt (A + lam₀) := Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.sq_sqrt hlam, Real.sq_sqrt (show 0 ≤ A + lam₀ by positivity),
    mul_nonneg (Real.sqrt_nonneg lam₀) (sub_nonneg.mpr hmono)]

/-- The original root width dominates the asymptotic parameter required by
the Poisson edge analysis. -/
theorem peak_scale_tendsto_of_root_width {lam₀ A : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hS : Tendsto (fun n => 2 * (Real.sqrt (A n + lam₀ n) - Real.sqrt (lam₀ n))) atTop atTop) :
    Tendsto (fun n => A n / Real.sqrt (A n + lam₀ n)) atTop atTop := by
  have hhalf : Tendsto (fun n => Real.sqrt (A n + lam₀ n) - Real.sqrt (lam₀ n)) atTop atTop := by
    convert hS.atTop_div_const (by norm_num : (0 : ℝ) < 2) using 1
    ext n
    ring
  exact tendsto_atTop_mono (fun n => half_root_width_le_peak_scale (hlam n) (hA n)) hhalf

/-- The uniform Poisson peak-layer count with the root-width hypothesis and
the radius range stated in Theorem 4(3). -/
theorem theorem4_poisson_peak_layer_count :
    ∃ (C S₀ : ℝ), 0 < C ∧ 0 < S₀ ∧
      ∀ {lam₀ A R : ℝ}, 0 ≤ lam₀ → 0 < A → 0 ≤ R →
        R ≤ Real.sqrt (A + lam₀) / 16 →
        S₀ ≤ 2 * (Real.sqrt (A + lam₀) - Real.sqrt lam₀) →
        ∀ opt : ShamaiOptimizer lam₀ A,
          let B := A + lam₀
          (((Finset.univ.image (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀))).filter
            (fun t => t ∈ Icc (0 : ℝ) R)).card : ℝ) ≤ C * (1 + R ^ 2) := by
  obtain ⟨C, S₁, hC, hS₁, hcount⟩ := theorem4_edge_limit_complete.2
  refine ⟨C, 2 * S₁, hC, by linarith, fun {lam₀ A R} hlam hA hR hRmax hS opt => ?_⟩
  have hroot_ge : S₁ ≤ Real.sqrt (A + lam₀) := by
    linarith [Real.sqrt_nonneg lam₀]
  have hscale := half_root_width_le_peak_scale hlam hA
  exact hcount hlam hA hR (by linarith) (by linarith) opt

/-- Inward root distance differs from inward count distance by at most its
squared count distance divided by `√B`. -/
theorem inward_root_coord_difference {B u : ℝ} (hB : 0 < B) (hu : 0 ≤ u) (huB : u ≤ B) :
    let x := peakCoord B u
    let y := 2 * (Real.sqrt B - Real.sqrt u)
    0 ≤ y - x ∧ y - x ≤ x ^ 2 / Real.sqrt B := by
  let s := Real.sqrt B
  let r := Real.sqrt u
  let x := peakCoord B u
  let y := 2 * (s - r)
  change 0 ≤ y - x ∧ y - x ≤ x ^ 2 / s
  have hs : 0 < s := Real.sqrt_pos.mpr hB
  have hr : 0 ≤ r := Real.sqrt_nonneg u
  have hrs : r ≤ s := Real.sqrt_le_sqrt huB
  have hx : x * s = (s - r) * (s + r) := by
    dsimp [x, peakCoord, s, r]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hB).ne']
    nlinarith [Real.sq_sqrt hB.le, Real.sq_sqrt hu]
  have hident : y - x = (s - r) ^ 2 / s := by
    apply (eq_div_iff hs.ne').mpr
    dsimp only [y]
    nlinarith
  rw [hident]
  have hxr : s - r ≤ x := by
    apply le_of_mul_le_mul_right _ hs
    rw [hx]
    nlinarith [mul_nonneg (sub_nonneg.mpr hrs) hr]
  exact ⟨div_nonneg (sq_nonneg _) hs.le, div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr hrs) hxr 2) hs.le⟩

/-- Vague convergence gives convergence of endpoint masses once a common
neighborhood contains no other atoms. -/
theorem tendsto_endpoint_mass_of_vague_isolation {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hμ : ∀ᶠ n in atTop, μ n (Iio 0) = 0 ∧ μ n (Ioo 0 δ) = 0)
    (hν : ν (Iio 0) = 0 ∧ ν (Ioo 0 δ) = 0)
    (hconv : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))) :
    Tendsto (fun n => (μ n).real ({0} : Set ℝ)) atTop (𝓝 (ν.real {0})) := by
  let f : ℝ → ℝ := fun x => max (1 - |x| / δ) 0
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hzero (x : ℝ) (hx : δ ≤ |x|) : f x = 0 := by
    dsimp only [f]
    rw [max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hδ).mpr (by linarith)))]
  have hcompact : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ)) ?_
    intro x hx
    have hxlt : |x| < δ := lt_of_not_ge fun h => hx (hzero x h)
    exact ⟨(abs_lt.mp hxlt).1.le, (abs_lt.mp hxlt).2.le⟩
  have hmass (σ : Measure ℝ) (hneg : σ (Iio 0) = 0) (hiso : σ (Ioo 0 δ) = 0) :
      (∫ x, f x ∂σ) = σ.real ({0} : Set ℝ) := by
    have hgood : ∀ᵐ x ∂σ, x ∉ Iio (0 : ℝ) ∪ Ioo 0 δ := by
      rw [ae_iff]
      rw [show {x : ℝ | ¬x ∉ Iio 0 ∪ Ioo 0 δ} = Iio 0 ∪ Ioo 0 δ by
        ext x
        exact not_not]
      exact measure_union_null hneg hiso
    have heq : f =ᵐ[σ] ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hgood] with x hx
      by_cases hx0 : x = 0
      · simp [f, hx0]
      · have hx_nn : 0 ≤ x := le_of_not_gt fun hh => hx (Or.inl hh)
        have hxδ : δ ≤ x := le_of_not_gt fun hh => hx (Or.inr ⟨lt_of_le_of_ne hx_nn (Ne.symm hx0), hh⟩)
        rw [indicator_of_notMem (fun h => hx0 (Set.mem_singleton_iff.mp h)), hzero]
        rwa [abs_of_nonneg hx_nn]
    rw [integral_congr_ae heq]
    change (∫ x, ({0} : Set ℝ).indicator (1 : ℝ → ℝ) x ∂σ) = σ.real {0}
    exact integral_indicator_one (measurableSet_singleton _)
  have ht := hconv f hcont hcompact
  rw [hmass ν hν.1 hν.2] at ht
  refine ht.congr' ?_
  exact hμ.mono fun n hn => hmass (μ n) hn.1 hn.2

/-- A compact count-coordinate window has uniformly bounded rescaled mass. -/
theorem peakMeasure_compact_mass {lam₀ A R : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) (N : ℕ) (hR : R < N)
    (hN : (N : ℝ) ≤ Real.sqrt (A + lam₀) / 2) :
    peakMeasure opt (Icc 0 R) ≤ ENNReal.ofReal ((N : ℝ) * (3 * Real.exp 1)) := by
  have hcover : Icc (0 : ℝ) R ⊆
      ⋃ j ∈ Finset.range N, Ico (j : ℝ) ((j : ℝ) + 1) := by
    intro x hx
    simp only [mem_iUnion, Finset.mem_range]
    have hfloor : (Nat.floor x : ℝ) < N := (Nat.floor_le hx.1).trans_lt (hx.2.trans_lt hR)
    exact ⟨Nat.floor x, by exact_mod_cast hfloor, Nat.floor_le hx.1, Nat.lt_floor_add_one x⟩
  calc
    peakMeasure opt (Icc 0 R) ≤
        ∑ j ∈ Finset.range N, peakMeasure opt (Ico (j : ℝ) ((j : ℝ) + 1)) :=
      (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (3 * Real.exp 1) := by
      refine Finset.sum_le_sum fun j hj => peakMeasure_Ico_le hlam hA opt (by positivity) ?_
      have hjN : (j : ℝ) + 1 ≤ N := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      exact hjN.trans hN
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

/-- Two-point convergence and a uniform modulus for the first derivatives
give isolation near a strictly decreasing boundary contact. -/
theorem eventually_no_positive_zero_of_simple_contact {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    {d M : ℝ} (hG : HasDerivAt G d 0) (hd : d < 0) (hM : 0 ≤ M)
    (hconv : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    (hreg : ∀ᶠ n in atTop,
      (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (F n) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        |deriv (F n) t - deriv (F n) s| ≤ M * |t - s|)
    (hzero : ∀ᶠ n in atTop, F n 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x ∈ Ioc (0 : ℝ) δ, F n x < 0 := by
  have ht : Tendsto (fun t : ℝ => (G t - G 0) / t) (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add, smul_eq_mul, div_eq_inv_mul] using hG.tendsto_slope_zero_right
  have he := ht.eventually (Iio_mem_nhds (show d < d / 2 by linarith))
  have he' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → (G t - G 0) / t < d / 2 :=
    eventually_nhdsWithin_iff.mp he
  obtain ⟨r, hr, hr_bound⟩ := Metric.eventually_nhds_iff.mp he'
  let δ := min (r / 2) (min (1 / 2) (-d / (8 * (M + 1))))
  have hδ : 0 < δ := lt_min (half_pos hr) (lt_min (by norm_num) (div_pos (neg_pos.mpr hd) (by positivity)))
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hsmall : M * δ ≤ -d / 8 := by
    have hδM : δ ≤ -d / (8 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hm : 0 < 8 * (M + 1) := by positivity
    have hprod := (le_div_iff₀ hm).mp hδM
    nlinarith
  have hsec_lim : (G δ - G 0) / δ < d / 2 := by
    have hdist : dist δ 0 < r := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hr_bound hdist hδ
  have hsec_tend : Tendsto (fun n => (F n δ - F n 0) / δ) atTop
      (𝓝 ((G δ - G 0) / δ)) :=
    ((hconv δ ⟨hδ.le, hδ1⟩).sub (hconv 0 (by simp))).div_const δ
  have hsec_ev := hsec_tend.eventually (Iio_mem_nhds (hsec_lim.trans (by linarith : d / 2 < d / 4)))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hreg, hzero, hsec_ev] with n hn h0 hsec
  intro x hx
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 δ) : DifferentiableAt ℝ (F n) t :=
    hn.1 t ⟨ht.1, ht.2.trans hδ1⟩
  have hcont : ContinuousOn (F n) (Icc 0 δ) :=
    fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hder⟩ := exists_deriv_eq_slope (F n) hδ hcont
    (fun t ht => (hdiff t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt)
  have hneg (t : ℝ) (ht : t ∈ Icc 0 δ) : deriv (F n) t < 0 := by
    have hL := hn.2 t ⟨ht.1, ht.2.trans hδ1⟩ c ⟨hc.1.le, hc.2.le.trans hδ1⟩
    have habs : |t - c| ≤ δ := abs_le.mpr ⟨by linarith [ht.1, hc.2], by linarith [ht.2, hc.1]⟩
    have hdiff_le := (le_abs_self _).trans (hL.trans (mul_le_mul_of_nonneg_left habs hM))
    rw [sub_zero] at hder
    change (F n δ - F n 0) / δ < d / 4 at hsec
    linarith
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 δ) hcont
    (fun t ht => hneg t (interior_subset ht))
  simpa only [h0] using hanti (show (0 : ℝ) ∈ Icc 0 δ from ⟨le_rfl, hδ.le⟩)
    (show x ∈ Icc 0 δ from ⟨hx.1.le, hx.2⟩) hx.1

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
