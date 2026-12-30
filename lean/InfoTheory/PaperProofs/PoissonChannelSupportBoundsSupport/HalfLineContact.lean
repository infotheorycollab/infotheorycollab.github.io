import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineStructure
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineVague

/-! Uniform derivative control around the Poisson peak contact. -/

open scoped BigOperators BoundedContinuousFunction Classical ENNReal Topology
open Filter MeasureTheory Metric Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The analytic growth bound on the expanding disk supplies a common first
derivative modulus on the fixed interval `[0, 1]`. -/
theorem peakAnalyticGap_derivative_lipschitz :
    ∃ (M B₀ : ℝ), 0 < M ∧ 16 ≤ B₀ ∧
      ∀ {lam₀ A : ℝ}, 0 ≤ lam₀ → 0 < A → B₀ ≤ A + lam₀ →
        ∀ opt : ShamaiOptimizer lam₀ A,
          let F := fun x : ℝ => (peakAnalyticGap opt (x : ℂ)).re
          (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F t) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
            |deriv F t - deriv F s| ≤ M * |t - s| := by
  obtain ⟨C, B₁, hC, hB₁, hbase⟩ :=
    peakAnalyticGap_analytic_and_growth (γ := 1 / 2) (by norm_num) (by norm_num)
  let K := C * 10 * Real.exp 18
  refine ⟨2 * K, max B₁ 64, by dsimp [K]; positivity, hB₁.trans (le_max_left _ _), ?_⟩
  intro lam₀ A hlam hA hB opt F
  let B := A + lam₀
  have hBpos : 0 < B := add_pos_of_pos_of_nonneg hA hlam
  have h8 : 8 ≤ Real.sqrt B := by
    rw [Real.le_sqrt (by norm_num) hBpos.le]
    exact (by norm_num : (8 : ℝ) ^ 2 ≤ 64).trans ((le_max_right _ _).trans hB)
  have hspos := Real.sqrt_pos.mpr hBpos
  obtain ⟨hana, hgrowth⟩ := hbase hlam hA ((le_max_left _ _).trans hB) opt
  have hsub : closedBall (0 : ℂ) 3 ⊆ closedBall (-1 : ℂ) ((1 / 2 : ℝ) * Real.sqrt B) := by
    intro z hz
    rw [mem_closedBall_iff_norm, sub_zero] at hz
    rw [mem_closedBall_iff_norm, sub_neg_eq_add]
    have htri := norm_add_le z (1 : ℂ)
    rw [norm_one] at htri
    linarith
  have hbd (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 3) : ‖peakAnalyticGap opt z‖ ≤ K := by
    have hz_norm : ‖z‖ ≤ 3 := by simpa only [mem_closedBall_iff_norm, sub_zero] using hz
    let u : ℂ := (B : ℂ) - z * (Real.sqrt B : ℂ)
    have hu_re : B / 2 ≤ u.re := by
      have hzre : z.re ≤ Real.sqrt B / 2 :=
        (Complex.re_le_norm z).trans (hz_norm.trans (by linarith))
      have hmul := mul_le_mul_of_nonneg_right hzre hspos.le
      have hs2 := Real.sq_sqrt hBpos.le
      change B / 2 ≤ ((B : ℂ) - z * (Real.sqrt B : ℂ)).re
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith
    have hu_im : |u.im| ≤ 3 * Real.sqrt B := by
      change |((B : ℂ) - z * (Real.sqrt B : ℂ)).im| ≤ _
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        mul_zero, zero_add, zero_sub, abs_neg, abs_mul, abs_of_nonneg hspos.le]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm z).trans hz_norm) hspos.le
    have hsquare : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hmul : (‖u‖ - u.re) * (‖u‖ + u.re) = u.im ^ 2 := by nlinarith
    have hsum : B ≤ ‖u‖ + u.re := by linarith [Complex.re_le_norm u]
    have him : u.im ^ 2 ≤ 9 * B := by
      have hh := pow_le_pow_left₀ (abs_nonneg u.im) hu_im 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hBpos.le] at hh
      nlinarith
    have hdiff : ‖u‖ - u.re ≤ 18 := by
      have hge := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr (Complex.re_le_norm u))
      rw [hmul] at hge
      apply le_of_mul_le_mul_right _ hBpos
      nlinarith
    calc
      ‖peakAnalyticGap opt z‖ ≤ C * (1 + ‖z‖ ^ 2) * Real.exp (‖u‖ - u.re) := hgrowth z (hsub hz)
      _ ≤ K := by
        dsimp only [K]
        gcongr
        nlinarith [norm_nonneg z]
  let D := fun x : ℝ => (deriv (peakAnalyticGap opt) (x : ℂ)).re
  have hball (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      closedBall (x : ℂ) 1 ⊆ closedBall (0 : ℂ) 3 := by
    intro z hz
    rw [mem_closedBall_iff_norm, sub_zero]
    rw [mem_closedBall_iff_norm] at hz
    have htri := norm_add_le (z - (x : ℂ)) (x : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hx.1] at htri
    linarith [hx.2]
  have hAna (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      AnalyticAt ℂ (peakAnalyticGap opt) (x : ℂ) :=
    hana _ (hsub (hball x hx (mem_closedBall_self zero_le_one)))
  have hF (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt F (D x) x := by
    have h := (hAna x hx).differentiableAt.hasDerivAt.comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  refine ⟨fun x hx => (hF x hx).differentiableAt, fun t ht s hs => ?_⟩
  have hder (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt D (iteratedDeriv 2 (peakAnalyticGap opt) (x : ℂ)).re (Icc 0 1) x := by
    have h := (hAna x hx).deriv.differentiableAt.hasDerivAt.comp_ofReal
    have hm := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    simpa only [D, iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def,
      Complex.reCLM_apply] using hm
  have hder_bd (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖(iteratedDeriv 2 (peakAnalyticGap opt) (x : ℂ)).re‖ ≤ 2 * K := by
    have hclosed := hana.mono ((hball x hx).trans hsub)
    have hdiff : DiffContOnCl ℂ (peakAnalyticGap opt) (ball (x : ℂ) 1) :=
      ⟨(hclosed.mono ball_subset_closedBall).differentiableOn, by
        rw [closure_ball (x : ℂ) one_ne_zero]; exact hclosed.continuousOn⟩
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      2 zero_lt_one hdiff (fun z hz => hbd z (hball x hx (sphere_subset_closedBall hz)))
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by simpa using hcauchy)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hder_bd (convex_Icc 0 1) hs ht
  rw [(hF t ht).deriv, (hF s hs).deriv]
  simpa only [Real.norm_eq_abs] using h

/-- The endpoint at (u=B) is a contact for each positive-width Poisson optimizer. -/
theorem peakAnalyticGap_zero_at_peak {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) : (peakAnalyticGap opt ((0 : ℝ) : ℂ)).re = 0 := by
  rw [peakAnalyticGap_real_eq hlam hA opt le_rfl (by rw [zero_mul]; positivity),
    Complex.ofReal_re, zero_mul, sub_zero]
  obtain ⟨i, hi⟩ := opt.endpoints.2
  have hk := opt.kkt_eq i
  rw [hi] at hk
  simpa only [ShamaiOptimizer.optQ, sub_eq_zero] using hk

/-- The normalized mass at the peak is the normalized weight of the unique
optimizer point at intensity `A + lam₀`. -/
theorem peakMeasure_endpoint_weight {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) (i : Fin opt.k) (hi : opt.pts i = A) :
    (peakMeasure opt).real ({0} : Set ℝ) = Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i := by
  have hroot := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hA hlam)
  have hcoord (j : Fin opt.k) :
      peakCoord (A + lam₀) (opt.pts j + lam₀) = 0 ↔ j = i := by
    unfold peakCoord
    rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · apply opt.pts_inj
        linarith
      · exact (hroot.ne' h).elim
    · rintro rfl
      exact Or.inl (by rw [hi, sub_self])
  rw [Measure.real_def, peakMeasure_apply_set opt (measurableSet_singleton _)]
  simp only [mem_singleton_iff, hcoord, Finset.filter_eq', Finset.mem_univ, ite_true,
    Finset.sum_singleton, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i))]

private lemma peak_scale_sqrt_tendsto {lam₀ A : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hS : Tendsto (fun n => A n / Real.sqrt (A n + lam₀ n)) atTop atTop) :
    Tendsto (fun n => Real.sqrt (A n + lam₀ n)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) hS
  have hB : 0 < A n + lam₀ n := add_pos_of_pos_of_nonneg (hA n) (hlam n)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hB), ← pow_two, Real.sq_sqrt hB.le]
  linarith [hlam n]

private theorem poisson_peak_has_isolated_endpoint_along {lam₀ A : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hS : Tendsto (fun n => A n / Real.sqrt (A n + lam₀ n)) atTop atTop)
    (opt : ∀ n, ShamaiOptimizer (lam₀ n) (A n))
    (sol : HalfLineKKTSol)
    (hgap : ∀ x : ℝ, Tendsto (fun n => (peakAnalyticGap (opt n) (x : ℂ)).re)
      atTop (𝓝 (sol.gap x))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, peakMeasure (opt n) (Ioo 0 δ) = 0 := by
  obtain ⟨M, B₀, hM, hB₀, hreg⟩ := peakAnalyticGap_derivative_lipschitz
  have hroot := peak_scale_sqrt_tendsto hlam hA hS
  have hB : ∀ᶠ n in atTop, B₀ ≤ A n + lam₀ n := by
    filter_upwards [hroot.eventually_ge_atTop (Real.sqrt B₀)] with n hn
    have hcast := pow_le_pow_left₀ (Real.sqrt_nonneg B₀) hn 2
    rwa [Real.sq_sqrt (by linarith : 0 ≤ B₀), Real.sq_sqrt
      (add_nonneg (hA n).le (hlam n))] at hcast
  obtain ⟨δ₀, hδ₀, hno⟩ := eventually_no_positive_zero_of_simple_contact
    ((sol.analyticAt_gap 0).differentiableAt.hasDerivAt)
    sol.gap_deriv_zero_lt_zero hM.le (fun x _ => hgap x)
    (hB.mono fun n hn => hreg (hlam n) (hA n) hn (opt n))
    (Eventually.of_forall fun n => peakAnalyticGap_zero_at_peak (hlam n) (hA n) (opt n))
  let δ := min 1 δ₀
  have hδ : 0 < δ := lt_min zero_lt_one hδ₀
  have hδ1 : δ ≤ δ₀ := min_le_right _ _
  have hδone : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hno, hroot.eventually_ge_atTop (2 : ℝ)] with n hn hroot_n
  rw [peakMeasure_apply_set (opt n) measurableSet_Ioo]
  refine Finset.sum_eq_zero fun i hi => False.elim ?_
  let B := A n + lam₀ n
  let x := peakCoord B ((opt n).pts i + lam₀ n)
  have hx : x ∈ Ioo (0 : ℝ) δ := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have hBpos : 0 < B := add_pos_of_pos_of_nonneg (hA n) (hlam n)
  have hs := Real.sqrt_pos.mpr hBpos
  have hxB : x * Real.sqrt B < B := by
    have h1 : x < Real.sqrt B := by linarith [hx.2]
    have h2 := mul_lt_mul_of_pos_right h1 hs
    rwa [← pow_two, Real.sq_sqrt hBpos.le] at h2
  have hgre := peakAnalyticGap_real_eq (hlam n) (hA n) (opt n) hx.1.le hxB
  have hdepth : B - x * Real.sqrt B = (opt n).pts i + lam₀ n := by
    dsimp [x, peakCoord]
    rw [div_mul_cancel₀ _ hs.ne']
    ring
  rw [hdepth] at hgre
  have hk := congrArg Complex.re hgre
  simp only [Complex.ofReal_re, ShamaiOptimizer.optQ, (opt n).kkt_eq i, sub_self] at hk
  exact (hn x ⟨hx.1, hx.2.le.trans hδ1⟩).ne hk

/-- The peak is isolated by one positive inward count radius for every dark
current once the root width is sufficiently large. -/
theorem theorem4_poisson_uniform_isolation :
    ∃ δ S₀ : ℝ, 0 < δ ∧ 0 < S₀ ∧
      ∀ {lam₀ A : ℝ}, 0 ≤ lam₀ → 0 < A →
        S₀ ≤ 2 * (Real.sqrt (A + lam₀) - Real.sqrt lam₀) →
        ∀ opt : ShamaiOptimizer lam₀ A, peakMeasure opt (Ioo 0 δ) = 0 := by
  by_contra! h
  have hstep (n : ℕ) : ∃ (lam₀ A : ℝ), 0 ≤ lam₀ ∧ 0 < A ∧
      (n : ℝ) + 1 ≤ 2 * (Real.sqrt (A + lam₀) - Real.sqrt lam₀) ∧
      ∃ opt : ShamaiOptimizer lam₀ A,
        peakMeasure opt (Ioo 0 (1 / ((n : ℝ) + 1))) ≠ 0 :=
    h (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity) (by positivity)
  choose lam₀ A hlam hA hwidth opt hnot using hstep
  have hSroot : Tendsto (fun n => 2 * (Real.sqrt (A n + lam₀ n) - Real.sqrt (lam₀ n))) atTop atTop :=
    tendsto_atTop_mono hwidth (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hS := peak_scale_tendsto_of_root_width hlam hA hSroot
  obtain ⟨sol, _, _, _, _, hgap⟩ := theorem4_edge_limit_complete.1 hlam hA hS opt
  obtain ⟨δ, hδ, hiso⟩ := poisson_peak_has_isolated_endpoint_along hlam hA hS opt sol hgap
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ := by
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (show ∀ᶠ x : ℝ in 𝓝 0, x < δ from Iio_mem_nhds hδ)
  obtain ⟨n, hiso_n, hsmall_n⟩ := (hiso.and hsmall).exists
  apply hnot n
  exact measure_mono_null (Ioo_subset_Ioo_right hsmall_n.le) hiso_n

/-- The endpoint masses of the normalized Poisson optimizers converge to
the endpoint mass of the normalized half-line solution. -/
theorem theorem4_poisson_endpoint_mass {lam₀ A : ℕ → ℝ}
    (hlam : ∀ n, 0 ≤ lam₀ n) (hA : ∀ n, 0 < A n)
    (hSroot : Tendsto (fun n => 2 * (Real.sqrt (A n + lam₀ n) - Real.sqrt (lam₀ n))) atTop atTop)
    (opt : ∀ n, ShamaiOptimizer (lam₀ n) (A n))
    (sol : HalfLineKKTSol) (hFneg : (1 / 2 : ℝ) < sol.gap (-1))
    (hconv : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ x, f x * Real.exp (-x) ∂truncPeakMeasure (opt n))
      atTop (𝓝 (∫ x, f x * Real.exp (-x) ∂sol.μ))) :
    Tendsto (fun n => (peakMeasure (opt n)).real ({0} : Set ℝ)) atTop
      (𝓝 (sol.μ.real {0})) := by
  have hS := peak_scale_tendsto_of_root_width hlam hA hSroot
  obtain ⟨δ₁, S₀, hδ₁, _, hiso⟩ := theorem4_poisson_uniform_isolation
  have hFneq : sol.gap (-1) ≠ 0 := by linarith
  have hsupp : sol.μ.supportᶜ ∈ 𝓝[≠] (0 : ℝ) := sol.support_isolated hFneq 0
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hsupp
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ δ₂ := min_le_right _ _
  have hlim_no : sol.μ (Ioo 0 δ) = 0 := by
    apply measure_mono_null _ Measure.measure_compl_support
    intro x hx
    apply hδ₂_sub
    exact ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le hδ2, by simpa using hx.1.ne'⟩
  have hnoatom : ∀ᶠ n in atTop,
      peakMeasure (opt n) (Iio 0) = 0 ∧ peakMeasure (opt n) (Ioo 0 δ) = 0 := by
    filter_upwards [hSroot.eventually_ge_atTop S₀] with n hSn
    exact ⟨peakMeasure_Iio_zero (hlam n) (hA n) (opt n),
      measure_mono_null (Ioo_subset_Ioo_right hδ1) (hiso (hlam n) (hA n) hSn (opt n))⟩
  apply tendsto_endpoint_mass_of_vague_isolation hδ hnoatom ⟨sol.supp_nonneg, hlim_no⟩
  intro f hf hcompact
  exact peakMeasure_tendsto_compact_test hlam hA hS opt hconv hf hcompact

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
