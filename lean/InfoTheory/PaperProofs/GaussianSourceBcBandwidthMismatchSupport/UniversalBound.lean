import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CoreEngine
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.MovingCutoff

/-!
# Theorem 2: Universal Finite-SNR Outer Bound for All `b > 0`

Proves Theorem 2 (`thm:universal`) of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex`:

1. `hasDerivAt_muFn`: exact integrating-factor derivative `μ'(s) = c / (1 + s(1 - c))²`.
2. `theorem2_finite_code`: universal finite-SNR integral bound (eq. (16)) for any radially
   bounded `(k, n)` code with `D₂ < N₂ / (P + N₂)`.
3. `theorem2_universal_outer_bound`: passage to the achievable distortion closure
   `AchievableRegion2 P N1 N2 b` via `lemma1_clipping_reduction`, Fatou's lemma on the
   nonnegative `lintegral` LHS (including the `δ = 0` limit where LHS = `⊤`), and
   dominated convergence on the bounded RHS.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped BigOperators Matrix ENNReal ContDiff

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Left-hand integrand of Theorem 2 (eq. (16)), extended by `0` outside `(0, T_max)`. -/
def univLhsIntegrand (μw d1 δ D2 t : ℝ) : ℝ :=
  if 0 < t ∧ t < Tmax μw D2 then
    (1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2 / (δ + Real.log ((1 + t) / (1 + t * d1)))
  else 0

/-- Right-hand integrand of Theorem 2 (eq. (16)). -/
def univRhsIntegrand (b c TmaxVal s : ℝ) : ℝ :=
  ((1 + s) / (1 + s * (1 - c)) ^ 2) * (1 - dFn b c s / (1 + TmaxVal))

lemma hasDerivAt_muFn {c s : ℝ} (hc1 : c < 1) (hs : 0 ≤ s) :
    HasDerivAt (muFn c) (c / (1 + s * (1 - c)) ^ 2) s := by
  unfold muFn
  have hden : 1 + s * (1 - c) ≠ 0 := by nlinarith
  have hnum : HasDerivAt (fun σ : ℝ => 1 + σ) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
  have hden_d : HasDerivAt (fun σ : ℝ => 1 + σ * (1 - c)) (1 - c) s := by
    simpa using ((hasDerivAt_id s).mul_const (1 - c)).const_add (1 : ℝ)
  have hq := hnum.div hden_d hden
  convert hq using 1
  field_simp [hden]
  ring

lemma univ_g_pos {μw D2 t : ℝ} (hμ : 1 < μw) (hD2 : 0 < D2) (hμD2 : μw * D2 < 1)
    (ht0 : 0 ≤ t) (ht : t < Tmax μw D2) :
    0 < 1 / (1 + t) - μw * D2 / (1 + t * D2) := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 + t * D2 := by positivity
  rw [sub_pos, div_lt_div_iff₀ h2 h1]
  unfold Tmax at ht
  rw [lt_div_iff₀ (mul_pos hD2 (by linarith))] at ht
  nlinarith

lemma log_ratio_pos {d1 t : ℝ} (hd1_pos : 0 < d1) (hd1_lt : d1 < 1) (ht : 0 < t) :
    0 < Real.log ((1 + t) / (1 + t * d1)) := by
  refine Real.log_pos ?_
  rw [one_lt_div (by positivity)]
  nlinarith

lemma univLhsIntegrand_nonneg {μw d1 δ D2 t : ℝ}
    (hd1_pos : 0 < d1) (hd1_lt : d1 < 1) (hδ : 0 ≤ δ) :
    0 ≤ univLhsIntegrand μw d1 δ D2 t := by
  unfold univLhsIntegrand
  split_ifs with h
  · exact div_nonneg (sq_nonneg _) (add_nonneg hδ (log_ratio_pos hd1_pos hd1_lt h.1).le)
  · exact le_rfl

/-- Elementary monotonicity helper: `x ↦ x - d / (1 + T x)` is increasing on `[0, 1]`,
so for `0 ≤ x ≤ 1`, `d > 0`, `T > 0`, we have `x - d / (1 + T x) ≤ 1 - d / (1 + T)`. -/
lemma sub_div_le_at_one {x d T : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd : 0 < d) (hT : 0 < T) :
    x - d / (1 + T * x) ≤ 1 - d / (1 + T) := by
  have h1 : 0 < 1 + T * x := by positivity
  have h2 : 0 < 1 + T := by positivity
  have hdiv : d / (1 + T) ≤ d / (1 + T * x) :=
    div_le_div_of_nonneg_left hd.le h1 (by nlinarith)
  linarith

/-- Closed-form integral `∫_{Ioc 0 w} (1 + s) / (1 + s(1 - c))² ds = Phi0 c w` (eq. (19)). -/
lemma integral_Phi0 {c w : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hw : 0 ≤ w) :
    ∫ s in Ioc (0 : ℝ) w, (1 + s) / (1 + s * (1 - c)) ^ 2 = Phi0 c w := by
  rw [← intervalIntegral.integral_of_le hw]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) w,
      HasDerivAt (fun σ => Phi0 c σ) ((1 + s) / (1 + s * (1 - c)) ^ 2) s := by
    intro s hs
    rw [uIcc_of_le hw] at hs
    have h1c : 0 < 1 - c := by linarith
    have hden : 0 < 1 + s * (1 - c) := by nlinarith [hs.1]
    unfold Phi0
    have hlin : HasDerivAt (fun σ : ℝ => 1 + σ * (1 - c)) (1 - c) s := by
      simpa using ((hasDerivAt_id s).mul_const (1 - c)).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun σ => Real.log (1 + σ * (1 - c))) ((1 - c) / (1 + s * (1 - c))) s :=
      hlin.log hden.ne'
    have hfrac : HasDerivAt (fun σ => σ / (1 + σ * (1 - c))) (1 / (1 + s * (1 - c)) ^ 2) s := by
      have hq : HasDerivAt (fun σ => σ / (1 + σ * (1 - c)))
          ((1 * (1 + s * (1 - c)) - s * (1 - c)) / (1 + s * (1 - c)) ^ 2) s :=
        (hasDerivAt_id s).div hlin hden.ne'
      convert hq using 1; field_simp [hden.ne']; ring
    have htot := (hlog.const_mul (1 / (1 - c) ^ 2)).sub (hfrac.const_mul (c / (1 - c)))
    convert htot using 1
    field_simp [h1c.ne', hden.ne']
    ring
  have hcont : ContinuousOn (fun s => (1 + s) / (1 + s * (1 - c)) ^ 2) (uIcc 0 w) := by
    rw [uIcc_of_le hw]
    intro s hs
    have hden : 0 < 1 + s * (1 - c) := by nlinarith [hs.1]
    exact ((continuousAt_const.add continuousAt_id).div
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
      (pow_ne_zero 2 hden.ne')).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have h0 : Phi0 c 0 = 0 := by simp [Phi0]
  rw [h0, sub_zero] at hftc
  exact hftc

/-- Monotonicity of `∫⁻` LHS in `(D₁, D₂)` for fixed `b`: if `D₁ ≤ D₁'` and `D₂ ≤ D₂' < μw⁻¹`,
then `univLhsIntegrand μw d1 δ' D2' t ≤ univLhsIntegrand μw d1 δ D2 t`. -/
lemma univLhsIntegrand_anti {μw d1 δ δ' D2 D2' t : ℝ}
    (hμ : 1 < μw) (hd1_pos : 0 < d1) (hd1_lt : d1 < 1)
    (hδ : 0 ≤ δ) (hδ_le : δ ≤ δ')
    (hD2_pos : 0 < D2) (hD2_le : D2 ≤ D2') (hμD2' : μw * D2' < 1) :
    univLhsIntegrand μw d1 δ' D2' t ≤ univLhsIntegrand μw d1 δ D2 t := by
  have hD2'_pos : 0 < D2' := lt_of_lt_of_le hD2_pos hD2_le
  have hT_le : Tmax μw D2' ≤ Tmax μw D2 := by
    unfold Tmax
    rw [div_le_div_iff₀ (mul_pos hD2'_pos (by linarith)) (mul_pos hD2_pos (by linarith))]
    nlinarith
  unfold univLhsIntegrand
  by_cases h1 : 0 < t ∧ t < Tmax μw D2' <;> by_cases h2 : 0 < t ∧ t < Tmax μw D2
  · simp only [if_pos h1, if_pos h2]
    have ht0 : 0 < t := h1.1
    have hnum_le : 1 / (1 + t) - μw * D2' / (1 + t * D2') ≤
        1 / (1 + t) - μw * D2 / (1 + t * D2) := by
      have hfrac : μw * D2 / (1 + t * D2) ≤ μw * D2' / (1 + t * D2') := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [ht0]
      linarith
    have hnum_nn : 0 ≤ 1 / (1 + t) - μw * D2' / (1 + t * D2') :=
      (univ_g_pos hμ hD2'_pos hμD2' ht0.le h1.2).le
    have hsq_le : (1 / (1 + t) - μw * D2' / (1 + t * D2')) ^ 2 ≤
        (1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2 :=
      pow_le_pow_left₀ hnum_nn hnum_le 2
    have hlog_pos : 0 < Real.log ((1 + t) / (1 + t * d1)) := log_ratio_pos hd1_pos hd1_lt ht0
    calc (1 / (1 + t) - μw * D2' / (1 + t * D2')) ^ 2 / (δ' + Real.log ((1 + t) / (1 + t * d1)))
        ≤ (1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2 / (δ' + Real.log ((1 + t) / (1 + t * d1))) :=
          div_le_div_of_nonneg_right hsq_le (by linarith)
      _ ≤ (1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2 / (δ + Real.log ((1 + t) / (1 + t * d1))) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  · exfalso
    exact h2 ⟨h1.1, lt_of_lt_of_le h1.2 hT_le⟩
  · simp only [if_neg h1, if_pos h2]
    exact div_nonneg (sq_nonneg _) (add_nonneg hδ (log_ratio_pos hd1_pos hd1_lt h2.1).le)
  · simp only [if_neg h1, if_neg h2, le_rfl]

/-- A continuously differentiable function has a continuous first-coordinate
slope along each horizontal line in the positive quadrant. -/
lemma continuousAt_deriv_fst_of_contDiffOn {f : ℝ × ℝ → ℝ} {q : ℕ∞ω}
    (hf : ContDiffOn ℝ q f { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 })
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hq : 1 ≤ q := by simp) :
    ContinuousAt (deriv (fun τ : ℝ => f (τ, s))) t := by
  have hpair : ContDiffOn ℝ q (fun τ : ℝ => (τ, s)) (Ioi (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hcomp : ContDiffOn ℝ q (fun τ : ℝ => f (τ, s)) (Ioi (0 : ℝ)) :=
    hf.comp hpair (fun τ hτ => ⟨hτ, hs⟩)
  exact (hcomp.continuousOn_deriv_of_isOpen isOpen_Ioi hq).continuousAt
    (isOpen_Ioi.mem_nhds ht)

/-- The first-coordinate slope is also continuous as the second coordinate varies. -/
lemma continuousAt_partial_fst_snd_of_contDiffOn {f : ℝ × ℝ → ℝ} {q : ℕ∞ω}
    (hf : ContDiffOn ℝ q f { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 })
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hq : 1 ≤ q := by simp) :
    ContinuousAt (fun σ : ℝ => fderiv ℝ f (t, σ) (1, 0)) s := by
  have hopen : IsOpen { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 } :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_fst).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd)
  have hfd_cont : ContinuousAt (fderiv ℝ f) (t, s) :=
    (hf.continuousOn_fderiv_of_isOpen hopen hq).continuousAt (hopen.mem_nhds ⟨ht, hs⟩)
  have hcomp : ContinuousAt (fun σ : ℝ => fderiv ℝ f (t, σ)) s :=
    hfd_cont.comp (continuousAt_const.prodMk continuousAt_id)
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.continuousAt.comp hcomp

/-- The analogous vertical-line slope only needs continuous differentiability. -/
lemma continuousAt_deriv_snd_of_contDiffOn_one {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 })
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ContinuousAt (deriv (fun σ : ℝ => f (t, σ))) s := by
  have hswap : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f (p.2, p.1)) {p | 0 < p.1 ∧ 0 < p.2} :=
    hf.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hp => ⟨hp.2, hp.1⟩)
  exact continuousAt_deriv_fst_of_contDiffOn hswap hs ht

/-- Helper: monotone exhaustion `Ioc (a / (j + 2)) a ↑ Ioc 0 a` for `lintegral` of an
`AEMeasurable` function on `Ioi 0`. -/
lemma tendsto_lintegral_Ioc_exhaust {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi (0 : ℝ)))) :
    Tendsto (fun j : ℕ => ∫⁻ t in Ioc (a / ((j : ℝ) + 2)) a, f t) atTop
      (𝓝 (∫⁻ t in Ioc (0 : ℝ) a, f t)) := by
  let εseq : ℕ → ℝ := fun j => a / ((j : ℝ) + 2)
  have hε_mem : ∀ j, εseq j ∈ Ioo (0 : ℝ) a := fun j => by
    refine ⟨div_pos ha (by positivity), ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hε_lim : Tendsto εseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (Eventually.of_forall fun j => (hε_mem j).1)
  have hset : Ioc (0 : ℝ) a = ⋃ j : ℕ, Ioc (εseq j) a := by
    ext t; simp only [mem_Ioc, mem_iUnion]
    constructor
    · rintro ⟨ht0, hta⟩
      obtain ⟨j, hj⟩ := (tendsto_order.mp (tendsto_nhdsWithin_iff.mp hε_lim).1 |>.2 t ht0).exists
      exact ⟨j, hj, hta⟩
    · rintro ⟨j, htε, hta⟩
      exact ⟨lt_trans (hε_mem j).1 htε, hta⟩
  have hmono_set : Monotone (fun j => Ioc (εseq j) a) := by
    intro i j hij
    refine Ioc_subset_Ioc_left (div_le_div_of_nonneg_left ha.le (by positivity) ?_)
    have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hsub_0 : Ioc (0 : ℝ) a ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
  have hsub_j : ∀ j, Ioc (εseq j) a ⊆ Ioi (0 : ℝ) := fun j t ht => lt_trans (hε_mem j).1 ht.1
  have hsup : ∫⁻ t in Ioc (0 : ℝ) a, f t = ⨆ j : ℕ, ∫⁻ t in Ioc (εseq j) a, f t := by
    have hmu0 : volume.restrict (Ioc (0 : ℝ) a) = μ.restrict (Ioc (0 : ℝ) a) :=
      (Measure.restrict_restrict_of_subset hsub_0).symm
    have hmuj : ∀ j, volume.restrict (Ioc (εseq j) a) = μ.restrict (Ioc (εseq j) a) := fun j =>
      (Measure.restrict_restrict_of_subset (hsub_j j)).symm
    rw [hmu0, hset, ← lintegral_indicator (MeasurableSet.iUnion fun _ => measurableSet_Ioc)]
    have hind : (⋃ j : ℕ, Ioc (εseq j) a).indicator f =
        fun t => ⨆ j : ℕ, (Ioc (εseq j) a).indicator f t := by
      funext t
      by_cases ht : t ∈ ⋃ j : ℕ, Ioc (εseq j) a
      · rw [Set.indicator_of_mem ht]
        obtain ⟨j0, hj0⟩ := mem_iUnion.mp ht
        refine le_antisymm (le_iSup_of_le j0 (by rw [Set.indicator_of_mem hj0]))
          (iSup_le fun j => Set.indicator_le_self _ _ _)
      · rw [Set.indicator_of_notMem ht]
        symm
        refine le_antisymm (iSup_le fun j => ?_) zero_le
        have hnj : t ∉ Ioc (εseq j) a := fun h => ht (mem_iUnion.mpr ⟨j, h⟩)
        simp [Set.indicator_of_notMem hnj]
    rw [hind, lintegral_iSup' (fun j => hf.indicator measurableSet_Ioc)
          (Eventually.of_forall fun t i j hij =>
            Set.indicator_le_indicator_of_subset (hmono_set hij) (fun _ => zero_le) t)]
    exact iSup_congr fun j => by rw [lintegral_indicator measurableSet_Ioc f, hmuj j]
  rw [hsup]
  exact tendsto_atTop_iSup fun i j hij => lintegral_mono_set (hmono_set hij)

/-- The finite-blocklength outer inequality follows from the scalar MMSE
path, covariance derivative bound, and weighted channel deviation bound. -/
theorem universalFiniteBound_of_mmse_cutoff {P N1 N2 : ℝ} {k n : ℕ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hk : 0 < k) (hn : 0 < n)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (m mSlope sourceSquare channelDeviation : ℝ → ℝ → ℝ) (m0 : ℝ → ℝ)
    (hm_smooth : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => m p.1 p.2) {p | 0 < p.1 ∧ 0 < p.2})
    (hm_deriv_s : ∀ t > 0, ∀ s > 0, HasDerivAt (m t) (mSlope t s) s)
    (hm_deriv_t : ∀ t > 0, ∀ s > 0, HasDerivAt (fun τ => m τ s) (-sourceSquare t s) t)
    (hSourceNonneg : ∀ t s, 0 ≤ sourceSquare t s)
    (hDeviationNonneg : ∀ t s, 0 ≤ channelDeviation t s)
    (hSourceMeasurable : Measurable (fun p : ℝ × ℝ => sourceSquare p.1 p.2))
    (hDeviationContinuous : ∀ t > 0, ∀ s > 0, ContinuousAt (channelDeviation t) s)
    (hCore : ∀ t > 0, ∀ s > 0, -(1 + s) * mSlope t s ≤
      cParam P N1 / (1 + s * (1 - cParam P N1)) * m t s +
        Real.sqrt (sourceSquare t s * channelDeviation t s))
    (hWeighted : ∀ t > 0,
      IntegrableOn (fun s => channelDeviation t s / (1 + s)) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), channelDeviation t s / (1 + s)) ≤
        deltaExcess (code.distortion 0) (p2pLimit P N1 ((n : ℝ) / (k : ℝ))) +
          Real.log ((1 + t) / (1 + t * p2pLimit P N1 ((n : ℝ) / (k : ℝ)))))
    (hm_tendsto_s0 : ∀ t > 0, Tendsto (m t) (𝓝[>] 0) (𝓝 ((1 + t)⁻¹)))
    (hm_tendsto_t0 : ∀ s > 0, Tendsto (fun t => m t s) (𝓝[>] 0) (𝓝 (m0 s)))
    (hm_w_le : ∀ t > 0, m t (wParam P N1 N2) ≤ code.distortion 1 / (1 + t * code.distortion 1))
    (hm0_le_one : ∀ s > 0, m0 s ≤ 1)
    (hm_lower : ∀ t > 0, ∀ s > 0,
      dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t) ≤ m t s)
    {D1 D2 : ℝ} (hD1_code : code.distortion 0 ≤ D1) (hD2_code : code.distortion 1 ≤ D2)
    (hD1_ge : p2pLimit P N1 ((n : ℝ) / (k : ℝ)) ≤ D1)
    (hD2_pos : 0 < D2) (hD2_lt : D2 < N2 / (P + N2))
    (T : ℝ) (hT_pos : 0 < T)
    (hT_le : T ≤ Tmax (muFn (cParam P N1) (wParam P N1 N2)) D2) :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    let c : ℝ := cParam P N1
    let w : ℝ := wParam P N1 N2
    let μw : ℝ := muFn c w
    let d1 : ℝ := p2pLimit P N1 b
    let δ : ℝ := deltaExcess D1 d1
    (∫⁻ t in Ioo (0 : ℝ) (T),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (δ + Real.log ((1 + t) / (1 + t * d1))))) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (T) s) := by
  set b : ℝ := (n : ℝ) / (k : ℝ)
  set c : ℝ := cParam P N1
  set w : ℝ := wParam P N1 N2
  set μw : ℝ := muFn c w
  set d1 : ℝ := p2pLimit P N1 b
  set δ : ℝ := deltaExcess D1 d1
  have hb_pos : 0 < b := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
  have hc0 : 0 < c := cParam_pos hP hN1
  have hc1 : c < 1 := cParam_lt_one hP hN1
  have hw_pos : 0 < w := wParam_pos hP hN1 hN12
  have hμw_eq : μw = 1 + P / N2 := muFn_wParam hP hN1 hN12
  have hμw_gt1 : 1 < μw := by rw [hμw_eq]; linarith [div_pos hP (lt_trans hN1 hN12)]
  have hμwD2 : μw * D2 < 1 := by
    have hinv := muFn_wParam_inv hP hN1 hN12
    have hμw_pos : 0 < μw := lt_trans zero_lt_one hμw_gt1
    calc μw * D2 < μw * (N2 / (P + N2)) := mul_lt_mul_of_pos_left hD2_lt hμw_pos
      _ = μw * μw⁻¹ := by rw [← hinv]
      _ = 1 := mul_inv_cancel₀ hμw_pos.ne'
  have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
  have hd1_lt1 : d1 < 1 := p2pLimit_lt_one hP hN1 hb_pos
  have hδ_nn : 0 ≤ δ := Real.log_nonneg ((one_le_div hd1_pos).mpr hD1_ge)
  -- Helper: δ_code ≤ δ
  have hδ_code_le : deltaExcess (code.distortion 0) d1 ≤ δ := by
    unfold deltaExcess
    by_cases h0 : code.distortion 0 ≤ 0
    · have : code.distortion 0 = 0 := le_antisymm h0 (code.distortion_nonneg 0)
      rw [this, zero_div, Real.log_zero]; exact hδ_nn
    · push_neg at h0
      exact Real.log_le_log (div_pos h0 hd1_pos) (div_le_div_of_nonneg_right hD1_code hd1_pos.le)
  -- Step 1: For fixed t ∈ (0, T), prove pointwise inequality in t (eq. after (17))
  have hpt_t : ∀ t ∈ Ioo (0 : ℝ) (T),
      ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
        (δ + Real.log ((1 + t) / (1 + t * d1)))) ≤
      ∫⁻ s in Ioc (0 : ℝ) w,
        ENNReal.ofReal (((1 + s) / (1 + s * (1 - c)) ^ 2) * sourceSquare t s) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    -- For every ε ∈ (0, w), integrate d/ds (μ(s) m(t, s)) over [ε, w]
    have hdiff_s : ∀ s > (0 : ℝ),
        -(1 / (1 + s * (1 - c))) * Real.sqrt (sourceSquare t s * channelDeviation t s) ≤
          deriv (fun σ => muFn c σ * m t σ) s := by
      intro s hs
      have h1s : 0 < 1 + s := by linarith
      have hden : 0 < 1 + s * (1 - c) := by nlinarith
      have hd : HasDerivAt (fun σ => muFn c σ * m t σ)
          (c / (1 + s * (1 - c)) ^ 2 * m t s + muFn c s * mSlope t s) s :=
        (hasDerivAt_muFn hc1 hs.le).mul (hm_deriv_s t ht0 s hs)
      rw [hd.deriv]
      have hPoint : -(1 + s) * mSlope t s ≤
          c / (1 + s * (1 - c)) * m t s + Real.sqrt (sourceSquare t s * channelDeviation t s) :=
        hCore t ht0 s hs
      have hmul := mul_le_mul_of_nonneg_left hPoint (div_nonneg zero_le_one hden.le)
      have h1 : (1 / (1 + s * (1 - c))) * (-(1 + s) * mSlope t s) =
          -(muFn c s * mSlope t s) := by
        unfold muFn
        field_simp [hden.ne'] <;> ring
      have h2 : (1 / (1 + s * (1 - c))) * (c / (1 + s * (1 - c)) * m t s) =
          c / (1 + s * (1 - c)) ^ 2 * m t s := by
        field_simp [hden.ne'] <;> ring
      rw [mul_add, h1, h2] at hmul
      linarith only [hmul]
    -- Reusable continuity of σ ↦ [A(t, σ)] on (0, ∞)
    have hA_cont_s : ∀ s > (0 : ℝ), ContinuousAt (fun σ => sourceSquare t σ) s := by
      intro s hs0
      have hopen : IsOpen { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 } :=
        (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_fst).inter
          (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd)
      have h1 := continuousAt_partial_fst_snd_of_contDiffOn hm_smooth ht0 hs0
      have heq : (fun σ => sourceSquare t σ) =ᶠ[𝓝 s]
          (fun σ => -(fderiv ℝ (fun p : ℝ × ℝ => m p.1 p.2) (t, σ) (1, 0))) := by
        filter_upwards [eventually_gt_nhds hs0] with σ hσ
        have hcdσ : DifferentiableAt ℝ (fun p : ℝ × ℝ => m p.1 p.2) (t, σ) :=
          (hm_smooth.contDiffAt (hopen.mem_nhds ⟨ht0, hσ⟩)).differentiableAt (by simp)
        have hline : HasDerivAt (fun τ => (τ, σ)) (1, 0) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t σ)
        have hcomp := hcdσ.hasFDerivAt.comp_hasDerivAt t hline
        have hEq := hcomp.unique (hm_deriv_t t ht0 σ hσ)
        linarith
      exact h1.neg.congr heq.symm
    -- FTC on [ε, w]
    have hint_eps : ∀ ε ∈ Ioo (0 : ℝ) w,
        muFn c ε * m t ε - μw * m t w ≤
          ∫ s in Ioc ε w, (1 / (1 + s * (1 - c))) *
            Real.sqrt (sourceSquare t s * channelDeviation t s) := by
      intro ε hε
      have hcont_d : ContinuousOn (fun s => deriv (fun σ => muFn c σ * m t σ) s) (Icc ε w) := by
        intro s hs
        have hs0 : 0 < s := lt_of_lt_of_le hε.1 hs.1
        have hm_d_cont : ContinuousAt (deriv (fun σ : ℝ => m t σ)) s :=
          continuousAt_deriv_snd_of_contDiffOn_one hm_smooth ht0 hs0
        have hm_cont : ContinuousAt (fun σ : ℝ => m t σ) s := (hm_deriv_s t ht0 s hs0).continuousAt
        have hmu_cont : ContinuousAt (muFn c) s := (hasDerivAt_muFn hc1 hs0.le).continuousAt
        have hmu_d_cont : ContinuousAt (fun σ : ℝ => c / (1 + σ * (1 - c)) ^ 2) s :=
          continuousAt_const.div
            ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
            (pow_ne_zero 2 (by change 1 + s * (1 - c) ≠ 0; nlinarith))
        have heq : (fun σ => deriv (fun u => muFn c u * m t u) σ) =ᶠ[𝓝 s]
            (fun σ => c / (1 + σ * (1 - c)) ^ 2 * m t σ + muFn c σ * deriv (fun u => m t u) σ) := by
          filter_upwards [eventually_gt_nhds hs0] with σ hσ
          have hd : HasDerivAt (fun u => muFn c u * m t u)
              (c / (1 + σ * (1 - c)) ^ 2 * m t σ + muFn c σ * mSlope t σ) σ :=
            (hasDerivAt_muFn hc1 hσ.le).mul (hm_deriv_s t ht0 σ hσ)
          rw [hd.deriv, (hm_deriv_s t ht0 σ hσ).deriv]
        exact ((hmu_d_cont.mul hm_cont).add (hmu_cont.mul hm_d_cont)).congr heq.symm |>.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun σ => muFn c σ * m t σ)
        (f' := fun σ => deriv (fun u => muFn c u * m t u) σ)
        (fun s hs => by
          rw [uIcc_of_le hε.2.le] at hs
          have hs0 : 0 < s := lt_of_lt_of_le hε.1 hs.1
          have hd : HasDerivAt (fun u => muFn c u * m t u) _ s :=
            (hasDerivAt_muFn hc1 hs0.le).mul (hm_deriv_s t ht0 s hs0)
          exact hd.differentiableAt.hasDerivAt)
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hε.2.le]; exact hcont_d))
      have hcont_rhs : ContinuousOn (fun s => (1 / (1 + s * (1 - c))) *
          Real.sqrt (sourceSquare t s * channelDeviation t s)) (Icc ε w) := by
        intro s hs
        have hs0 : 0 < s := lt_of_lt_of_le hε.1 hs.1
        have hB_cont := hDeviationContinuous t ht0 s hs0
        exact ((continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
          (by change 1 + s * (1 - c) ≠ 0; nlinarith)).mul
            (Real.continuous_sqrt.continuousAt.comp ((hA_cont_s s hs0).mul hB_cont))).continuousWithinAt
      rw [intervalIntegral.integral_of_le hε.2.le] at hftc
      have hmono := setIntegral_mono_on
        ((hcont_rhs.neg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
        ((hcont_d.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc
        (fun s hs => by simpa [neg_mul] using hdiff_s s (lt_trans hε.1 hs.1))
      simp only [Pi.neg_apply, integral_neg] at hmono
      linarith
    -- Now bound ∫_{Ioc ε w} (1/(1+s(1-c))) √([A] Bdev) by Cauchy–Schwarz in s!
    have hcs_eps : ∀ ε ∈ Ioo (0 : ℝ) w,
        muFn c ε * m t ε - μw * m t w ≤
          Real.sqrt (∫ s in Ioc ε w, ((1 + s) / (1 + s * (1 - c)) ^ 2) * sourceSquare t s) *
          Real.sqrt (δ + Real.log ((1 + t) / (1 + t * d1))) := by
      intro ε hε
      have h1a := hWeighted t ht0
      have hB_int : IntegrableOn (fun s => channelDeviation t s / (1 + s)) (Ioc ε w) volume :=
        h1a.1.mono_set (fun s hs => lt_trans hε.1 hs.1)
      have hB_le : ∫ s in Ioc ε w, channelDeviation t s / (1 + s) ≤
          δ + Real.log ((1 + t) / (1 + t * d1)) := by
        have hsub : ∫ s in Ioc ε w, channelDeviation t s / (1 + s) ≤
            ∫ s in Ioi (0 : ℝ), channelDeviation t s / (1 + s) :=
          setIntegral_mono_set h1a.1
            (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
              div_nonneg (hDeviationNonneg t s) (by linarith [mem_Ioi.mp hs]))
            (Eventually.of_forall fun s hs => lt_trans hε.1 hs.1)
        linarith [h1a.2, hδ_code_le]
      -- Continuity of [A(t, ·)] on Icc ε w gives IntegrableOn
      have hA_cont : ContinuousOn (fun s => ((1 + s) / (1 + s * (1 - c)) ^ 2) *
          sourceSquare t s) (Icc ε w) := by
        intro s hs
        have hs0 : 0 < s := lt_of_lt_of_le hε.1 hs.1
        exact (((continuousAt_const.add continuousAt_id).div
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
          (pow_ne_zero 2 (by change 1 + s * (1 - c) ≠ 0; nlinarith))).mul
            (hA_cont_s s hs0)).continuousWithinAt
      have hA_int : IntegrableOn (fun s => ((1 + s) / (1 + s * (1 - c)) ^ 2) *
          sourceSquare t s) (Ioc ε w) volume :=
        hA_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      -- Rewrite integrand as √f * √g on Ioc ε w
      let f : ℝ → ℝ := fun s => if s ∈ Ioc ε w then
        ((1 + s) / (1 + s * (1 - c)) ^ 2) * sourceSquare t s else 0
      let g : ℝ → ℝ := fun s => if s ∈ Ioc ε w then channelDeviation t s / (1 + s) else 0
      have hf_nn : ∀ s, 0 ≤ f s := fun s => by
        simp only [f]; split_ifs with hs
        · have hs0 : 0 < s := lt_trans hε.1 hs.1
          exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (hSourceNonneg t s)
        · exact le_rfl
      have hg_nn : ∀ s, 0 ≤ g s := fun s => by
        simp only [g]; split_ifs with hs
        · have hs0 : 0 < s := lt_trans hε.1 hs.1
          exact div_nonneg (hDeviationNonneg t s) (by linarith)
        · exact le_rfl
      have hfg_eq : ∀ s ∈ Ioc ε w,
          (1 / (1 + s * (1 - c))) * Real.sqrt (sourceSquare t s * channelDeviation t s) =
          Real.sqrt (f s) * Real.sqrt (g s) := by
        intro s hs
        have hs0 : 0 < s := lt_trans hε.1 hs.1
        have h1s : 0 < 1 + s := by linarith
        have hden : 0 < 1 + s * (1 - c) := by nlinarith
        simp only [f, g, if_pos hs]
        rw [← Real.sqrt_mul (mul_nonneg (div_nonneg h1s.le (sq_nonneg _)) (hSourceNonneg t s))]
        have hrew : ((1 + s) / (1 + s * (1 - c)) ^ 2 * sourceSquare t s) *
            (channelDeviation t s / (1 + s)) =
            (1 / (1 + s * (1 - c))) ^ 2 * (sourceSquare t s * channelDeviation t s) := by
          field_simp [h1s.ne', hden.ne']
        rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg zero_le_one hden.le)]
      have hf_int : IntegrableOn f (Ioc ε w) volume :=
        hA_int.congr_fun (fun s hs => by simp only [f, if_pos hs]) measurableSet_Ioc
      have hg_int : IntegrableOn g (Ioc ε w) volume :=
        hB_int.congr_fun (fun s hs => by simp only [g, if_pos hs]) measurableSet_Ioc
      have hfg_int : IntegrableOn (fun s => Real.sqrt (f s) * Real.sqrt (g s)) (Ioc ε w) volume := by
        refine (hf_int.add hg_int).mono' ?_ ?_
        · exact (Real.continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).mul
            (Real.continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
          rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          have hsq : 0 ≤ (Real.sqrt (f s) - Real.sqrt (g s)) ^ 2 := sq_nonneg _
          have h1 : Real.sqrt (f s) ^ 2 = f s := Real.sq_sqrt (hf_nn s)
          have h2 : Real.sqrt (g s) ^ 2 = g s := Real.sq_sqrt (hg_nn s)
          have h3 : 0 ≤ Real.sqrt (f s) * Real.sqrt (g s) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have h4 : 2 * (Real.sqrt (f s) * Real.sqrt (g s)) ≤ f s + g s := by nlinarith
          change Real.sqrt (f s) * Real.sqrt (g s) ≤ f s + g s
          linarith
      have hcs := integral_sqrt_mul_sqrt_le hf_int hg_int hf_nn hg_nn hfg_int
      have h1 := hint_eps ε hε
      rw [setIntegral_congr_fun measurableSet_Ioc hfg_eq] at h1
      have hf_eq_int : ∫ s in Ioc ε w, f s =
          ∫ s in Ioc ε w, ((1 + s) / (1 + s * (1 - c)) ^ 2) * sourceSquare t s :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp only [f, if_pos hs]
      have hg_eq_int : ∫ s in Ioc ε w, g s = ∫ s in Ioc ε w, channelDeviation t s / (1 + s) :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp only [g, if_pos hs]
      rw [hf_eq_int, hg_eq_int] at hcs
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB_le) (Real.sqrt_nonneg _)))
    -- Let ε ↓ 0 and pass to lintegral in s
    have hmw_le : m t w ≤ D2 / (1 + t * D2) := by
      have h1 := hm_w_le t ht0
      have h2 : code.distortion 1 / (1 + t * code.distortion 1) ≤ D2 / (1 + t * D2) := by
        have hnn := code.distortion_nonneg 1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans h2
    have hlim_eps : Tendsto (fun ε => muFn c ε * m t ε) (𝓝[>] 0) (𝓝 ((1 + t)⁻¹)) := by
      have hmu0 : Tendsto (muFn c) (𝓝[>] 0) (𝓝 1) := by
        have hcont : ContinuousAt (muFn c) 0 := (hasDerivAt_muFn hc1 le_rfl).continuousAt
        simpa [muFn_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have h := hmu0.mul (hm_tendsto_s0 t ht0)
      rwa [one_mul] at h
    have hlim_lhs : Tendsto (fun ε => ENNReal.ofReal
        ((muFn c ε * m t ε - μw * (D2 / (1 + t * D2))) ^ 2 /
          (δ + Real.log ((1 + t) / (1 + t * d1)))))
        (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (δ + Real.log ((1 + t) / (1 + t * d1)))))) := by
      have hreal : Tendsto (fun ε => (muFn c ε * m t ε - μw * (D2 / (1 + t * D2))) ^ 2 /
          (δ + Real.log ((1 + t) / (1 + t * d1))))
          (𝓝[>] 0)
          (𝓝 (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
            (δ + Real.log ((1 + t) / (1 + t * d1))))) := by
        have h1 := ((hlim_eps.sub (tendsto_const_nhds (x := μw * (D2 / (1 + t * D2))))).pow 2).div_const
          (δ + Real.log ((1 + t) / (1 + t * d1)))
        convert h1 using 2; ring
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ muFn c ε * m t ε - μw * (D2 / (1 + t * D2)) := by
      have hgt : μw * (D2 / (1 + t * D2)) < (1 + t)⁻¹ := by
        have hg := univ_g_pos hμw_gt1 hD2_pos hμwD2 ht0.le (ht.2.trans_le hT_le)
        have : (1 + t)⁻¹ = 1 / (1 + t) := one_div _ |>.symm
        have : μw * (D2 / (1 + t * D2)) = μw * D2 / (1 + t * D2) := by ring
        linarith
      filter_upwards [(tendsto_order.mp hlim_eps).1 _ hgt] with ε hε
      linarith
    refine le_of_tendsto hlim_lhs ?_
    filter_upwards [Ioo_mem_nhdsGT hw_pos, hev_pos] with ε hε hpos
    have hle_cs : muFn c ε * m t ε - μw * (D2 / (1 + t * D2)) ≤
        Real.sqrt (∫ s in Ioc ε w, ((1 + s) / (1 + s * (1 - c)) ^ 2) * sourceSquare t s) *
        Real.sqrt (δ + Real.log ((1 + t) / (1 + t * d1))) := by
      have hμ_nn : 0 ≤ μw := (lt_trans zero_lt_one hμw_gt1).le
      linarith [hcs_eps ε hε, mul_le_mul_of_nonneg_left hmw_le hμ_nn]
    have hden_pos : 0 < δ + Real.log ((1 + t) / (1 + t * d1)) :=
      lt_of_le_of_lt hδ_nn (by linarith [log_ratio_pos hd1_pos hd1_lt1 ht0])
    have hI_nn : 0 ≤ ∫ s in Ioc ε w, ((1 + s) / (1 + s * (1 - c)) ^ 2) * sourceSquare t s :=
      setIntegral_nonneg measurableSet_Ioc fun s hs =>
        mul_nonneg (div_nonneg (by linarith [lt_trans hε.1 hs.1]) (sq_nonneg _)) (hSourceNonneg t s)
    have hsq : (muFn c ε * m t ε - μw * (D2 / (1 + t * D2))) ^ 2 ≤
        (∫ s in Ioc ε w, ((1 + s) / (1 + s * (1 - c)) ^ 2) * sourceSquare t s) *
        (δ + Real.log ((1 + t) / (1 + t * d1))) := by
      have h1 := pow_le_pow_left₀ hpos hle_cs 2
      rwa [mul_pow, Real.sq_sqrt hI_nn, Real.sq_sqrt hden_pos.le] at h1
    have hdiv := (div_le_iff₀ hden_pos).mpr hsq
    have hA_int_eps : IntegrableOn (fun s => ((1 + s) / (1 + s * (1 - c)) ^ 2) *
        sourceSquare t s) (Ioc ε w) volume := by
      have hcont : ContinuousOn (fun s => ((1 + s) / (1 + s * (1 - c)) ^ 2) *
          sourceSquare t s) (Icc ε w) := by
        intro s hs
        have hs0 : 0 < s := lt_of_lt_of_le hε.1 hs.1
        exact (((continuousAt_const.add continuousAt_id).div
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
          (pow_ne_zero 2 (by change 1 + s * (1 - c) ≠ 0; nlinarith))).mul
            (hA_cont_s s hs0)).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc ENNReal.ofReal ((muFn c ε * m t ε - μw * (D2 / (1 + t * D2))) ^ 2 /
          (δ + Real.log ((1 + t) / (1 + t * d1))))
        ≤ ENNReal.ofReal (∫ s in Ioc ε w, ((1 + s) / (1 + s * (1 - c)) ^ 2) *
            sourceSquare t s) := ENNReal.ofReal_le_ofReal hdiv
      _ = ∫⁻ s in Ioc ε w, ENNReal.ofReal (((1 + s) / (1 + s * (1 - c)) ^ 2) *
            sourceSquare t s) := by
          rw [ofReal_integral_eq_lintegral_ofReal hA_int_eps
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
              mul_nonneg (div_nonneg (by linarith [lt_trans hε.1 hs.1]) (sq_nonneg _))
                (hSourceNonneg t s))]
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) w, ENNReal.ofReal (((1 + s) / (1 + s * (1 - c)) ^ 2) *
            sourceSquare t s) :=
          lintegral_mono_set (Ioc_subset_Ioc_left hε.1.le)
  -- Step 2: Integrate over t ∈ (0, T) and apply Tonelli (lintegral_lintegral_swap)
  have htonelli :
      (∫⁻ t in Ioo (0 : ℝ) (T),
          ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
            (δ + Real.log ((1 + t) / (1 + t * d1))))) ≤
      ∫⁻ s in Ioc (0 : ℝ) w,
        ENNReal.ofReal ((1 + s) / (1 + s * (1 - c)) ^ 2) *
          (∫⁻ t in Ioo (0 : ℝ) (T), ENNReal.ofReal (sourceSquare t s)) := by
    have h1 : (∫⁻ t in Ioo (0 : ℝ) (T),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (δ + Real.log ((1 + t) / (1 + t * d1))))) ≤
        ∫⁻ t in Ioo (0 : ℝ) (T), ∫⁻ s in Ioc (0 : ℝ) w,
          ENNReal.ofReal (((1 + s) / (1 + s * (1 - c)) ^ 2) * sourceSquare t s) :=
      setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt_t)
    have hmeas : AEMeasurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (((1 + p.2) / (1 + p.2 * (1 - c)) ^ 2) * sourceSquare p.1 p.2))
        ((volume.restrict (Ioo (0 : ℝ) (T))).prod (volume.restrict (Ioc (0 : ℝ) w))) := by
      have hm1 : Measurable (fun p : ℝ × ℝ => (1 + p.2) / (1 + p.2 * (1 - c)) ^ 2) :=
        (measurable_const.add measurable_snd).div
          ((measurable_const.add (measurable_snd.mul measurable_const)).pow_const 2)
      exact (ENNReal.measurable_ofReal.comp (hm1.mul hSourceMeasurable)).aemeasurable
    rw [lintegral_lintegral_swap hmeas] at h1
    refine h1.trans (setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun s hs => ?_))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t _ => ?_)
    rw [ENNReal.ofReal_mul (div_nonneg (by linarith [hs.1]) (sq_nonneg _))]
  -- Step 3: For each s ∈ (0, w], ∫⁻_{t ∈ (0, T)} [A(t, s)] dt ≤ 1 - d(s)/(1 + T)
  have ht_int_le : ∀ s ∈ Ioc (0 : ℝ) w,
      (∫⁻ t in Ioo (0 : ℝ) (T), ENNReal.ofReal (sourceSquare t s)) ≤
        ENNReal.ofReal (1 - dFn b c s / (1 + T)) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    -- For every ε ∈ (0, T), ∫_{ε}^{T} [A(t, s)] dt = m(ε, s) - m(T, s)
    have hftc_t : ∀ ε ∈ Ioo (0 : ℝ) (T),
        ∫⁻ t in Ioc ε (T), ENNReal.ofReal (sourceSquare t s) =
          ENNReal.ofReal (m ε s - m (T) s) := by
      intro ε hε
      have hA_cont : ContinuousOn (fun τ => sourceSquare τ s) (Icc ε (T)) := by
        intro τ hτ
        have hτ0 : 0 < τ := lt_of_lt_of_le hε.1 hτ.1
        have hd := continuousAt_deriv_fst_of_contDiffOn hm_smooth hτ0 hs0
        have heq : (fun u => sourceSquare u s) =ᶠ[𝓝 τ]
            (fun u => -deriv (fun v => m v s) u) := by
          filter_upwards [eventually_gt_nhds hτ0] with u hu
          rw [(hm_deriv_t u hu s hs0).deriv, neg_neg]
        exact hd.neg.congr heq.symm |>.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ => -m τ s)
        (f' := fun τ => sourceSquare τ s)
        (fun τ hτ => by
          rw [uIcc_of_le hε.2.le] at hτ
          convert (hm_deriv_t τ (lt_of_lt_of_le hε.1 hτ.1) s hs0).neg using 1
          ring)
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hε.2.le]; exact hA_cont))
      rw [intervalIntegral.integral_of_le hε.2.le] at hftc
      have hint : IntegrableOn (fun τ => sourceSquare τ s) (Ioc ε (T)) volume :=
        hA_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ _ => hSourceNonneg τ s), hftc]
      ring_nf
    -- Pass ε ↓ 0 by monotone convergence on Ioc ε T ↑ Ioo 0 T (up to endpoint)
    have hsup_eq : ∫⁻ t in Ioo (0 : ℝ) (T), ENNReal.ofReal (sourceSquare t s) =
        ∫⁻ t in Ioc (0 : ℝ) (T), ENNReal.ofReal (sourceSquare t s) :=
      setLIntegral_congr Ioo_ae_eq_Ioc
    rw [hsup_eq]
    let εseq : ℕ → ℝ := fun j => T / ((j : ℝ) + 2)
    have hε_mem : ∀ j, εseq j ∈ Ioo (0 : ℝ) (T) := fun j => by
      refine ⟨div_pos hT_pos (by positivity), ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    have hε_lim : Tendsto εseq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun j => (hε_mem j).1)
    have hlim_val : Tendsto (fun j => ENNReal.ofReal (m (εseq j) s - m (T) s)) atTop
        (𝓝 (ENNReal.ofReal (m0 s - m (T) s))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hm_tendsto_t0 s hs0).comp hε_lim).sub tendsto_const_nhds)
    have hA_t_meas : AEMeasurable (fun τ => ENNReal.ofReal (sourceSquare τ s))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (ENNReal.measurable_ofReal.comp
        (hSourceMeasurable.comp (measurable_id.prodMk measurable_const))).aemeasurable
    have hmon_int : ∫⁻ t in Ioc (0 : ℝ) (T), ENNReal.ofReal (sourceSquare t s) =
        ENNReal.ofReal (m0 s - m (T) s) := by
      have hlim_int : Tendsto (fun j : ℕ => ∫⁻ t in Ioc (εseq j) (T),
          ENNReal.ofReal (sourceSquare t s)) atTop
          (𝓝 (∫⁻ t in Ioc (0 : ℝ) (T), ENNReal.ofReal (sourceSquare t s))) :=
        tendsto_lintegral_Ioc_exhaust hT_pos hA_t_meas
      simp_rw [fun j => hftc_t (εseq j) (hε_mem j)] at hlim_int
      exact tendsto_nhds_unique hlim_int hlim_val
    rw [hmon_int]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmax := hm_lower (T) hT_pos s hs0
    have hAtZero := hm0_le_one s hs0
    change m0 s - m (T) s ≤ 1 - dFn b c s / (1 + T)
    linarith
  -- Step 4: Combine Steps 2 and 3 and convert RHS lintegral to Bochner integral
  have hrhs_cont : ContinuousOn (fun s => univRhsIntegrand b c (T) s) (Icc 0 w) := by
    intro s hs
    unfold univRhsIntegrand dFn muFn
    have hden : 0 < 1 + s * (1 - c) := by nlinarith [hs.1]
    have hmu : 0 < (1 + s) / (1 + s * (1 - c)) := div_pos (by linarith [hs.1]) hden
    have h1 : ContinuousAt (fun σ => (1 + σ) / (1 + σ * (1 - c)) ^ 2) s :=
      (continuousAt_const.add continuousAt_id).div
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
        (pow_ne_zero 2 hden.ne')
    have h2 : ContinuousAt (fun σ => ((1 + σ) / (1 + σ * (1 - c))) ^ (-b)) s :=
      ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) hden.ne').rpow_const
        (Or.inl hmu.ne')
    exact (h1.mul (continuousAt_const.sub (h2.div_const _))).continuousWithinAt
  have hrhs_int : IntegrableOn (fun s => univRhsIntegrand b c (T) s) (Ioc 0 w) volume :=
    hrhs_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hrhs_nn : ∀ s ∈ Ioc (0 : ℝ) w, 0 ≤ univRhsIntegrand b c (T) s := by
    intro s hs
    unfold univRhsIntegrand
    have h1 : 0 ≤ (1 + s) / (1 + s * (1 - c)) ^ 2 := div_nonneg (by linarith [hs.1]) (sq_nonneg _)
    have h2 : dFn b c s / (1 + T) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact (dFn_le_one hb_pos hc0 hc1 hs.1.le).trans (by linarith)
    exact mul_nonneg h1 (by linarith)
  calc (∫⁻ t in Ioo (0 : ℝ) (T),
          ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
            (δ + Real.log ((1 + t) / (1 + t * d1)))))
      ≤ ∫⁻ s in Ioc (0 : ℝ) w,
          ENNReal.ofReal ((1 + s) / (1 + s * (1 - c)) ^ 2) *
            (∫⁻ t in Ioo (0 : ℝ) (T), ENNReal.ofReal (sourceSquare t s)) := htonelli
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) w,
          ENNReal.ofReal ((1 + s) / (1 + s * (1 - c)) ^ 2) *
            ENNReal.ofReal (1 - dFn b c s / (1 + T)) :=
        setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun s hs => by
          gcongr; exact ht_int_le s hs)
    _ = ∫⁻ s in Ioc (0 : ℝ) w, ENNReal.ofReal (univRhsIntegrand b c (T) s) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (by linarith [hs.1]) (sq_nonneg _))]; rfl
    _ = ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (T) s) :=
        (ofReal_integral_eq_lintegral_ofReal hrhs_int
          (ae_restrict_of_forall_mem measurableSet_Ioc hrhs_nn)).symm

theorem universalFiniteBound_of_mmse {P N1 N2 : ℝ} {k n : ℕ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hk : 0 < k) (hn : 0 < n)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (m mSlope sourceSquare channelDeviation : ℝ → ℝ → ℝ) (m0 : ℝ → ℝ)
    (hm_smooth : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => m p.1 p.2) {p | 0 < p.1 ∧ 0 < p.2})
    (hm_deriv_s : ∀ t > 0, ∀ s > 0, HasDerivAt (m t) (mSlope t s) s)
    (hm_deriv_t : ∀ t > 0, ∀ s > 0, HasDerivAt (fun τ => m τ s) (-sourceSquare t s) t)
    (hSourceNonneg : ∀ t s, 0 ≤ sourceSquare t s)
    (hDeviationNonneg : ∀ t s, 0 ≤ channelDeviation t s)
    (hSourceMeasurable : Measurable (fun p : ℝ × ℝ => sourceSquare p.1 p.2))
    (hDeviationContinuous : ∀ t > 0, ∀ s > 0, ContinuousAt (channelDeviation t) s)
    (hCore : ∀ t > 0, ∀ s > 0, -(1 + s) * mSlope t s ≤
      cParam P N1 / (1 + s * (1 - cParam P N1)) * m t s +
        Real.sqrt (sourceSquare t s * channelDeviation t s))
    (hWeighted : ∀ t > 0,
      IntegrableOn (fun s => channelDeviation t s / (1 + s)) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), channelDeviation t s / (1 + s)) ≤
        deltaExcess (code.distortion 0) (p2pLimit P N1 ((n : ℝ) / (k : ℝ))) +
          Real.log ((1 + t) / (1 + t * p2pLimit P N1 ((n : ℝ) / (k : ℝ)))))
    (hm_tendsto_s0 : ∀ t > 0, Tendsto (m t) (𝓝[>] 0) (𝓝 ((1 + t)⁻¹)))
    (hm_tendsto_t0 : ∀ s > 0, Tendsto (fun t => m t s) (𝓝[>] 0) (𝓝 (m0 s)))
    (hm_w_le : ∀ t > 0, m t (wParam P N1 N2) ≤ code.distortion 1 / (1 + t * code.distortion 1))
    (hm0_le_one : ∀ s > 0, m0 s ≤ 1)
    (hm_lower : ∀ t > 0, ∀ s > 0,
      dFn ((n : ℝ) / (k : ℝ)) (cParam P N1) s / (1 + t) ≤ m t s)
    {D1 D2 : ℝ} (hD1_code : code.distortion 0 ≤ D1) (hD2_code : code.distortion 1 ≤ D2)
    (hD1_ge : p2pLimit P N1 ((n : ℝ) / (k : ℝ)) ≤ D1)
    (hD2_pos : 0 < D2) (hD2_lt : D2 < N2 / (P + N2)) :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    let c : ℝ := cParam P N1
    let w : ℝ := wParam P N1 N2
    let μw : ℝ := muFn c w
    let d1 : ℝ := p2pLimit P N1 b
    let δ : ℝ := deltaExcess D1 d1
    (∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (δ + Real.log ((1 + t) / (1 + t * d1))))) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (Tmax μw D2) s) := by
  let c := cParam P N1
  let w := wParam P N1 N2
  let μw := muFn c w
  have hμw_eq : μw = 1 + P / N2 := muFn_wParam hP hN1 hN12
  have hμw_gt1 : 1 < μw := by rw [hμw_eq]; linarith [div_pos hP (lt_trans hN1 hN12)]
  have hμwD2 : μw * D2 < 1 := by
    have hinv := muFn_wParam_inv hP hN1 hN12
    have hμw_pos : 0 < μw := lt_trans zero_lt_one hμw_gt1
    calc μw * D2 < μw * (N2 / (P + N2)) := mul_lt_mul_of_pos_left hD2_lt hμw_pos
      _ = μw * μw⁻¹ := by rw [← hinv]
      _ = 1 := mul_inv_cancel₀ hμw_pos.ne'
  have hT_pos : 0 < Tmax μw D2 := Tmax_pos hμw_gt1 hD2_pos hμwD2
  exact universalFiniteBound_of_mmse_cutoff hP hN1 hN12 hk hn (code := code)
    m mSlope sourceSquare channelDeviation m0 hm_smooth hm_deriv_s hm_deriv_t
    hSourceNonneg hDeviationNonneg hSourceMeasurable hDeviationContinuous hCore hWeighted
    hm_tendsto_s0 hm_tendsto_t0 hm_w_le hm0_le_one hm_lower hD1_code hD2_code hD1_ge
    hD2_pos hD2_lt _ hT_pos le_rfl


/-- **Theorem 2 — Finite-`(k, n)` radially bounded code bound (eq. (16)):**
For any radially bounded `(k, n)` code with `b = n/k > 0`, `0 < P`, `0 < N1 < N2`,
`d₁ ≤ D₁` (`δ = log(D₁/d₁) ≥ 0`), and `0 < D₂ < N₂ / (P + N₂)` where `code.distortion 0 ≤ D₁`
and `code.distortion 1 ≤ D₂`:
`∫⁻ t in Ioo 0 T_max, ofReal (LHS(t)) ≤ ofReal (∫ s in Ioc 0 w, RHS(s))`. -/
theorem theorem2_finite_code {P N1 N2 : ℝ} {k n : ℕ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hk : 0 < k) (hn : 0 < n)
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code)
    (hm_deriv_s : ∀ t > 0, ∀ s > 0, HasDerivAt (fun σ => M.m t σ) (-frobBracket M.prob' k (M.C t s)) s)
    (hm_deriv_t : ∀ t > 0, ∀ s > 0, HasDerivAt (fun τ => M.m τ s) (-frobBracket M.prob' k (M.A t s)) t)
    (hg_deriv_s : ∀ t > 0, ∀ s > 0, HasDerivAt (fun σ => M.g t σ) (-frobBracket M.prob' k (M.B t s)) s)
    (hprod_int : ∀ (t : ℝ), 0 < t → ∀ (s : ℝ), 0 < s →
      Integrable (fun sample : M.Ω' => frobNorm (M.A t s sample) * frobNorm (Bdev M t s sample)) M.prob')
    {D1 D2 : ℝ} (hD1_code : code.distortion 0 ≤ D1) (hD2_code : code.distortion 1 ≤ D2)
    (hD1_ge : p2pLimit P N1 ((n : ℝ) / (k : ℝ)) ≤ D1)
    (hD2_pos : 0 < D2) (hD2_lt : D2 < N2 / (P + N2)) :
    let b : ℝ := (n : ℝ) / (k : ℝ)
    let c : ℝ := cParam P N1
    let w : ℝ := wParam P N1 N2
    let μw : ℝ := muFn c w
    let d1 : ℝ := p2pLimit P N1 b
    let δ : ℝ := deltaExcess D1 d1
    (∫⁻ t in Ioo (0 : ℝ) (Tmax μw D2),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (δ + Real.log ((1 + t) / (1 + t * d1))))) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c (Tmax μw D2) s) := by
  let b := (n : ℝ) / (k : ℝ)
  let c := cParam P N1
  have hCore (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 0 < s) :
      -(1 + s) * (-frobBracket M.prob' k (M.C t s)) ≤
        c / (1 + s * (1 - c)) * M.m t s +
          Real.sqrt (frobBracket M.prob' k (M.A t s) * BdevBracket M t s) := by
    simpa only [neg_mul, mul_neg, neg_neg] using theorem1_part_b hk hP hN1 M ht hs (hprod_int t ht s hs)
  have hDeviationContinuous (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 0 < s) :
      ContinuousAt (BdevBracket M t) s := by
    have hg_cont := (hg_deriv_s t ht s hs).continuousAt
    have hB_frob_cont : ContinuousAt (fun σ => frobBracket M.prob' k (M.B t σ)) s := by
      have hd := continuousAt_deriv_snd_of_contDiffOn M.g_smooth ht hs
      have heq : (fun σ => frobBracket M.prob' k (M.B t σ)) =ᶠ[𝓝 s]
          (fun σ => -deriv (fun u => M.g t u) σ) := by
        filter_upwards [eventually_gt_nhds hs] with σ hσ
        rw [(hg_deriv_s t ht σ hσ).deriv, neg_neg]
      exact hd.neg.congr heq.symm
    have heq : BdevBracket M t =ᶠ[𝓝 s]
        (fun σ => b - 2 * (1 + σ) * M.g t σ + (1 + σ) ^ 2 * frobBracket M.prob' k (M.B t σ)) := by
      filter_upwards [eventually_gt_nhds hs] with σ hσ
      exact BdevBracket_eq hk M ht hσ
    have hbase : ContinuousAt (fun σ => b - 2 * (1 + σ) * M.g t σ +
        (1 + σ) ^ 2 * frobBracket M.prob' k (M.B t σ)) s :=
      (continuousAt_const.sub ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
        hg_cont)).add (((continuousAt_const.add continuousAt_id).pow 2).mul hB_frob_cont)
    exact hbase.congr heq.symm
  have hm_lower (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 0 < s) :
      dFn b c s / (1 + t) ≤ M.m t s := by
    have hm0_nn : 0 ≤ M.m0 s := by
      refine ge_of_tendsto (M.m_tendsto_t0 s hs) (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
      refine div_nonneg (integral_nonneg_of_ae ?_) (Nat.cast_nonneg k)
      exact (M.A_posDef τ hτ s hs).mono fun _ hA => posSemidef_trace_nonneg hA.posSemidef
    have hden : 0 < 1 + t * M.m0 s := by positivity
    have hdenLe : 1 + t * M.m0 s ≤ 1 + t := by
      linarith only [mul_le_mul_of_nonneg_left (M.m0_le_one s hs) ht.le]
    exact (div_le_div_of_nonneg_left (dFn_pos (cParam_lt_one hP hN1) hs.le).le hden hdenLe).trans
      (M.m_ge_maxent t ht s hs)
  exact universalFiniteBound_of_mmse hP hN1 hN12 hk hn (code := code) M.m
    (fun t s => -frobBracket M.prob' k (M.C t s))
    (fun t s => frobBracket M.prob' k (M.A t s)) (BdevBracket M) M.m0
    (M.m_smooth.of_le le_top) hm_deriv_s hm_deriv_t (fun _ _ => frobBracket_nonneg _ _ _)
    (fun _ _ => frobBracket_nonneg _ _ _) M.A_frob_meas hDeviationContinuous hCore
    (fun t ht => let h := theorem1_part_a hk M hg_deriv_s ht; ⟨h.2.2.2.1, h.2.2.2.2.2⟩)
    M.m_tendsto_s0 M.m_tendsto_t0 M.m_w_le M.m0_le_one hm_lower
    hD1_code hD2_code hD1_ge hD2_pos hD2_lt

/-- **Theorem 2 (`thm:universal`, eq. (16)) — Passage to the Achievable Distortion Closure:**
For every `b > 0`, `P > 0`, `0 < N₁ < N₂`, and every achievable pair
`(D₁, D₂) ∈ AchievableRegion2 P N1 N2 b` with `d₁ ≤ D₁` (`δ = log(D₁/d₁) ≥ 0`) and
`D₂ < N₂ / (P + N₂)`, Fatou's lemma on the LHS and dominated convergence on the RHS transfer
the finite-`(k, n)` bound to `(D₁, D₂, b)` at any positive cutoff no greater than `Tmax`, including `δ = 0`,
where the left-hand `lintegral` equals `⊤`. -/
theorem theorem2_universal_outer_bound_cutoff {P N1 N2 b D1 D2 : ℝ}
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) (hb : 0 < b)
    (hach : (D1, D2) ∈ AchievableRegion2 P N1 N2 b)
    (hD1_ge : p2pLimit P N1 b ≤ D1) (hD2_lt : D2 < N2 / (P + N2))
    (T : ℝ) (hT_pos : 0 < T)
    (hT_le : T ≤ Tmax (muFn (cParam P N1) (wParam P N1 N2)) D2)
    (hfinite : ∀ (k n : ℕ) (_ : 0 < k) (_ : 0 < n)
      (code : JsccCode 2 P (noisePair N1 N2) k n) {ρ : ℝ} (_ : code.IsRadiallyBounded ρ)
      (D1' D2' : ℝ),
      code.distortion 0 ≤ D1' → code.distortion 1 ≤ D2' →
      p2pLimit P N1 ((n : ℝ) / (k : ℝ)) ≤ D1' → 0 < D2' → D2' < N2 / (P + N2) →
      ∀ T' : ℝ, 0 < T' → T' ≤ Tmax (muFn (cParam P N1) (wParam P N1 N2)) D2' →
      let bm : ℝ := (n : ℝ) / (k : ℝ)
      let c : ℝ := cParam P N1
      let w : ℝ := wParam P N1 N2
      let μw : ℝ := muFn c w
      let d1m : ℝ := p2pLimit P N1 bm
      (∫⁻ t in Ioo (0 : ℝ) T',
        ENNReal.ofReal (((1 / (1 + t) - μw * D2' / (1 + t * D2')) ^ 2) /
          (deltaExcess D1' d1m + Real.log ((1 + t) / (1 + t * d1m))))) ≤
        ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand bm c T' s)) :
    let c : ℝ := cParam P N1
    let w : ℝ := wParam P N1 N2
    let μw : ℝ := muFn c w
    let d1 : ℝ := p2pLimit P N1 b
    let δ : ℝ := deltaExcess D1 d1
    (∫⁻ t in Ioo (0 : ℝ) T,
      ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
        (δ + Real.log ((1 + t) / (1 + t * d1))))) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c T s) := by
  set c : ℝ := cParam P N1
  set w : ℝ := wParam P N1 N2
  set μw : ℝ := muFn c w
  set d1 : ℝ := p2pLimit P N1 b
  set δ : ℝ := deltaExcess D1 d1
  have hc0 : 0 < c := cParam_pos hP hN1
  have hc1 : c < 1 := cParam_lt_one hP hN1
  have hw : 0 < w := wParam_pos hP hN1 hN12
  have hD1_pos : 0 < D1 := hach.1 0
  have hD2_pos : 0 < D2 := hach.1 1
  have hμw_gt1 : 1 < μw := by
    rw [show μw = 1 + P / N2 from muFn_wParam hP hN1 hN12]
    linarith [div_pos hP (lt_trans hN1 hN12)]
  have hd1_pos : 0 < d1 := p2pLimit_pos hP hN1
  have hd1_lt1 : d1 < 1 := p2pLimit_lt_one hP hN1 hb
  -- For each m : ℕ, pick ε_m > 0 small enough that D2 + 2 ε_m < N2/(P + N2) and ε_m → 0
  set gap : ℝ := (N2 / (P + N2) - D2) / 4
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  let εseq : ℕ → ℝ := fun m => min gap (1 / ((m : ℝ) + 1))
  have hε_pos : ∀ m, 0 < εseq m := fun m => lt_min hgap (by positivity)
  have hε_zero : Tendsto εseq atTop (𝓝 0) := by
    refine squeeze_zero (fun m => (hε_pos m).le) (fun m => min_le_right _ _) ?_
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- For each m, extract a radially bounded (k_m, n_m) code via Definition 1 + Lemma 1 Part 1
  have hex : ∀ m : ℕ, ∃ (bm D1m D2m : ℝ),
      |bm - b| < εseq m ∧ 0 < bm ∧
      D1m = max (p2pLimit P N1 bm) (D1 + 2 * εseq m) ∧
      D2m = D2 + 2 * εseq m ∧
      (∫⁻ t in Ioo (0 : ℝ) (min T (Tmax μw D2m)),
        ENNReal.ofReal (((1 / (1 + t) - μw * D2m / (1 + t * D2m)) ^ 2) /
          (deltaExcess D1m (p2pLimit P N1 bm) + Real.log ((1 + t) / (1 + t * p2pLimit P N1 bm))))) ≤
      ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand bm c (min T (Tmax μw D2m)) s) := by
    intro m
    obtain ⟨k, n, hk, hn, code, hrat, hdist⟩ := hach.2 (εseq m) (hε_pos m)
    obtain ⟨ρ, code', hrb, hd0', hd1'⟩ := lemma1_clipping_reduction hk code (hε_pos m)
    set bm : ℝ := (n : ℝ) / (k : ℝ)
    have hbm_pos : 0 < bm := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
    set D1m : ℝ := max (p2pLimit P N1 bm) (D1 + 2 * εseq m)
    set D2m : ℝ := D2 + 2 * εseq m
    have hD1m_code : code'.distortion 0 ≤ D1m := by
      have h0 := hdist 0
      simp only [distPair, Matrix.cons_val_zero] at h0
      exact (hd0'.trans (by linarith)).trans (le_max_right _ _)
    have hD2m_code : code'.distortion 1 ≤ D2m := by
      have h1 := hdist 1
      simp only [distPair, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      dsimp only [D2m]; linarith
    have hD2m_pos : 0 < D2m := by dsimp only [D2m]; linarith [hε_pos m]
    have hD2m_lt : D2m < N2 / (P + N2) := by
      have : εseq m ≤ gap := min_le_left _ _
      dsimp only [D2m, gap] at *; linarith
    have hμw_pos := zero_lt_one.trans hμw_gt1
    have hμwD2m : μw * D2m < 1 := by
      calc μw * D2m < μw * (N2 / (P + N2)) := mul_lt_mul_of_pos_left hD2m_lt hμw_pos
        _ = 1 := by rw [← muFn_wParam_inv hP hN1 hN12, mul_inv_cancel₀ hμw_pos.ne']
    have hTm_pos := Tmax_pos hμw_gt1 hD2m_pos hμwD2m
    exact ⟨bm, D1m, D2m, hrat, hbm_pos, rfl, rfl,
      hfinite k n hk hn code' hrb D1m D2m hD1m_code hD2m_code (le_max_left _ _) hD2m_pos hD2m_lt
        (min T (Tmax μw D2m)) (lt_min hT_pos hTm_pos) (min_le_right _ _)⟩
  choose bseq D1seq D2seq hbrat hbpos hD1eq hD2eq hineq using hex
  have hb_lim : Tendsto bseq atTop (𝓝 b) := by
    refine tendsto_sub_nhds_zero_iff.mp ?_
    refine squeeze_zero_norm' (Eventually.of_forall fun m => ?_) hε_zero
    rw [Real.norm_eq_abs]; exact (hbrat m).le
  have hd1_lim : Tendsto (fun m => p2pLimit P N1 (bseq m)) atTop (𝓝 d1) := by
    unfold p2pLimit
    have hcont : Continuous (fun β : ℝ => (1 + P / N1) ^ (-β)) :=
      Real.continuous_const_rpow (by positivity : (1 + P / N1) ≠ 0) |>.comp continuous_neg
    exact hcont.continuousAt.tendsto.comp hb_lim
  have hD1_lim : Tendsto D1seq atTop (𝓝 D1) := by
    have h1 : Tendsto (fun m => D1 + 2 * εseq m) atTop (𝓝 D1) := by
      simpa using tendsto_const_nhds.add (hε_zero.const_mul 2)
    have h2 : Tendsto (fun m => max (p2pLimit P N1 (bseq m)) (D1 + 2 * εseq m)) atTop (𝓝 (max d1 D1)) :=
      hd1_lim.max h1
    rw [max_eq_right hD1_ge] at h2
    exact h2.congr fun m => (hD1eq m).symm
  have hD2_lim : Tendsto D2seq atTop (𝓝 D2) := by
    have h1 : Tendsto (fun m => D2 + 2 * εseq m) atTop (𝓝 D2) := by
      simpa using tendsto_const_nhds.add (hε_zero.const_mul 2)
    exact h1.congr fun m => (hD2eq m).symm
  have hTmax_lim : Tendsto (fun m => Tmax μw (D2seq m)) atTop (𝓝 (Tmax μw D2)) := by
    unfold Tmax
    exact (tendsto_const_nhds.sub (hD2_lim.const_mul μw)).div
      (hD2_lim.mul tendsto_const_nhds) (mul_pos hD2_pos (by linarith)).ne'
  have hT_lim := cutoff_converges hTmax_lim hT_le
  have hδ_lim : Tendsto (fun m => deltaExcess (D1seq m) (p2pLimit P N1 (bseq m))) atTop (𝓝 δ) := by
    unfold deltaExcess
    exact (Real.continuousAt_log (div_pos hD1_pos hd1_pos).ne').tendsto.comp
      (hD1_lim.div hd1_lim hd1_pos.ne')
  let Fseq (m : ℕ) (t : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (((1 / (1 + t) - μw * D2seq m / (1 + t * D2seq m)) ^ 2) /
      (deltaExcess (D1seq m) (p2pLimit P N1 (bseq m)) +
        Real.log ((1 + t) / (1 + t * p2pLimit P N1 (bseq m)))))
  have hF_meas : ∀ m, Measurable (Fseq m) := fun m => by
    unfold Fseq
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun t : ℝ => (1 / (1 + t) - μw * D2seq m / (1 + t * D2seq m)) ^ 2) :=
      ((measurable_const.div (measurable_const.add measurable_id)).sub
        (measurable_const.div (measurable_const.add (measurable_id.mul measurable_const)))).pow_const 2
    have h2 : Measurable (fun t : ℝ => deltaExcess (D1seq m) (p2pLimit P N1 (bseq m)) +
        Real.log ((1 + t) / (1 + t * p2pLimit P N1 (bseq m)))) :=
      measurable_const.add (Real.measurable_log.comp
        ((measurable_const.add measurable_id).div (measurable_const.add (measurable_id.mul measurable_const))))
    exact h1.div h2
  have hF_lim : ∀ t ∈ Ioo (0 : ℝ) T,
      Tendsto (fun m => Fseq m t) atTop
        (𝓝 (ENNReal.ofReal (((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2) /
          (δ + Real.log ((1 + t) / (1 + t * d1)))))) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hnum : Tendsto (fun m => (1 / (1 + t) - μw * D2seq m / (1 + t * D2seq m)) ^ 2) atTop
        (𝓝 ((1 / (1 + t) - μw * D2 / (1 + t * D2)) ^ 2)) := by
      refine (tendsto_const_nhds.sub ?_).pow 2
      exact (hD2_lim.const_mul μw).div
        (tendsto_const_nhds.add (hD2_lim.const_mul t)) (by positivity)
    have hlog_pos := log_ratio_pos hd1_pos hd1_lt1 ht0
    have hδ_nn : 0 ≤ δ := Real.log_nonneg ((one_le_div hd1_pos).mpr hD1_ge)
    have hden : Tendsto (fun m => deltaExcess (D1seq m) (p2pLimit P N1 (bseq m)) +
        Real.log ((1 + t) / (1 + t * p2pLimit P N1 (bseq m)))) atTop
        (𝓝 (δ + Real.log ((1 + t) / (1 + t * d1)))) := by
      refine hδ_lim.add ((Real.continuousAt_log (div_pos (by linarith) (by positivity)).ne').tendsto.comp ?_)
      exact tendsto_const_nhds.div (tendsto_const_nhds.add (hd1_lim.const_mul t)) (by positivity)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hnum.div hden (by linarith))
  -- Dominated convergence on RHS
  have hrhs_lim : Tendsto (fun m => ∫ s in Ioc (0 : ℝ) w, univRhsIntegrand (bseq m) c (min T (Tmax μw (D2seq m))) s)
      atTop (𝓝 (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c T s)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => (1 + s) / (1 + s * (1 - c)) ^ 2)
      ?_ ?_ ?_ ?_
    · intro m
      unfold univRhsIntegrand dFn muFn
      have h1 : Measurable (fun s : ℝ => (1 + s) / (1 + s * (1 - c)) ^ 2) :=
        (measurable_const.add measurable_id).div
          ((measurable_const.add (measurable_id.mul measurable_const)).pow_const 2)
      have h2 : Measurable (fun s : ℝ => 1 - ((1 + s) / (1 + s * (1 - c))) ^ (-bseq m) / (1 + min T (Tmax μw (D2seq m)))) :=
        measurable_const.sub ((((measurable_const.add measurable_id).div
          (measurable_const.add (measurable_id.mul measurable_const))).pow_const (-bseq m)).div_const _)
      exact (h1.mul h2).aestronglyMeasurable
    · have hcont : ContinuousOn (fun s => (1 + s) / (1 + s * (1 - c)) ^ 2) (Icc 0 w) := fun s hs =>
        ((continuousAt_const.add continuousAt_id).div
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
          (pow_ne_zero 2 (by change 1 + s * (1 - c) ≠ 0; nlinarith [hs.1]))).continuousWithinAt
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      unfold univRhsIntegrand
      have hTm_pos : 0 < min T (Tmax μw (D2seq m)) := by
        have hD2m_eq := hD2eq m
        have hD2m_pos : 0 < D2seq m := by linarith [hε_pos m]
        have hD2m_lt : D2seq m < N2 / (P + N2) := by
          have h1 : εseq m ≤ gap := min_le_left _ _
          dsimp only [gap] at h1
          linarith
        have hμwD2m : μw * D2seq m < 1 := by
          have hinv := muFn_wParam_inv hP hN1 hN12
          have hμw_pos : 0 < μw := lt_trans zero_lt_one hμw_gt1
          calc μw * D2seq m < μw * (N2 / (P + N2)) := mul_lt_mul_of_pos_left hD2m_lt hμw_pos
            _ = 1 := by rw [← hinv, mul_inv_cancel₀ hμw_pos.ne']
        exact lt_min hT_pos (Tmax_pos hμw_gt1 hD2m_pos hμwD2m)
      have hfac_nn : 0 ≤ (1 + s) / (1 + s * (1 - c)) ^ 2 := div_nonneg (by linarith [hs.1]) (sq_nonneg _)
      have hd_pos : 0 < dFn (bseq m) c s := dFn_pos hc1 hs.1.le
      have hd_le1 : dFn (bseq m) c s ≤ 1 := dFn_le_one (hbpos m) hc0 hc1 hs.1.le
      have hbr_nn : 0 ≤ 1 - dFn (bseq m) c s / (1 + min T (Tmax μw (D2seq m))) := by
        have : dFn (bseq m) c s / (1 + min T (Tmax μw (D2seq m))) ≤ 1 :=
          (div_le_one (by linarith)).mpr (hd_le1.trans (by linarith))
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg hfac_nn hbr_nn)]
      have hbr_le1 : 1 - dFn (bseq m) c s / (1 + min T (Tmax μw (D2seq m))) ≤ 1 := by
        linarith [div_nonneg hd_pos.le (by linarith : 0 ≤ 1 + min T (Tmax μw (D2seq m)))]
      nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      unfold univRhsIntegrand dFn
      have hmu_pos : 0 < muFn c s := muFn_pos hc1 hs.1.le
      have hd_lim : Tendsto (fun m => (muFn c s) ^ (-bseq m)) atTop (𝓝 ((muFn c s) ^ (-b))) :=
        ((Real.continuous_const_rpow hmu_pos.ne').comp continuous_neg).continuousAt.tendsto.comp hb_lim
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (hd_lim.div (tendsto_const_nhds.add hT_lim) (by linarith)))
  have hlim_rhs_enn : Tendsto (fun m => ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w,
      univRhsIntegrand (bseq m) c (min T (Tmax μw (D2seq m))) s)) atTop
      (𝓝 (ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w, univRhsIntegrand b c T s))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrhs_lim
  exact moving_fatou hT_lim Fseq _ hF_meas hF_lim hlim_rhs_enn (Eventually.of_forall hineq)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
