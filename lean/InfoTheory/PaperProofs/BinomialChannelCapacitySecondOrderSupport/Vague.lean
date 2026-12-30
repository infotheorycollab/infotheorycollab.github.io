import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Kernels

/-! # Vague convergence: compactness, uniqueness of limits, Lemma 5 (iii) and (v) -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Nat CompactlySupported

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### Measures with a weighted mass bound -/

/-- `ν` lives on `[0,∞)` and `∫ e^{-x/32} dν ≤ D`. -/
def WB (D : ℝ≥0∞) (ν : Measure ℝ) : Prop :=
  ν (Iio 0) = 0 ∧ ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / 32))) ∂ν ≤ D

lemma WB.ae_nonneg {D : ℝ≥0∞} {ν : Measure ℝ} (h : WB D ν) : ∀ᵐ x ∂ν, 0 ≤ x := by
  rw [ae_iff]; convert h.1 using 2; ext x; simp

lemma WB.finite {D : ℝ≥0∞} (hD : D ≠ ⊤) {ν : Measure ℝ} (h : WB D ν) :
    IsFiniteMeasureOnCompacts ν := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have h1 : ν K ≤ ENNReal.ofReal (Real.exp (r / 32)) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / 32))) ∂ν := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    calc ν K = ∫⁻ x in K, 1 ∂ν := by simp
      _ ≤ ∫⁻ x in K, ENNReal.ofReal (Real.exp (r / 32)) *
            ENNReal.ofReal (Real.exp (-(x / 32))) ∂ν := by
          refine setLIntegral_mono' hK.measurableSet fun x hx => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have := hr hx
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
          exact Real.one_le_exp (by linarith [le_abs_self x])
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.2.trans_lt hD.lt_top))

lemma WB.integrable_weight {D : ℝ≥0∞} (hD : D ≠ ⊤) {ν : Measure ℝ} (h : WB D ν) :
    Integrable (fun x => Real.exp (-(x / 32))) ν := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => Real.exp_nonneg _)]
  exact h.2.trans_lt hD.lt_top

lemma WB.integral_weight_le {D : ℝ≥0∞} (hD : D ≠ ⊤) {ν : Measure ℝ} (h : WB D ν) :
    ∫ x, Real.exp (-(x / 32)) ∂ν ≤ D.toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => Real.exp_nonneg _)
    (by fun_prop)]
  exact ENNReal.toReal_mono hD h.2

lemma WB.integrable {D : ℝ≥0∞} (hD : D ≠ ⊤) {ν : Measure ℝ} (h : WB D ν) {g : ℝ → ℝ} {A : ℝ}
    (hg : AEStronglyMeasurable g ν) (hb : ∀ᵐ x ∂ν, |g x| ≤ A * Real.exp (-(x / 32))) :
    Integrable g ν :=
  ((h.integrable_weight hD).const_mul A).mono' hg hb

lemma WB.abs_integral_le {D : ℝ≥0∞} (hD : D ≠ ⊤) {ν : Measure ℝ} (h : WB D ν) {g : ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hb : ∀ᵐ x ∂ν, |g x| ≤ A * Real.exp (-(x / 32))) :
    |∫ x, g x ∂ν| ≤ A * D.toReal := by
  have hb' : ∀ᵐ x ∂ν, ‖g x‖ ≤ A * Real.exp (-(x / 32)) := hb
  have h1 := norm_integral_le_of_norm_le ((h.integrable_weight hD).const_mul A) hb'
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (h.integral_weight_le hD) hA)

/-! ### A continuous cutoff on `ℝ` -/

/-- `1` on `[-X,X]`, `0` off `[-X-1,X+1]`. -/
noncomputable def cut (X x : ℝ) : ℝ := max 0 (min 1 (X + 1 - |x|))

lemma continuous_cut (X : ℝ) : Continuous (cut X) := by unfold cut; fun_prop

lemma cut_nonneg (X x : ℝ) : 0 ≤ cut X x := le_max_left _ _

lemma cut_le_one (X x : ℝ) : cut X x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cut_eq_one {X x : ℝ} (h : |x| ≤ X) : cut X x = 1 := by
  unfold cut; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma cut_mono {X Y : ℝ} (h : X ≤ Y) (x : ℝ) : cut X x ≤ cut Y x := by unfold cut; gcongr

lemma hasCompactSupport_cut (X : ℝ) : HasCompactSupport (cut X) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (X + 1)) fun x hx => ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at hx
  unfold cut
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-! ### Limits of integrals -/

/-- Fatou's lemma for vague limits. -/
lemma vague_lintegral_le {l : Filter ℕ} [l.NeBot] {μ : ℕ → Measure ℝ} {σ : Measure ℝ}
    (hσ : IsFiniteMeasureOnCompacts σ) (hμ : ∀ᶠ i in l, IsFiniteMeasureOnCompacts (μ i))
    (hv : VagueTendsto μ l σ) {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {D : ℝ≥0∞}
    (hD : ∀ᶠ i in l, ∫⁻ x, ENNReal.ofReal (f x) ∂(μ i) ≤ D) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂σ ≤ D := by
  have hc : ∀ N : ℕ, Continuous fun x => f x * cut N x := fun N => hf.mul (continuous_cut N)
  have hs : ∀ N : ℕ, HasCompactSupport fun x => f x * cut N x := fun N =>
    (hasCompactSupport_cut N).mul_left
  have key : ∀ N : ℕ, ∫⁻ x, ENNReal.ofReal (f x * cut N x) ∂σ ≤ D := by
    intro N
    have h0 : ∀ x, 0 ≤ f x * cut N x := fun x => mul_nonneg (hf0 x) (cut_nonneg _ _)
    have e : ∀ ν : Measure ℝ, IsFiniteMeasureOnCompacts ν →
        ENNReal.ofReal (∫ x, f x * cut N x ∂ν) = ∫⁻ x, ENNReal.ofReal (f x * cut N x) ∂ν :=
      fun ν hν => ofReal_integral_eq_lintegral_ofReal
        ((hc N).integrable_of_hasCompactSupport (hs N)) (Eventually.of_forall h0)
    rw [← e σ hσ]
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (hv _ (hc N) (hs N))) ?_
    filter_upwards [hμ, hD] with i hi hi2
    simp only [Function.comp]
    rw [e _ hi]
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_).trans hi2
    exact mul_le_of_le_one_right (hf0 x) (cut_le_one _ _)
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (μ := σ)
    (f := fun (N : ℕ) x => ENNReal.ofReal (f x * cut N x)) (F := fun x => ENNReal.ofReal (f x))
    (fun N => (hc N).measurable.ennreal_ofReal.aemeasurable) ?_ ?_) key
  · refine Eventually.of_forall fun x N M h => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left (cut_mono (by exact_mod_cast h) x) (hf0 x)
  · refine Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with N hN
    rw [cut_eq_one (Nat.ceil_le.1 hN), mul_one]

lemma WB.limit {l : Filter ℕ} [l.NeBot] {μ : ℕ → Measure ℝ} {σ : Measure ℝ} {D : ℝ≥0∞}
    (hD : D ≠ ⊤) (hσ : IsFiniteMeasureOnCompacts σ) (hμ : ∀ᶠ i in l, WB D (μ i))
    (hv : VagueTendsto μ l σ) : WB D σ := by
  have hfin : ∀ᶠ i in l, IsFiniteMeasureOnCompacts (μ i) := hμ.mono fun i h => h.finite hD
  constructor
  · have h := vague_lintegral_le hσ hfin hv (f := fun x => max (-x) 0) (by fun_prop)
      (fun x => le_max_right _ _) (D := 0) ?_
    · have h2 := (lintegral_eq_zero_iff (by fun_prop)).1 (le_antisymm h zero_le)
      have h3 : ∀ᵐ x ∂σ, 0 ≤ x := by
        filter_upwards [h2] with x hx
        have : max (-x) 0 ≤ 0 := by simpa using hx
        linarith [le_max_left (-x) 0]
      rw [ae_iff] at h3; convert h3 using 2; ext x; simp
    · filter_upwards [hμ] with i hi
      rw [nonpos_iff_eq_zero, lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [hi.ae_nonneg] with x hx
      simp [hx]
  · exact vague_lintegral_le hσ hfin hv (by fun_prop) (fun x => Real.exp_nonneg _)
      (hμ.mono fun i h => h.2)

/-- Vague convergence and the weighted mass bound give convergence of integrals of continuous
functions on `[0,∞)` that are `O(e^{-x/2})`. -/
lemma vague_decay {l : Filter ℕ} {μ : ℕ → Measure ℝ} {σ : Measure ℝ} {D : ℝ≥0∞}
    (hD : D ≠ ⊤) (hσ : WB D σ) (hμ : ∀ᶠ i in l, WB D (μ i)) (hv : VagueTendsto μ l σ)
    {g : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hg : ContinuousOn g (Ici 0))
    (hb : ∀ x : ℝ, 0 ≤ x → |g x| ≤ A * Real.exp (-(x / 2))) :
    Tendsto (fun i => ∫ x, g x ∂(μ i)) l (𝓝 (∫ x, g x ∂σ)) := by
  set g0 : ℝ → ℝ := fun x => g (max x 0) with hg0
  have hg0c : Continuous g0 :=
    hg.comp_continuous (by fun_prop) fun x => le_max_right x 0
  have e : ∀ ν : Measure ℝ, WB D ν → ∫ x, g x ∂ν = ∫ x, g0 x ∂ν := fun ν hν => by
    refine integral_congr_ae ?_
    filter_upwards [hν.ae_nonneg] with x hx
    simp [hg0, hx]
  have hb0 : ∀ x : ℝ, 0 ≤ x → |g0 x| ≤ A * Real.exp (-(x / 2)) := fun x hx => by
    simp only [hg0, max_eq_left hx]; exact hb x hx
  have hexp : ∀ x : ℝ, Real.exp (-(x / 2)) = Real.exp (-(15 / 32 * x)) * Real.exp (-(x / 32)) :=
    fun x => by rw [← Real.exp_add]; congr 1; ring
  -- truncation error
  have htr : ∀ X : ℝ, 0 ≤ X → ∀ ν : Measure ℝ, WB D ν →
      |∫ x, g0 x ∂ν - ∫ x, g0 x * cut X x ∂ν| ≤ A * Real.exp (-(15 / 32 * X)) * D.toReal := by
    intro X hX ν hν
    have hfin := hν.finite hD
    have hbig : ∀ x : ℝ, 0 ≤ x → |g0 x| ≤ A * Real.exp (-(x / 32)) := fun x hx => by
      refine (hb0 x hx).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [Real.exp_le_exp]; linarith
    have i1 : Integrable g0 ν := hν.integrable hD hg0c.aestronglyMeasurable
      (hν.ae_nonneg.mono hbig)
    have i2 : Integrable (fun x => g0 x * cut X x) ν :=
      (hg0c.mul (continuous_cut X)).integrable_of_hasCompactSupport
        (hasCompactSupport_cut X).mul_left
    rw [← integral_sub i1 i2]
    refine hν.abs_integral_le hD (by positivity) ?_
    filter_upwards [hν.ae_nonneg] with x hx
    rcases le_total x X with h | h
    · rw [cut_eq_one (by rwa [abs_of_nonneg hx])]; simp; positivity
    · have h1 : |g0 x - g0 x * cut X x| ≤ |g0 x| := by
        rw [show g0 x - g0 x * cut X x = g0 x * (1 - cut X x) by ring, abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        rw [abs_of_nonneg (by linarith [cut_le_one X x])]; linarith [cut_nonneg X x]
      refine h1.trans ((hb0 x hx).trans ?_)
      rw [hexp x, ← mul_assoc]
      gcongr
  have hlim0 : Tendsto (fun i => ∫ x, g0 x ∂(μ i)) l (𝓝 (∫ x, g0 x ∂σ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : Tendsto (fun X : ℝ => A * Real.exp (-(15 / 32 * X)) * D.toReal) atTop (𝓝 0) := by
      have : Tendsto (fun X : ℝ => Real.exp (-(15 / 32 * X))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
      simpa using (this.const_mul A).mul_const D.toReal
    obtain ⟨X, hX, hX0⟩ :=
      ((h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and
        (eventually_ge_atTop 0)).exists
    have h2 := hv (fun x => g0 x * cut X x) (hg0c.mul (continuous_cut X))
      (hasCompactSupport_cut X).mul_left
    rw [Metric.tendsto_nhds] at h2
    filter_upwards [hμ, h2 (ε / 3) (by positivity)] with i hi hi2
    rw [Real.dist_eq] at hi2 ⊢
    have a := abs_le.1 (htr X hX0 _ hi)
    have b := abs_le.1 (htr X hX0 _ hσ)
    have c := abs_lt.1 hi2
    rw [abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  rw [e σ hσ]
  exact hlim0.congr' (hμ.mono fun i hi => (e _ hi).symm)

/-- Integrals of kernels that converge in the sense of `UC` against vaguely convergent measures. -/
lemma vague_UC {l : Filter ℕ} (hl : l ≤ atTop) {μ : ℕ → Measure ℝ} {σ : Measure ℝ} {D : ℝ≥0∞}
    (hD : D ≠ ⊤) (hσ : WB D σ) (hμ : ∀ᶠ i in l, WB D (μ i)) (hμn : ∀ᶠ i in l, μ i (Ioi (i : ℝ)) = 0)
    (hv : VagueTendsto μ l σ)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hg : ContinuousOn g (Ici 0))
    (hb : ∀ x : ℝ, 0 ≤ x → |g x| ≤ A * Real.exp (-(x / 2))) (hUC : UC f g)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) (μ i)) :
    Tendsto (fun i => ∫ x, f i x ∂(μ i)) l (𝓝 (∫ x, g x ∂σ)) := by
  have h1 := vague_decay hD hσ hμ hv hA hg hb
  have h2 : Tendsto (fun i => ∫ x, f i x ∂(μ i) - ∫ x, g x ∂(μ i)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hd : 0 < ε / (D.toReal + 1) := by positivity
    filter_upwards [hl (hUC _ hd), hμ, hμn, hf] with i h3 h4 h5 h6
    have hae : ∀ᵐ x ∂(μ i), |f i x - g x| ≤ ε / (D.toReal + 1) * Real.exp (-(x / 32)) := by
      have h5' : ∀ᵐ x : ℝ ∂(μ i), x ≤ (i : ℝ) := by
        rw [ae_iff]; convert h5 using 2; ext x; simp
      filter_upwards [h4.ae_nonneg, h5'] with x hx hx2 using h3 x hx hx2
    have hgi : Integrable g (μ i) := by
      refine h4.integrable (A := A) hD ?_ ?_
      · have : (μ i).restrict (Ici 0) = μ i :=
          Measure.restrict_eq_self_of_ae_mem h4.ae_nonneg
        rw [← this]; exact hg.aestronglyMeasurable measurableSet_Ici
      · filter_upwards [h4.ae_nonneg] with x hx
        refine (hb x hx).trans (mul_le_mul_of_nonneg_left ?_ hA)
        rw [Real.exp_le_exp]; linarith
    have hfg : Integrable (fun x => f i x - g x) (μ i) :=
      h4.integrable hD (h6.sub hgi.aestronglyMeasurable) hae
    have hfi : Integrable (f i) (μ i) := by
      have := hfg.add hgi
      refine this.congr (Eventually.of_forall fun x => by simp)
    rw [Real.dist_eq, sub_zero, ← integral_sub hfi hgi]
    refine (h4.abs_integral_le hD hd.le hae).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have : 0 ≤ D.toReal := ENNReal.toReal_nonneg
    nlinarith
  simpa using h2.add h1

/-! ### Existence and uniqueness of vague limits -/

lemma VagueTendsto.unique {l : Filter ℕ} [l.NeBot] {μ : ℕ → Measure ℝ} {σ₁ σ₂ : Measure ℝ}
    (h1 : IsFiniteMeasureOnCompacts σ₁) (h2 : IsFiniteMeasureOnCompacts σ₂)
    (hv1 : VagueTendsto μ l σ₁) (hv2 : VagueTendsto μ l σ₂) : σ₁ = σ₂ :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    tendsto_nhds_unique (hv1 f f.continuous f.hasCompactSupport)
      (hv2 f f.continuous f.hasCompactSupport)

/-- Vague compactness, by the Riesz–Markov–Kakutani theorem: along an ultrafilter, measures with a
common weighted mass bound converge vaguely. -/
theorem exists_vague_limit (l : Ultrafilter ℕ) {μ : ℕ → Measure ℝ} {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hμ : ∀ᶠ i in (l : Filter ℕ), WB D (μ i)) :
    ∃ σ : Measure ℝ, IsFiniteMeasureOnCompacts σ ∧ WB D σ ∧ VagueTendsto μ l σ := by
  have hfin : ∀ᶠ i in (l : Filter ℕ), IsFiniteMeasureOnCompacts (μ i) :=
    hμ.mono fun i h => h.finite hD
  have hex : ∀ f : C_c(ℝ, ℝ), ∃ L : ℝ, Tendsto (fun i => ∫ x, f x ∂(μ i)) l (𝓝 L) := by
    intro f
    -- `|f x| ≤ K e^{-x/32}`
    have hc : Continuous fun x => f x * Real.exp (x / 32) := by
      have := f.continuous; fun_prop
    obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support f.hasCompactSupport.mul_right
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    have hb : ∀ x, |f x| ≤ K * Real.exp (-(x / 32)) := fun x => by
      have := hK x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at this
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact this
    have hmem : ∀ᶠ i in (l : Filter ℕ), ∫ x, f x ∂(μ i) ∈ Icc (-(K * D.toReal)) (K * D.toReal) := by
      filter_upwards [hμ] with i hi
      exact abs_le.1 (hi.abs_integral_le hD hK0 (Eventually.of_forall hb))
    obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (l.map fun i => ∫ x, f x ∂(μ i)) hmem
    exact ⟨L, hL⟩
  choose L hL using hex
  let Λ₀ : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        refine tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr' ?_)
        filter_upwards [hfin] with i hi
        exact (integral_add (f := ⇑f) (g := ⇑g)
          (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
          (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)).symm
      map_smul' := fun c f => by
        refine tendsto_nhds_unique (hL (c • f)) (((hL f).const_mul c).congr fun i => ?_)
        rw [← integral_const_mul]
        rfl }
  let Λ : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ fun f hf =>
    ge_of_tendsto (hL f) (Eventually.of_forall fun i => integral_nonneg fun x => hf x)
  have hσ : IsFiniteMeasureOnCompacts (RealRMK.rieszMeasure Λ) := inferInstance
  have hv : VagueTendsto μ l (RealRMK.rieszMeasure Λ) := by
    intro f hf hs
    have h1 := RealRMK.integral_rieszMeasure Λ ⟨⟨f, hf⟩, hs⟩
    have h2 := hL ⟨⟨f, hf⟩, hs⟩
    change ∫ x, f x ∂(RealRMK.rieszMeasure Λ) = L _ at h1
    rw [h1]; exact h2
  exact ⟨_, hσ, WB.limit hD hσ hμ hv, hv⟩

/-! ### The class `𝓜` -/

lemma measurableSet_JJ (j : ℕ) : MeasurableSet (JJ j) := by
  have e : JJ j = Ici 0 ∩ (Real.sqrt ⁻¹' Ico (j : ℝ) (j + 1)) := by ext x; simp [JJ]
  rw [e]
  exact measurableSet_Ici.inter (Real.continuous_sqrt.measurable measurableSet_Ico)

lemma mem_JJ_floor {x : ℝ} (hx : 0 ≤ x) : x ∈ JJ ⌊√x⌋₊ :=
  ⟨hx, Nat.floor_le (Real.sqrt_nonneg x), Nat.lt_floor_add_one _⟩

/-- Integrals of functions bounded by `c_j` on `J_j`. -/
lemma lintegral_le_JJ {ν : Measure ℝ} (hν : ν (Iio 0) = 0) {f : ℝ → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (hc : ∀ j, ∀ x ∈ JJ j, f x ≤ c j) : ∫⁻ x, f x ∂ν ≤ ∑' j, c j * ν (JJ j) := by
  have h1 : ∀ᵐ x ∂ν, x ∈ ⋃ j, JJ j := by
    have : ∀ᵐ x ∂ν, 0 ≤ x := by rw [ae_iff]; convert hν using 2; ext x; simp
    exact this.mono fun x hx => mem_iUnion.2 ⟨_, mem_JJ_floor hx⟩
  calc ∫⁻ x, f x ∂ν = ∫⁻ x in ⋃ j, JJ j, f x ∂ν := by
        rw [Measure.restrict_eq_self_of_ae_mem h1]
    _ ≤ ∑' j, ∫⁻ x in JJ j, f x ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, c j * ν (JJ j) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (measurableSet_JJ j) (hc j)

/-- `∑_j e^{-j/32}`. -/
noncomputable def Dw : ℝ≥0∞ := ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((j : ℝ) / 32)))

lemma Dw_ne_top : Dw ≠ ⊤ := by
  unfold Dw
  have h : Summable fun j : ℕ => Real.exp (-((j : ℝ) / 32)) := by
    have := Real.summable_exp_nat_mul_iff.2 (by norm_num : (-(1 / 32) : ℝ) < 0)
    exact this.congr fun j => by congr 1; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => Real.exp_nonneg _) h]
  exact ENNReal.ofReal_ne_top

lemma weight_le_JJ {j : ℕ} {x : ℝ} (hx : x ∈ JJ j) :
    Real.exp (-(x / 32)) ≤ Real.exp (-((j : ℝ) / 32)) := by
  obtain ⟨h0, h1, _⟩ := hx
  rw [Real.exp_le_exp]
  have h2 : ((j : ℝ)) ^ 2 ≤ x := by
    calc ((j : ℝ)) ^ 2 ≤ √x ^ 2 := by gcongr
      _ = x := Real.sq_sqrt h0
  have h3 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero j
  linarith

lemma WB_of_JJ {ν : Measure ℝ} (h0 : ν (Iio 0) = 0) {C : ℝ≥0∞} (hC : ∀ j, ν (JJ j) ≤ C) :
    WB (Dw * C) ν := by
  refine ⟨h0, (lintegral_le_JJ h0 fun j x hx => ENNReal.ofReal_le_ofReal (weight_le_JJ hx)).trans ?_⟩
  unfold Dw
  rw [← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun j => mul_le_mul_right (hC j) _

lemma MemM.exists_WB {σ : Measure ℝ} (h : MemM σ) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ WB D σ := by
  obtain ⟨h0, C, hC⟩ := h
  exact ⟨_, ENNReal.mul_ne_top Dw_ne_top ENNReal.ofReal_ne_top, WB_of_JJ h0 hC⟩

lemma MemM.finite {σ : Measure ℝ} (h : MemM σ) : IsFiniteMeasureOnCompacts σ := by
  obtain ⟨D, hD, hw⟩ := h.exists_WB
  exact hw.finite hD

/-- Continuous bump equal to `1` on `J_j` and supported near it. -/
noncomputable def bumpJ (j : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (min (√x - j + 1) (j + 2 - √x)))

/-- **Lemma 5(iii)**, the mass bound of a vague limit. -/
lemma vague_JJ_le {l : Filter ℕ} [l.NeBot] {μ : ℕ → Measure ℝ} {σ : Measure ℝ} {D : ℝ≥0∞}
    (hD : D ≠ ⊤) (hσ : IsFiniteMeasureOnCompacts σ) (hμ : ∀ᶠ i in l, WB D (μ i))
    (hv : VagueTendsto μ l σ) {C : ℝ≥0∞} (hC : ∀ j, ∀ᶠ i in l, μ i (JJ j) ≤ C) (j : ℕ) :
    σ (JJ j) ≤ 3 * C := by
  have hfin : ∀ᶠ i in l, IsFiniteMeasureOnCompacts (μ i) := hμ.mono fun i h => h.finite hD
  have h := vague_lintegral_le hσ hfin hv (f := bumpJ j) (by unfold bumpJ; fun_prop)
    (fun x => le_max_left _ _) (D := 3 * C) ?_
  · refine le_trans ?_ h
    calc σ (JJ j) = ∫⁻ x in JJ j, 1 ∂σ := by simp
      _ ≤ ∫⁻ x in JJ j, ENNReal.ofReal (bumpJ j x) ∂σ := by
          refine setLIntegral_mono' (measurableSet_JJ j) fun x hx => ?_
          obtain ⟨_, h1, h2⟩ := hx
          have : bumpJ j x = 1 := by
            unfold bumpJ
            rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
          rw [this]; simp
      _ ≤ _ := setLIntegral_le_lintegral _ _
  · filter_upwards [hμ, hC (j - 1), hC j, hC (j + 1)] with i hi h1 h2 h3
    set T : Set ℝ := Iio 0 ∪ (JJ (j - 1) ∪ (JJ j ∪ JJ (j + 1))) with hT
    have hTm : MeasurableSet T := measurableSet_Iio.union ((measurableSet_JJ _).union
      ((measurableSet_JJ _).union (measurableSet_JJ _)))
    calc ∫⁻ x, ENNReal.ofReal (bumpJ j x) ∂(μ i) ≤ ∫⁻ x, T.indicator 1 x ∂(μ i) := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ T
          · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (max_le zero_le_one (min_le_left _ _))
          · rw [indicator_of_notMem hx]
            have h0 : 0 ≤ x := by
              by_contra h; exact hx (Or.inl (not_le.1 h))
            have hz : bumpJ j x = 0 := by
              refine max_eq_left ((min_le_right _ _).trans ?_)
              by_contra hpos
              rw [not_le, lt_min_iff] at hpos
              have hf := mem_JJ_floor h0
              have a1 := Nat.floor_le (Real.sqrt_nonneg x)
              have a2 := Nat.lt_floor_add_one (√x)
              have b1 : (⌊√x⌋₊ : ℝ) < (j : ℝ) + 2 := by linarith [hpos.2]
              have b2 : (j : ℝ) < (⌊√x⌋₊ : ℝ) + 2 := by linarith [hpos.1]
              have b1' : ⌊√x⌋₊ < j + 2 := by exact_mod_cast b1
              have b2' : j < ⌊√x⌋₊ + 2 := by exact_mod_cast b2
              have : ⌊√x⌋₊ = j - 1 ∨ ⌊√x⌋₊ = j ∨ ⌊√x⌋₊ = j + 1 := by omega
              rcases this with h | h | h <;> rw [h] at hf
              · exact hx (Or.inr (Or.inl hf))
              · exact hx (Or.inr (Or.inr (Or.inl hf)))
              · exact hx (Or.inr (Or.inr (Or.inr hf)))
            simp [hz]
      _ = μ i T := by rw [lintegral_indicator_one hTm]
      _ ≤ μ i (Iio 0) + (μ i (JJ (j - 1)) + (μ i (JJ j) + μ i (JJ (j + 1)))) := by
          refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
          refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
          exact measure_union_le _ _
      _ ≤ 0 + (C + (C + C)) := by rw [hi.1]; gcongr
      _ = 3 * C := by ring

/-! ### Lemma 5(v): injectivity of `K` -/

lemma exp_mem_expSet {D : ℝ≥0∞} (hD : D ≠ ⊤) {σ : Measure ℝ} (h : WB D σ) {t : ℝ} (ht : t < 1 / 2) :
    t ∈ ProbabilityTheory.integrableExpSet id
      (σ.withDensity fun x => ENNReal.ofReal (Real.exp (-x))) := by
  change Integrable _ _
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine h.integrable hD (A := 1) (by fun_prop) ?_
  filter_upwards [h.ae_nonneg] with x hx
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← Real.exp_add, one_mul,
    abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  simp only [id]; nlinarith

lemma moments_eq {σ : Measure ℝ} (n : ℕ) :
    ∫ x, (x : ℂ) ^ n ∂(σ.withDensity fun x => ENNReal.ofReal (Real.exp (-x))) =
      (((n ! : ℝ) * Kop σ n : ℝ) : ℂ) := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  unfold Kop
  rw [← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  unfold kk
  have : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [Complex.real_smul]; push_cast; field_simp

/-- **Lemma 5(v)**: `K` is injective on measures with a weighted mass bound, hence on `𝓜`. -/
theorem Kop_injective {D : ℝ≥0∞} (hD : D ≠ ⊤) {σ₁ σ₂ : Measure ℝ} (h1 : WB D σ₁) (h2 : WB D σ₂)
    (h : ∀ s, Kop σ₁ s = Kop σ₂ s) : σ₁ = σ₂ := by
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-x)) with hf
  set U : Set ℂ := {z : ℂ | z.re < 1 / 2} with hU
  have hsub : ∀ σ : Measure ℝ, WB D σ → ∀ z ∈ U,
      z.re ∈ interior (ProbabilityTheory.integrableExpSet id (σ.withDensity f)) := by
    intro σ hσ z hz
    exact interior_maximal (t := Iio (1 / 2 : ℝ)) (fun t ht => exp_mem_expSet hD hσ (mem_Iio.1 ht)) isOpen_Iio hz
  have h0U : (0 : ℂ) ∈ U := by simp [hU]
  have han : ∀ σ : Measure ℝ, WB D σ →
      AnalyticOnNhd ℂ (ProbabilityTheory.complexMGF id (σ.withDensity f)) U := fun σ hσ z hz =>
    ProbabilityTheory.analyticOnNhd_complexMGF z (hsub σ hσ z hz)
  have hder : ∀ σ : Measure ℝ, WB D σ → ∀ n : ℕ,
      iteratedDeriv n (ProbabilityTheory.complexMGF id (σ.withDensity f)) 0 =
        (((n ! : ℝ) * Kop σ n : ℝ) : ℂ) := by
    intro σ hσ n
    rw [ProbabilityTheory.iteratedDeriv_complexMGF (hsub σ hσ 0 h0U) n, ← moments_eq n]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
  have hev : ProbabilityTheory.complexMGF id (σ₁.withDensity f) =ᶠ[𝓝 0]
      ProbabilityTheory.complexMGF id (σ₂.withDensity f) := by
    have p1 := ((han σ₁ h1) 0 h0U).hasFPowerSeriesAt.eventually_hasSum
    have p2 := ((han σ₂ h2) 0 h0U).hasFPowerSeriesAt.eventually_hasSum
    have e : (fun n : ℕ => iteratedDeriv n
          (ProbabilityTheory.complexMGF id (σ₁.withDensity f)) 0 / (n ! : ℂ)) =
        fun n : ℕ => iteratedDeriv n
          (ProbabilityTheory.complexMGF id (σ₂.withDensity f)) 0 / (n ! : ℂ) := by
      ext n; rw [hder σ₁ h1, hder σ₂ h2, h n]
    rw [e] at p1
    filter_upwards [p1, p2] with z hz1 hz2
    simpa using hz1.unique hz2
  have hUc : IsPreconnected U :=
    (convex_halfSpace_re_lt (1 / 2)).isPreconnected
  have heq := (han σ₁ h1).eqOn_of_preconnected_of_eventuallyEq (han σ₂ h2) hUc h0U hev
  have hfin : ∀ σ : Measure ℝ, WB D σ → IsFiniteMeasure (σ.withDensity f) := by
    intro σ hσ
    refine isFiniteMeasure_withDensity_ofReal ?_
    refine (hσ.integrable hD (A := 1) (by fun_prop) ?_).2
    filter_upwards [hσ.ae_nonneg] with x hx
    rw [one_mul, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]; linarith
  haveI := hfin σ₁ h1
  haveI := hfin σ₂ h2
  have hρ : σ₁.withDensity f = σ₂.withDensity f := by
    refine Measure.ext_of_charFun ?_
    ext t
    rw [← ProbabilityTheory.complexMGF_id_mul_I, ← ProbabilityTheory.complexMGF_id_mul_I]
    exact heq (by simp [hU])
  have hinv : ∀ σ : Measure ℝ, (σ.withDensity f).withDensity (fun x => (f x)⁻¹) = σ := fun σ =>
    withDensity_inv_same (by fun_prop)
      (Eventually.of_forall fun x => by simp [hf, Real.exp_pos])
      (Eventually.of_forall fun x => ENNReal.ofReal_ne_top)
  rw [← hinv σ₁, ← hinv σ₂, hρ]

lemma WB.mono {D D' : ℝ≥0∞} (h : D ≤ D') {ν : Measure ℝ} (hν : WB D ν) : WB D' ν :=
  ⟨hν.1, hν.2.trans h⟩

/-- **Lemma 5(v)** on `𝓜`. -/
theorem Kop_injective_MemM {σ₁ σ₂ : Measure ℝ} (h1 : MemM σ₁) (h2 : MemM σ₂)
    (h : ∀ s, Kop σ₁ s = Kop σ₂ s) : σ₁ = σ₂ := by
  obtain ⟨D₁, hD₁, w₁⟩ := h1.exists_WB
  obtain ⟨D₂, hD₂, w₂⟩ := h2.exists_WB
  exact Kop_injective ((max_lt hD₁.lt_top hD₂.lt_top).ne : max D₁ D₂ ≠ ⊤) (w₁.mono (le_max_left _ _))
    (w₂.mono (le_max_right _ _)) h

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
