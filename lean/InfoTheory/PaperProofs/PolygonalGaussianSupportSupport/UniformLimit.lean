import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.GapEntire

/-!
# Limits of optimal laws

Weak limits of laws on a common ball, optimality of the limit, convergence of the capacities, and
continuous (hence locally uniform) convergence on `ℂ²` of the gaps and of the averaged posterior
means.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform

open Noise

/-- Weak convergence of laws carried by a common ball, tested on continuous functions. -/
structure WConv (κ : ℕ → Measure (ℝ × ℝ)) (μ : Measure (ℝ × ℝ)) (R : ℝ) : Prop where
  probs : ∀ n, IsProbabilityMeasure (κ n)
  prob : IsProbabilityMeasure μ
  bals : ∀ n, Bal (κ n) R
  bal : Bal μ R
  lim : ∀ f : ℝ × ℝ → ℝ, Continuous f →
    Tendsto (fun n => ∫ x, f x ∂κ n) atTop (𝓝 (∫ x, f x ∂μ))

/-- Laws on a common ball have a weakly convergent subsequence. -/
theorem exists_wconv {κ : ℕ → Measure (ℝ × ℝ)} {R : ℝ} (hp : ∀ n, IsProbabilityMeasure (κ n))
    (hb : ∀ n, Bal (κ n) R) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ, WConv (κ ∘ φ) μ R := by
  set B : Set (ℝ × ℝ) := closedBall 0 R with hB
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  have hval : Measurable (Subtype.val : B → ℝ × ℝ) := measurable_subtype_coe
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hBe : MeasurableEmbedding (Subtype.val : B → ℝ × ℝ) := MeasurableEmbedding.subtype_coe hBm
  have hmem : ∀ n, ∀ᵐ x ∂κ n, x ∈ B := fun n => (hb n).mono fun x hx => by
    rwa [hB, mem_closedBall_zero_iff]
  have hmap : ∀ n, ((κ n).comap (Subtype.val : B → ℝ × ℝ)).map Subtype.val = κ n := fun n => by
    rw [hBe.map_comap, Subtype.range_coe]; exact Measure.restrict_eq_self_of_ae_mem (hmem n)
  have hq : ∀ n, IsProbabilityMeasure ((κ n).comap (Subtype.val : B → ℝ × ℝ)) := fun n => ⟨by
    haveI := hp n
    have h1 := congrArg (fun m : Measure (ℝ × ℝ) => m univ) (hmap n)
    simp only [measure_univ] at h1
    rwa [Measure.map_apply hval MeasurableSet.univ, preimage_univ] at h1⟩
  let ν : ℕ → ProbabilityMeasure B := fun n => ⟨(κ n).comap Subtype.val, hq n⟩
  obtain ⟨ν₀, -, φ, hφ, hlim⟩ := (isCompact_univ (X := ProbabilityMeasure B)).tendsto_subseq
    (x := ν) fun n => mem_univ _
  refine ⟨φ, hφ, (ν₀ : Measure B).map Subtype.val, fun n => hp _,
    inferInstance, fun n => hb _, ?_, fun f hf => ?_⟩
  · rw [Bal, ae_map_iff hval.aemeasurable (measurableSet_le measurable_norm measurable_const)]
    exact Eventually.of_forall fun x => mem_closedBall_zero_iff.mp x.2
  · let g : B →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x : B => f x, hf.comp continuous_subtype_val⟩
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g
    have e : ∀ m : Measure B, ∫ x, f x ∂(m.map Subtype.val) = ∫ x, g x ∂m := fun m => by
      rw [integral_map hval.aemeasurable hf.aestronglyMeasurable]; rfl
    rw [e]
    refine h1.congr fun n => ?_
    show ∫ x, g x ∂((κ (φ n)).comap Subtype.val) = _
    rw [← e, hmap]; rfl

variable {κ : ℕ → Measure (ℝ × ℝ)} {μ : Measure (ℝ × ℝ)} {R : ℝ}

namespace WConv

lemma mn_lim (h : WConv κ μ R) (y : ℝ × ℝ) :
    Tendsto (fun n => pl.Mn (κ n) y) atTop (𝓝 (pl.Mn μ y)) := h.lim _ (cont_exp y)

lemma lg_lim (h : WConv κ μ R) (y : ℝ × ℝ) :
    Tendsto (fun n => pl.lg (κ n) y) atTop (𝓝 (pl.lg μ y)) := by
  haveI := h.prob
  exact ((Real.continuousAt_log (mn_pos h.bal y).ne').tendsto).comp (h.mn_lim y)

lemma dv_lim (h : WConv κ μ R) {s : ℕ → ℝ × ℝ} {s₀ : ℝ × ℝ} (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun n => pl.Dv (κ n) (s n)) atTop (𝓝 (pl.Dv μ s₀)) := by
  haveI := h.prob
  exact dv_tendsto h.probs h.bals h.bal h.lg_lim hs

/-- The limit law is carried by the limit set. -/
lemma supp_lim (h : WConv κ μ R) {K : Set (ℝ × ℝ)} (hK : IsClosed K) (hKn : K.Nonempty)
    {A : ℕ → Set (ℝ × ℝ)} (hA : ∀ n, κ n (A n)ᶜ = 0) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hd : ∀ n, ∀ x ∈ A n, infDist x K ≤ ε n) : μ Kᶜ = 0 := by
  haveI := h.prob
  have hc : Continuous fun x : ℝ × ℝ => infDist x K := continuous_infDist_pt K
  have hint : ∀ ν : Measure (ℝ × ℝ), IsProbabilityMeasure ν → Bal ν R →
      Integrable (fun x => infDist x K) ν := fun ν _ hν => by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
      hc.continuousOn
    refine Integrable.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [hν] with x hx
    exact hC x (mem_closedBall_zero_iff.mpr hx)
  have h1 : ∀ n, ∫ x, infDist x K ∂κ n ≤ ε n := fun n => by
    haveI := h.probs n
    have hae : ∀ᵐ x ∂κ n, x ∈ A n := by rw [ae_iff]; exact hA n
    have := integral_mono_ae (hint _ (h.probs n) (h.bals n)) (integrable_const (ε n))
      (hae.mono fun x hx => hd n x hx)
    simpa using this
  have h2 : ∫ x, infDist x K ∂μ ≤ 0 := le_of_tendsto_of_tendsto' (h.lim _ hc) hε h1
  have h3 := (integral_eq_zero_iff_of_nonneg (fun x => infDist_nonneg) (hint μ h.prob h.bal)).mp
    (le_antisymm h2 (integral_nonneg fun x => infDist_nonneg))
  have h4 : ∀ᵐ x ∂μ, x ∈ K := h3.mono fun x hx => (hK.mem_iff_infDist_zero hKn).mpr hx
  rwa [ae_iff] at h4

/-- **The limit law is optimal and capacities converge.** -/
theorem opt_lim (h : WConv κ μ R) {K : Set (ℝ × ℝ)} {A : ℕ → Set (ℝ × ℝ)}
    (hAm : ∀ n, MeasurableSet (A n)) (hAR : ∀ n, ∀ x ∈ A n, ‖x‖ ≤ R) (hKR : ∀ x ∈ K, ‖x‖ ≤ R)
    (hopt : ∀ n, pl.IsOpt (A n) (κ n)) (hsupp : μ Kᶜ = 0)
    (happ : ∀ s ∈ K, ∃ t : ℕ → ℝ × ℝ, (∀ n, t n ∈ A n) ∧ Tendsto t atTop (𝓝 s)) :
    pl.IsOpt K μ ∧ Tendsto (fun n => pl.Iv (κ n)) atTop (𝓝 (pl.Iv μ)) := by
  haveI := h.prob
  have hup : ∀ n, pl.Iv (κ n) ≤ ∫ x, pl.Dv μ x ∂κ n := fun n => by
    haveI := h.probs n; exact (golden (N := pl) h.bal (h.bals n)).2.1
  have hupl : Tendsto (fun n => ∫ x, pl.Dv μ x ∂κ n) atTop (𝓝 (pl.Iv μ)) := h.lim _ (dv_cont h.bal)
  have hlo : ∀ n, ∀ t ∈ A n, pl.Dv (κ n) t ≤ pl.Iv (κ n) := fun n t ht => by
    haveI := h.probs n
    have := gap_nonpos_of_opt (hAm n) (hAR n) (hopt n) ht
    rw [gap_eq (h.bals n)] at this
    unfold Iv; linarith
  have hle : ∀ s ∈ K, pl.Dv μ s ≤ pl.Iv μ := fun s hs => by
    obtain ⟨t, ht, hts⟩ := happ s hs
    exact le_of_tendsto_of_tendsto' (h.dv_lim hts) hupl fun n => (hlo n _ (ht n)).trans (hup n)
  refine ⟨opt_of_gap hKR hsupp fun s hs => ?_, ?_⟩
  · rw [gap_eq h.bal]; have := hle s hs; unfold Iv at this; linarith
  · obtain ⟨-, -, hi⟩ := mi_eq (N := pl) h.bal
    obtain ⟨s, hsK, hs⟩ := exists_notMem_null_integral_le hi hsupp
    have hsK' : s ∈ K := not_not.mp hsK
    obtain ⟨t, ht, hts⟩ := happ s hsK'
    have h1 := h.dv_lim hts
    rw [le_antisymm (hle s hsK') hs] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 hupl (fun n => hlo n _ (ht n)) hup

/-! ### Convergence on `ℂ²` -/

lemma lap_lim (h : WConv κ μ R) (z : ℂ × ℂ) :
    Tendsto (fun p : ℕ × (ℂ × ℂ) => Lap pl.γ (fun y => (pl.lg (κ p.1) y : ℂ)) p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (Lap pl.γ (fun y => (pl.lg μ y : ℂ)) z)) := by
  haveI := h.prob
  have h0 := norm_nonneg pl.ip
  unfold Lap
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => Real.exp (‖pl.ip‖ * R ^ 2 / 2) *
      Real.exp ((‖pl.ip‖ * R + 2 * (‖z‖ + 1)) * ‖y‖)) ?_ ?_ ((pl.moment _).const_mul _) ?_
  · refine Eventually.of_forall fun p => ?_
    haveI := h.probs p.1
    exact ((Complex.continuous_ofReal.comp (lg_cont (h.bals p.1))).mul
      (continuous_lapExp p.2)).aestronglyMeasurable
  · have h1 : ∀ᶠ p : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝 z, ‖p.2‖ ≤ ‖z‖ + 1 :=
      tendsto_snd.eventually ((continuous_norm.tendsto z).eventually
        (Iic_mem_nhds (lt_add_one ‖z‖)))
    filter_upwards [h1] with p hp
    haveI := h.probs p.1
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, Real.exp_add, ← mul_assoc]
    refine mul_le_mul (lg_growth (h.bals p.1) y) ((lapExp_le hp y).trans
      (Real.exp_le_exp.mpr ?_)) (norm_nonneg _) (by positivity)
    have h2 : |y.1| ≤ ‖y‖ := norm_fst_le y
    have h3 : |y.2| ≤ ‖y‖ := norm_snd_le y
    have h4 : 0 ≤ ‖z‖ + 1 := by positivity
    nlinarith
  · refine Eventually.of_forall fun y => ?_
    have h1 : Tendsto (fun p : ℕ × (ℂ × ℂ) => (pl.lg (κ p.1) y : ℂ)) (atTop ×ˢ 𝓝 z)
        (𝓝 (pl.lg μ y : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((h.lg_lim y).comp tendsto_fst)
    have h2 : Continuous fun w : ℂ × ℂ => Complex.exp (w.1 * y.1 + w.2 * y.2) := by fun_prop
    exact h1.mul ((h2.tendsto z).comp tendsto_snd)

/-- The gaps converge continuously on `ℂ²`. -/
theorem FF_lim (h : WConv κ μ R)
    (hI : Tendsto (fun n => pl.Iv (κ n)) atTop (𝓝 (pl.Iv μ))) (z : ℂ × ℂ) :
    Tendsto (fun p : ℕ × (ℂ × ℂ) => FF (κ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (FF μ z)) := by
  have h1 : Continuous fun w : ℂ × ℂ => (w.1 ^ 2 + w.2 ^ 2) / 2 := by fun_prop
  have h2 : Continuous fun w : ℂ × ℂ => Complex.exp (-(w.1 ^ 2 + w.2 ^ 2) / 2) := by fun_prop
  have h3 : Tendsto (fun p : ℕ × (ℂ × ℂ) => (pl.Iv (κ p.1) : ℂ)) (atTop ×ˢ 𝓝 z)
      (𝓝 (pl.Iv μ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp (hI.comp tendsto_fst)
  exact (((h1.tendsto z).comp tendsto_snd).sub
    (((h2.tendsto z).comp tendsto_snd).mul (h.lap_lim z))).sub h3

lemma mg_real {ν : Measure (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} (y : ℝ × ℝ) : Mg ν (fun x => (g x : ℂ)) (rc y) =
    ((∫ x, g x * gw x * Real.exp (y.1 * x.1 + y.2 * x.2) ∂ν : ℝ) : ℂ) := by
  unfold Mg Lap
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [rc]; push_cast; ring_nf

lemma qq_lim (h : WConv κ μ R) {g : ℝ × ℝ → ℝ} (hg : Continuous g) (y : ℝ × ℝ) :
    Tendsto (fun n => qq (κ n) (fun x => (g x : ℂ)) (rc y)) atTop
      (𝓝 (qq μ (fun x => (g x : ℂ)) (rc y))) := by
  haveI := h.prob
  have hgw := continuous_gw
  have h1 : ∀ f : ℝ × ℝ → ℝ, Continuous f → Tendsto (fun n => Mg (κ n) (fun x => (f x : ℂ)) (rc y))
      atTop (𝓝 (Mg μ (fun x => (f x : ℂ)) (rc y))) := fun f hf => by
    simp only [mg_real]
    exact (Complex.continuous_ofReal.tendsto _).comp (h.lim _ (by fun_prop))
  have h2 := h1 (fun _ => 1) continuous_const
  simp only [Complex.ofReal_one] at h2
  exact (h1 g hg).div h2 ((good_rc (bdd_of_bal h.bal) y).ne (bdd_of_bal h.bal))

lemma gk2_le {s : ℂ × ℂ} {S : ℝ} (hs : ‖s‖ ≤ S) (y : ℝ × ℝ) : ‖gk2 s (rc y)‖ ≤
    Real.exp (3 * S ^ 2) * (Real.exp (-(1/4) * y.1 ^ 2) * Real.exp (-(1/4) * y.2 ^ 2)) := by
  rw [norm_gk2, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have key : ∀ (w : ℂ) (u : ℝ), ‖w‖ ≤ S →
      -(u - w.re) ^ 2 / 2 + (0 - w.im) ^ 2 / 2 ≤ -(1/4) * u ^ 2 + 3 / 2 * S ^ 2 := fun w u hw => by
    have h1 : w.re ^ 2 + w.im ^ 2 ≤ S ^ 2 := by
      have := Complex.sq_norm w
      rw [Complex.normSq_apply] at this
      have h2 : ‖w‖ ^ 2 ≤ S ^ 2 := by gcongr
      nlinarith
    nlinarith [sq_nonneg (u / 2 - w.re), sq_nonneg w.im, sq_nonneg w.re]
  have a := key s.1 y.1 ((norm_fst_le s).trans hs)
  have b := key s.2 y.2 ((norm_snd_le s).trans hs)
  simp only [rc, Complex.ofReal_re, Complex.ofReal_im]
  linarith

lemma avg_lim (h : WConv κ μ R) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ 2 * R → |g x| ≤ 2 * R) (z : ℂ × ℂ) :
    Tendsto (fun p : ℕ × (ℂ × ℂ) => avg (κ p.1) (fun x => (g x : ℂ)) p.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (avg μ (fun x => (g x : ℂ)) z)) := by
  haveI := h.prob
  have hgC : Continuous fun x => (g x : ℂ) := Complex.continuous_ofReal.comp hg
  have hC' : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ 2 * R → ‖(g x : ℂ)‖ ≤ 2 * R := fun x hx => by
    rw [Complex.norm_real]; exact hC x hx
  have hR : 0 ≤ 2 * R := bdd_nonneg (bdd_of_bal h.bal)
  unfold avg
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun y : ℝ × ℝ => Real.exp (3 * (‖z‖ + 1) ^ 2) *
      (Real.exp (-(1/4) * y.1 ^ 2) * Real.exp (-(1/4) * y.2 ^ 2)) * (2 * (2 * R))) ?_ ?_ ?_ ?_)
  · refine Eventually.of_forall fun p => ?_
    haveI := h.probs p.1
    have hb := bdd_of_bal (h.bals p.1)
    have h1 : Continuous fun y : ℝ × ℝ => qq (κ p.1) (fun x => (g x : ℂ)) (rc y) :=
      continuousOn_univ.mp ((qq_contOn hb hgC hC').comp continuous_rc.continuousOn
        fun y _ => (good_rc hb y).ne hb)
    have h2 : Continuous fun y : ℝ × ℝ => gk2 p.2 (rc y) := by unfold gk2 rc; fun_prop
    exact (h2.mul h1).aestronglyMeasurable
  · have h1 : ∀ᶠ p : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝 z, ‖p.2‖ ≤ ‖z‖ + 1 :=
      tendsto_snd.eventually ((continuous_norm.tendsto z).eventually
        (Iic_mem_nhds (lt_add_one ‖z‖)))
    filter_upwards [h1] with p hp
    haveI := h.probs p.1
    have hb := bdd_of_bal (h.bals p.1)
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul (gk2_le hp y) (qq_le hb (good_rc hb y) hC' hR) (norm_nonneg _) (by positivity)
  · have h0 : Integrable fun x : ℝ => Real.exp (-(1/4) * x ^ 2) :=
      integrable_exp_neg_mul_sq (by norm_num)
    exact ((h0.mul_prod h0).const_mul _).mul_const _
  · refine Eventually.of_forall fun y => ?_
    have h2 : Continuous fun w : ℂ × ℂ => gk2 w (rc y) := by unfold gk2; fun_prop
    exact ((h2.tendsto z).comp tendsto_snd).mul ((h.qq_lim hg y).comp tendsto_fst)

/-- The averaged posterior means converge continuously on `ℂ²`. -/
theorem GG_lim (h : WConv κ μ R) (z : ℂ × ℂ) :
    Tendsto (fun p : ℕ × (ℂ × ℂ) => GG (κ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (GG μ z)) :=
  (h.avg_lim continuous_fst (fun x hx => by linarith [abs_nonneg x.2]) z).prodMk_nhds
    (h.avg_lim continuous_snd (fun x hx => by linarith [abs_nonneg x.1]) z)

end WConv

lemma GG_diff [IsProbabilityMeasure μ] (hμ : Bal μ R) : Differentiable ℂ (GG μ) := by
  have hb := bdd_of_bal hμ
  have h1 := avg_differentiable hb (g := fun x => (x.1 : ℂ)) (by fun_prop) (bdd_nonneg hb)
    fun x hx => by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg x.2]
  have h2 := avg_differentiable hb (g := fun x => (x.2 : ℂ)) (by fun_prop) (bdd_nonneg hb)
    fun x hx => by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg x.1]
  exact h1.prodMk h2

end InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform
