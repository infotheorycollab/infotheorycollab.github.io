import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Channel

/-!
# Existence, uniqueness and optimality conditions for peak-constrained inputs
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

namespace Noise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {N : Noise E} {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R : ℝ}

/-- change of variables back to the reference noise law -/
lemma int_ref {f : E → ℝ} (hf : Continuous f) (s : E) :
    ∫ z, f (s + z) ∂N.γ = ∫ y, f y * Real.exp (N.den s y) ∂N.γ := by
  have hsh : N.γ.map (s + ·) = N.γ.withDensity fun y => ENNReal.ofReal (Real.exp (N.den s y)) :=
    N.shift s
  rw [← integral_map (φ := (s + ·)) (f := f) (by fun_prop) hf.aestronglyMeasurable, hsh,
    integral_withDensity_eq_integral_toReal_smul
      ((cont_exp' s).measurable.ennreal_ofReal : Measurable fun y =>
        ENNReal.ofReal (Real.exp (N.den s y))) (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm]

/-- Continuity of the relative entropies in signal and law. -/
lemma dv_tendsto {κ : ℕ → Measure E} (hκp : ∀ n, IsProbabilityMeasure (κ n))
    (hκ : ∀ n, Bal (κ n) R) (hμ : Bal μ R)
    (hl : ∀ y, Tendsto (fun n => N.lg (κ n) y) atTop (𝓝 (N.lg μ y))) {s : ℕ → E} {s₀ : E}
    (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun n => N.Dv (κ n) (s n)) atTop (𝓝 (N.Dv μ s₀)) := by
  have hR := bal_nonneg hμ
  have hip : Tendsto (fun n => N.ip (s n) (s n)) atTop (𝓝 (N.ip s₀ s₀)) := by
    have hc : Continuous fun p : E => N.ip p p := N.ip.continuous.clm_apply continuous_id
    exact (hc.tendsto s₀).comp hs
  refine (hip.div_const 2).sub ?_
  obtain ⟨S, hS⟩ := hs.norm.bddAbove_range
  have hsS : ∀ n, ‖s n‖ ≤ S := fun n => hS (mem_range_self n)
  have h0 := norm_nonneg N.ip
  have e : ∀ n, ∫ z, N.lg (κ n) (s n + z) ∂N.γ =
      ∫ y, N.lg (κ n) y * Real.exp (N.den (s n) y) ∂N.γ := fun n =>
    haveI := hκp n; int_ref (lg_cont (hκ n)) (s n)
  simp only [e]
  rw [int_ref (lg_cont hμ) s₀]
  refine tendsto_integral_of_dominated_convergence
    (fun y => Real.exp (‖N.ip‖ * R ^ 2 / 2) * Real.exp ((‖N.ip‖ * R + ‖N.ip‖ * S) * ‖y‖))
    (fun n => ?_) ((N.moment _).const_mul _) (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · haveI := hκp n
    exact ((lg_cont (hκ n)).mul (cont_exp' (s n))).aestronglyMeasurable
  · haveI := hκp n
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _), add_mul, Real.exp_add,
      ← mul_assoc]
    refine mul_le_mul (lg_growth (hκ n) y) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      (by positivity)
    have h1 := (le_abs_self _).trans (N.ip_le (s n) y)
    have h2 := N.ip_nonneg (s n)
    have h3 : ‖N.ip‖ * ‖s n‖ * ‖y‖ ≤ ‖N.ip‖ * S * ‖y‖ := by gcongr; exact hsS n
    unfold den; linarith
  · refine (hl y).mul ((Real.continuous_exp.tendsto _).comp ?_)
    exact ((N.continuous_den.comp (by fun_prop : Continuous fun x : E => (x, y))).tendsto s₀).comp hs

lemma dv_cont (hμ : Bal μ R) : Continuous (N.Dv μ) := by
  rw [continuous_iff_seqContinuous]
  intro s s₀ hs
  exact dv_tendsto (κ := fun _ => μ) (fun _ => inferInstance) (fun _ => hμ) hμ
    (fun y => tendsto_const_nhds) hs

lemma gap_cont (hμ : Bal μ R) : Continuous (N.gap μ) := by
  have : N.gap μ = fun s => N.Dv μ s - ∫ x, N.Dv μ x ∂μ := funext fun s => gap_eq hμ s
  rw [this]; exact (dv_cont hμ).sub continuous_const

/-- Weak limits give pointwise limits of the output densities. -/
lemma lg_tendsto {ι : Type*} {l : Filter ι} {κ : ι → ProbabilityMeasure E} {κ₀ : ProbabilityMeasure E}
    (h : Tendsto κ l (𝓝 κ₀)) (hκ₀ : Bal (κ₀ : Measure E) R) (y : E) :
    Tendsto (fun i => N.lg (κ i : Measure E) y) l (𝓝 (N.lg (κ₀ : Measure E) y)) := by
  let f : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.exp (N.den x y))
    (cont_exp y) (Real.exp (N.ip y y / 2)) fun x => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (N.den_le_quad x y)
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f
  exact ((Real.continuousAt_log (mn_pos hκ₀ y).ne').tendsto).comp h1

lemma bal_of_supp {K : Set E} (hK : ∀ x ∈ K, ‖x‖ ≤ R) (h : μ Kᶜ = 0) : Bal μ R := by
  have : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; exact h
  exact this.mono hK

/-- information as a real number -/
noncomputable def Iv (N : Noise E) (μ : Measure E) : ℝ := ∫ x, N.Dv μ x ∂μ

lemma mi_le_iff (hμ : Bal μ R) (hν : Bal ν R) : N.mi ν ≤ N.mi μ ↔ N.Iv ν ≤ N.Iv μ := by
  obtain ⟨h1, h2, -⟩ := mi_eq (N := N) hμ
  obtain ⟨h3, h4, -⟩ := mi_eq (N := N) hν
  rw [h1, h3, ENNReal.ofReal_le_ofReal_iff h2]; rfl

/-- **KKT conditions, sufficiency.** -/
theorem opt_of_gap {K : Set E} (hK : ∀ x ∈ K, ‖x‖ ≤ R) (h0 : μ Kᶜ = 0)
    (h : ∀ s ∈ K, N.gap μ s ≤ 0) : N.IsOpt K μ := by
  have hμ := bal_of_supp hK h0
  refine ⟨inferInstance, h0, fun ν hν h1 => ?_⟩
  have hν' := bal_of_supp hK h1
  rw [mi_le_iff hμ hν']
  obtain ⟨g1, g2, -⟩ := golden (N := N) hμ hν'
  refine g2.trans ?_
  have hae : ∀ᵐ x ∂ν, N.Dv μ x ≤ N.Iv μ := by
    have : ∀ᵐ x ∂ν, x ∈ K := by rw [ae_iff]; exact h1
    filter_upwards [this] with x hx
    have := h x hx
    rw [gap_eq hμ] at this
    unfold Iv; linarith
  have := integral_mono_ae g1 (integrable_const (N.Iv μ)) hae
  simpa using this

lemma mix_mn (hμ : Bal μ R) (s : E) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (y : E) :
    N.Mn (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • Measure.dirac s) y =
      (1 - t) * N.Mn μ y + t * Real.exp (N.den s y) := by
  have hd : Integrable (fun x => Real.exp (N.den x y)) (Measure.dirac s) :=
    integrable_dirac (by simp)
  rw [Mn, integral_add_measure ((mn_int hμ y).smul_measure ENNReal.ofReal_ne_top)
    (hd.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
  rfl

/-- **KKT conditions, necessity.** -/
theorem gap_nonpos_of_opt {K : Set E} (hKm : MeasurableSet K) (hK : ∀ x ∈ K, ‖x‖ ≤ R) (h : N.IsOpt K μ) {s : E}
    (hs : s ∈ K) : N.gap μ s ≤ 0 := by
  have hμ := bal_of_supp hK h.supp
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ht
  have t0 : ∀ n, 0 < t n := fun n => by positivity
  have t1 : ∀ n, t n ≤ 1 := fun n => by
    rw [ht]; exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (by positivity)
  set κ : ℕ → Measure E := fun n =>
    ENNReal.ofReal (1 - t n) • μ + ENNReal.ofReal (t n) • Measure.dirac s with hκ
  have hp : ∀ n, IsProbabilityMeasure (κ n) := fun n => ⟨by
    simp only [hκ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [t1 n]) (t0 n).le]; simp⟩
  have hsup : ∀ n, κ n Kᶜ = 0 := fun n => by
    have : (Measure.dirac s) Kᶜ = 0 := by
      rw [dirac_eq_zero_iff_notMem hKm.compl]; simpa using hs
    simp [hκ, h.supp, this]
  have hb : ∀ n, Bal (κ n) R := fun n => bal_of_supp hK (hsup n)
  have hle : ∀ n, N.Dv (κ n) s ≤ N.Iv μ := fun n => by
    haveI := hp n
    have h1 := (mi_le_iff (N := N) hμ (hb n)).mp (h.max (κ n) (hp n) (hsup n))
    obtain ⟨g1, g2, -⟩ := golden (N := N) (hb n) hμ
    have h2 : N.Iv (κ n) = (1 - t n) * ∫ x, N.Dv (κ n) x ∂μ + t n * N.Dv (κ n) s := by
      have hd : Integrable (N.Dv (κ n)) (Measure.dirac s) := integrable_dirac (by simp)
      have e : N.Iv (κ n) = ∫ x, N.Dv (κ n) x
          ∂(ENNReal.ofReal (1 - t n) • μ + ENNReal.ofReal (t n) • Measure.dirac s) := rfl
      rw [e, integral_add_measure (g1.smul_measure ENNReal.ofReal_ne_top)
        (hd.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
        integral_dirac, ENNReal.toReal_ofReal (by linarith [t1 n]),
        ENNReal.toReal_ofReal (t0 n).le]
      rfl
    have h3 : (1 - t n) * N.Iv μ ≤ (1 - t n) * ∫ x, N.Dv (κ n) x ∂μ :=
      mul_le_mul_of_nonneg_left g2 (by linarith [t1 n])
    have h4 : t n * N.Dv (κ n) s ≤ t n * N.Iv μ := by linarith
    exact le_of_mul_le_mul_left h4 (t0 n)
  have htl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := dv_tendsto (N := N) hp hb hμ (fun y => ?_) (tendsto_const_nhds (x := s))
  · rw [gap_eq hμ]
    have := le_of_tendsto' hlim hle
    unfold Iv at this; linarith
  · have h5 : Tendsto (fun n => N.Mn (κ n) y) atTop (𝓝 (N.Mn μ y)) := by
      have e : ∀ n, N.Mn (κ n) y = (1 - t n) * N.Mn μ y + t n * Real.exp (N.den s y) :=
        fun n => mix_mn hμ s (t0 n).le (t1 n) y
      simp only [e]
      have := ((tendsto_const_nhds (x := (1:ℝ))).sub htl).mul_const (N.Mn μ y) |>.add
        (htl.mul_const (Real.exp (N.den s y)))
      simpa using this
    exact ((Real.continuousAt_log (mn_pos hμ y).ne').tendsto).comp h5

/-- **Contacts contain the support** (eq:E). -/
theorem gap_eq_zero_of_support {K : Set E} (hKc : IsClosed K) (hK : ∀ x ∈ K, ‖x‖ ≤ R)
    (h : N.IsOpt K μ) : μ.support ⊆ N.contacts K μ := by
  have hμ := bal_of_supp hK h.supp
  have hc := gap_cont (N := N) hμ
  obtain ⟨-, -, hi⟩ := mi_eq (N := N) hμ
  have hgi : Integrable (N.gap μ) μ :=
    (hi.sub (integrable_const (N.Iv μ))).congr (Eventually.of_forall fun s => (gap_eq hμ s).symm)
  have hz : ∫ x, -N.gap μ x ∂μ = 0 := by
    have e : ∀ s, N.gap μ s = N.Dv μ s - N.Iv μ := fun s => gap_eq hμ s
    rw [integral_neg]
    simp only [e]
    rw [integral_sub hi (integrable_const _)]
    simp [Iv]
  have hK' : ∀ᵐ x ∂μ, x ∈ K := by rw [ae_iff]; exact h.supp
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (f := fun x => -N.gap μ x) (by
    filter_upwards [hK'] with x hx
    have := gap_nonpos_of_opt hKc.measurableSet hK h hx
    simp only [Pi.zero_apply]; linarith) hgi.neg).mp hz
  have hcl : IsClosed (N.contacts K μ) := hKc.inter (isClosed_eq hc continuous_const)
  refine Measure.support_subset_of_isClosed hcl ?_
  filter_upwards [hK', h0] with x hx hx0
  exact ⟨hx, by simpa using hx0⟩

/-- **Uniqueness of the capacity-achieving law.** -/
theorem opt_unique {K : Set E} (hKm : MeasurableSet K) (hK : ∀ x ∈ K, ‖x‖ ≤ R) (h : N.IsOpt K μ) (h' : N.IsOpt K ν) :
    ν = μ := by
  have hμ := bal_of_supp hK h.supp
  have hν := bal_of_supp hK h'.supp
  have e : N.Iv ν = N.Iv μ :=
    le_antisymm ((mi_le_iff hμ hν).mp (h.max ν inferInstance h'.supp))
      ((mi_le_iff hν hμ).mp (h'.max μ inferInstance h.supp))
  obtain ⟨g1, g2, g3⟩ := golden (N := N) hμ hν
  have hae : ∀ᵐ x ∂ν, N.Dv μ x ≤ N.Iv μ := by
    have : ∀ᵐ x ∂ν, x ∈ K := by rw [ae_iff]; exact h'.supp
    filter_upwards [this] with x hx
    have := gap_nonpos_of_opt hKm hK h hx
    rw [gap_eq hμ] at this
    unfold Iv; linarith
  have h1 : ∫ x, N.Dv μ x ∂ν ≤ N.Iv μ := by
    simpa using integral_mono_ae g1 (integrable_const (N.Iv μ)) hae
  have h2 : N.Iv ν = ∫ x, N.Dv ν x ∂ν := rfl
  exact out_inj (g3 (le_antisymm g2 (by linarith)))

/-- **Existence of a capacity-achieving law.** -/
theorem opt_exists {K : Set E} (hKc : IsCompact K) (hKn : K.Nonempty) : ∃ μ, N.IsOpt K μ := by
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  haveI : Nonempty K := hKn.to_subtype
  have hval : Measurable (Subtype.val : K → E) := measurable_subtype_coe
  let em : ProbabilityMeasure K → ProbabilityMeasure E := fun ν => ν.map (Subtype.val : K → E)
  have hem : ∀ ν, ((em ν : ProbabilityMeasure E) : Measure E) = (ν : Measure K).map Subtype.val :=
    fun ν => rfl
  have hsupp : ∀ ν, ((em ν : ProbabilityMeasure E) : Measure E) Kᶜ = 0 := fun ν => by
    rw [hem, Measure.map_apply hval hKc.isClosed.measurableSet.compl]
    simp
  have hbal : ∀ ν, Bal ((em ν : ProbabilityMeasure E) : Measure E) R :=
    fun ν => bal_of_supp hR (hsupp ν)
  have husc : UpperSemicontinuous fun ν => N.Iv (em ν : Measure E) := by
    intro ν₀ y hy
    let f : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K => N.Dv (em ν₀ : Measure E) x, (dv_cont (hbal ν₀)).comp continuous_subtype_val⟩
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_id (x := 𝓝 ν₀)) f
    have e : ∀ ν : ProbabilityMeasure K, ∫ x, f x ∂(ν : Measure K) =
        ∫ x, N.Dv (em ν₀ : Measure E) x ∂(em ν : Measure E) := fun ν => by
      rw [hem, integral_map hval.aemeasurable (dv_cont (hbal ν₀)).aestronglyMeasurable]; rfl
    simp only [e, id] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (show N.Iv (em ν₀ : Measure E) < y from hy))]
      with ν hν
    exact (golden (N := N) (hbal ν₀) (hbal ν)).2.1.trans_lt hν
  haveI : Nonempty (ProbabilityMeasure K) :=
    ⟨⟨Measure.dirac (Classical.arbitrary K), inferInstance⟩⟩
  obtain ⟨ν, -, hν⟩ := (husc.upperSemicontinuousOn univ).exists_isMaxOn univ_nonempty isCompact_univ
  refine ⟨em ν, inferInstance, hsupp ν, fun κ hκ hκ0 => ?_⟩
  rw [mi_le_iff (hbal ν) (bal_of_supp hR hκ0)]
  have hKe : MeasurableEmbedding (Subtype.val : K → E) :=
    MeasurableEmbedding.subtype_coe hKc.isClosed.measurableSet
  have hK' : ∀ᵐ x ∂κ, x ∈ K := by rw [ae_iff]; exact hκ0
  have hmap : (κ.comap (Subtype.val : K → E)).map Subtype.val = κ := by
    rw [hKe.map_comap, Subtype.range_coe]; exact Measure.restrict_eq_self_of_ae_mem hK'
  have hp : IsProbabilityMeasure (κ.comap (Subtype.val : K → E)) := ⟨by
    have := congrArg (fun m : Measure E => m univ) hmap
    simp only [measure_univ] at this
    rwa [Measure.map_apply hval MeasurableSet.univ, preimage_univ] at this⟩
  let κ' : ProbabilityMeasure K := ⟨κ.comap Subtype.val, hp⟩
  have h1 : N.Iv (em κ' : Measure E) ≤ N.Iv (em ν : Measure E) := hν (mem_univ κ')
  have h2 : (em κ' : Measure E) = κ := hmap
  rwa [h2] at h1

end Noise

end InfoTheory.PaperProofs.PolygonalGaussianSupport
