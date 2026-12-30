import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.Defs

/-! # Countable partitions, chain rule, and causality -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov

variable {Ω 𝒳 𝒴 Ξ S : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma tsum_measure_inter_preimage [MeasurableSpace S] [MeasurableSingletonClass S]
    {Y : Ω → S} (hY : Measurable Y) (hc : (Set.range Y).Countable) (E : Set Ω)
    (hE : MeasurableSet E) : ∑' s, μ (E ∩ Y ⁻¹' {s}) = μ E := by
  have h1 : ∑' s, μ (E ∩ Y ⁻¹' {s}) = ∑' s : Set.range Y, μ (E ∩ Y ⁻¹' {(s : S)}) := by
    refine (tsum_subtype_eq_of_support_subset (f := fun s => μ (E ∩ Y ⁻¹' {s})) ?_).symm
    intro s hs
    by_contra hns
    apply hs
    have : Y ⁻¹' {s} = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h; exact hns ⟨ω, h⟩
    simp [this]
  have : Countable (Set.range Y) := hc.to_subtype
  rw [h1, ← measure_iUnion]
  · congr 1
    ext ω; simp
  · intro s t hst
    refine Set.disjoint_left.2 fun ω h1 h2 => hst (Subtype.ext ?_)
    exact (h1.2 : Y ω = _).symm.trans h2.2
  · intro s; exact hE.inter (hY (measurableSet_singleton _))

lemma hasSum_measureReal_inter [IsFiniteMeasure μ] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Y : Ω → S} (hY : Measurable Y) (hc : (Set.range Y).Countable) (E : Set Ω)
    (hE : MeasurableSet E) : HasSum (fun s => μ.real (E ∩ Y ⁻¹' {s})) (μ.real E) := by
  have h := tsum_measure_inter_preimage (μ := μ) hY hc E hE
  have hne : ∑' s, μ (E ∩ Y ⁻¹' {s}) ≠ ∞ := by rw [h]; exact measure_ne_top _ _
  have h2 := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq (fun s => measure_ne_top _ _), h] at h2
  exact h2

lemma measurable_hist [MeasurableSpace 𝒴] {Y : ℕ → Ω → 𝒴} (hY : ∀ t, Measurable (Y t)) (n : ℕ) :
    Measurable (hist Y n) := measurable_pi_iff.2 fun i => hY i

lemma countable_range_hist {Y : ℕ → Ω → 𝒴} (hc : ∀ t, (Set.range (Y t)).Countable) (n : ℕ) :
    (Set.range (hist Y n)).Countable := by
  refine (Set.countable_univ_pi (fun i : Fin n => hc i)).mono ?_
  rintro _ ⟨ω, rfl⟩ i _
  exact ⟨ω, rfl⟩

lemma hist_succ_preimage (Y : ℕ → Ω → 𝒴) (n : ℕ) (s : Fin n → 𝒴) (k : 𝒴) :
    hist Y (n + 1) ⁻¹' {Fin.snoc s k} = hist Y n ⁻¹' {s} ∩ Y n ⁻¹' {k} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      have := congrFun h i.castSucc
      simpa [hist] using this
    · have := congrFun h (Fin.last n)
      simpa [hist] using this
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [hist] using h2
    · have := congrFun h1 j
      simpa [hist] using this

/-- Sums over histories of length `n+1` split into history and last symbol. -/
lemma tsum_hist_succ (n : ℕ) (F : (Fin (n + 1) → 𝒴) → ℝ≥0∞) :
    ∑' s, F s = ∑' s : Fin n → 𝒴, ∑' k : 𝒴, F (Fin.snoc s k) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => 𝒴)).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rfl

lemma discEntropy_hist_succ (Y : ℕ → Ω → 𝒴) (n : ℕ) :
    discEntropy μ (hist Y (n + 1)) = ∑' s : Fin n → 𝒴, ∑' k : 𝒴,
      ENNReal.ofReal (Real.negMulLog (μ.real (hist Y n ⁻¹' {s} ∩ Y n ⁻¹' {k}))) := by
  unfold discEntropy
  rw [tsum_hist_succ]
  simp_rw [hist_succ_preimage]

lemma discEntropy_hist_zero [IsProbabilityMeasure μ] (Y : ℕ → Ω → 𝒴) :
    discEntropy μ (hist Y 0) = 0 := by
  unfold discEntropy
  refine ENNReal.tsum_eq_zero.2 fun s => ?_
  have : hist Y 0 ⁻¹' {s} = Set.univ := by
    ext ω; simp [Subsingleton.elim (hist Y 0 ω) s]
  simp [this]

lemma negMulLog_nonneg_of_prob [IsProbabilityMeasure μ] (E : Set Ω) :
    0 ≤ Real.negMulLog (μ.real E) :=
  Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one

/-- If `U` is independent of `(A, W)` and `A` is independent of `W`, then `(A, U)` is independent
of `W`. -/
lemma indepFun_prod_of_indep {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [IsProbabilityMeasure μ] {A : Ω → α} {W : Ω → β} {U : Ω → γ}
    (hA : Measurable A) (hW : Measurable W) (hU : Measurable U)
    (h1 : IndepFun A W μ) (h2 : IndepFun U (fun ω => (A ω, W ω)) μ) :
    IndepFun (fun ω => (A ω, U ω)) W μ := by
  have : IsProbabilityMeasure (μ.map A) := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map U) := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hU).aemeasurable hW.aemeasurable]
  have hAU : IndepFun A U μ := (h2.comp measurable_id measurable_fst).symm
  rw [(indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hU.aemeasurable).1 hAU]
  symm
  refine Measure.prod_eq_generateFrom (C := Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s}
    {t : Set γ | MeasurableSet t}) (D := {s : Set β | MeasurableSet s})
    generateFrom_prod MeasurableSpace.generateFrom_measurableSet isPiSystem_prod
    MeasurableSpace.isPiSystem_measurableSet ⟨fun _ => Set.univ, fun _ => ?_, fun _ => ?_, ?_⟩
    ⟨fun _ => Set.univ, fun _ => MeasurableSet.univ, fun _ => ?_, ?_⟩ ?_
  · exact ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩
  · simp
  · exact Set.iUnion_const _
  · simp
  · exact Set.iUnion_const _
  · rintro _ ⟨s, hs, t, ht, rfl⟩ w hw
    simp only [Set.mem_setOf_eq] at hs ht hw
    rw [Measure.map_apply ((hA.prodMk hU).prodMk hW) ((hs.prod ht).prod hw), Measure.prod_prod,
      Measure.map_apply hA hs, Measure.map_apply hU ht, Measure.map_apply hW hw]
    have e : (fun ω => ((A ω, U ω), W ω)) ⁻¹' ((s ×ˢ t) ×ˢ w)
        = U ⁻¹' t ∩ (fun ω => (A ω, W ω)) ⁻¹' (s ×ˢ w) := by
      ext ω; simp; tauto
    rw [e, h2.measure_inter_preimage_eq_mul _ _ ht (hs.prod hw)]
    have e2 : (fun ω => (A ω, W ω)) ⁻¹' (s ×ˢ w) = A ⁻¹' s ∩ W ⁻¹' w := by ext ω; simp
    rw [e2, h1.measure_inter_preimage_eq_mul _ _ hs hw]
    ring

/-- The basic causality fact used in every converse: the reproductions up to time `t`, together with
the source sample at time `t`, are a function of `(X_1..X_t, U)` and hence independent of any
variable that is independent of that pair. -/
lemma RandCausalCoder.indep_of [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ξ]
    {β : Type*} [MeasurableSpace β] (f : RandCausalCoder 𝒳 𝒴 Ξ) {X : ℕ → Ω → 𝒳} {U : Ω → Ξ}
    {W : Ω → β} {t : ℕ} (h : IndepFun (fun ω => (hist X (t + 1) ω, U ω)) W μ) :
    IndepFun (fun ω => (X t ω, hist (f.out X U) (t + 1) ω)) W μ := by
  have hm : Measurable (fun z : (Fin (t + 1) → 𝒳) × Ξ =>
      (z.1 (Fin.last t), (fun i : Fin (t + 1) =>
        f.enc i (fun j : Fin (i + 1) => z.1 ⟨j, by omega⟩, z.2)))) := by
    refine ((measurable_pi_apply _).comp measurable_fst).prodMk (measurable_pi_iff.2 fun i => ?_)
    refine (f.measurable_enc i).comp ?_
    exact (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_fst).prodMk
      measurable_snd
  exact h.comp hm measurable_id

lemma RandCausalCoder.measurable_out [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ξ]
    (f : RandCausalCoder 𝒳 𝒴 Ξ) {X : ℕ → Ω → 𝒳} {U : Ω → Ξ} (hX : ∀ t, Measurable (X t))
    (hU : Measurable U) (t : ℕ) : Measurable (f.out X U t) :=
  (f.measurable_enc t).comp ((measurable_hist hX _).prodMk hU)

lemma RandCausalCoder.countable_range_out [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ξ] (f : RandCausalCoder 𝒳 𝒴 Ξ) (X : ℕ → Ω → 𝒳) (U : Ω → Ξ) (t : ℕ) :
    (Set.range (f.out X U t)).Countable :=
  (f.countable_range t).mono (by rintro _ ⟨ω, rfl⟩; exact ⟨_, rfl⟩)

lemma CausalCoder.measurable_out [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (f : CausalCoder 𝒳 𝒴) {X : ℕ → Ω → 𝒳} (hX : ∀ t, Measurable (X t)) (t : ℕ) :
    Measurable (f.out X t) := (f.measurable_enc t).comp (measurable_hist hX _)

lemma CausalCoder.countable_range_out [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (f : CausalCoder 𝒳 𝒴) (X : ℕ → Ω → 𝒳) (t : ℕ) : (Set.range (f.out X t)).Countable :=
  (f.countable_range t).mono (by rintro _ ⟨ω, rfl⟩; exact ⟨_, rfl⟩)

lemma CausalCoder.toRand_out [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ξ]
    (f : CausalCoder 𝒳 𝒴) (X : ℕ → Ω → 𝒳) (U : Ω → Ξ) : f.toRand.out X U = f.out X := rfl

/-- Subadditivity in the form used for achievability: the rate bound from per-`n` entropy bounds. -/
lemma rateBits_eq (Y : ℕ → Ω → 𝒴) :
    rateBits μ Y = rateNats μ Y / ENNReal.ofReal (Real.log 2) := by
  have h2 : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ ∞ := by
    simp [ENNReal.inv_eq_top, Real.log_pos]
  unfold rateBits rateNats
  rw [div_eq_mul_inv, mul_comm, ← ENNReal.limsup_const_mul_of_ne_top h2]
  congr 1; funext n
  simp only [div_eq_mul_inv]; ring

/-- Subadditivity of the limit superior of extended nonnegative sequences. -/
lemma limsup_add_le_nat (u v : ℕ → ℝ≥0∞) :
    limsup (fun n => u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  have hu : limsup u atTop ≠ ∞ := (le_self_add.trans_lt hlt).ne
  have hv : limsup v atTop ≠ ∞ := (le_add_self.trans_lt hlt).ne
  have h2 : ((ε : ℝ≥0∞) / 2) ≠ 0 := by
    simpa using hε.ne'
  have eu : ∀ᶠ n in atTop, u n < limsup u atTop + (ε : ℝ≥0∞) / 2 :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hu h2)
  have ev : ∀ᶠ n in atTop, v n < limsup v atTop + (ε : ℝ≥0∞) / 2 :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hv h2)
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eu, ev] with n h3 h4
  refine (add_le_add h3.le h4.le).trans (le_of_eq ?_)
  rw [add_add_add_comm, ENNReal.add_halves]

end InfoTheory.PaperProofs.CausalRdGaussMarkov
