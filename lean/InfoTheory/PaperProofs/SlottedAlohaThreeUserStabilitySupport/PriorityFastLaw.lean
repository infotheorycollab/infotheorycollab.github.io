import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceCovariance
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceStochasticOrder
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity

/-! Existence of an invariant fast queue via increasing stochastic
iteration, dominated by the invariant priority system's queue 2. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def fastUpdate (P : PriorityFaceAccess) (A : PMF ℕ) (μ : Measure ℕ) : Measure ℕ :=
  (μ.prod (priorityFastMeasure P A)).map
    (fun z : ℕ × (Bool × ℕ) => priorityFastNext z.1 z.2.1 z.2.2)

private instance fastUpdate_prob (P : PriorityFaceAccess) (A : PMF ℕ)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (fastUpdate P A μ) := by
  unfold fastUpdate
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

private def cdf (μ : Measure ℕ) (k : ℕ) : ℝ≥0∞ := μ (Iio k)

private theorem cdf_zero (μ : Measure ℕ) : cdf μ 0 = 0 := by
  simp [cdf]

private theorem cdf_mono (μ : Measure ℕ) : Monotone (cdf μ) :=
  fun _ _ h => measure_mono (Iio_subset_Iio h)

private theorem cdf_succ (μ : Measure ℕ) (k : ℕ) : cdf μ (k + 1) = cdf μ k + μ {k} := by
  have he : Iio (k + 1) = Iio k ∪ {k} := by ext n; simp
  have hd : Disjoint (Iio k) ({k} : Set ℕ) := by simp
  unfold cdf
  rw [he, measure_union hd MeasurableSet.of_discrete]

private theorem cdf_ext (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k, cdf μ k = cdf ν k) : μ = ν := by
  apply Measure.ext_of_singleton
  intro k
  have he := h (k + 1)
  rw [cdf_succ, cdf_succ, h k] at he
  exact (ENNReal.add_right_inj (measure_ne_top ν (Iio k))).mp he

private theorem cdf_tendsto_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Tendsto (cdf μ) atTop (𝓝 1) := by
  have he : (⋃ k : ℕ, Iio k) = univ := by
    ext n
    simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
    exact ⟨n + 1, Nat.lt_succ_self n⟩
  have h := tendsto_measure_iUnion_atTop (μ := μ)
    (fun _ _ h => Iio_subset_Iio h : Monotone (fun k : ℕ => Iio k))
  rw [he, measure_univ] at h
  exact h

private def preCut (k : ℕ) (u : Bool × ℕ) : ℕ :=
  if u.2 < k then k - u.2 + (if u.1 then 1 else 0) else 0

private theorem cdf_update (P : PriorityFaceAccess) (A : PMF ℕ) (μ : Measure ℕ) (k : ℕ) :
    cdf (fastUpdate P A μ) k = ∫⁻ u, cdf μ (preCut k u) ∂priorityFastMeasure P A := by
  unfold cdf fastUpdate
  rw [Measure.map_apply .of_discrete .of_discrete, Measure.prod_apply_symm .of_discrete]
  apply lintegral_congr
  intro u
  congr 1
  ext n
  simp only [mem_preimage, mem_Iio, priorityFastNext, preCut]
  by_cases h : u.2 < k
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

private theorem update_mono (P : PriorityFaceAccess) (A : PMF ℕ) {μ ν : Measure ℕ}
    (h : ∀ k, cdf μ k ≤ cdf ν k) (k : ℕ) :
    cdf (fastUpdate P A μ) k ≤ cdf (fastUpdate P A ν) k := by
  rw [cdf_update, cdf_update]
  exact lintegral_mono fun u => h (preCut k u)

private def fastIterate (P : PriorityFaceAccess) (A : PMF ℕ) : ℕ → Measure ℕ
  | 0 => Measure.dirac 0
  | n + 1 => fastUpdate P A (fastIterate P A n)

private instance fastIterate_prob (P : PriorityFaceAccess) (A : PMF ℕ) (n : ℕ) :
    IsProbabilityMeasure (fastIterate P A n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac 0); infer_instance
  | succ n hn =>
    let := hn
    change IsProbabilityMeasure (fastUpdate P A (fastIterate P A n))
    infer_instance

private theorem cdf_dirac_max (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    cdf μ k ≤ cdf (Measure.dirac 0) k := by
  by_cases hk : k = 0
  · simp [hk, cdf_zero]
  · have hmem : 0 ∈ Iio k := Nat.pos_iff_ne_zero.mpr hk
    rw [show cdf (Measure.dirac 0) k = 1 from Measure.dirac_apply_of_mem hmem]
    exact prob_le_one

private theorem iterate_cdf_anti (P : PriorityFaceAccess) (A : PMF ℕ) (k : ℕ) :
    Antitone (fun n => cdf (fastIterate P A n) k) := by
  apply antitone_nat_of_succ_le
  suffices h : ∀ n k, cdf (fastIterate P A (n + 1)) k ≤ cdf (fastIterate P A n) k from
    fun n => h n k
  intro n
  induction n with
  | zero => exact cdf_dirac_max _
  | succ n hn =>
    intro k
    exact update_mono P A hn k

private theorem stationary_dominates_fast (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3) (k : ℕ) :
    cdf (π.toMeasure.map Prod.fst) k ≤ cdf (fastUpdate P A2 (π.toMeasure.map Prod.fst)) k := by
  let U := (priorityAccessMeasure P).prod (A2.toMeasure.prod A3.toMeasure)
  let μ := prioritySlotMeasure P π A2 A3
  let pick := fun u : PriorityFaceBits × PriorityFaceQueues => (u.1.1, u.2.1)
  have hb : (priorityAccessMeasure P).map Prod.fst = priorityBitMeasure P.clear :=
    (measurePreserving_fst (μ := priorityBitMeasure P.clear)
      (ν := priorityBitMeasure P.contend)).map_eq
  have ha : (A2.toMeasure.prod A3.toMeasure).map Prod.fst = A2.toMeasure :=
    measurePreserving_fst.map_eq
  have hU : U.map pick = priorityFastMeasure P A2 := by
    change ((priorityAccessMeasure P).prod (A2.toMeasure.prod A3.toMeasure)).map
      (Prod.map Prod.fst Prod.fst) = _
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst, hb, ha]
    rfl
  have hpush : μ.map (Prod.map Prod.fst pick) =
      (π.toMeasure.map Prod.fst).prod (priorityFastMeasure P A2) := by
    change (π.toMeasure.prod U).map _ = _
    rw [← Measure.map_prod_map _ _ measurable_fst Measurable.of_discrete, hU]
  let g := fun z : PriorityFaceSample => (priorityNextQueues z).1
  let f := fun z : PriorityFaceSample => priorityFastNext z.1.1 z.2.1.1 z.2.2.1
  have hg : μ.map g = π.toMeasure.map Prod.fst := by
    change μ.map (Prod.fst ∘ priorityNextQueues) = _
    rw [← Measure.map_map measurable_fst Measurable.of_discrete,
      show μ.map priorityNextQueues = π.toMeasure from hinv]
  have hf : μ.map f = fastUpdate P A2 (π.toMeasure.map Prod.fst) := by
    unfold fastUpdate
    rw [← hpush, Measure.map_map .of_discrete .of_discrete]
    rfl
  have hstep (z : PriorityFaceSample) : f z ≤ g z := by
    change priorityFastNext z.1.1 z.2.1.1 z.2.2.1 ≤
      z.1.1 - priorityDeparture2 z.1 z.2.1 + z.2.2.1
    unfold priorityFastNext
    apply Nat.add_le_add_right
    apply Nat.sub_le_sub_left
    unfold priorityDeparture2
    by_cases hb : z.2.1.1 = true
    · simp only [hb, ite_true, true_and]
      split_ifs <;> norm_num
    · simp [hb]
  unfold cdf
  rw [← hf, ← hg, Measure.map_apply .of_discrete .of_discrete,
    Measure.map_apply .of_discrete .of_discrete]
  exact measure_mono fun z hz => (hstep z).trans_lt hz

private theorem limit_reconstruct (H : ℕ → ℝ≥0∞) (h0 : H 0 = 0) (hm : Monotone H)
    (ht : Tendsto H atTop (𝓝 1)) : ∃ ν : PMF ℕ, ∀ k, cdf ν.toMeasure k = H k := by
  let w := fun k => H (k + 1) - H k
  have hsum (k : ℕ) : (∑ n ∈ Finset.range k, w n) = H k := by
    induction k with
    | zero => simpa using h0.symm
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      exact add_tsub_cancel_of_le (hm (Nat.le_succ _))
  have hW : HasSum w 1 := (ENNReal.hasSum_iff_tendsto_nat 1).mpr (by simpa only [hsum] using ht)
  let ν : PMF ℕ := ⟨w, hW⟩
  refine ⟨ν, ?_⟩
  intro k
  induction k with
  | zero => simpa [cdf_zero] using h0.symm
  | succ k ih =>
    rw [cdf_succ, ih, ν.toMeasure_apply_singleton _ .of_discrete]
    exact add_tsub_cancel_of_le (hm (Nat.le_succ _))

/-- The actual invariant priority system supplies a stationary law for its
fast standalone queue, by domination of every queue iterate from empty. -/
theorem priority_fast_law_exists (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3) :
    ∃ ν : PMF ℕ, (ν.toMeasure.prod (priorityFastMeasure P A2)).map
        (fun z : ℕ × (Bool × ℕ) => priorityFastNext z.1 z.2.1 z.2.2) = ν.toMeasure := by
  let M := π.toMeasure.map Prod.fst
  let H := fun k => ⨅ n, cdf (fastIterate P A2 n) k
  have hMprob : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hmax (n k : ℕ) : cdf M k ≤ cdf (fastIterate P A2 n) k := by
    induction n generalizing k with
    | zero => exact cdf_dirac_max M k
    | succ n ih => exact (stationary_dominates_fast P π A2 A3 hinv k).trans (update_mono P A2 ih k)
  have hH₀ : H 0 = 0 := by simp [H, cdf_zero]
  have hHm : Monotone H := fun _ _ h => iInf_mono fun _ => cdf_mono _ h
  have hHle (k : ℕ) : H k ≤ 1 :=
    (iInf_le (fun n => cdf (fastIterate P A2 n) k) 0).trans prob_le_one
  have hHl (k : ℕ) : cdf M k ≤ H k := le_iInf fun n => hmax n k
  have hHt : Tendsto H atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (cdf_tendsto_one M) tendsto_const_nhds hHl hHle
  obtain ⟨ν, hν⟩ := limit_reconstruct H hH₀ hHm hHt
  refine ⟨ν, cdf_ext (fastUpdate P A2 ν.toMeasure) ν.toMeasure ?_⟩
  intro k
  rw [cdf_update, hν]
  have hc (j : ℕ) : Tendsto (fun n => cdf (fastIterate P A2 n) j) atTop (𝓝 (H j)) :=
    tendsto_atTop_iInf (iterate_cdf_anti P A2 j)
  have hstep : Tendsto (fun n => ∫⁻ u, cdf (fastIterate P A2 n) (preCut k u)
      ∂priorityFastMeasure P A2) atTop (𝓝 (∫⁻ u, H (preCut k u) ∂priorityFastMeasure P A2)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun _ => .of_discrete)
      (Eventually.of_forall fun _ => ae_of_all _ fun _ => prob_le_one) (by simp) ?_
    exact ae_of_all _ fun u => hc (preCut k u)
  have hshift : Tendsto (fun n => cdf (fastIterate P A2 (n + 1)) k) atTop (𝓝 (H k)) :=
    (hc k).comp (tendsto_add_atTop_nat 1)
  simp_rw [fastIterate, cdf_update] at hshift
  have hlim := tendsto_nhds_unique hstep hshift
  simpa only [hν] using hlim

private theorem fast_preCut_le_except (k : ℕ) (u : Bool × ℕ) (h : u ≠ (true, 0)) :
    preCut k u ≤ k := by
  rcases u with ⟨b,a⟩
  cases b <;> by_cases ha : a < k
  · simp [preCut, ha]
  · simp [preCut, ha]
  · have hn : a ≠ 0 := fun e => h (by simp [e])
    simp only [preCut, ha, ite_true]
    omega
  · simp [preCut, ha]

private theorem fast_reset_noise_pos (P : PriorityFaceAccess) (A : PMF ℕ)
    (hA0 : 0 < A.toMeasure {0}) :
    0 < priorityFastMeasure P A {(true, 0)} := by
  have hp : 0 < priorityBitMeasure P.clear {true} := by
    unfold priorityBitMeasure
    rw [ProbabilityTheory.bernoulliMeasure_apply P.clear .of_discrete]
    change 0 < (unitInterval.toNNReal P.clear : ℝ≥0∞)
    exact ENNReal.coe_pos.mpr (show 0 < unitInterval.toNNReal P.clear from P.clear_pos)
  unfold priorityFastMeasure
  rw [← singleton_prod_singleton, Measure.prod_prod]
  exact ENNReal.mul_pos_iff.mpr ⟨hp, hA0⟩

/-- A finite-mean arrival law with positive mass at zero admits at most one
stationary fast queue law. The rate identity fixes the mass at zero, and
each CDF equation determines the next CDF value. -/
theorem priority_fast_law_unique (P : PriorityFaceAccess) (A μ ν : PMF ℕ)
    (hA : Integrable (fun n : ℕ => (n : ℝ)) A.toMeasure)
    (hA0 : 0 < A.toMeasure {0})
    (hμ : priorityFastInvariant P A μ) (hν : priorityFastInvariant P A ν) : μ = ν := by
  let M := μ.toMeasure
  let N := ν.toMeasure
  let W := priorityFastMeasure P A
  let e : Set (Bool × ℕ) := {(true, 0)}
  apply PMF.toMeasure_injective
  apply cdf_ext
  have he : {n : ℕ | 0 < n} = (Iio 1)ᶜ := by ext n; simp; omega
  have hbusy : M.real {n : ℕ | 0 < n} = N.real {n : ℕ | 0 < n} :=
    (priority_fast_busy_probability P A μ hμ hA).trans
      (priority_fast_busy_probability P A ν hν hA).symm
  rw [he, measureReal_compl .of_discrete, measureReal_compl .of_discrete] at hbusy
  simp only [probReal_univ] at hbusy
  change 1 - (M (Iio 1)).toReal = 1 - (N (Iio 1)).toReal at hbusy
  have hbase : cdf M 1 = cdf N 1 := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top M _) (measure_ne_top N _)).mp
    linarith only [hbusy]
  have hpos : 0 < W e := fast_reset_noise_pos P A hA0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | k
    · simp [cdf_zero]
    by_cases hk : k = 0
    · simpa [hk] using hbase
    have hk' : 0 < k := Nat.pos_iff_ne_zero.mpr hk
    let g := fun u => if u ∈ e then 0 else cdf M (preCut k u)
    have hgfin : (∫⁻ u, g u ∂W) ≠ ∞ := by
      have hb : ∫⁻ u, g u ∂W ≤ ∫⁻ _u, (1 : ℝ≥0∞) ∂W := by
        apply lintegral_mono
        intro u
        dsimp only [g]
        split_ifs
        · simp
        · exact prob_le_one
      exact ne_top_of_le_ne_top (by simp) hb
    have hMform (u : Bool × ℕ) :
        cdf M (preCut k u) = e.indicator (fun _ => cdf M (k + 1)) u + g u := by
      by_cases hu : u ∈ e
      · have he' : u = (true, 0) := hu
        subst u
        simp [preCut, hk', e, g]
      · simp [Set.indicator, g, hu]
    have hNform (u : Bool × ℕ) :
        cdf N (preCut k u) = e.indicator (fun _ => cdf N (k + 1)) u + g u := by
      by_cases hu : u ∈ e
      · have he' : u = (true, 0) := hu
        subst u
        simp [preCut, hk', e, g]
      · have hle := fast_preCut_le_except k u hu
        have hh := ih (preCut k u) (Nat.lt_succ_of_le hle)
        simpa [Set.indicator, g, hu] using
          (show cdf M (preCut k u) = cdf N (preCut k u) from hh).symm
    have hcurrM : cdf M k = ∫⁻ u, cdf M (preCut k u) ∂W := by
      have heq : fastUpdate P A M = M := hμ
      exact (congrArg (fun d => cdf d k) heq.symm).trans (cdf_update P A _ k)
    have hcurrN : cdf N k = ∫⁻ u, cdf N (preCut k u) ∂W := by
      have heq : fastUpdate P A N = N := hν
      exact (congrArg (fun d => cdf d k) heq.symm).trans (cdf_update P A _ k)
    simp_rw [hMform] at hcurrM
    simp_rw [hNform] at hcurrN
    rw [lintegral_add_left .of_discrete, lintegral_indicator_const .of_discrete] at hcurrM hcurrN
    have hsame := hcurrM.symm.trans ((ih k (Nat.lt_succ_self k)).trans hcurrN)
    exact (ENNReal.mul_left_inj hpos.ne' (measure_ne_top W e)).mp
      ((ENNReal.add_left_inj hgfin).mp hsame)

/-- The fast queue has exactly one invariant law under the operational
priority-face hypotheses. -/
theorem priority_fast_law_existsUnique (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hmean2 : 0 < priorityArrivalMean A2) (hmean3 : 0 < priorityArrivalMean A3) :
    ∃! ν : PMF ℕ, priorityFastInvariant P A2 ν := by
  have hfast : ∃ ν : PMF ℕ, priorityFastInvariant P A2 ν := priority_fast_law_exists P π A2 A3 hinv
  obtain ⟨ν, hν⟩ := hfast
  refine ⟨ν, hν, ?_⟩
  intro μ hμ
  apply priority_fast_law_unique P A2 μ ν h2 _ hμ hν
  have hsmall := priority_face_slow_threshold P π A2 A3 hinv h2 h3 hmean2 hmean3
  have hmean : priorityArrivalMean A2 < 1 := by
    exact hsmall.trans_le ((mul_le_mul_of_nonneg_left
      (sub_le_self 1 P.contend_pos.le) P.clear_pos.le).trans (by simpa using P.clear.property.2))
  by_contra! h
  have hzero : A2.toMeasure {0} = 0 := bot_unique h
  have hne : ∀ᵐ n ∂A2.toMeasure, n ≠ 0 := by
    have hs : {n : ℕ | ¬n ≠ 0} = {0} := by ext n; simp
    rw [ae_iff, hs, hzero]
  have hge : ∀ᵐ n : ℕ ∂A2.toMeasure, (1 : ℝ) ≤ (n : ℝ) :=
    hne.mono fun n hn => by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hbound := integral_mono_ae (integrable_const (1 : ℝ)) h2 hge
  exact hmean.not_ge (by simpa [priorityArrivalMean] using hbound)

/-- Part 1 of the priority-face theorem in bounded-test form, together
with the conditional busy-probability bound. -/
theorem priority_face_idle_law (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hmean2 : 0 < priorityArrivalMean A2) (hmean3 : 0 < priorityArrivalMean A3) :
    (∃! ν : PMF ℕ, priorityFastInvariant P A2 ν) ∧
    (∀ ν : PMF ℕ, priorityFastInvariant P A2 ν →
      ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n ∧ f n ≤ 1) → Monotone f →
        priorityIdleAverage π f / priorityIdleMass π ≤ ∫ n, f n ∂ν.toMeasure) ∧
    π.toMeasure.real alohaQuadrant10 / priorityIdleMass π ≤
      priorityArrivalMean A2 / (P.clear : ℝ) := by
  have hmass : 0 < priorityIdleMass π := by
    rw [priority_idleMass_eq]
    exact sub_pos.mpr (priority_face_positive_covariance P π A2 A3 hinv h2 h3 hmean2 hmean3).2.1
  refine ⟨priority_fast_law_existsUnique P π A2 A3 hinv h2 h3 hmean2 hmean3, ?_, ?_⟩
  · intro ν hν f hf hm
    apply (div_le_iff₀ hmass).mpr
    simpa only [mul_comm] using priority_idle_stochastically_le_fast P π A2 A3 ν hinv hν
      (priority_arrival_zero_lt_one A3 hmean3) f hf hm
  · have hb := priority_idle_quadrant_bound P π A2 A3 hinv h2
    apply (div_le_iff₀ hmass).mpr
    have he : π.toMeasure.real alohaQuadrant10 ≤
        (priorityArrivalMean A2 * priorityIdleMass π) / (P.clear : ℝ) :=
      (le_div_iff₀ P.clear_pos).mpr (by simpa [mul_comm] using hb)
    rw [mul_comm (priorityArrivalMean A2) (priorityIdleMass π), mul_div_assoc] at he
    simpa only [mul_comm] using he

open Lean Elab Command in
run_cmd do
  for n in [``priority_fast_law_exists, ``priority_fast_law_unique, ``priority_fast_law_existsUnique,
      ``priority_face_idle_law] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
