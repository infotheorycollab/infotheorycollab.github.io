import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedAvailability

/-! The clipped timing experiment and its coupling to the physical experiment. -/

noncomputable section

open scoped ENNReal NNReal
open Classical MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

section WaitMoment

variable {α : Type*} [MeasurableSpace α] {q : ℝ}

/-- The marginal output law for a measurable wait table under independent availability. -/
def waitTableOutput (μ : ProbabilityMeasure α) (wait : α → ℕ → ℕ) (q : ℝ) (t : ℕ) : ℝ :=
  ∫ a, causalWaitMass q (wait a) t ∂(μ : Measure α)

lemma measurable_waitTableMass (wait : α → ℕ → ℕ)
    (hwait : ∀ g, Measurable (fun a => wait a g)) (t : ℕ) :
    Measurable (fun a => causalWaitMass q (wait a) t) := by
  unfold causalWaitMass
  apply Measurable.tsum
  intro g
  have hset : MeasurableSet {a : α | wait a g = t} :=
    hwait g (measurableSet_singleton t)
  exact Measurable.ite hset measurable_const measurable_const

lemma integrable_waitTableMass (μ : ProbabilityMeasure α) (wait : α → ℕ → ℕ)
    (hwait : ∀ g, Measurable (fun a => wait a g))
    (hq0 : 0 < q) (hq1 : q < 1) (t : ℕ) :
    Integrable (fun a => causalWaitMass q (wait a) t) (μ : Measure α) :=
  (integrable_const (1 : ℝ)).mono' (measurable_waitTableMass wait hwait t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (causalWaitMass_nonneg hq0 hq1 _ _)]
      exact causalWaitMass_le_one hq0 hq1 _ _)

lemma waitTableOutput_nonneg (μ : ProbabilityMeasure α) (wait : α → ℕ → ℕ)
    (hq0 : 0 < q) (hq1 : q < 1) (t : ℕ) : 0 ≤ waitTableOutput μ wait q t :=
  integral_nonneg (fun a => causalWaitMass_nonneg hq0 hq1 (wait a) t)

private theorem ofReal_causalWaitMass (hq0 : 0 < q) (hq1 : q < 1)
    (wait : ℕ → ℕ) (t : ℕ) :
    ENNReal.ofReal (causalWaitMass q wait t) =
      ∑' g : ℕ, if wait g = t then ENNReal.ofReal (geomPMF q g) else 0 := by
  have hnonneg (g : ℕ) : 0 ≤ (if wait g = t then geomPMF q g else 0) := by
    split_ifs
    · exact geomPMF_nonneg hq0 hq1 g
    · exact le_rfl
  have hle (g : ℕ) : (if wait g = t then geomPMF q g else 0) ≤ geomPMF q g := by
    split_ifs
    · exact le_rfl
    · exact geomPMF_nonneg hq0 hq1 g
  unfold causalWaitMass
  rw [ENNReal.ofReal_tsum_of_nonneg hnonneg
    ((geomPMF_hasSum hq0 hq1).summable.of_nonneg_of_le hnonneg hle)]
  exact tsum_congr (fun g => by split_ifs <;> simp)

private theorem causalWaitMass_hasSum_ennreal (hq0 : 0 < q) (hq1 : q < 1) (wait : ℕ → ℕ) :
    HasSum (fun t => ENNReal.ofReal (causalWaitMass q wait t)) 1 := by
  suffices heq : (∑' t, ENNReal.ofReal (causalWaitMass q wait t)) = 1 by
    rw [← heq]
    exact CompleteLattice.summable.hasSum
  simp_rw [ofReal_causalWaitMass hq0 hq1]
  rw [tsum_comm]
  simp_rw [tsum_ite_eq']
  rw [← ENNReal.ofReal_tsum_of_nonneg (geomPMF_nonneg hq0 hq1) (geomPMF_hasSum hq0 hq1).summable,
    (geomPMF_hasSum hq0 hq1).tsum_eq, ENNReal.ofReal_one]

/-- Each deterministic wait table preserves the full unit mass of availability. -/
theorem causalWaitMass_hasSum (hq0 : 0 < q) (hq1 : q < 1) (wait : ℕ → ℕ) :
    HasSum (causalWaitMass q wait) 1 := by
  have h := causalWaitMass_hasSum_ennreal hq0 hq1 wait
  have h' := ENNReal.hasSum_toReal (by rw [h.tsum_eq]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), h.tsum_eq, ENNReal.toReal_one] at h'
  simpa only [ENNReal.toReal_ofReal (causalWaitMass_nonneg hq0 hq1 wait _)] using h'

/-- A measurable wait experiment preserves the full unit mass of the arrival law. -/
theorem waitTableOutput_hasSum (μ : ProbabilityMeasure α) (wait : α → ℕ → ℕ)
    (hwait : ∀ g, Measurable (fun a => wait a g)) (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (waitTableOutput μ wait q) 1 := by
  have hn (t : ℕ) : 0 ≤ waitTableOutput μ wait q t := waitTableOutput_nonneg μ wait hq0 hq1 t
  have hmeas (t : ℕ) : Measurable (fun a => ENNReal.ofReal (causalWaitMass q (wait a) t)) :=
    ENNReal.measurable_ofReal.comp (measurable_waitTableMass wait hwait t)
  have hsum : (∑' t, ENNReal.ofReal (waitTableOutput μ wait q t)) = 1 := by
    simp_rw [waitTableOutput, ofReal_integral_eq_lintegral_ofReal
      (integrable_waitTableMass μ wait hwait hq0 hq1 _)
      (Filter.Eventually.of_forall (fun a => causalWaitMass_nonneg hq0 hq1 (wait a) _))]
    rw [← lintegral_tsum (fun t => (hmeas t).aemeasurable)]
    simp_rw [(causalWaitMass_hasSum_ennreal hq0 hq1 (wait _)).tsum_eq]
    rw [lintegral_const, measure_univ, mul_one]
  have hfin : (∑' t, ENNReal.ofReal (waitTableOutput μ wait q t)) ≠ ∞ := by simp [hsum]
  have hreal := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), hsum, ENNReal.toReal_one] at hreal
  simpa only [ENNReal.toReal_ofReal (hn _)] using hreal

/-- The extended expected wait computed directly over the independent auxiliary and arrivals. -/
def waitTableMoment (μ : ProbabilityMeasure α) (wait : α → ℕ → ℕ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ∑' g : ℕ, (wait a g : ℝ≥0∞) * ENNReal.ofReal (geomPMF q g) ∂(μ : Measure α)

private theorem measurable_waitMomentRow (wait : α → ℕ → ℕ)
    (hwait : ∀ g, Measurable (fun a => wait a g)) :
    Measurable (fun a => ∑' g : ℕ, (wait a g : ℝ≥0∞) * ENNReal.ofReal (geomPMF q g)) := by
  apply Measurable.tsum
  intro g
  exact ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (hwait g)).mul_const _

/-- Reindexing the output expectation by the independent physical arrival time. -/
theorem waitTableMoment_eq_output (μ : ProbabilityMeasure α) (wait : α → ℕ → ℕ)
    (hwait : ∀ g, Measurable (fun a => wait a g)) (hq0 : 0 < q) (hq1 : q < 1) :
    waitTableMoment μ wait q =
      ∑' t : ℕ, ENNReal.ofReal ((t : ℝ) * waitTableOutput μ wait q t) := by
  have hm (t : ℕ) : Measurable (fun a => ENNReal.ofReal (causalWaitMass q (wait a) t)) :=
    ENNReal.measurable_ofReal.comp (measurable_waitTableMass wait hwait t)
  have hsum : (∑' t : ℕ, ENNReal.ofReal ((t : ℝ) * waitTableOutput μ wait q t)) =
      ∫⁻ a, ∑' t : ℕ, (t : ℝ≥0∞) * ENNReal.ofReal (causalWaitMass q (wait a) t)
        ∂(μ : Measure α) := by
    rw [lintegral_tsum
      (f := fun t : ℕ => fun a : α => (t : ℝ≥0∞) * ENNReal.ofReal (causalWaitMass q (wait a) t))
      (fun t => (measurable_const.mul (hm t)).aemeasurable)]
    apply tsum_congr
    intro t
    change ENNReal.ofReal ((t : ℝ) * ∫ a, causalWaitMass q (wait a) t ∂(μ : Measure α)) = _
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg t), ENNReal.ofReal_natCast,
      ofReal_integral_eq_lintegral_ofReal (integrable_waitTableMass μ wait hwait hq0 hq1 t)
        (Filter.Eventually.of_forall fun a => causalWaitMass_nonneg hq0 hq1 (wait a) t),
      lintegral_const_mul _ (hm t)]
  rw [hsum]
  apply lintegral_congr
  intro a
  symm
  simp_rw [ofReal_causalWaitMass hq0 hq1, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  rw [tsum_comm]
  apply tsum_congr
  intro g
  simp only [@eq_comm ℕ (wait a g), tsum_ite_eq]

/-- Equivalence of finite expected time in the two ways to sum the wait experiment. -/
theorem waitTableMoment_lt_top_iff (μ : ProbabilityMeasure α) (wait : α → ℕ → ℕ)
    (hwait : ∀ g, Measurable (fun a => wait a g)) (hq0 : 0 < q) (hq1 : q < 1) :
    waitTableMoment μ wait q < ∞ ↔
      Summable (fun t : ℕ => (t : ℝ) * waitTableOutput μ wait q t) := by
  rw [waitTableMoment_eq_output μ wait hwait hq0 hq1]
  let f := fun t : ℕ => (t : ℝ) * waitTableOutput μ wait q t
  have hf (t : ℕ) : 0 ≤ f t := mul_nonneg (Nat.cast_nonneg t) (waitTableOutput_nonneg μ wait hq0 hq1 t)
  change (∑' t, ENNReal.ofReal (f t)) < ∞ ↔ Summable f
  have hcoe : (fun t => ((f t).toNNReal : ℝ)) = f :=
    funext (fun t => Real.coe_toNNReal _ (hf t))
  simpa only [ENNReal.ofReal, hcoe, lt_top_iff_ne_top] using
    (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun t => (f t).toNNReal))

theorem waitTableMoment_eq_ofReal (μ : ProbabilityMeasure α) (wait : α → ℕ → ℕ)
    (hwait : ∀ g, Measurable (fun a => wait a g)) (hq0 : 0 < q) (hq1 : q < 1)
    (hmean : Summable (fun t : ℕ => (t : ℝ) * waitTableOutput μ wait q t)) :
    waitTableMoment μ wait q = ENNReal.ofReal (∑' t : ℕ, (t : ℝ) * waitTableOutput μ wait q t) := by
  rw [waitTableMoment_eq_output μ wait hwait hq0 hq1,
    ENNReal.ofReal_tsum_of_nonneg
      (fun t => mul_nonneg (Nat.cast_nonneg t) (waitTableOutput_nonneg μ wait hq0 hq1 t)) hmean]

private theorem geomPMF_weighted_tsum {w : ℕ → ℕ} {b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (h : HasSum (fun g : ℕ => (w g : ℝ) * geomPMF q g) b) :
    (∑' g : ℕ, (w g : ℝ≥0∞) * ENNReal.ofReal (geomPMF q g)) = ENNReal.ofReal b := by
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun g => mul_nonneg (Nat.cast_nonneg _) (geomPMF_nonneg hq0 hq1 g)) h.summable]
  apply tsum_congr
  intro g
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end WaitMoment

/-- The clipped encoder observes only `min G m`. The law of the auxiliary is sampled independently. -/
structure ClippedCausalLaw (q : ℝ) (m : ℕ) (α : Type*) [MeasurableSpace α] where
  auxiliaryLaw : ProbabilityMeasure α
  wait : α → ℕ → ℕ
  measurable_wait : ∀ g, Measurable (fun a => wait a g)
  wait_ge : ∀ a g, 1 ≤ g → g ≤ m → g ≤ wait a g
  finiteMean : Summable (fun t : ℕ => (t : ℝ) *
    waitTableOutput auxiliaryLaw (fun a g => wait a (min g m)) q t)

namespace ClippedCausalLaw

variable {q : ℝ} {m : ℕ} {α : Type*} [MeasurableSpace α]

/-- The clipped decision as a function of the original independent availability. -/
def decision (L : ClippedCausalLaw q m α) (a : α) (g : ℕ) : ℕ := L.wait a (min g m)

lemma measurable_decision (L : ClippedCausalLaw q m α) (g : ℕ) :
    Measurable (fun a => L.decision a g) := L.measurable_wait (min g m)

/-- Output marginal of the clipped experiment. -/
def output (L : ClippedCausalLaw q m α) : ℕ → ℝ := waitTableOutput L.auxiliaryLaw L.decision q

/-- Expected output time under clipped availability. -/
def mean (L : ClippedCausalLaw q m α) : ℝ := ∑' t : ℕ, (t : ℝ) * L.output t

/-- Mutual information between the auxiliary and the output of the clipped experiment. -/
def mutualInfo (L : ClippedCausalLaw q m α) : ℝ :=
  (∑' t : ℕ, negMulLog (L.output t)) -
    ∫ a, ∑' t : ℕ, negMulLog (causalWaitMass q (L.decision a) t) ∂(L.auxiliaryLaw : Measure α)

/-- Nats per slot achieved by the clipped experiment. -/
def rate (L : ClippedCausalLaw q m α) : ℝ := L.mutualInfo / L.mean

lemma decision_ge_clip (L : ClippedCausalLaw q m α) (a : α) (g : ℕ) :
    min g m ≤ L.decision a g := by
  rcases Nat.eq_zero_or_pos (min g m) with hz | hz
  · rw [hz]; exact Nat.zero_le _
  · exact L.wait_ge a (min g m) hz (min_le_right _ _)

/-- The clipped marginal is a probability distribution on positive output slots. -/
def outputDist (L : ClippedCausalLaw q m α) (hm : 1 ≤ m) (hq0 : 0 < q) (hq1 : q < 1) :
    DistN where
  p := L.output
  nonneg := waitTableOutput_nonneg L.auxiliaryLaw L.decision hq0 hq1
  hasSum_one := waitTableOutput_hasSum L.auxiliaryLaw L.decision L.measurable_decision hq0 hq1
  zero_eq := by
    unfold output waitTableOutput causalWaitMass
    have hz (a : α) (g : ℕ) : (if L.decision a g = 0 then geomPMF q g else 0) = 0 := by
      by_cases hg : g = 0
      · simp [hg, geomPMF]
      · have hp : 0 < min g m := lt_min (Nat.pos_of_ne_zero hg) hm
        simp [ne_of_gt (hp.trans_le (L.decision_ge_clip a g))]
    simp only [hz, tsum_zero, integral_zero]

theorem mean_pos (L : ClippedCausalLaw q m α) (hm : 1 ≤ m) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < L.mean :=
  zero_lt_one.trans_le ((L.outputDist hm hq0 hq1).mean_ge_one L.finiteMean)

/-- A conditional row of a clipped experiment is a distribution on positive times. -/
def conditionalDist (L : ClippedCausalLaw q m α) (hm : 1 ≤ m) (hq0 : 0 < q) (hq1 : q < 1)
    (a : α) : DistN where
  p := causalWaitMass q (L.decision a)
  zero_eq := by
    unfold causalWaitMass
    have hz (g : ℕ) : (if L.decision a g = 0 then geomPMF q g else 0) = 0 := by
      by_cases hg : g = 0
      · simp [hg, geomPMF]
      · have hp : 0 < min g m := lt_min (Nat.pos_of_ne_zero hg) hm
        simp [ne_of_gt (hp.trans_le (L.decision_ge_clip a g))]
    simp only [hz, tsum_zero]
  nonneg := causalWaitMass_nonneg hq0 hq1 (L.decision a)
  hasSum_one := causalWaitMass_hasSum hq0 hq1 (L.decision a)

/-- Each conditional row uses only the finitely many possible outputs of its
finite availability profile. -/
theorem conditionalDist_finiteMean (L : ClippedCausalLaw q m α)
    (hm : 1 ≤ m) (hq0 : 0 < q) (hq1 : q < 1) (a : α) :
    (L.conditionalDist hm hq0 hq1 a).FiniteMean := by
  let M := (Finset.range (m + 1)).sup (L.wait a)
  have hle (g : ℕ) : L.decision a g ≤ M :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right g m)))
  have hz (t : ℕ) (ht : t ∉ Finset.range (M + 1)) : (L.conditionalDist hm hq0 hq1 a).p t = 0 := by
    change causalWaitMass q (L.decision a) t = 0
    unfold causalWaitMass
    have ht' := Finset.mem_range.not.mp ht
    have hg (g : ℕ) : L.decision a g ≠ t := by
      have := hle g
      omega
    simp [hg]
  exact (hasSum_sum_of_ne_finset_zero (fun t ht => by rw [hz t ht, mul_zero])).summable

/-- The physical decision obtained from the clipped encoder by waiting for energy
if it is unavailable at the clipped transmission time. -/
def physicalWait (L : ClippedCausalLaw q m α) (a : α) (g : ℕ) : ℕ :=
  maxCoupledWait m (L.wait a) g

lemma measurable_physicalWait (L : ClippedCausalLaw q m α) (g : ℕ) :
    Measurable (fun a => L.physicalWait a g) := by
  exact (measurable_of_countable (fun n : ℕ => max n g)).comp (L.measurable_decision g)

theorem physicalWait_eq_of_le (L : ClippedCausalLaw q m α) (a : α) {g : ℕ} (hg : g ≤ m) :
    L.physicalWait a g = L.decision a g :=
  maxCoupledWait_eq_clipped (L.wait a) (L.wait_ge a) hg

theorem decision_le_physicalWait (L : ClippedCausalLaw q m α) (a : α) (g : ℕ) :
    L.decision a g ≤ L.physicalWait a g := le_max_left _ _

/-- On the mismatch event the physical decision equals the original availability
and the clipped decision ranges over at most `g - m` values. -/
theorem physicalWait_mismatch (L : ClippedCausalLaw q m α) (hm : 1 ≤ m)
    (a : α) (g : ℕ) (h : L.physicalWait a g ≠ L.decision a g) :
    m < g ∧ L.physicalWait a g = g ∧ m ≤ L.decision a g ∧ L.decision a g < g := by
  have hg : m < g := lt_of_not_ge (fun hgm => h (L.physicalWait_eq_of_le a hgm))
  have hd : L.decision a g < g := by
    by_contra! hle
    exact h (max_eq_left hle)
  exact ⟨hg, max_eq_right hd.le, by
    simpa only [decision, min_eq_right hg.le] using L.wait_ge a m hm le_rfl, hd⟩

private theorem physicalMoment_le (L : ClippedCausalLaw q m α) (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) :
    waitTableMoment L.auxiliaryLaw L.physicalWait q ≤
      waitTableMoment L.auxiliaryLaw L.decision q + ENNReal.ofReal (xGrid q m / q) := by
  have hrow (a : α) :
      (∑' g : ℕ, (L.physicalWait a g : ℝ≥0∞) * ENNReal.ofReal (geomPMF q g)) ≤
        (∑' g : ℕ, (L.decision a g : ℝ≥0∞) * ENNReal.ofReal (geomPMF q g)) +
          ENNReal.ofReal (xGrid q m / q) := by
    rw [← geomPMF_weighted_tsum hq0 hq1 (geomPMF_excess_hasSum hq0 hq1 m), ← tsum_add]
    apply tsum_le_tsum
    intro g
    change (L.physicalWait a g : ℝ≥0∞) * ENNReal.ofReal (geomPMF q g) ≤
      (L.decision a g : ℝ≥0∞) * ENNReal.ofReal (geomPMF q g) +
        ((g - m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (geomPMF q g)
    rw [← add_mul, ← Nat.cast_add]
    have h := maxCoupledWait_extra_le hm (L.wait a) (L.wait_ge a) (g := g)
    have hextra : L.physicalWait a g - L.decision a g ≤ g - m := h
    have hle : (L.physicalWait a g : ℝ≥0∞) ≤ ((L.decision a g + (g - m) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show L.physicalWait a g ≤ L.decision a g + (g - m) by omega)
    exact mul_le_mul_left hle _
  unfold waitTableMoment
  apply (lintegral_mono hrow).trans_eq
  rw [lintegral_add_left (measurable_waitMomentRow L.decision L.measurable_decision),
    lintegral_const, measure_univ, mul_one]

/-- The max-coupled physical decision is a genuine finite-mean causal law. -/
def physicalLaw (L : ClippedCausalLaw q m α) (hm : 1 ≤ m) (hq0 : 0 < q) (hq1 : q < 1) :
    MeasurableCausalLaw q α where
  auxiliaryLaw := L.auxiliaryLaw
  wait := L.physicalWait
  measurable_wait := L.measurable_physicalWait
  wait_ge := fun _ _ _ => le_max_right _ _
  finiteMean := by
    change Summable (fun t : ℕ => (t : ℝ) * waitTableOutput L.auxiliaryLaw L.physicalWait q t)
    apply (waitTableMoment_lt_top_iff L.auxiliaryLaw L.physicalWait L.measurable_physicalWait hq0 hq1).mp
    apply (L.physicalMoment_le hm hq0 hq1).trans_lt
    rw [waitTableMoment_eq_ofReal L.auxiliaryLaw L.decision L.measurable_decision hq0 hq1 L.finiteMean]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

theorem mean_ge_clippedAvailability (L : ClippedCausalLaw q m α)
    (hq0 : 0 < q) (hq1 : q < 1) : (1 - xGrid q m) / q ≤ L.mean := by
  have hnonneg : 0 ≤ L.mean :=
    tsum_nonneg (fun t => mul_nonneg (Nat.cast_nonneg t)
      (waitTableOutput_nonneg L.auxiliaryLaw L.decision hq0 hq1 t))
  apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
  change ENNReal.ofReal ((1 - xGrid q m) / q) ≤
    ENNReal.ofReal (∑' t : ℕ, (t : ℝ) * waitTableOutput L.auxiliaryLaw L.decision q t)
  have hc :
      (∫⁻ _ : α, (∑' g : ℕ, ((min g m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (geomPMF q g))
        ∂(L.auxiliaryLaw : Measure α)) = ENNReal.ofReal ((1 - xGrid q m) / q) := by
    rw [lintegral_const, measure_univ, mul_one,
      geomPMF_weighted_tsum hq0 hq1 (geomPMF_clip_hasSum hq0 hq1 m)]
  rw [← waitTableMoment_eq_ofReal L.auxiliaryLaw L.decision L.measurable_decision hq0 hq1 L.finiteMean,
    ← hc, waitTableMoment]
  apply lintegral_mono
  intro a
  apply tsum_le_tsum
  intro g
  have hle : ((min g m : ℕ) : ℝ≥0∞) ≤ (L.decision a g : ℝ≥0∞) := by
    exact_mod_cast L.decision_ge_clip a g
  exact mul_le_mul_left hle _

/-- The max-coupling increases the mean time by at most the original residual. -/
theorem physicalMean_sub_le (L : ClippedCausalLaw q m α) (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (L.physicalLaw hm hq0 hq1).mean - L.mean ≤ xGrid q m / q := by
  have h := L.physicalMoment_le hm hq0 hq1
  let phys := L.physicalLaw hm hq0 hq1
  have hp : waitTableMoment L.auxiliaryLaw L.physicalWait q = ENNReal.ofReal phys.mean :=
    waitTableMoment_eq_ofReal L.auxiliaryLaw L.physicalWait L.measurable_physicalWait hq0 hq1 phys.finiteMean
  rw [hp, waitTableMoment_eq_ofReal L.auxiliaryLaw L.decision L.measurable_decision hq0 hq1 L.finiteMean] at h
  have hL : 0 ≤ L.mean :=
    tsum_nonneg (fun t => mul_nonneg (Nat.cast_nonneg t)
      (waitTableOutput_nonneg L.auxiliaryLaw L.decision hq0 hq1 t))
  have hx : 0 ≤ xGrid q m / q := div_nonneg (xGrid_pos hq1 m).le hq0.le
  change ENNReal.ofReal phys.mean ≤ ENNReal.ofReal L.mean + ENNReal.ofReal (xGrid q m / q) at h
  rw [← ENNReal.ofReal_add hL hx] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hL hx)).mp h
  change phys.mean - L.mean ≤ xGrid q m / q
  linarith

end ClippedCausalLaw

/-- Renewal timing rates under the prescribed cutoff, over measurable auxiliaries. -/
def clippedTimingRates (q : ℝ) (m : ℕ) : Set ℝ :=
  {r | ∃ (α : Type) (M : MeasurableSpace α) (L : @ClippedCausalLaw q m α M), r = L.rate}

/-- The renewal timing capacity of the actual clipped experiment (Eq. (bn-def)). -/
def clippedTimingCapacity (q : ℝ) (m : ℕ) : ℝ := sSup (clippedTimingRates q m)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``waitTableMoment_eq_output, ``waitTableMoment_lt_top_iff,
      ``causalWaitMass_hasSum, ``waitTableOutput_hasSum, ``ClippedCausalLaw.mean_pos,
      ``ClippedCausalLaw.conditionalDist_finiteMean,
      ``ClippedCausalLaw.physicalWait_mismatch, ``ClippedCausalLaw.mean_ge_clippedAvailability,
      ``ClippedCausalLaw.physicalMean_sub_le, ``clippedTimingCapacity] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
