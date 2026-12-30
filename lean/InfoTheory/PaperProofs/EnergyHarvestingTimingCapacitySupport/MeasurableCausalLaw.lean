import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalFlowRefinement
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Logic.Encodable.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Group.Tannery

/-! The concrete law of a timing strategy on a measurable auxiliary space.
Availability is independent of the auxiliary and enters through its
geometric mass in the conditional output formula. -/

noncomputable section

open scoped ENNReal Topology
open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The conditional output mass of one deterministic wait under independent
geometric availability. -/
def causalWaitMass (q : ℝ) (wait : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑' g : ℕ, if wait g = t then geomPMF q g else 0

lemma causalWaitMass_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (wait : ℕ → ℕ) (t : ℕ) : 0 ≤ causalWaitMass q wait t :=
  tsum_nonneg (fun g => by split_ifs; exacts [geomPMF_nonneg hq0 hq1 g, le_rfl])

lemma causalWaitMass_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (wait : ℕ → ℕ) (t : ℕ) : causalWaitMass q wait t ≤ 1 := by
  have hg := geomPMF_hasSum hq0 hq1
  have hn : ∀ g, 0 ≤ (if wait g = t then geomPMF q g else 0) := by
    intro g
    split_ifs
    · exact geomPMF_nonneg hq0 hq1 g
    · exact le_rfl
  have hle : ∀ g, (if wait g = t then geomPMF q g else 0) ≤ geomPMF q g := by
    intro g
    split_ifs
    · exact le_rfl
    · exact geomPMF_nonneg hq0 hq1 g
  exact ((hg.summable.of_nonneg_of_le hn hle).tsum_le_tsum hle hg.summable).trans_eq hg.tsum_eq

/-- A measurable auxiliary with genuinely causal waits and finite expected
output time. Independence from availability is encoded by product sampling. -/
structure MeasurableCausalLaw (q : ℝ) (α : Type*) [MeasurableSpace α] where
  auxiliaryLaw : ProbabilityMeasure α
  wait : α → ℕ → ℕ
  measurable_wait : ∀ g, Measurable (fun a => wait a g)
  wait_ge : ∀ a g, 1 ≤ g → g ≤ wait a g
  finiteMean : Summable (fun t : ℕ => (t : ℝ) *
    ∫ a, causalWaitMass q (wait a) t ∂(auxiliaryLaw : Measure α))

namespace MeasurableCausalLaw

variable {q : ℝ} {α : Type*} [MeasurableSpace α]

/-- The output law averaged over the auxiliary. -/
def output (L : MeasurableCausalLaw q α) (t : ℕ) : ℝ :=
  ∫ a, causalWaitMass q (L.wait a) t ∂(L.auxiliaryLaw : Measure α)

/-- Mean time in the causal timing experiment. -/
def mean (L : MeasurableCausalLaw q α) : ℝ :=
  ∑' t : ℕ, (t : ℝ) * L.output t

/-- Output entropy less conditional output entropy averaged over the
auxiliary. -/
def mutualInfo (L : MeasurableCausalLaw q α) : ℝ :=
  (∑' t : ℕ, negMulLog (L.output t)) -
    ∫ a, ∑' t : ℕ, negMulLog (causalWaitMass q (L.wait a) t) ∂(L.auxiliaryLaw : Measure α)

theorem measurable_causalWaitMass (L : MeasurableCausalLaw q α) (t : ℕ) :
    Measurable (fun a => causalWaitMass q (L.wait a) t) := by
  unfold causalWaitMass
  apply Measurable.tsum
  intro g
  have hset : MeasurableSet {a : α | L.wait a g = t} := by
    have heq : {a : α | L.wait a g = t} = (fun a => L.wait a g) ⁻¹' {t} := by
      ext a
      simp
    rw [heq]
    exact L.measurable_wait g (measurableSet_singleton t)
  exact Measurable.ite hset measurable_const measurable_const

/-- The finite window of a causal table used by the truncated strategy. -/
def waitProfile (L : MeasurableCausalLaw q α) (N : ℕ) (a : α) : Fin N → ℕ :=
  fun g => L.wait a g

theorem measurable_waitProfile (L : MeasurableCausalLaw q α) (N : ℕ) :
    Measurable (L.waitProfile N) :=
  Measurable.of_eval (fun g => L.measurable_wait g)

/-- Wait according to the original table before the cutoff and transmit
immediately on arrivals at or after it. -/
def truncateWait (L : MeasurableCausalLaw q α) (N : ℕ) (a : α) (g : ℕ) : ℕ :=
  if hg : g < N then L.waitProfile N a ⟨g, hg⟩ else g

theorem truncateWait_ge (L : MeasurableCausalLaw q α) (N : ℕ) (a : α) (g : ℕ)
    (hg : 1 ≤ g) : g ≤ L.truncateWait N a g := by
  unfold truncateWait
  split_ifs
  · exact L.wait_ge a g hg
  · exact le_rfl

theorem truncateWait_le (L : MeasurableCausalLaw q α) (N : ℕ) (a : α) (g : ℕ)
    (hg : 1 ≤ g) : L.truncateWait N a g ≤ L.wait a g := by
  unfold truncateWait
  split_ifs
  · exact le_rfl
  · exact L.wait_ge a g hg

/-- Every output mass below the cutoff agrees with the original causal
experiment, for every auxiliary value. -/
theorem truncateWait_output_eq (L : MeasurableCausalLaw q α) (N : ℕ) (a : α)
    {t : ℕ} (ht : t < N) :
    causalWaitMass q (L.truncateWait N a) t = causalWaitMass q (L.wait a) t := by
  unfold causalWaitMass
  apply tsum_congr
  intro g
  by_cases hg : g < N
  · simp [truncateWait, waitProfile, hg]
  have hgt : t < g := by omega
  have hg1 : 1 ≤ g := by omega
  have hWait := L.wait_ge a g hg1
  simp [truncateWait, hg, ne_of_gt hgt, ne_of_gt (hgt.trans_le hWait)]

/-- Averaging preserves the exact match of every marginal mass below the cutoff. -/
theorem truncateWait_marginal_eq (L : MeasurableCausalLaw q α) (N : ℕ)
    {t : ℕ} (ht : t < N) :
    (∫ a, causalWaitMass q (L.truncateWait N a) t ∂(L.auxiliaryLaw : Measure α)) = L.output t :=
  integral_congr_ae (Filter.Eventually.of_forall (fun a => L.truncateWait_output_eq N a ht))

/-- Natural-number code of the finite window of a causal table. -/
def encodedWaitProfile (L : MeasurableCausalLaw q α) (N : ℕ) (a : α) : ℕ :=
  Encodable.encode (L.waitProfile N a)

theorem measurable_encodedWaitProfile (L : MeasurableCausalLaw q α) (N : ℕ) :
    Measurable (L.encodedWaitProfile N) :=
  (measurable_of_countable (Encodable.encode : (Fin N → ℕ) → ℕ)).comp (L.measurable_waitProfile N)

/-- Decode a finite table into a wait rule and use immediate transmission at
and after the cutoff. The maximum enforces causality for every input code. -/
def decodedWait (N : ℕ) (u g : ℕ) : ℕ :=
  if hg : g < N then
    max g ((((Encodable.decode u : Option (Fin N → ℕ))).getD (fun i => i)) ⟨g, hg⟩)
  else g

lemma decodedWait_ge (N u g : ℕ) : g ≤ decodedWait N u g := by
  unfold decodedWait
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- The coded profile implements the truncated wait exactly. -/
theorem decodedWait_encodedProfile (L : MeasurableCausalLaw q α) (N : ℕ) (a : α) (g : ℕ) :
    decodedWait N (L.encodedWaitProfile N a) g = L.truncateWait N a g := by
  by_cases hg : g < N
  · have hge : g ≤ L.wait a g := by
      by_cases h : 1 ≤ g
      · exact L.wait_ge a g h
      · have hz : g = 0 := by omega
        simpa only [hz] using Nat.zero_le (L.wait a 0)
    simp only [decodedWait, encodedWaitProfile, truncateWait, hg, dite_true,
      Encodable.encodek, Option.getD_some, waitProfile, Fin.val_mk, max_eq_right hge]
  · simp only [decodedWait, truncateWait, hg, dite_false]

/-- The law of the coded profile of a general auxiliary. -/
def encodedProfileLaw (L : MeasurableCausalLaw q α) (N : ℕ) : ProbabilityMeasure ℕ :=
  ⟨Measure.map (L.encodedWaitProfile N) (L.auxiliaryLaw : Measure α),
    (Measure.isProbabilityMeasure_map_iff (L.measurable_encodedWaitProfile N).aemeasurable).mpr
      inferInstance⟩

/-- Mass of a coded profile under the pushed-forward auxiliary law. -/
def encodedProfileWeight (L : MeasurableCausalLaw q α) (N u : ℕ) : ℝ :=
  ((L.encodedProfileLaw N : Measure ℕ) {u}).toReal

lemma encodedProfileWeight_nonneg (L : MeasurableCausalLaw q α) (N u : ℕ) :
    0 ≤ L.encodedProfileWeight N u :=
  ENNReal.toReal_nonneg

theorem encodedProfileWeight_hasSum (L : MeasurableCausalLaw q α) (N : ℕ) :
    HasSum (L.encodedProfileWeight N) 1 := by
  let ν := (L.encodedProfileLaw N : Measure ℕ)
  have h := congrArg (fun μ : Measure ℕ => μ Set.univ) (Measure.sum_smul_dirac ν)
  have hsum : (∑' u : ℕ, ν {u}) = 1 := by
    change Measure.sum (fun u => ν {u} • Measure.dirac u) Set.univ = ν Set.univ at h
    rw [Measure.sum_apply _ MeasurableSet.univ] at h
    simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using h
  have hfinite : (∑' u : ℕ, ν {u}) ≠ ∞ := by rw [hsum]; exact ENNReal.one_ne_top
  have hreal := ENNReal.hasSum_toReal hfinite
  rw [← ENNReal.tsum_toReal_eq (fun u => measure_ne_top ν {u}), hsum, ENNReal.toReal_one] at hreal
  exact hreal

/-- Mixture output of the coded profiles after the availability cutoff. -/
theorem encodedProfile_output (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    (N t : ℕ) :
    (∑' u, L.encodedProfileWeight N u * causalWaitMass q (decodedWait N u) t) =
      ∫ a, causalWaitMass q (L.truncateWait N a) t ∂(L.auxiliaryLaw : Measure α) := by
  let f (u : ℕ) := causalWaitMass q (decodedWait N u) t
  let ν := (L.encodedProfileLaw N : Measure ℕ)
  have hMeas : Measurable f := measurable_of_countable f
  have hInt : Integrable f ν := (integrable_const (1 : ℝ)).mono' hMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun u => by
      change ‖causalWaitMass q (decodedWait N u) t‖ ≤ 1
      rw [Real.norm_of_nonneg (causalWaitMass_nonneg hq0 hq1 (decodedWait N u) t)]
      exact causalWaitMass_le_one hq0 hq1 (decodedWait N u) t))
  have hCount : (∫ u, f u ∂ν) = ∑' u, L.encodedProfileWeight N u * f u := by
    simpa only [encodedProfileWeight, ν, measureReal_def, smul_eq_mul] using integral_countable hInt
  change (∑' u, L.encodedProfileWeight N u * f u) = _
  rw [← hCount]
  change (∫ u, f u ∂Measure.map (L.encodedWaitProfile N) (L.auxiliaryLaw : Measure α)) = _
  rw [integral_map (L.measurable_encodedWaitProfile N).aemeasurable hMeas.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  exact congrArg (fun w => causalWaitMass q w t) (funext (L.decodedWait_encodedProfile N a))

/-- The countable coded profile reproduces every marginal coordinate strictly
below the cutoff of the original measurable causal law. -/
theorem encodedProfile_output_eq (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    {N t : ℕ} (ht : t < N) :
    (∑' u, L.encodedProfileWeight N u * causalWaitMass q (decodedWait N u) t) = L.output t :=
  (L.encodedProfile_output hq0 hq1 N t).trans (L.truncateWait_marginal_eq N ht)

private lemma causalWaitMass_summable_availability {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (wait : ℕ → ℕ) (t : ℕ) :
    Summable (fun g => if wait g = t then geomPMF q g else 0) :=
  (geomPMF_hasSum hq0 hq1).summable.of_nonneg_of_le
    (fun g => by split_ifs; exacts [geomPMF_nonneg hq0 hq1 g, le_rfl])
    (fun g => by split_ifs; exacts [le_rfl, geomPMF_nonneg hq0 hq1 g])

/-- Truncation can add mass at time `t` only from availability at time `t`. -/
theorem truncateWait_mass_le (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (a : α) (t : ℕ) :
    causalWaitMass q (L.truncateWait N a) t ≤ causalWaitMass q (L.wait a) t + geomPMF q t := by
  let f (g : ℕ) := if L.wait a g = t then geomPMF q g else 0
  let v (g : ℕ) := if g = t then geomPMF q g else 0
  have hf : Summable f := causalWaitMass_summable_availability hq0 hq1 (L.wait a) t
  have hv : Summable v := causalWaitMass_summable_availability hq0 hq1 id t
  have hv_eq : (∑' g, v g) = geomPMF q t := by
    rw [tsum_eq_single t]
    · simp [v]
    · intro g hg
      simp [v, hg]
  have hbound (g : ℕ) : (if L.truncateWait N a g = t then geomPMF q g else 0) ≤ f g + v g := by
    have hf0 : 0 ≤ f g := by unfold f; split_ifs; exacts [geomPMF_nonneg hq0 hq1 g, le_rfl]
    have hv0 : 0 ≤ v g := by unfold v; split_ifs; exacts [geomPMF_nonneg hq0 hq1 g, le_rfl]
    by_cases hg : g < N
    · simp only [truncateWait, hg, dite_true, waitProfile, Fin.val_mk]
      exact le_add_of_nonneg_right hv0
    · simp only [truncateWait, hg, dite_false]
      exact le_add_of_nonneg_left hf0
  unfold causalWaitMass
  rw [← hv_eq, ← hf.tsum_add hv]
  exact (causalWaitMass_summable_availability hq0 hq1 (L.truncateWait N a) t).tsum_le_tsum
    hbound (hf.add hv)

lemma integrable_causalWaitMass (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℕ) : Integrable (fun a => causalWaitMass q (L.wait a) t) (L.auxiliaryLaw : Measure α) :=
  (integrable_const (1 : ℝ)).mono' (L.measurable_causalWaitMass t).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun a => by
      rw [Real.norm_of_nonneg (causalWaitMass_nonneg hq0 hq1 (L.wait a) t)]
      exact causalWaitMass_le_one hq0 hq1 (L.wait a) t))

/-- Every countable coded profile is dominated coordinatewise by the original
output plus the geometric availability law. -/
theorem encodedProfile_output_le (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    (N t : ℕ) :
    (∑' u, L.encodedProfileWeight N u * causalWaitMass q (decodedWait N u) t) ≤
      L.output t + geomPMF q t := by
  let f (a : α) := causalWaitMass q (L.truncateWait N a) t
  have hMeas : Measurable f := by
    have heq : f = fun a => causalWaitMass q (decodedWait N (L.encodedWaitProfile N a)) t := by
      funext a
      exact congrArg (fun w => causalWaitMass q w t) (funext (L.decodedWait_encodedProfile N a)).symm
    rw [heq]
    exact (measurable_of_countable (fun u => causalWaitMass q (decodedWait N u) t)).comp
      (L.measurable_encodedWaitProfile N)
  have hInt : Integrable f (L.auxiliaryLaw : Measure α) :=
    (integrable_const (1 : ℝ)).mono' hMeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun a => by
        change ‖causalWaitMass q (L.truncateWait N a) t‖ ≤ 1
        rw [Real.norm_of_nonneg (causalWaitMass_nonneg hq0 hq1 (L.truncateWait N a) t)]
        exact causalWaitMass_le_one hq0 hq1 (L.truncateWait N a) t))
  rw [L.encodedProfile_output hq0 hq1 N t]
  have hL := L.integrable_causalWaitMass hq0 hq1 t
  calc
    _ ≤ ∫ a, causalWaitMass q (L.wait a) t + geomPMF q t ∂(L.auxiliaryLaw : Measure α) :=
      integral_mono hInt (hL.add (integrable_const _)) (L.truncateWait_mass_le hq0 hq1 N · t)
    _ = L.output t + geomPMF q t := by
      simp only [integral_add hL (integrable_const _), integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul, output]

lemma geomPMF_summable_mean {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun t : ℕ => (t : ℝ) * geomPMF q t) := by
  have hnorm : ‖1 - q‖ < 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hq1.le)]
    linarith
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h0 := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hq1.le)
    (show 1 - q < 1 by linarith)).summable
  apply (summable_nat_add_iff 1).mp
  have hEq (t : ℕ) : ((t + 1 : ℕ) : ℝ) * geomPMF q (t + 1) =
      q * ((t : ℝ) ^ 1 * (1 - q) ^ t + (1 - q) ^ t) := by
    simp only [geomPMF, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, pow_one]
    ring
  simpa only [hEq] using (hs.add h0).mul_left q

/-- The coded finite window is a countable causal strategy with finite mean. -/
def encodedProfileStrategy (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    DiscreteStrategy q where
  prob := L.encodedProfileWeight N
  prob_nonneg := L.encodedProfileWeight_nonneg N
  prob_hasSum := L.encodedProfileWeight_hasSum N
  wait := decodedWait N
  wait_ge u g _ := decodedWait_ge N u g
  condOut u t := causalWaitMass q (decodedWait N u) t
  condOut_def _ _ := rfl
  finiteMean := by
    have hs := L.finiteMean.add (geomPMF_summable_mean hq0 hq1)
    refine hs.of_nonneg_of_le (fun t => ?_) (fun t => ?_)
    · exact mul_nonneg (Nat.cast_nonneg t) (tsum_nonneg (fun u =>
        mul_nonneg (L.encodedProfileWeight_nonneg N u) (causalWaitMass_nonneg hq0 hq1 (decodedWait N u) t)))
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (L.encodedProfile_output_le hq0 hq1 N t) (Nat.cast_nonneg t)

/-- The output masses of the coded profiles converge coordinatewise to the
output masses of the original measurable causal law. -/
theorem encodedProfileStrategy_outP_tendsto (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) (t : ℕ) :
    Tendsto (fun N => (L.encodedProfileStrategy hq0 hq1 N).outP t) atTop (𝓝 (L.output t)) := by
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop t).mono (fun N hN => ?_))
  exact (L.encodedProfile_output_eq hq0 hq1 hN).symm

/-- The coded profiles have a common mean bound, the sum of the original
mean and the mean geometric availability. -/
theorem encodedProfileStrategy_mean_le (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    (L.encodedProfileStrategy hq0 hq1 N).meanT ≤
      ∑' t : ℕ, ((t : ℝ) * L.output t + (t : ℝ) * geomPMF q t) := by
  apply (L.encodedProfileStrategy hq0 hq1 N).finiteMean.tsum_le_tsum _
    (L.finiteMean.add (geomPMF_summable_mean hq0 hq1))
  intro t
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (L.encodedProfile_output_le hq0 hq1 N t) (Nat.cast_nonneg t)

/-- The coded profiles have convergent output means. -/
theorem encodedProfileStrategy_mean_tendsto (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N => (L.encodedProfileStrategy hq0 hq1 N).meanT) atTop (𝓝 L.mean) := by
  have hsum := L.finiteMean.add (geomPMF_summable_mean hq0 hq1)
  apply tendsto_tsum_of_dominated_convergence hsum
  · exact fun t => (L.encodedProfileStrategy_outP_tendsto hq0 hq1 t).const_mul (t : ℝ)
  · refine Eventually.of_forall (fun N t => ?_)
    have hOut0 : 0 ≤ (L.encodedProfileStrategy hq0 hq1 N).outP t :=
      tsum_nonneg (fun u => mul_nonneg (L.encodedProfileWeight_nonneg N u)
        (causalWaitMass_nonneg hq0 hq1 (decodedWait N u) t))
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg t) hOut0), ← mul_add]
    exact mul_le_mul_of_nonneg_left (L.encodedProfile_output_le hq0 hq1 N t) (Nat.cast_nonneg t)

lemma output_nonneg (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1) (t : ℕ) :
    0 ≤ L.output t :=
  integral_nonneg (fun a => causalWaitMass_nonneg hq0 hq1 (L.wait a) t)

lemma output_zero (L : MeasurableCausalLaw q α) : L.output 0 = 0 := by
  have hzero (a : α) : causalWaitMass q (L.wait a) 0 = 0 := by
    have heq : (fun g => if L.wait a g = 0 then geomPMF q g else 0) = fun _ => 0 := by
      funext g
      by_cases hg : g = 0
      · simp [geomPMF, hg]
      · have h := L.wait_ge a g (by omega)
        simp [show L.wait a g ≠ 0 by omega]
    rw [causalWaitMass, heq, tsum_zero]
  simp only [output, hzero, integral_zero]

lemma output_summable (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1) :
    Summable L.output := by
  refine L.finiteMean.of_nonneg_of_le (L.output_nonneg hq0 hq1) (fun t => ?_)
  cases t with
  | zero => simp [L.output_zero]
  | succ t =>
      exact le_mul_of_one_le_left (L.output_nonneg hq0 hq1 _) (by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le t))

private lemma encodedProfileStrategy_outP_eq_flow (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) (N t : ℕ) :
    ((L.encodedProfileStrategy hq0 hq1 N).refinementFlow hq0 hq1).outP t =
      (L.encodedProfileStrategy hq0 hq1 N).outP t :=
  (L.encodedProfileStrategy hq0 hq1 N).refinementFlow_outP hq0 hq1 t

/-- The causal law on the measurable auxiliary has a normalized marginal
output distribution, by approximation with the countable coded profiles. -/
def outputDist (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1) : DistN where
  p := L.output
  zero_eq := L.output_zero
  nonneg := L.output_nonneg hq0 hq1
  hasSum_one := by
    let p (N : ℕ) := (L.encodedProfileStrategy hq0 hq1 N).outP
    have hgeom := (geomPMF_hasSum hq0 hq1).summable
    have hsum := (L.output_summable hq0 hq1).add hgeom
    have hconv : Tendsto (fun N => ∑' t, p N t) atTop (𝓝 (∑' t, L.output t)) := by
      refine tendsto_tsum_of_dominated_convergence hsum
        (L.encodedProfileStrategy_outP_tendsto hq0 hq1) ?_
      refine Eventually.of_forall (fun N t => ?_)
      have hp0 : 0 ≤ p N t := by
        change 0 ≤ (L.encodedProfileStrategy hq0 hq1 N).outP t
        rw [← L.encodedProfileStrategy_outP_eq_flow hq0 hq1 N t]
        exact DAGFlow.outP_nonneg hq0 hq1 _ t
      rw [Real.norm_of_nonneg hp0]
      exact L.encodedProfile_output_le hq0 hq1 N t
    have hep (N : ℕ) : (∑' t, p N t) = 1 := by
      change (∑' t, (L.encodedProfileStrategy hq0 hq1 N).outP t) = 1
      simp_rw [← L.encodedProfileStrategy_outP_eq_flow hq0 hq1 N]
      exact (DAGFlow.outP_hasSum_one hq0 hq1 _).tsum_eq
    simp_rw [hep] at hconv
    have heq := tendsto_nhds_unique hconv (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [← heq] using (L.output_summable hq0 hq1).hasSum

/-- The marginal output entropies of the countable coded profiles converge
to the marginal output entropy of the measurable causal law. -/
theorem encodedProfileStrategy_margEnt_tendsto (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N => ∑' t, negMulLog ((L.encodedProfileStrategy hq0 hq1 N).outP t)) atTop
      (𝓝 (∑' t, negMulLog (L.output t))) := by
  let p (N : ℕ) := ((L.encodedProfileStrategy hq0 hq1 N).refinementFlow hq0 hq1).toDistN hq0 hq1
  let M := ∑' t : ℕ, ((t : ℝ) * L.output t + (t : ℝ) * geomPMF q t)
  have hFin (N : ℕ) : (p N).FiniteMean :=
    (L.encodedProfileStrategy hq0 hq1 N).refinementFlow_finiteMean hq0 hq1
  have hp (N t : ℕ) : (p N).p t = (L.encodedProfileStrategy hq0 hq1 N).outP t :=
    L.encodedProfileStrategy_outP_eq_flow hq0 hq1 N t
  have hBound (N : ℕ) : (p N).mean ≤ M := by
    change (∑' t : ℕ, (t : ℝ) * (p N).p t) ≤
      ∑' t : ℕ, ((t : ℝ) * L.output t + (t : ℝ) * geomPMF q t)
    apply (hFin N).tsum_le_tsum _ (L.finiteMean.add (geomPMF_summable_mean hq0 hq1))
    intro t
    rw [hp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (L.encodedProfile_output_le hq0 hq1 N t) (Nat.cast_nonneg t)
  have hConv (t : ℕ) : Tendsto (fun N => (p N).p t) atTop (𝓝 ((L.outputDist hq0 hq1).p t)) := by
    simp_rw [hp]
    exact L.encodedProfileStrategy_outP_tendsto hq0 hq1 t
  have h := (lemma3_tail_entropy_continuity p (L.outputDist hq0 hq1) M hConv hFin hBound).2.2.2
  simpa only [DistN.entropy, outputDist, hp] using h

end MeasurableCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``MeasurableCausalLaw.measurable_causalWaitMass,
      ``MeasurableCausalLaw.encodedProfile_output_eq, ``MeasurableCausalLaw.encodedProfileStrategy_mean_tendsto,
      ``MeasurableCausalLaw.encodedProfileStrategy_margEnt_tendsto] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
