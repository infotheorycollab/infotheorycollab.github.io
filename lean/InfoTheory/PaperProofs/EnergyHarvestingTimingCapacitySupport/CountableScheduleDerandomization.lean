import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RandomScheduleTableLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleTableInformation

/-! A deterministic countable table preserving the linear rate objective
and controlling support and atom probabilities. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private lemma bregman_eq_log (w p : ℝ) :
    bregman w p = w * Real.log (w / p) - w + p := by
  by_cases hw : w = 0 <;> simp [bregman, hw]

private lemma bregman_le_log_weight {w p a : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) (h : a * w ≤ p) :
    0 ≤ bregman w p ∧ bregman w p ≤ -Real.log a + 1 := by
  have hl : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.le ha1)
  by_cases hwz : w = 0
  · rw [hwz]
    simpa [bregman] using And.intro hp (hp1.trans (by linarith : 1 ≤ -Real.log a + 1))
  have hw' : 0 < w := lt_of_le_of_ne hw (Ne.symm hwz)
  have hp' : 0 < p := (mul_pos ha hw').trans_le h
  refine ⟨bregman_nonneg hw hp', ?_⟩
  have hdiv : w / p ≤ 1 / a := (div_le_div_iff₀ hp' ha).2 (by simpa [mul_comm] using h)
  have hlog := Real.log_le_log (div_pos hw' hp') hdiv
  rw [one_div, Real.log_inv] at hlog
  have hmul := (mul_le_mul_of_nonneg_left hlog hw).trans (mul_le_of_le_one_left hl hw1)
  rw [bregman_eq_log]
  linarith

namespace DiscreteStrategy

variable {q : ℝ}

private def tableInformationTerm (D : DiscreteStrategy q) (v : ℕ × ℕ) (S : ℕ → Continuation 0) : ℝ :=
  D.prob v.1 * bregman ((S v.1).pathFlow q |>.outP v.2) ((D.tableFlow S).outP v.2)

private lemma tableInformationTerm_nonneg (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1)
    (v : ℕ × ℕ) (S : ℕ → Continuation 0) : 0 ≤ D.tableInformationTerm v S := by
  simp only [tableInformationTerm, D.tableFlow_output_eq]
  exact (weightedBregman_column D.prob_hasSum D.prob_nonneg
    (fun u => ((S u).pathFlow q).outP_nonneg hq0 hq1 v.2)
    (fun u => (((S u).pathFlow q).toDistN hq0 hq1).le_one v.2)).2 v.1

private lemma hasSum_tableInformationTerm (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1)
    (S : ℕ → Continuation 0) (hS : (D.tableFlow S).FiniteMean) :
    HasSum (fun v => D.tableInformationTerm v S) (D.tableFlow S).mutualInfo := by
  let w (u t : ℕ) := ((S u).pathFlow q).outP t
  let p (t : ℕ) := ∑' u, D.prob u * w u t
  have hp (t : ℕ) : (D.tableFlow S).outP t = p t := D.tableFlow_output_eq S t
  have hm : Summable (fun t => negMulLog (p t)) := by
    simpa only [DAGFlow.toDistN, hp] using ((D.tableFlow S).toDistN hq0 hq1).summable_entropy hS
  have h := weightedBregman_series D.prob_hasSum D.prob_nonneg
    (fun u t => ((S u).pathFlow q).outP_nonneg hq0 hq1 t)
    (fun u t => (((S u).pathFlow q).toDistN hq0 hq1).le_one t) hm
  have hc : (D.tableFlow S).condEnt = ∑' t, ∑' u, D.prob u * negMulLog (w u t) := by
    unfold DAGFlow.condEnt
    apply tsum_congr
    intro t
    let A (i j : ℕ) := negMulLog (edgeWeight q i j)
    calc
      _ = ∑' u, D.prob u * (∑ i ∈ Finset.range t, ((S u).pathFlow q).pi i t * A i t) :=
        DAGFlow.countableMix_column D.prob D.prob_hasSum D.prob_nonneg (fun u => (S u).pathFlow q) A t
      _ = _ := tsum_congr (fun u => congrArg (D.prob u * ·) ((S u).pathFlow_condEnt_column q t))
  unfold DAGFlow.mutualInfo DAGFlow.margEnt tableInformationTerm
  rw [hc, h.2.2]
  simp_rw [hp]
  exact h.1

private lemma integral_tableInformationTerm_ge (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1)
    (v : ℕ × ℕ) : Integrable (D.tableInformationTerm v) (D.randomScheduleTableLaw hq0 hq1) ∧
      D.prob v.1 * bregman (D.condOut v.1 v.2) (D.outP v.2) ≤
        ∫ S, D.tableInformationTerm v S ∂D.randomScheduleTableLaw hq0 hq1 := by
  let μ := D.randomScheduleTableLaw hq0 hq1
  let f (S : ℕ → Continuation 0) := ((S v.1).pathFlow q).outP v.2
  let g (S : ℕ → Continuation 0) := (D.tableFlow S).outP v.2
  let a := D.prob v.1
  have hf : Integrable f μ := D.integrable_randomScheduleTableLaw_row_output hq0 hq1 v.1 v.2
  have hg : Integrable g μ := D.integrable_randomScheduleTableLaw_output hq0 hq1 v.2
  by_cases ha0 : a = 0
  · have hz : D.tableInformationTerm v = 0 := funext (fun S => by simp [tableInformationTerm, ← show a = D.prob v.1 from rfl, ha0])
    rw [hz]
    simp [← show a = D.prob v.1 from rfl, ha0]
  have ha : 0 < a := lt_of_le_of_ne (D.prob_nonneg v.1) (Ne.symm ha0)
  have ha1 : a ≤ 1 := by
    rw [← D.prob_hasSum.tsum_eq]
    exact D.prob_hasSum.summable.le_tsum v.1 (fun u _ => D.prob_nonneg u)
  have hf0 (S : ℕ → Continuation 0) : 0 ≤ f S := ((S v.1).pathFlow q).outP_nonneg hq0 hq1 v.2
  have hf1 (S : ℕ → Continuation 0) : f S ≤ 1 := (((S v.1).pathFlow q).toDistN hq0 hq1).le_one v.2
  have hg0 (S : ℕ → Continuation 0) : 0 ≤ g S := (D.tableFlow S).outP_nonneg hq0 hq1 v.2
  have hg1 (S : ℕ → Continuation 0) : g S ≤ 1 := ((D.tableFlow S).toDistN hq0 hq1).le_one v.2
  have hfg (S : ℕ → Continuation 0) : a * f S ≤ g S := by
    change a * f S ≤ (D.tableFlow S).outP v.2
    rw [D.tableFlow_output_eq]
    exact weightedOutput_le D.prob_hasSum.summable D.prob_nonneg
      (fun u => ((S u).pathFlow q).outP_nonneg hq0 hq1 v.2)
      (fun u => (((S u).pathFlow q).toDistN hq0 hq1).le_one v.2) v.1
  have hm : AEMeasurable (fun S => bregman (f S) (g S)) μ := by
    simp_rw [bregman_eq_log]
    exact ((hf.aemeasurable.mul (hf.aemeasurable.div hg.aemeasurable).log).sub hf.aemeasurable).add
      hg.aemeasurable
  have hb : Integrable (fun S => bregman (f S) (g S)) μ := by
    refine (integrable_const (-Real.log a + 1)).mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun S => by
      obtain ⟨hb0, hb1⟩ := bregman_le_log_weight (hf0 S) (hf1 S) (hg0 S) (hg1 S) ha ha1 (hfg S)
      simpa only [Real.norm_of_nonneg hb0] using hb1)
  refine ⟨hb.const_mul a, ?_⟩
  have h := bregman_integral_le hf hg hb (Eventually.of_forall (fun S => by
    refine ⟨hf0 S, hg0 S, fun hzero => ?_⟩
    have hin := (hfg S).trans_eq hzero
    exact le_antisymm (nonpos_of_mul_nonpos_right hin ha) (hf0 S)))
  rw [show (∫ S, f S ∂μ) = D.condOut v.1 v.2 from D.randomScheduleTableLaw_row_output hq0 hq1 v.1 v.2,
    show (∫ S, g S ∂μ) = D.outP v.2 from D.randomScheduleTableLaw_output hq0 hq1 v.2] at h
  change a * _ ≤ ∫ S, a * bregman (f S) (g S) ∂μ
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h ha.le

/-- The independent random table has expected mutual information at least
that of the strategy, and its information is integrable. -/
theorem randomScheduleTableLaw_information_ge (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) :
    Integrable (fun S => (D.tableFlow S).mutualInfo) (D.randomScheduleTableLaw hq0 hq1) ∧
      D.mutualInfo ≤ ∫ S, (D.tableFlow S).mutualInfo ∂D.randomScheduleTableLaw hq0 hq1 := by
  let μ := D.randomScheduleTableLaw hq0 hq1
  let f := D.tableInformationTerm
  let bound (S : ℕ → Continuation 0) := Real.log 2 * (D.tableFlow S).mean
  have hMean := D.randomScheduleTableLaw_finiteMean hq0 hq1
  have hBound : Integrable bound μ := hMean.1.const_mul _
  have hf0 (v : ℕ × ℕ) (S : ℕ → Continuation 0) : 0 ≤ f v S :=
    D.tableInformationTerm_nonneg hq0 hq1 v S
  have hint (v : ℕ × ℕ) : Integrable (f v) μ := (D.integral_tableInformationTerm_ge hq0 hq1 v).1
  have hsum : ∀ᵐ S ∂μ, HasSum (fun v => f v S) (D.tableFlow S).mutualInfo :=
    hMean.2.1.mono (fun S hS => D.hasSum_tableInformationTerm hq0 hq1 S hS)
  have hlim : ∀ᵐ S ∂μ, (D.tableFlow S).mutualInfo ≤ bound S := by
    filter_upwards [hMean.2.1] with S hS
    have hcond : 0 ≤ (D.tableFlow S).condEnt := by
      unfold DAGFlow.condEnt
      exact tsum_nonneg (fun t => Finset.sum_nonneg (fun i hi =>
        mul_nonneg ((D.tableFlow S).nonneg i t)
          (negMulLog_nonneg (edgeWeight_pos hq0 hq1 (Finset.mem_range.mp hi)).le
            (edgeWeight_lt_one hq0 hq1 (Finset.mem_range.mp hi)).le)))
    exact (sub_le_self _ hcond).trans (((D.tableFlow S).toDistN hq0 hq1).entropy_le_log2_mul_mean hS)
  have hEq : (fun S => (D.tableFlow S).mutualInfo) =ᵐ[μ] fun S => ∑' v, f v S :=
    hsum.mono (fun _ hS => hS.tsum_eq.symm)
  have hAEM : AEMeasurable (fun S => (D.tableFlow S).mutualInfo) μ :=
    (AEMeasurable.tsum (fun v => (hint v).aemeasurable)).congr hEq.symm
  have hMI : Integrable (fun S => (D.tableFlow S).mutualInfo) μ := by
    refine hBound.mono' hAEM.aestronglyMeasurable ?_
    filter_upwards [hsum, hlim] with S hS hLe
    rw [← hS.tsum_eq, Real.norm_of_nonneg (tsum_nonneg (fun v => hf0 v S)), hS.tsum_eq]
    exact hLe
  have hs : Summable (fun v => ∫ S, f v S ∂μ) := by
    apply summable_of_sum_le (c := ∫ S, bound S ∂μ)
      (fun v => integral_nonneg (hf0 v))
    intro k
    rw [← integral_finsetSum k (fun v _ => hint v)]
    apply integral_mono_ae (integrable_finsetSum k (fun v _ => hint v)) hBound
    filter_upwards [hsum, hlim] with S hS hLe
    exact ((hS.summable.sum_le_tsum k (fun v _ => hf0 v S)).trans_eq hS.tsum_eq).trans hLe
  have hNorm (v : ℕ × ℕ) : (∫ S, ‖f v S‖ ∂μ) = ∫ S, f v S ∂μ :=
    integral_congr_ae (Eventually.of_forall (fun S => Real.norm_of_nonneg (hf0 v S)))
  have hSumNorm : Summable (fun v => ∫ S, ‖f v S‖ ∂μ) := by simpa only [hNorm] using hs
  refine ⟨hMI, ?_⟩
  rw [integral_congr_ae hEq, ← integral_tsum_of_summable_integral_norm hint hSumNorm]
  have hD := (D.hasSum_weightedBregman hq0 hq1).1
  rw [← hD.tsum_eq]
  exact hD.summable.tsum_le_tsum (fun v => (D.integral_tableInformationTerm_ge hq0 hq1 v).2) hs

/-- Proposition 1(2). A discrete strategy admits a deterministic countable
schedule table preserving nonnegativity of the linear rate objective. -/
theorem exists_countable_schedule_table (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1)
    (γ : ℝ) (hγ : 0 ≤ D.mutualInfo - γ * D.meanT) :
    ∃ M : DiscreteScheduleMix q,
      0 ≤ M.flow.mutualInfo - γ * M.flow.mean ∧
      (∀ m, D.SupportLe m → M.SupportLe m) ∧ D.maxAtom ≤ M.maxAtom := by
  classical
  let μ := D.randomScheduleTableLaw hq0 hq1
  let J (S : ℕ → Continuation 0) := (D.tableFlow S).mutualInfo - γ * (D.tableFlow S).mean
  have hMean := D.randomScheduleTableLaw_finiteMean hq0 hq1
  have hInfo := D.randomScheduleTableLaw_information_ge hq0 hq1
  have hJ : Integrable J μ := hInfo.1.sub (hMean.1.const_mul γ)
  have hInt : 0 ≤ ∫ S, J S ∂μ := by
    unfold J
    rw [integral_sub hInfo.1 (hMean.1.const_mul γ), integral_const_mul, hMean.2.2]
    linarith [hInfo.2]
  have hex : ∃ S : ℕ → Continuation 0, (D.tableFlow S).FiniteMean ∧ 0 ≤ J S := by
    by_contra! h
    have hstrict : ∀ᵐ S ∂μ, 0 < -J S := hMean.2.1.mono (fun S hS => neg_pos.mpr (h S hS))
    have hSupport : μ (Function.support (fun S => -J S)) = 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_congr (hstrict.mono (fun S hS => by
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact hS.ne'))
    have hPos := (integral_pos_iff_support_of_nonneg_ae (hstrict.mono (fun _ hS => hS.le)) hJ.neg).2
      (by simpa only [hSupport] using (zero_lt_one : (0 : ENNReal) < 1))
    rw [integral_neg] at hPos
    linarith
  obtain ⟨S, hS, hJ0⟩ := hex
  exact ⟨DiscreteScheduleMix.ofCountableTable D S hS, hJ0,
    fun _ => DiscreteScheduleMix.ofCountableTable_supportLe D S hS,
    DiscreteScheduleMix.ofCountableTable_maxAtom_ge D S hS⟩

end DiscreteStrategy

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DiscreteStrategy.randomScheduleTableLaw_information_ge,
      ``DiscreteStrategy.exists_countable_schedule_table] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
