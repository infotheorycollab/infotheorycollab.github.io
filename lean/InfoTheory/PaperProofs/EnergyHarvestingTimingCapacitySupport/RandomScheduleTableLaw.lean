import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalFlowRefinement
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCapacityFlow
import Mathlib.Probability.ProductMeasure
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.MeasurableCausalEntropy

/-! The random schedule table used in countable auxiliary derandomization. -/

noncomputable section

open Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private lemma affine_le_bregman {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < c)
    (hzero : v = 0 → u = 0) :
    Real.log c * u + (1 - c) * v ≤ bregman u v := by
  by_cases hv0 : v = 0
  · simp [hv0, hzero hv0, bregman]
  have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  by_cases hu0 : u = 0
  · simp [hu0, bregman]
    nlinarith [mul_nonneg hc.le hv]
  have hvc : 0 < v * c := mul_pos hv' hc
  have h := bregman_nonneg hu hvc
  rw [bregman, ite_eq_right hu0, Real.log_div hu0 hvc.ne', Real.log_mul hv0 hc.ne'] at h
  rw [bregman, ite_eq_right hu0, Real.log_div hu0 hv0]
  linarith

/-- The Bregman contribution of averaged masses is bounded above by the
average contribution whenever the two masses have compatible zero sets. -/
theorem bregman_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hb : Integrable (fun x => bregman (f x) (g x)) μ)
    (hfg : ∀ᵐ x ∂μ, 0 ≤ f x ∧ 0 ≤ g x ∧ (g x = 0 → f x = 0)) :
    bregman (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ∫ x, bregman (f x) (g x) ∂μ := by
  let p := ∫ x, f x ∂μ
  let q := ∫ x, g x ∂μ
  have hf0 : 0 ≤ᵐ[μ] f := hfg.mono (fun x hx => hx.1)
  have hg0 : 0 ≤ᵐ[μ] g := hfg.mono (fun x hx => hx.2.1)
  have hp0 : 0 ≤ p := integral_nonneg_of_ae hf0
  have hq0 : 0 ≤ q := integral_nonneg_of_ae hg0
  change bregman p q ≤ _
  by_cases hp : p = 0
  · have hfz := (integral_eq_zero_iff_of_nonneg_ae hf0 hf).mp hp
    have hEq : (fun x => bregman (f x) (g x)) =ᵐ[μ] g := by
      filter_upwards [hfz] with x hx
      change f x = 0 at hx
      simp [hx, bregman]
    rw [hp, integral_congr_ae hEq]
    simp [bregman, q]
  have hq : q ≠ 0 := by
    intro hq
    have hgz := (integral_eq_zero_iff_of_nonneg_ae hg0 hg).mp hq
    apply hp
    refine (integral_eq_zero_iff_of_nonneg_ae hf0 hf).mpr ?_
    filter_upwards [hfg, hgz] with x hx hy
    exact hx.2.2 hy
  let c := p / q
  have hc : 0 < c := div_pos (lt_of_le_of_ne hp0 (Ne.symm hp)) (lt_of_le_of_ne hq0 (Ne.symm hq))
  have hInt := (hf.const_mul (Real.log c)).add (hg.const_mul (1 - c))
  have hLe (x : α) (hx : 0 ≤ f x ∧ 0 ≤ g x ∧ (g x = 0 → f x = 0)) :
      Real.log c * f x + (1 - c) * g x ≤ bregman (f x) (g x) :=
    affine_le_bregman hx.1 hx.2.1 hc hx.2.2
  have h := integral_mono_ae hInt hb (hfg.mono hLe)
  have hLin : (∫ x, Real.log c * f x + (1 - c) * g x ∂μ) = Real.log c * p + (1 - c) * q := by
    rw [integral_add (hf.const_mul (Real.log c)) (hg.const_mul (1 - c)), integral_const_mul,
      integral_const_mul]
  have hExact : bregman p q = Real.log c * p + (1 - c) * q := by
    rw [bregman, ite_eq_right hp]
    have hpq : c * q = p := div_mul_cancel₀ _ hq
    change p * Real.log c - p + q = _
    linarith
  rw [hExact, ← hLin]
  exact h

namespace DiscreteStrategy

variable {q : ℝ}

private def tableRowFlow (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) (u : ℕ) : DAGFlow q :=
  efFlow hq0 hq1 (D.conditionalDist hq0 hq1 u) (D.conditionalDist_feasible hq0 hq1 u)

/-- The schedule law for one row, with the exact conditional output law of
that causal auxiliary value. -/
def tableRowLaw (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) (u : ℕ) :
    Measure (Continuation 0) :=
  (D.tableRowFlow hq0 hq1 u).markovScheduleLaw

instance tableRowLaw_probability (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) (u : ℕ) :
    IsProbabilityMeasure (D.tableRowLaw hq0 hq1 u) := by
  unfold tableRowLaw
  infer_instance

/-- Independent choice of a schedule for each auxiliary value. -/
def randomScheduleTableLaw (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) :
    Measure (ℕ → Continuation 0) :=
  Measure.infinitePi (D.tableRowLaw hq0 hq1)

instance randomScheduleTableLaw_probability (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) :
    IsProbabilityMeasure (D.randomScheduleTableLaw hq0 hq1) := by
  unfold randomScheduleTableLaw
  infer_instance

/-- The coordinate law of each row is the Markov realization for that row. -/
theorem randomScheduleTableLaw_map_row (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1)
    (u : ℕ) :
    (D.randomScheduleTableLaw hq0 hq1).map (fun S => S u) = D.tableRowLaw hq0 hq1 u :=
  Measure.infinitePi_map_eval (D.tableRowLaw hq0 hq1) u

/-- Row expectation recovers the original conditional mass at every time. -/
theorem randomScheduleTableLaw_row_output (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1)
    (u t : ℕ) :
    (∫ S : ℕ → Continuation 0, ((S u).pathFlow q).outP t ∂D.randomScheduleTableLaw hq0 hq1) =
      D.condOut u t := by
  let ν := D.randomScheduleTableLaw hq0 hq1
  let μ := D.tableRowLaw hq0 hq1 u
  let F := D.tableRowFlow hq0 hq1 u
  letI : IsProbabilityMeasure μ := D.tableRowLaw_probability hq0 hq1 u
  have hmap : ν.map (fun S => S u) = μ := D.randomScheduleTableLaw_map_row hq0 hq1 u
  have hf : Integrable (fun C : Continuation 0 => (C.pathFlow q).outP t) μ :=
    Continuation.integrable_pathFlow_column q μ (edgeWeight q) t
  have hfm : AEStronglyMeasurable (fun C : Continuation 0 => (C.pathFlow q).outP t)
      (ν.map (fun S => S u)) := hmap.symm ▸ hf.aestronglyMeasurable
  have hflow : (Continuation.flowOfMeasure q μ).outP t = F.outP t := by
    change (Continuation.flowOfMeasure q F.markovScheduleLaw).outP t = F.outP t
    unfold DAGFlow.outP
    exact Finset.sum_congr rfl (fun i _ => by rw [F.markovScheduleLaw_flow])
  calc
    _ = ∫ C : Continuation 0, (C.pathFlow q).outP t ∂ν.map (fun S => S u) :=
      (integral_map (measurable_pi_apply u).aemeasurable hfm).symm
    _ = (Continuation.flowOfMeasure q μ).outP t := by
      rw [hmap, Continuation.integral_pathFlow_outP]
    _ = F.outP t := hflow
    _ = _ := efFlow_outP hq0 hq1 _ _ t

/-- Flow of the mixture determined by a table of schedules and the original
auxiliary weights. -/
def tableFlow (D : DiscreteStrategy q) (S : ℕ → Continuation 0) : DAGFlow q :=
  DAGFlow.countableMix D.prob D.prob_hasSum D.prob_nonneg (fun u => (S u).pathFlow q)

theorem tableFlow_output_eq (D : DiscreteStrategy q) (S : ℕ → Continuation 0) (t : ℕ) :
    (D.tableFlow S).outP t = ∑' u, D.prob u * ((S u).pathFlow q).outP t :=
  DAGFlow.countableMix_column _ _ _ _ (edgeWeight q) t

theorem integrable_randomScheduleTableLaw_row_output (D : DiscreteStrategy q)
    (hq0 : 0 < q) (hq1 : q < 1) (u t : ℕ) :
    Integrable (fun S : ℕ → Continuation 0 => ((S u).pathFlow q).outP t)
      (D.randomScheduleTableLaw hq0 hq1) := by
  have hrow : Integrable (fun C : Continuation 0 => (C.pathFlow q).outP t) (D.tableRowLaw hq0 hq1 u) :=
    Continuation.integrable_pathFlow_column q _ (edgeWeight q) t
  rw [← D.randomScheduleTableLaw_map_row hq0 hq1 u] at hrow
  exact hrow.comp_aemeasurable (measurable_pi_apply u).aemeasurable

/-- Averaging the randomized table's output recovers the causal marginal. -/
theorem randomScheduleTableLaw_output (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1)
    (t : ℕ) :
    (∫ S : ℕ → Continuation 0, (D.tableFlow S).outP t ∂D.randomScheduleTableLaw hq0 hq1) = D.outP t := by
  let μ := D.randomScheduleTableLaw hq0 hq1
  let g (u : ℕ) (S : ℕ → Continuation 0) := D.prob u * ((S u).pathFlow q).outP t
  have hInt (u : ℕ) : Integrable (g u) μ :=
    (D.integrable_randomScheduleTableLaw_row_output hq0 hq1 u t).const_mul _
  have hEq (u : ℕ) : (∫ S, g u S ∂μ) = D.prob u * D.condOut u t := by
    unfold g
    rw [integral_const_mul]
    exact congrArg (D.prob u * ·) (D.randomScheduleTableLaw_row_output hq0 hq1 u t)
  have hNorm (u : ℕ) : (∫ S, ‖g u S‖ ∂μ) = D.prob u * D.condOut u t := by
    rw [← hEq]
    apply integral_congr_ae
    exact Eventually.of_forall (fun S => Real.norm_of_nonneg
      (mul_nonneg (D.prob_nonneg u) ((S u).pathFlow q |>.outP_nonneg hq0 hq1 t)))
  have hs : Summable (fun u => ∫ S, ‖g u S‖ ∂μ) := by
    simpa only [hNorm] using D.prob_mul_condOut_summable hq0 hq1 t
  simp_rw [tableFlow_output_eq]
  change (∫ S, ∑' u, g u S ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hInt hs]
  exact tsum_congr hEq

theorem integrable_randomScheduleTableLaw_output (D : DiscreteStrategy q)
    (hq0 : 0 < q) (hq1 : q < 1) (t : ℕ) :
    Integrable (fun S => (D.tableFlow S).outP t) (D.randomScheduleTableLaw hq0 hq1) := by
  have hm : AEMeasurable (fun S => (D.tableFlow S).outP t) (D.randomScheduleTableLaw hq0 hq1) := by
    simp_rw [D.tableFlow_output_eq]
    exact AEMeasurable.tsum (fun u => ((D.integrable_randomScheduleTableLaw_row_output hq0 hq1 u t).const_mul
      (D.prob u)).aemeasurable)
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall (fun S => by
    rw [Real.norm_of_nonneg ((D.tableFlow S).outP_nonneg hq0 hq1 t)]
    exact ((D.tableFlow S).toDistN hq0 hq1).le_one t)

/-- The random table almost surely induces a finite-mean mixture and its
expected mean equals the given causal mean. -/
theorem randomScheduleTableLaw_finiteMean (D : DiscreteStrategy q) (hq0 : 0 < q) (hq1 : q < 1) :
    Integrable (fun S => (D.tableFlow S).mean) (D.randomScheduleTableLaw hq0 hq1) ∧
      (∀ᵐ S : ℕ → Continuation 0 ∂D.randomScheduleTableLaw hq0 hq1, (D.tableFlow S).FiniteMean) ∧
      (∫ S : ℕ → Continuation 0, (D.tableFlow S).mean ∂D.randomScheduleTableLaw hq0 hq1) = D.meanT := by
  let μ := D.randomScheduleTableLaw hq0 hq1
  let m (t : ℕ) (S : ℕ → Continuation 0) := (t : ℝ) * (D.tableFlow S).outP t
  have hm0 (t : ℕ) (S : ℕ → Continuation 0) : 0 ≤ m t S :=
    mul_nonneg (Nat.cast_nonneg t) ((D.tableFlow S).outP_nonneg hq0 hq1 t)
  have hmInt (t : ℕ) : Integrable (m t) μ :=
    (D.integrable_randomScheduleTableLaw_output hq0 hq1 t).const_mul (t : ℝ)
  have heq (t : ℕ) : (∫ S, m t S ∂μ) = (t : ℝ) * D.outP t := by
    unfold m
    rw [integral_const_mul, D.randomScheduleTableLaw_output hq0 hq1]
  have hs : Summable (fun t => ∫ S, m t S ∂μ) := by
    simpa only [heq, DiscreteStrategy.outP] using D.finiteMean
  obtain ⟨hMean, hAE⟩ := integrable_and_ae_summable_of_nonneg hm0 hmInt hs
  refine ⟨hMean, hAE, ?_⟩
  have hNorm (t : ℕ) : (∫ S, ‖m t S‖ ∂μ) = ∫ S, m t S ∂μ :=
    integral_congr_ae (Eventually.of_forall (fun S => Real.norm_of_nonneg (hm0 t S)))
  have hSumNorm : Summable (fun t => ∫ S, ‖m t S‖ ∂μ) := by
    simpa only [hNorm] using hs
  change (∫ S, ∑' t, m t S ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hmInt hSumNorm]
  exact tsum_congr heq

end DiscreteStrategy

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``bregman_integral_le, ``DiscreteStrategy.randomScheduleTableLaw_finiteMean] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
