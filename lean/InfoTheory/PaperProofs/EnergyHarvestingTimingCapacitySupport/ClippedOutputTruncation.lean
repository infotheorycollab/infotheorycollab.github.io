import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedCensorEntropyLimit
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedGeometricContinuation

/-! Timing mutual information is the limit of the information in its finite
capped outputs. The auxiliary space stays measurable throughout. -/

noncomputable section

open scoped Topology
open Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

theorem causalWaitMass_capped_prefix {q : ℝ} (wait : ℕ → ℕ) {N t : ℕ} (ht : t ≤ N) :
    causalWaitMass q (fun g => min (wait g) (N + 1)) t = causalWaitMass q wait t := by
  unfold causalWaitMass
  apply tsum_congr
  intro g
  have heq : min (wait g) (N + 1) = t ↔ wait g = t := by omega
  exact if_congr heq rfl rfl

theorem causalWaitMass_capped_sink {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (wait : ℕ → ℕ) (d : DistN) (hd : d.p = causalWaitMass q wait) (N : ℕ) :
    causalWaitMass q (fun g => min (wait g) (N + 1)) (N + 1) = d.surv N := by
  change causalWaitMass q ((fun j => min j (N + 1)) ∘ wait) (N + 1) = _
  rw [causalWaitMass_map hq0 hq1, DistN.surv, hd]
  exact tsum_congr (fun j => if_congr (show min j (N + 1) = N + 1 ↔ N < j by omega) rfl rfl)

theorem waitTableOutput_capped_sink {q : ℝ} {α : Type*} [MeasurableSpace α]
    (hq0 : 0 < q) (hq1 : q < 1) (μ : ProbabilityMeasure α) (wait : α → ℕ → ℕ)
    (hw : ∀ g, Measurable (fun a => wait a g)) (d : DistN) (hd : d.p = waitTableOutput μ wait q) (N : ℕ) :
    waitTableOutput μ (fun a g => min (wait a g) (N + 1)) q (N + 1) = d.surv N := by
  let v : α → ℕ → ℕ := fun a g => min (wait a g) (N + 1)
  let p := waitTableOutput μ v q
  have hv (g : ℕ) : Measurable (fun a => v a g) :=
    (measurable_of_countable (fun t : ℕ => min t (N + 1))).comp (hw g)
  have hs := waitTableOutput_hasSum μ v hv hq0 hq1
  have hSupp (t : ℕ) (ht : t ∉ Finset.range (N + 2)) : p t = 0 := by
    have ht' := Finset.mem_range.not.mp ht
    have h (a : α) (g : ℕ) : v a g ≠ t := by
      have := min_le_right (wait a g) (N + 1)
      change min (wait a g) (N + 1) ≠ t
      omega
    simp [p, waitTableOutput, causalWaitMass, h]
  have htotal := (hasSum_sum_of_ne_finset_zero hSupp).unique hs
  rw [Finset.sum_range_succ] at htotal
  have hp (t : ℕ) (ht : t ≤ N) : p t = d.p t := by
    rw [hd]
    exact integral_congr_ae (Eventually.of_forall (fun a => causalWaitMass_capped_prefix (wait a) ht))
  have hPrefix : (∑ j ∈ Finset.range (N + 1), p j) = ∑ j ∈ Finset.range (N + 1), d.p j :=
    Finset.sum_congr rfl (fun j hj => hp j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  change p (N + 1) = d.surv N
  rw [d.surv_eq_one_sub_sum, ← hPrefix]
  linarith

/-- A measurable timing encoder's mutual information is the limit of the
finite timing outputs obtained by clipping each output at the last slot. -/
theorem capped_waitTable_information_tendsto {q : ℝ} {α : Type*} [MeasurableSpace α]
    (hq0 : 0 < q) (hq1 : q < 1) (μ : ProbabilityMeasure α) (wait : α → ℕ → ℕ)
    (hw : ∀ g, Measurable (fun a => wait a g)) (d : DistN) (hd : d.p = waitTableOutput μ wait q)
    (hmean : d.FiniteMean) (rows : α → DistN) (hrows : ∀ a, (rows a).p = causalWaitMass q (wait a))
    (hRowMean : ∀ᵐ a ∂(μ : Measure α), (rows a).FiniteMean)
    (hEnt : Integrable (fun a => (rows a).entropy) (μ : Measure α)) :
    Tendsto (fun N : ℕ =>
      (∑ j ∈ Finset.range (N + 2), negMulLog (waitTableOutput μ (fun a g => min (wait a g) (N + 1)) q j)) -
        ∫ a, ∑ j ∈ Finset.range (N + 2), negMulLog (causalWaitMass q (fun g => min (wait a g) (N + 1)) j)
          ∂(μ : Measure α)) atTop
      (𝓝 (d.entropy - ∫ a, (rows a).entropy ∂(μ : Measure α))) := by
  have hrow (N : ℕ) (a : α) :
      (∑ j ∈ Finset.range (N + 2), negMulLog (causalWaitMass q (fun g => min (wait a g) (N + 1)) j)) =
        (rows a).collapsedEntropy N := by
    rw [Finset.sum_range_succ, causalWaitMass_capped_sink hq0 hq1 _ _ (hrows a), DistN.collapsedEntropy]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hrows a, causalWaitMass_capped_prefix _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have hOut (N : ℕ) :
      (∑ j ∈ Finset.range (N + 2), negMulLog (waitTableOutput μ (fun a g => min (wait a g) (N + 1)) q j)) =
        d.collapsedEntropy N := by
    rw [Finset.sum_range_succ, waitTableOutput_capped_sink hq0 hq1 μ wait hw d hd, DistN.collapsedEntropy]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hd]
    exact congrArg negMulLog (integral_congr_ae (Eventually.of_forall (fun a =>
      causalWaitMass_capped_prefix (wait a) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))))
  simp_rw [hrow, hOut]
  have hM (j : ℕ) : Measurable (fun a => (rows a).p j) := by
    simpa only [hrows] using measurable_waitTableMass wait hw j
  exact (d.collapsedEntropy_tendsto hmean).sub (DistN.integral_collapsedEntropy_tendsto rows hM hRowMean hEnt)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``causalWaitMass_capped_prefix, ``causalWaitMass_capped_sink,
      ``waitTableOutput_capped_sink, ``capped_waitTable_information_tendsto] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
