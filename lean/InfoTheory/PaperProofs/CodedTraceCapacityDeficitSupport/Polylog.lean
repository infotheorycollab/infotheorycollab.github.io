import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.MaskLaw
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Qualitative

/-! Derive the printed 5/2 lower bound from the formal single-trace
indistinguishability result. The intermediary power estimate is stronger
than needed for this particular consequence. -/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Filter Topology

variable (q : ℝ) (hq : 0 < q) (hq' : q < 1)
include hq hq'

theorem mask_minimum_eq (n : ℕ) :
    OAI.TraceReconstruction.minTraceTV n q = minSingleTV q hq.le hq'.le n := by
  let W := deletionDMC q hq.le hq'.le n
  have he (u v : Fin n → Bool) : OAI.TraceReconstruction.traceTV q u v =
      tvDistance (dmcRow W u) (dmcRow W v) := by
    change TraceReconstructionWorstCaseBridge.traceTV q u v = _
    unfold TraceReconstructionWorstCaseBridge.traceTV tvDistance
    rw [← Finset.sum_coe_sort (TraceReconstructionWorstCaseBridge.traceSpace n)]
    congr 1
    rw [← (TraceReconstructionWorstCaseBridge.traceEquiv n).sum_comp]
    apply Finset.sum_congr rfl
    intro z _
    change |OAI.TraceReconstruction.traceMass q u (List.ofFn z.2) -
      OAI.TraceReconstruction.traceMass q v (List.ofFn z.2)| = _
    rw [mask_trace_eq, mask_trace_eq]
    rfl
  unfold OAI.TraceReconstruction.minTraceTV minSingleTV
  simp_rw [he]
  rfl

theorem smallSingleTV_checked : SmallSingleTV q hq.le hq'.le := by
  intro K hK
  simp_rw [← mask_minimum_eq q hq hq']
  exact OAI.TraceReconstruction.superpolynomial_one_trace q ⟨hq,hq'⟩ K hK

/-- For all sufficiently small gaps, even every integer budget below the
explicit 5/2 threshold has a strict capacity gap at the selected length. -/
theorem polylog_threshold :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : ℕ,
      (T:ℝ) ≤ (Real.log (1/ε))^((5:ℝ)/2) / (Real.log (Real.log (1/ε)))^7 →
      (∀ S, Feasible q hq.le hq'.le ε S → T < S) ∧
      (traceDMC q hq.le hq'.le T (hardLength ε)).capacity / hardLength ε < 1 - ε := by
  have ht : Tendsto (fun ε : ℝ => Real.log (1/ε)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [ht.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    qualitative_exclusion q hq.le hq'.le (smallSingleTV_checked q hq hq')
      (by norm_num : (0:ℝ) < 5/2) (by norm_num : (0:ℝ) < 1)]
    with ε hL hlog hex
  intro T h
  apply hex T
  rw [one_mul]
  have hle : Real.log (1/ε) ≤ log2 (1/ε) := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    exact mul_le_of_le_one_right hL.le (by linarith [Real.log_two_lt_d9])
  exact h.trans ((div_le_self (by positivity) (one_le_pow₀ hlog)).trans
    (Real.rpow_le_rpow hL.le hle (by norm_num)))

/-- A big-Omega lower bound with explicit constant one, simultaneously
for every budget meeting the rate and vanishing-error requirements. -/
theorem polylog_lower :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : ℕ, Feasible q hq.le hq'.le ε T →
      (Real.log (1/ε))^((5:ℝ)/2) / (Real.log (Real.log (1/ε)))^7 < (T:ℝ) := by
  filter_upwards [polylog_threshold q hq hq'] with ε h
  intro T hf
  exact lt_of_not_ge fun ht => lt_irrefl _ ((h T ht).1 T hf)

theorem polylog_exponential :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : ℕ,
      (T:ℝ) ≤ (Real.log (1/ε))^((5:ℝ)/2) / (Real.log (Real.log (1/ε)))^7 →
      ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ, hardLength ε ≤ n → ∀ (M : Type) [Fintype M] [Nonempty M]
        (e : M ↪ (Fin n → Bool)) (D : DMC (Fin T → Trace n) M),
        1 - ε ≤ log2 (Fintype.card M) / n →
        1 - decoderError (traceDMC q hq.le hq'.le T n) e D ≤
          (2:ℝ) ^ ((hardLength ε:ℝ) - E * n) := by
  filter_upwards [polylog_threshold q hq hq', hardLength_tendsto.eventually_gt_atTop 0]
    with ε h hm
  exact fun T ht => trace_strong_converse q hq.le hq'.le T hm (h T ht).2

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``mask_minimum_eq, ``smallSingleTV_checked, ``polylog_threshold,
      ``polylog_lower, ``polylog_exponential] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
