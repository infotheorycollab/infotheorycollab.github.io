import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedPrefixFlow
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedPrefixStats
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalEarliestFirst

/-! The expected entropy of a deterministic clipped prefix, under the Markov
schedule law, agrees with the finite conditional entropy of the flow. -/

noncomputable section

open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

variable {q : ℝ} {N : ℕ}

private theorem pathFlow_row (C : Continuation 0) (k j : ℕ) :
    (C.pathFlow q).pi (C.s k) j = if j = C.s (k + 1) then 1 else 0 := by
  unfold pathFlow
  apply if_congr ?_ rfl rfl
  constructor
  · rintro ⟨l, hl, rfl⟩
    rw [C.strictMono.injective hl]
  · rintro rfl
    exact ⟨k, rfl, rfl⟩

private theorem pathFlow_column (C : Continuation 0) (k i : ℕ) :
    (C.pathFlow q).pi i (C.s (k + 1)) = if i = C.s k then 1 else 0 := by
  unfold pathFlow
  apply if_congr ?_ rfl rfl
  constructor
  · rintro ⟨l, rfl, hl⟩
    have hk : l = k := by have := C.strictMono.injective hl; omega
    rw [hk]
  · rintro rfl
    exact ⟨k, rfl, rfl⟩

/-- For a schedule that visits the cutoff, censoring keeps the genuine incoming
terminal edge and every earlier edge. -/
theorem pathFlow_censor_pi_of_visits (C : Continuation 0) (hC : C ∈ visits (N + 1))
    (i j : ℕ) (hj : j ≤ N + 1) : ((C.pathFlow q).censor N).pi i j = (C.pathFlow q).pi i j := by
  by_cases hjN : j ≤ N
  · simp [DAGFlow.censor, hjN]
  have hj' : j = N + 1 := by omega
  subst j
  have hN : ¬N + 1 ≤ N := by omega
  by_cases hi : i ≤ N
  · simp only [DAGFlow.censor, hN, ↓reduceIte, true_and, hi]
    by_cases hVi : C ∈ visits i
    · obtain ⟨k, hk⟩ := hVi
      have hki := C.strictMono (Nat.lt_succ_self k)
      obtain ⟨l, hl⟩ := hC
      have hkl : k < l := C.strictMono.lt_iff_lt.mp (by omega : C.s k < C.s l)
      have hnext : C.s (k + 1) ≤ N + 1 := hl ▸ C.strictMono.monotone (by omega : k + 1 ≤ l)
      rw [← hk]
      simp_rw [C.pathFlow_row]
      have hrho : (C.pathFlow q).rho (C.s k) = 1 := by simp [pathFlow, show ∃ l, C.s l = C.s k from ⟨k, rfl⟩]
      rw [hrho]
      by_cases hs : C.s (k + 1) = N + 1
      · simp [hs]
      · have hmem : C.s (k + 1) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        simp [hmem, Ne.symm hs]
    · have hz (j : ℕ) : (C.pathFlow q).pi i j = 0 := by
        unfold pathFlow
        exact ite_eq_right (fun ⟨k, hk, _⟩ => hVi ⟨k, hk⟩)
      have hrho : (C.pathFlow q).rho i = 0 := by exact ite_eq_right hVi
      simp [hz, hrho]
  · rw [(C.pathFlow q).upper i (N + 1) (by omega)]
    simp [DAGFlow.censor, hN, hi]

private theorem pathFlow_entropy_column (C : Continuation 0) (j : ℕ) (A : ℕ → ℝ) :
    negMulLog (∑ i ∈ Finset.range j, (C.pathFlow q).pi i j * A i) =
      ∑ i ∈ Finset.range j, (C.pathFlow q).pi i j * negMulLog (A i) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [negMulLog_zero]
  by_cases hC : C ∈ visits j
  · obtain ⟨k, hk⟩ := hC
    cases k with
    | zero => rw [C.start_eq] at hk; omega
    | succ k =>
      subst j
      simp_rw [C.pathFlow_column]
      have hmem : C.s k ∈ Finset.range (C.s (k + 1)) :=
        Finset.mem_range.mpr (C.strictMono (Nat.lt_succ_self k))
      simp [hmem, ite_mul]
  · have hz (i : ℕ) : (C.pathFlow q).pi i j = 0 := by
      unfold pathFlow
      exact ite_eq_right (fun ⟨k, _, hk⟩ => hC ⟨k + 1, hk⟩)
    simp [hz, negMulLog_zero]

/-- Conditional entropy of a path prefix is the sum of its edge entropy costs. -/
theorem prefixEntropy_eq_columnSum (C : Continuation 0) (hq0 : 0 < q) (hq1 : q < 1)
    (hC : C ∈ visits (N + 1)) :
    (∑ j ∈ Finset.range (N + 1), negMulLog ((C.pathFlow q).outP j)) +
      negMulLog (((C.pathFlow q).toDistN hq0 hq1).surv N) =
        ∑ j ∈ Finset.Icc 1 (N + 1), ∑ i ∈ Finset.range j,
          (C.pathFlow q).pi i j * negMulLog (censoredWeight q N i j) := by
  let P := (C.pathFlow q).toDistN hq0 hq1
  let F := (C.pathFlow q).censor N
  change (∑ j ∈ Finset.range (N + 1), negMulLog (P.p j)) + negMulLog (P.surv N) = _
  rw [P.prefixEntropy_eq F (fun _ hj => (C.pathFlow q).censor_outP_eq hj)
    ((C.pathFlow q).censor_outP_sink hq0 hq1 N)]
  unfold CensoredFlow.margEnt
  apply Finset.sum_congr rfl
  intro j hj
  unfold CensoredFlow.outP
  have hpi (i : ℕ) : F.pi i j = (C.pathFlow q).pi i j := C.pathFlow_censor_pi_of_visits hC i j (Finset.mem_Icc.mp hj).2
  simp_rw [hpi]
  exact C.pathFlow_entropy_column j (fun i => censoredWeight q N i j)

end Continuation

namespace CensoredFlow

variable {q : ℝ} {N : ℕ}

/-- In the completed Markov law the terminal cutoff is visited almost surely. -/
theorem extend_markov_ae_visits (F : CensoredFlow q N) :
    ∀ᵐ C ∂F.extend.markovScheduleLaw, C ∈ Continuation.visits (N + 1) := by
  let μ := F.extend.markovScheduleLaw
  have h := (Continuation.flowOfMeasure q F.extend.markovScheduleLaw).in_sum (N + 1) (by omega)
  simp_rw [F.extend.markovScheduleLaw_flow] at h
  have hsum := (F.extend.censor N).in_sum (N + 1) (by omega) le_rfl
  simp_rw [F.extend_censor_pi] at hsum
  simp only [DAGFlow.censor, show ¬N + 1 ≤ N by omega, ↓reduceIte] at hsum
  have h' : ∑ i ∈ Finset.range (N + 1), F.extend.pi i (N + 1) =
      ∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (F.extend.markovScheduleLaw_flow i (N + 1)).symm.trans
      (F.extend_markovScheduleLaw_edges i (N + 1) le_rfl)
  rw [h', hsum] at h
  change 1 = (μ (Continuation.visits (N + 1))).toReal at h
  exact (mem_ae_iff_prob_eq_one (Continuation.measurableSet_visits _)).mpr
    ((ENNReal.toReal_eq_one_iff _).mp h.symm)

/-- The clipped-prefix conditional entropy averaged over the Markov law is the
conditional entropy in the finite concave program. -/
theorem extend_markov_prefixEntropy (F : CensoredFlow q N) (hq0 : 0 < q) (hq1 : q < 1) :
    (∫ C : Continuation 0, ((∑ j ∈ Finset.range (N + 1), negMulLog ((C.pathFlow q).outP j)) +
      negMulLog (((C.pathFlow q).toDistN hq0 hq1).surv N)) ∂F.extend.markovScheduleLaw) = F.condEnt := by
  let μ := F.extend.markovScheduleLaw
  calc
    _ = ∫ C : Continuation 0, ∑ j ∈ Finset.Icc 1 (N + 1), ∑ i ∈ Finset.range j,
          (C.pathFlow q).pi i j * negMulLog (censoredWeight q N i j) ∂μ :=
      integral_congr_ae (F.extend_markov_ae_visits.mono (fun C h => C.prefixEntropy_eq_columnSum hq0 hq1 h))
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => Continuation.integrable_pathFlow_column q μ
        (fun i j => negMulLog (censoredWeight q N i j)) j)]
      unfold CensoredFlow.condEnt
      apply Finset.sum_congr rfl
      intro j hj
      rw [Continuation.integral_pathFlow_column q μ (fun i j => negMulLog (censoredWeight q N i j)) j]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact F.extend_markovScheduleLaw_edges i j (Finset.mem_Icc.mp hj).2

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``Continuation.prefixEntropy_eq_columnSum, ``CensoredFlow.extend_markov_ae_visits,
      ``CensoredFlow.extend_markov_prefixEntropy] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
