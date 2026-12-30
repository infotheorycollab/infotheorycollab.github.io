import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BellmanFlow

/-! Realization of a continuation from zero as a deterministic flow. This
allows the variational inequality to test each individual continuation. -/

noncomputable section

open scoped BigOperators Topology
open Filter Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

/-- The deterministic unit flow for an infinite attempt schedule. -/
def pathFlow (q : ℝ) (C : Continuation 0) : DAGFlow q where
  pi i j := if ∃ k, C.s k = i ∧ C.s (k + 1) = j then 1 else 0
  rho i := if ∃ k, C.s k = i then 1 else 0
  nonneg := by intro i j; split_ifs <;> norm_num
  upper := by
    intro i j hji
    refine ite_eq_right ?_
    rintro ⟨k, rfl, rfl⟩
    exact (not_lt_of_ge hji) (C.strictMono (Nat.lt_succ_self k))
  rho_zero := ite_eq_left ⟨0, C.start_eq⟩
  out_sum := by
    intro i
    split_ifs with hi
    · obtain ⟨k, rfl⟩ := hi
      have hrow (j : ℕ) :
          (if ∃ l, C.s l = C.s k ∧ C.s (l + 1) = j then (1 : ℝ) else 0) =
            if j = C.s (k + 1) then 1 else 0 := by
        apply if_congr ?_ rfl rfl
        constructor
        · rintro ⟨l, hl, rfl⟩
          rw [C.strictMono.injective hl]
        · intro h
          exact ⟨k, rfl, h.symm⟩
      simp_rw [hrow]
      exact hasSum_ite_eq _ _
    · have hrow (j : ℕ) : ¬∃ k, C.s k = i ∧ C.s (k + 1) = j :=
        fun ⟨k, hk, _⟩ => hi ⟨k, hk⟩
      simp_rw [ite_eq_right (hrow _)]
      exact hasSum_zero
  in_sum := by
    intro j hj
    split_ifs with hv
    · obtain ⟨k, rfl⟩ := hv
      cases k with
      | zero => simp [C.start_eq] at hj
      | succ k =>
          have hcol (i : ℕ) :
              (if ∃ l : ℕ, C.s l = i ∧ C.s (l + 1) = C.s (k + 1) then (1 : ℝ) else 0) =
                if i = C.s k then 1 else 0 := by
            apply if_congr ?_ rfl rfl
            constructor
            · rintro ⟨l, rfl, hl⟩
              have : l = k := by have := C.strictMono.injective hl; omega
              rw [this]
            · intro h
              exact ⟨k, h.symm, rfl⟩
          simp_rw [hcol]
          simp [Finset.mem_range.mpr (C.strictMono (Nat.lt_succ_self k))]
    · apply Finset.sum_eq_zero
      intro i _
      exact ite_eq_right (fun ⟨k, _, hk⟩ => hv ⟨k + 1, hk⟩)

private lemma pathFlow_column (q : ℝ) (C : Continuation 0) (k : ℕ)
    (A : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range (C.s (k + 1)), (C.pathFlow q).pi i (C.s (k + 1)) * A i (C.s (k + 1))) =
      A (C.s k) (C.s (k + 1)) := by
  rw [Finset.sum_eq_single (C.s k)]
  · rw [show (C.pathFlow q).pi (C.s k) (C.s (k + 1)) = 1 from ite_eq_left ⟨k, rfl, rfl⟩,
      one_mul]
  · intro i _ hi
    have hpi : (C.pathFlow q).pi i (C.s (k + 1)) = 0 := by
      apply ite_eq_right
      rintro ⟨l, hl, he⟩
      have hlk : l = k := by have := C.strictMono.injective he; omega
      exact hi (hlk ▸ hl).symm
    rw [hpi, zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_range.mpr (C.strictMono (Nat.lt_succ_self k))))

private lemma pathFlow_column_zero (q : ℝ) (C : Continuation 0) {j : ℕ}
    (hj : j ∉ Set.range (fun k => C.s (k + 1))) (A : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range j, (C.pathFlow q).pi i j * A i j) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [show (C.pathFlow q).pi i j = 0 from ite_eq_right (fun ⟨k, _, hk⟩ => hj ⟨k, hk⟩),
    zero_mul]

private lemma pathFlow_series (q : ℝ) (C : Continuation 0) (A : ℕ → ℕ → ℝ) (v : ℝ) :
    HasSum (fun j => ∑ i ∈ Finset.range j, (C.pathFlow q).pi i j * A i j) v ↔
      HasSum (fun k => A (C.s k) (C.s (k + 1))) v := by
  have hinj : Function.Injective (fun k => C.s (k + 1)) :=
    fun _ _ h => by have := C.strictMono.injective h; omega
  have heq := hinj.hasSum_iff (a := v) (fun j hj => C.pathFlow_column_zero q hj A)
  simpa only [Function.comp_def, C.pathFlow_column q] using heq.symm

lemma pathFlow_finiteMean (q : ℝ) (C : Continuation 0) (hC : C.FiniteMean q) :
    (C.pathFlow q).FiniteMean := by
  have h := (C.pathFlow_series q (fun i j => (j : ℝ) * edgeWeight q i j) _).2 hC.hasSum
  unfold DAGFlow.FiniteMean DAGFlow.outP
  simp_rw [Finset.mul_sum]
  convert h.summable using 1
  ext j
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma pathFlow_sum_slack (q : ℝ) (C : Continuation 0) (V z : ℕ → ℝ) (v : ℝ) :
    HasSum (fun j => ∑ i ∈ Finset.range j, (C.pathFlow q).pi i j * edgeSlack q V z i j) v ↔
      HasSum (fun k => edgeSlack q V z (C.s k) (C.s (k + 1))) v :=
  C.pathFlow_series q (edgeSlack q V z) v

lemma pathFlow_mutualInfo (q : ℝ) (C : Continuation 0) :
    (C.pathFlow q).mutualInfo = 0 := by
  have hcol (j : ℕ) :
      ∑ i ∈ Finset.range j, (C.pathFlow q).pi i j * negMulLog (edgeWeight q i j) =
        negMulLog ((C.pathFlow q).outP j) := by
    by_cases h : j ∈ Set.range (fun k => C.s (k + 1))
    · obtain ⟨k, rfl⟩ := h
      rw [C.pathFlow_column q k (fun i j => negMulLog (edgeWeight q i j)),
        DAGFlow.outP, C.pathFlow_column q k (edgeWeight q)]
    · rw [C.pathFlow_column_zero q h (fun i j => negMulLog (edgeWeight q i j)),
        DAGFlow.outP, C.pathFlow_column_zero q h (edgeWeight q), negMulLog_zero]
  unfold DAGFlow.mutualInfo DAGFlow.condEnt DAGFlow.margEnt
  simp_rw [hcol]
  exact sub_self _

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity
