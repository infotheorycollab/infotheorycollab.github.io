import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredDualPotentials
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredCrossingPenalty
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredNonCrossingUniqueness

/-! Strictly feasible censored outputs have a noncrossing optimum with a uniform crossing penalty. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace CensoredFlow

variable {q : ℝ} {n : ℕ}

private def edgeOfNat (i j : ℕ) (hij : i < j) (hj : j ≤ n + 1) : Edge n :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hij⟩

private theorem outP_le_rho (F : CensoredFlow q n) (hq0 : 0 < q) (hq1 : q < 1)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) : F.outP j ≤ F.rho j := by
  unfold CensoredFlow.outP
  rw [← F.in_sum j hj (by omega)]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hij := Finset.mem_range.mp hi
  have hw : censoredWeight q n i j ≤ 1 := by
    simpa [censoredWeight, censoredGrid, hij.le.trans hjn, hjn, edgeWeight] using
      (edgeWeight_lt_one hq0 hq1 hij).le
  exact mul_le_of_le_one_right (F.nonneg i j) hw

private theorem outP_pos (F : CensoredFlow q n) (hq0 : 0 < q) (hq1 : q < 1)
    (hF : ∀ i j, i < j → j ≤ n + 1 → 0 < F.pi i j) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    0 < F.outP j := by
  unfold CensoredFlow.outP
  have hwt (i : ℕ) (hij : i < j) : 0 < censoredWeight q n i j := by
    simpa [censoredWeight, censoredGrid, hij.le.trans hjn, hjn, edgeWeight] using edgeWeight_pos hq0 hq1 hij
  have hp : 0 < F.pi 0 j * censoredWeight q n 0 j := mul_pos (hF 0 j (by omega) (by omega)) (hwt 0 (by omega))
  exact hp.trans_le (Finset.single_le_sum (fun i hi => mul_nonneg (F.nonneg i j)
    (hwt i (Finset.mem_range.mp hi)).le) (Finset.mem_range.mpr hj))

/-- The strictly feasible censored program has a noncrossing optimum.
For any competing flow each positive crossing contributes the cutoff's
positive geometric penalty times its smaller edge mass to the cost gap. -/
theorem exists_noncrossing_optimum_of_positive (hq0 : 0 < q) (hq1 : q < 1)
    (F : CensoredFlow q n) (hF : ∀ i j, i < j → j ≤ n + 1 → 0 < F.pi i j) :
    ∃ G : CensoredFlow q n,
      (∀ j, 1 ≤ j → j ≤ n + 1 → G.outP j = F.outP j) ∧ G.NonCrossing ∧
      ∀ H : CensoredFlow q n, (∀ j, 1 ≤ j → j ≤ n + 1 → H.outP j = F.outP j) →
        G.condEnt ≤ H.condEnt ∧
        ∀ i h j k, i < h → h < j → j < k → k ≤ n + 1 →
          min (H.pi i k) (H.pi h j) * crossingPenalty
            (censoredGrid q n i) (censoredGrid q n h) (censoredGrid q n j) (censoredGrid q n k) ≤
              H.condEnt - G.condEnt := by
  obtain ⟨G, y, hout, hs, ht, hgap⟩ := F.exists_optimal_with_dual hF
  obtain ⟨V, z, _, hVz⟩ := exists_bellman_form_of_dual y
  have hForm (i j : ℕ) (hij : i < j) (hj : j ≤ n + 1) :
      CensoredFlow.edgeSlack q n y (edgeOfNat i j hij hj) = censoredBellmanSlack q n V z i j :=
    hVz (edgeOfNat i j hij hj)
  have hs' (i j : ℕ) (hij : i < j) (hj : j ≤ n + 1) : 0 ≤ censoredBellmanSlack q n V z i j := by
    rw [← hForm i j hij hj]
    exact hs _
  have ht' (i j : ℕ) (hij : i < j) (hj : j ≤ n + 1) (hpos : 0 < G.pi i j) :
      censoredBellmanSlack q n V z i j = 0 := by
    rw [← hForm i j hij hj]
    exact ht _ hpos
  have hOut (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ∃ l, i < l ∧ l ≤ n + 1 ∧ censoredBellmanSlack q n V z i l = 0 := by
    have hp := F.outP_pos hq0 hq1 hF hi hin
    rw [← hout i hi (by omega)] at hp
    have hr := hp.trans_le (G.outP_le_rho hq0 hq1 hi hin)
    rw [← G.out_sum i hin] at hr
    have hex : ∃ l ∈ Finset.Icc (i + 1) (n + 1), 0 < G.pi i l := by
      by_contra! hn
      exact (not_lt_of_ge (Finset.sum_nonpos hn)) hr
    obtain ⟨l, hl, hlpos⟩ := hex
    have hll := Finset.mem_Icc.mp hl
    exact ⟨l, hll.1, hll.2, ht' i l hll.1 hll.2 hlpos⟩
  refine ⟨G, hout, ?_, ?_⟩
  · intro i h j k hih hhj hjk hk
    by_contra! hcross
    have h1 : 0 < G.pi i k := lt_of_le_of_ne (G.nonneg i k) (Ne.symm hcross.1)
    have h2 : 0 < G.pi h j := lt_of_le_of_ne (G.nonneg h j) (Ne.symm hcross.2)
    have hPenalty := censored_crossing_penalty hq0 hq1 V z hs' hOut hih hhj hjk hk
    rw [ht' i k (by omega) hk h1, ht' h j hhj (by omega) h2, max_self] at hPenalty
    have hk0 : 0 ≤ censoredGrid q n k := by unfold censoredGrid; split_ifs <;> first | exact (xGrid_pos hq1 _).le | exact le_rfl
    have hpos := crossingPenalty_pos hk0 (censoredGrid_strictAnti hq0 hq1 hjk hk)
      (censoredGrid_strictAnti hq0 hq1 hhj (by omega)) (censoredGrid_strictAnti hq0 hq1 hih (by omega))
    exact (not_lt_of_ge hPenalty) hpos
  · intro H hH
    have hHnonneg (e : Edge n) : 0 ≤ H.coordinates e := H.nonneg _ _
    have hsum0 : 0 ≤ ∑ e, H.coordinates e * CensoredFlow.edgeSlack q n y e :=
      Finset.sum_nonneg (fun e _ => mul_nonneg (hHnonneg e) (hs e))
    refine ⟨sub_nonneg.mp (hgap H hH ▸ hsum0), ?_⟩
    intro i h j k hih hhj hjk hk
    let e₁ : Edge n := edgeOfNat i k (by omega) hk
    let e₂ : Edge n := edgeOfNat h j hhj (by omega)
    have h1 : CensoredFlow.edgeSlack q n y e₁ = censoredBellmanSlack q n V z i k := hForm i k (by omega) hk
    have h2 : CensoredFlow.edgeSlack q n y e₂ = censoredBellmanSlack q n V z h j := hForm h j hhj (by omega)
    have hPenalty := censored_crossing_penalty hq0 hq1 V z hs' hOut hih hhj hjk hk
    rw [← h1, ← h2] at hPenalty
    have hmin0 : 0 ≤ min (H.pi i k) (H.pi h j) := le_min (H.nonneg _ _) (H.nonneg _ _)
    rw [hgap H hH]
    rcases le_total (CensoredFlow.edgeSlack q n y e₁) (CensoredFlow.edgeSlack q n y e₂) with hle | hle
    · rw [max_eq_right hle] at hPenalty
      have ht := (mul_le_mul_of_nonneg_left hPenalty hmin0).trans
        (mul_le_mul_of_nonneg_right (min_le_right (H.pi i k) (H.pi h j)) (hs e₂))
      exact ht.trans (Finset.single_le_sum (fun e _ => mul_nonneg (hHnonneg e) (hs e)) (Finset.mem_univ e₂))
    · rw [max_eq_left hle] at hPenalty
      have ht := (mul_le_mul_of_nonneg_left hPenalty hmin0).trans
        (mul_le_mul_of_nonneg_right (min_le_left (H.pi i k) (H.pi h j)) (hs e₁))
      exact ht.trans (Finset.single_le_sum (fun e _ => mul_nonneg (hHnonneg e) (hs e)) (Finset.mem_univ e₁))

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``CensoredFlow.exists_noncrossing_optimum_of_positive
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "CensoredFlow.exists_noncrossing_optimum_of_positive depends on disallowed axioms: {extra}"
