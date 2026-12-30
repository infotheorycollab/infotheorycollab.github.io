import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredFlowTransfer

/-! A noncrossing censored flow is determined by its prescribed output law. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace CensoredFlow

variable {q : ℝ} {n : ℕ}

/-- There is no pair of positive edges `(i,k)`, `(h,j)` with `i<h<j<k`. -/
def NonCrossing (F : CensoredFlow q n) : Prop :=
  ∀ i h j k, i < h → h < j → j < k → k ≤ n + 1 → F.pi i k = 0 ∨ F.pi h j = 0

private lemma weight_pos (hq0 : 0 < q) (hq1 : q < 1) {i j : ℕ} (hij : i < j) (hj : j ≤ n + 1) :
    0 < censoredWeight q n i j := by
  have hi : i ≤ n := by omega
  by_cases hjn : j ≤ n
  · simpa [censoredWeight, censoredGrid, hi, hjn, edgeWeight] using edgeWeight_pos hq0 hq1 hij
  · simpa [censoredWeight, censoredGrid, hi, hjn] using xGrid_pos hq1 i

private lemma row_sum (F : CensoredFlow q n) (i : ℕ) (hi : i ≤ n) :
    ∑ j ∈ Finset.range (n + 2), F.pi i j = F.rho i := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ n + 2)]
  have hzero : (∑ j ∈ Finset.range (i + 1), F.pi i j) = 0 :=
    Finset.sum_eq_zero (fun j hj => F.upper i j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hset : Finset.Ico (i + 1) (n + 2) = Finset.Icc (i + 1) (n + 1) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hzero, zero_add, hset, F.out_sum i hi]

private lemma edge_le_residual (F : CensoredFlow q n) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n + 1) :
    F.pi i j ≤ F.rho i - ∑ k ∈ Finset.range j, F.pi i k := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega : j + 1 ≤ n + 2)) (fun k _ _ => F.nonneg i k)
  rw [F.row_sum i hi, Finset.sum_range_succ] at h
  linarith

private lemma edge_eq_residual_of_later (F : CensoredFlow q n) (hF : F.NonCrossing)
    {i h j : ℕ} (hih : i < h) (hhj : h < j) (hj : j ≤ n + 1) (hpos : 0 < F.pi h j) :
    F.pi i j = F.rho i - ∑ k ∈ Finset.range j, F.pi i k := by
  have hs := F.row_sum i (by omega)
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ n + 2)] at hs
  have hz : (∑ k ∈ Finset.Ico (j + 1) (n + 2), F.pi i k) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk' := Finset.mem_Ico.mp hk
    exact (hF i h j k hih hhj (by omega) (by omega)).resolve_right hpos.ne'
  rw [hz, add_zero, Finset.sum_range_succ] at hs
  linarith

private lemma col_le_of_nonCrossing (hq0 : 0 < q) (hq1 : q < 1)
    (F G : CensoredFlow q n) (hF : F.NonCrossing) (hG : G.NonCrossing)
    {j : ℕ} (hj : j ≤ n + 1) (hout : F.outP j = G.outP j)
    (hprev : ∀ i k, k < j → F.pi i k = G.pi i k) {i : ℕ} (hij : i < j) :
    F.pi i j ≤ G.pi i j := by
  have hrho (h : ℕ) (hh : h < j) : F.rho h = G.rho h := by
    by_cases h0 : h = 0
    · subst h
      rw [F.rho_zero, G.rho_zero]
    · rw [← F.in_sum h (by omega) (by omega), ← G.in_sum h (by omega) (by omega)]
      exact Finset.sum_congr rfl (fun r _ => hprev r h hh)
  have ha (h : ℕ) (hh : h < j) :
      F.rho h - ∑ k ∈ Finset.range j, F.pi h k = G.rho h - ∑ k ∈ Finset.range j, G.pi h k := by
    rw [hrho h hh, Finset.sum_congr rfl (fun k hk => hprev h k (Finset.mem_range.mp hk))]
  by_contra! hlt
  have hex : ∃ h : ℕ, h < j ∧ F.pi h j < G.pi h j := by
    by_contra! hn
    have hsum := Finset.sum_lt_sum (s := Finset.range j)
      (fun r hr => mul_le_mul_of_nonneg_right (hn r (Finset.mem_range.mp hr))
        (weight_pos hq0 hq1 (Finset.mem_range.mp hr) hj).le)
      ⟨i, Finset.mem_range.mpr hij, mul_lt_mul_of_pos_right hlt (weight_pos hq0 hq1 hij hj)⟩
    exact (ne_of_lt hsum) hout.symm
  obtain ⟨h, hhj, hlt'⟩ := hex
  have hn : h ≠ i := fun hhi => hlt.asymm (hhi ▸ hlt')
  rcases lt_or_gt_of_ne hn with hhi | hih
  · have hipos : 0 < F.pi i j := (G.nonneg i j).trans_lt hlt
    have hFull := F.edge_eq_residual_of_later hF hhi hij hj hipos
    have hBound := G.edge_le_residual (i := h) (by omega) hj
    rw [← ha h hhj, ← hFull] at hBound
    exact (not_lt_of_ge hBound) hlt'
  · have hhpos : 0 < G.pi h j := (F.nonneg h j).trans_lt hlt'
    have hFull := G.edge_eq_residual_of_later hG hih hhj hj hhpos
    have hBound := F.edge_le_residual (i := i) (by omega) hj
    rw [ha i hij, ← hFull] at hBound
    exact (not_lt_of_ge hBound) hlt

/-- At a fixed output law the noncrossing censored edge flow is unique. -/
theorem pi_eq_of_nonCrossing_of_outP_eq (hq0 : 0 < q) (hq1 : q < 1)
    (F G : CensoredFlow q n) (hF : F.NonCrossing) (hG : G.NonCrossing)
    (hout : ∀ j, 1 ≤ j → j ≤ n + 1 → F.outP j = G.outP j) :
    ∀ i j, F.pi i j = G.pi i j := by
  have hcol (j : ℕ) : ∀ i, F.pi i j = G.pi i j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro i
      by_cases hj : j ≤ n + 1
      · by_cases hij : i < j
        · have hprev (r k : ℕ) (hk : k < j) : F.pi r k = G.pi r k := ih k hk r
          have hj1 : 1 ≤ j := by omega
          exact le_antisymm (col_le_of_nonCrossing hq0 hq1 F G hF hG hj (hout j hj1 hj) hprev hij)
            (col_le_of_nonCrossing hq0 hq1 G F hG hF hj (hout j hj1 hj).symm
              (fun r k hk => (hprev r k hk).symm) hij)
        · rw [F.upper i j (Nat.le_of_not_gt hij), G.upper i j (Nat.le_of_not_gt hij)]
      · rw [F.bound i j (lt_of_not_ge hj), G.bound i j (lt_of_not_ge hj)]
  exact fun i j => hcol j i

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``CensoredFlow.pi_eq_of_nonCrossing_of_outP_eq
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "CensoredFlow.pi_eq_of_nonCrossing_of_outP_eq depends on disallowed axioms: {extra}"
