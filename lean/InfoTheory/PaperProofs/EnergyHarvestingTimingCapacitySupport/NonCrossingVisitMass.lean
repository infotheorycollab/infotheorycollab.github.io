import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.EarliestFirst

/-! Noncrossing unit flows are determined by their visit masses. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private lemma DAGFlow.edge_le_residual {q : ℝ} (F : DAGFlow q) (i j : ℕ) :
    F.pi i j ≤ F.rho i - ∑ k ∈ Finset.range j, F.pi i k := by
  have h := (F.out_sum i).summable.sum_le_tsum (Finset.range (j + 1)) (fun k _ => F.nonneg i k)
  rw [(F.out_sum i).tsum_eq, Finset.sum_range_succ] at h
  linarith

private lemma DAGFlow.edge_eq_residual_of_later_nonCrossing {q : ℝ} (F : DAGFlow q) (hF : F.NonCrossing)
    {i h j : ℕ} (hih : i < h) (hhj : h < j) (hpos : 0 < F.pi h j) :
    F.pi i j = F.rho i - ∑ k ∈ Finset.range j, F.pi i k := by
  have hz (k : ℕ) (hk : k ∉ Finset.range (j + 1)) : F.pi i k = 0 := by
    have hjk : j < k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    exact (hF i h j k hih hhj hjk).resolve_right hpos.ne'
  have hsum : (∑' k : ℕ, F.pi i k) = ∑ k ∈ Finset.range (j + 1), F.pi i k := tsum_eq_sum hz
  rw [(F.out_sum i).tsum_eq, Finset.sum_range_succ] at hsum
  linarith

private lemma col_eq_of_nonCrossing {q : ℝ} (F G : DAGFlow q) (hF : F.NonCrossing) (hG : G.NonCrossing)
    (hρ : ∀ i, F.rho i = G.rho i) {j : ℕ}
    (hprev : ∀ i k, k < j → F.pi i k = G.pi i k) (i : ℕ) (hij : i < j) :
    F.pi i j ≤ G.pi i j := by
  have ha (h : ℕ) : F.rho h - ∑ k ∈ Finset.range j, F.pi h k = G.rho h - ∑ k ∈ Finset.range j, G.pi h k := by
    rw [hρ h, Finset.sum_congr rfl (fun k hk => hprev h k (Finset.mem_range.mp hk))]
  by_contra! hlt
  have hcol : (∑ r ∈ Finset.range j, F.pi r j) = ∑ r ∈ Finset.range j, G.pi r j := by
    rw [F.in_sum j (by omega), G.in_sum j (by omega), hρ]
  have hex : ∃ h : ℕ, h < j ∧ F.pi h j < G.pi h j := by
    by_contra! hn
    have hsum := Finset.sum_lt_sum (fun r hr => hn r (Finset.mem_range.mp hr))
      ⟨i, Finset.mem_range.mpr hij, hlt⟩
    linarith
  obtain ⟨h, hhj, hlt'⟩ := hex
  have hn : h ≠ i := fun hhi => hlt.asymm (hhi ▸ hlt')
  rcases lt_or_gt_of_ne hn with hhi | hih
  · have hipos : 0 < F.pi i j := (G.nonneg i j).trans_lt hlt
    have hFull := F.edge_eq_residual_of_later_nonCrossing hF hhi hij hipos
    have hBound := G.edge_le_residual h j
    rw [← ha h, ← hFull] at hBound
    exact (not_lt_of_ge hBound) hlt'
  · have hhpos : 0 < G.pi h j := (F.nonneg h j).trans_lt hlt'
    have hFull := G.edge_eq_residual_of_later_nonCrossing hG hih hhj hhpos
    have hBound := F.edge_le_residual i j
    rw [ha i, ← hFull] at hBound
    exact (not_lt_of_ge hBound) hlt

/-- The incoming visit masses determine all edges when both unit flows
obey the noncrossing rule. -/
theorem DAGFlow.pi_eq_of_nonCrossing_of_rho_eq {q : ℝ} (F G : DAGFlow q)
    (hF : F.NonCrossing) (hG : G.NonCrossing) (hρ : ∀ i, F.rho i = G.rho i) :
    ∀ i j, F.pi i j = G.pi i j := by
  have hcol (j : ℕ) : ∀ i, F.pi i j = G.pi i j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro i
      by_cases hij : i < j
      · have hprev (r k : ℕ) (hk : k < j) : F.pi r k = G.pi r k := ih k hk r
        exact le_antisymm (col_eq_of_nonCrossing F G hF hG hρ hprev i hij)
          (col_eq_of_nonCrossing G F hG hF (fun r => (hρ r).symm)
            (fun r k hk => (hprev r k hk).symm) i hij)
      · rw [F.upper i j (Nat.le_of_not_gt hij), G.upper i j (Nat.le_of_not_gt hij)]
  exact fun i j => hcol j i

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``DAGFlow.pi_eq_of_nonCrossing_of_rho_eq
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "DAGFlow.pi_eq_of_nonCrossing_of_rho_eq depends on disallowed axioms: {extra}"
