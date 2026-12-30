import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredFlowApproximation

/-! The survival tail after a slot is determined by the edges crossing that
slot's cut. Local noncrossing excludes all early predecessors from this cut. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace DAGFlow

variable {q : ℝ}

private theorem censor_sink_pi_eq_tail (F : DAGFlow q) {n i : ℕ} (hi : i ≤ n) :
    (F.censor n).pi i (n + 1) = ∑' k : ℕ, F.pi i (k + (n + 1)) := by
  have h := (hasSum_nat_add_iff' (n + 1)).mpr (F.out_sum i)
  simpa [DAGFlow.censor, hi] using h.tsum_eq.symm

/-- An uncrossed incoming edge gives both tail bounds used in the retained
visit estimate. The detailed bound uses only the exact finite cut. -/
theorem local_non_crossing_surv_bounds (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1)
    {i j : ℕ} (hij : i < j) (hCut : ∀ h k, h < i → j < k → F.pi h k = 0) :
    (F.toDistN hq0 hq1).surv j ≤ (F.rho i - F.pi i j) * xGrid q i +
      (∑ h ∈ Finset.Ico (i + 1) j, F.rho h * xGrid q h) + xGrid q j ∧
    (F.toDistN hq0 hq1).surv j ≤ xGrid q i / q := by
  let H (h : ℕ) := (F.censor j).pi h (j + 1) * xGrid q h
  have hSurv : (F.toDistN hq0 hq1).surv j = ∑ h ∈ Finset.range (j + 1), H h := by
    rw [← F.censor_outP_sink hq0 hq1 j]
    unfold CensoredFlow.outP
    exact Finset.sum_congr rfl fun h hh => by
      have hl := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      simp [H, censoredWeight, censoredGrid, hl]
  have hZero (h : ℕ) (hh : h < i) : H h = 0 := by
    change (F.censor j).pi h (j + 1) * xGrid q h = 0
    rw [F.censor_sink_pi_eq_tail (by omega)]
    have hz (k : ℕ) : F.pi h (k + (j + 1)) = 0 := hCut h _ hh (by omega)
    simp only [hz, tsum_zero, zero_mul]
  have hDrop : (F.toDistN hq0 hq1).surv j = ∑ h ∈ Finset.Ico i (j + 1), H h := by
    rw [hSurv, ← Finset.sum_range_add_sum_Ico H (by omega : i ≤ j + 1),
      Finset.sum_eq_zero (fun h hh => hZero h (Finset.mem_range.mp hh)), zero_add]
  have hπ (h : ℕ) (hh : h ≤ j) : (F.censor j).pi h (j + 1) =
      F.rho h - ∑ k ∈ Finset.range (j + 1), F.pi h k := by
    simp [DAGFlow.censor, hh]
  have hρ (h : ℕ) (hh : h ≤ j) : H h ≤ F.rho h * xGrid q h := by
    change (F.censor j).pi h (j + 1) * xGrid q h ≤ _
    rw [hπ h hh]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (Finset.sum_nonneg (fun k _ => F.nonneg h k)))
      (xGrid_pos hq1 h).le
  have hi : H i ≤ (F.rho i - F.pi i j) * xGrid q i := by
    change (F.censor j).pi i (j + 1) * xGrid q i ≤ _
    rw [hπ i hij.le]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left
      (Finset.single_le_sum (fun k _ => F.nonneg i k) (Finset.mem_range.mpr (Nat.lt_succ_self j))) _)
      (xGrid_pos hq1 i).le
  have h1 (h : ℕ) (hh : h ≤ j) : H h ≤ xGrid q h :=
    (hρ h hh).trans (mul_le_of_le_one_left (xGrid_pos hq1 h).le (F.rho_le_one h))
  constructor
  · rw [hDrop, Finset.sum_Ico_succ_top hij.le, Finset.sum_eq_sum_Ico_succ_bot hij]
    have hMid : (∑ h ∈ Finset.Ico (i + 1) j, H h) ≤
        ∑ h ∈ Finset.Ico (i + 1) j, F.rho h * xGrid q h :=
      Finset.sum_le_sum (fun h hh => hρ h ((Finset.mem_Ico.mp hh).2.le))
    linarith only [hi, hMid, h1 j le_rfl]
  · rw [hDrop]
    refine (Finset.sum_le_sum (fun h hh => h1 h (by have := (Finset.mem_Ico.mp hh).2; omega))).trans ?_
    have hGeo : HasSum (fun k : ℕ => xGrid q i * (1 - q) ^ k) (xGrid q i / q) := by
      have h := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1 - q) (by linarith)).mul_left (xGrid q i)
      convert h using 1
      ring
    rw [Finset.sum_Ico_eq_sum_range, ← hGeo.tsum_eq]
    have hTerm (k : ℕ) : xGrid q (i + k) = xGrid q i * (1 - q) ^ k := by
      simp only [xGrid, pow_add]
    simp_rw [hTerm]
    exact hGeo.summable.sum_le_tsum _ (fun k _ =>
      mul_nonneg (xGrid_pos hq1 i).le (pow_nonneg (sub_nonneg.mpr hq1.le) k))

/-- One edge crossing the cutoff contributes its full source survival mass
to the output tail above the cutoff. -/
theorem edge_le_surv_of_crosses_cut (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1)
    {i N k : ℕ} (hi : i ≤ N) (hk : N < k) :
    F.pi i k * xGrid q i ≤ (F.toDistN hq0 hq1).surv N := by
  have hSum := (hasSum_nat_add_iff' (N + 1)).mpr (F.out_sum i)
  have hπ : F.pi i k ≤ (F.censor N).pi i (N + 1) := by
    rw [F.censor_sink_pi_eq_tail hi]
    have h := hSum.summable.le_tsum (k - (N + 1)) (fun l _ => F.nonneg i (l + (N + 1)))
    rwa [Nat.sub_add_cancel (by omega : N + 1 ≤ k)] at h
  rw [← F.censor_outP_sink hq0 hq1 N]
  unfold CensoredFlow.outP
  have hW : censoredWeight q N i (N + 1) = xGrid q i := by simp [censoredWeight, censoredGrid, hi]
  have h0 (l : ℕ) (hl : l ∈ Finset.range (N + 1)) :
      0 ≤ (F.censor N).pi l (N + 1) * censoredWeight q N l (N + 1) := by
    have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [show censoredWeight q N l (N + 1) = xGrid q l by simp [censoredWeight, censoredGrid, hl']]
    exact mul_nonneg ((F.censor N).nonneg _ _) (xGrid_pos hq1 _).le
  have h := Finset.single_le_sum h0 (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [hW] at h
  exact (mul_le_mul_of_nonneg_right hπ (xGrid_pos hq1 i).le).trans h

end DAGFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DAGFlow.local_non_crossing_surv_bounds, ``DAGFlow.edge_le_surv_of_crosses_cut] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
