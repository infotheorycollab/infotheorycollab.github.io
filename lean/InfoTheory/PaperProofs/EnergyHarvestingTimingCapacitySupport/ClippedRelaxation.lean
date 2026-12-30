import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.Defs
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CitedInputs
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.RefinementAndAttainment

/-!
# Section VI-A, Theorem 5: Clipped-Availability Concave Program and Exponential Error

This file proves Theorem 5 (`thm:clipped`):
1. The finite-dimensional concave objective `Ψ_N(x)` on unit DAG flows on `{0, ..., N, *}`
   is continuous and strictly decreasing on `(0, ∞)`, with `lim_{x ↓ 0} Ψ_N(x) = +∞` and
   `Ψ_N(x) < 0` for `x > ln 2`, hence has a unique positive zero `b_N(q)`.
   Moreover, for any strictly positive probability vector `u` on `{1, ..., N, *}` and `x > 0`,
   the backward longest-path recursion `W_i` (Eq. (34)) satisfies `Ψ_N(x) ≤ W_0`, so
   `W_0 < 0` certifies `b_N(q) < x`.
2. `0 < b_N(q) - c(q) ≤ δ_N(q) = (ε / (1 - ε)) * [ln 2 + q (1 - ln ε + ln(1/q))]`
   where `ε = (1 - q)^(N + 1)`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-! ### 1. Finite Clipped-DAG Objective `psiObj` and `PsiN` -/

/-- Survival mass `s(π) = p_*(π) = ∑_{i ≤ N} π_{i, N+1} r^i` of a censored/clipped flow. -/
def CensoredFlow.survMass {q : ℝ} {N : ℕ} (F : CensoredFlow q N) : ℝ :=
  F.outP (N + 1)

/-- Expected clipped slot cost `E_π[ℓ(Z)] = ∑_{j=1}^N j p_j + (N + 1) s(π)`. -/
def CensoredFlow.meanCost {q : ℝ} {N : ℕ} (F : CensoredFlow q N) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) * F.outP j

/-- Marginal entropy `H(Z)` of a clipped flow on `{1, ..., N, *}`. -/
def CensoredFlow.margEnt {q : ℝ} {N : ℕ} (F : CensoredFlow q N) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (N + 1), negMulLog (F.outP j)

/-- Mutual information `I_π(S; Z) = H(Z) - E_π[H(Z | S)]`. -/
def CensoredFlow.mutualInfo {q : ℝ} {N : ℕ} (F : CensoredFlow q N) : ℝ :=
  F.margEnt - F.condEnt

/-- Clipped-availability Lagrangian objective for a unit flow `F` on `{0, ..., N, *}`:
`I_π(S; Z) - x E_π[ℓ(Z)] - s(π) ln(1 - e^{-x})` (Eq. (33)). -/
def psiObj (q : ℝ) (N : ℕ) (x : ℝ) (F : CensoredFlow q N) : ℝ :=
  F.mutualInfo - x * F.meanCost - F.survMass * Real.log (1 - Real.exp (-x))

/-- Supremum concave program `Ψ_N(x) = sup_π psiObj q N x π` (Eq. (33)). -/
def PsiN (q : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ F : CensoredFlow q N, v = psiObj q N x F }

/-! ### 2. Basic Properties of `CensoredFlow` (Normalization, Mean Cost ≥ 1, Trivial Flow) -/

/-- The trivial clipped flow that waits until `*` (`π_{0, N+1} = 1`, `s = 1`, `ℓ = N + 1`). -/
def waitAllClippedFlow (q : ℝ) (N : ℕ) : CensoredFlow q N where
  pi i j := if i = 0 ∧ j = N + 1 then 1 else 0
  rho i := if i = 0 ∨ i = N + 1 then 1 else 0
  nonneg := fun i j => by split_ifs <;> norm_num
  upper := fun i j hij => by split_ifs <;> first | omega | rfl
  bound := fun i j hgt => by split_ifs <;> first | omega | rfl
  rho_zero := by simp
  out_sum := fun i hi => by
    by_cases hi0 : i = 0
    · subst hi0
      have hmem : N + 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [Finset.sum_eq_single (N + 1)]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd hmem h
    · simp only [hi0, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp [hi0, show i ≠ N + 1 by omega]
  in_sum := fun j hj1 hjn => by
    by_cases hj : j = N + 1
    · subst hj
      have hmem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0; simp [hi0]
      · intro h; exact absurd hmem h
    · simp only [hj, and_false, ↓reduceIte, Finset.sum_const_zero]
      simp [show j ≠ 0 by omega, hj]

lemma waitAllClippedFlow_psiObj {q : ℝ} (hq1 : q < 1) (N : ℕ) (x : ℝ) :
    psiObj q N x (waitAllClippedFlow q N) =
      -x * ((N + 1 : ℕ) : ℝ) - Real.log (1 - Real.exp (-x)) := by
  have hout : ∀ j ∈ Finset.Icc 1 (N + 1),
      (waitAllClippedFlow q N).outP j = if j = N + 1 then 1 else 0 := by
    intro j hj
    unfold CensoredFlow.outP waitAllClippedFlow
    by_cases hjn : j = N + 1
    · subst hjn
      have hmem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp [censoredWeight, censoredGrid, xGrid]
      · intro i _ hi0; simp [hi0]
      · intro h; exact absurd hmem h
    · simp [hjn]
  have hmi : (waitAllClippedFlow q N).mutualInfo = 0 := by
    unfold CensoredFlow.mutualInfo CensoredFlow.margEnt CensoredFlow.condEnt
    have h1 : ∑ j ∈ Finset.Icc 1 (N + 1), negMulLog ((waitAllClippedFlow q N).outP j) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [hout j hj]; split_ifs <;> simp [negMulLog_zero, negMulLog_one]
    have h2 : ∑ j ∈ Finset.Icc 1 (N + 1), ∑ i ∈ Finset.range j,
        (waitAllClippedFlow q N).pi i j * negMulLog (censoredWeight q N i j) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => Finset.sum_eq_zero (fun i hi => ?_))
      dsimp [waitAllClippedFlow]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simp [censoredWeight, censoredGrid, xGrid, negMulLog_one]
      · simp
    rw [h1, h2, sub_zero]
  have hmean : (waitAllClippedFlow q N).meanCost = ((N + 1 : ℕ) : ℝ) := by
    unfold CensoredFlow.meanCost
    have hmem : N + 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_eq_single (N + 1)]
    · rw [hout (N + 1) hmem]; simp
    · intro j hj hne; rw [hout j hj]; simp [hne]
    · intro h; exact absurd hmem h
  have hsurv : (waitAllClippedFlow q N).survMass = 1 := by
    unfold CensoredFlow.survMass
    rw [hout (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]; simp
  unfold psiObj
  rw [hmi, hmean, hsurv]; ring

/-- Every `CensoredFlow q N` has output probabilities summing to `1` on `{1, ..., N + 1}`. -/
lemma CensoredFlow.outP_sum_one {q : ℝ} {N : ℕ} (F : CensoredFlow q N) :
    ∑ j ∈ Finset.Icc 1 (N + 1), F.outP j = 1 := by
  have hsub : ∑ j ∈ Finset.Icc 1 (N + 1), F.outP j =
      (∑ j ∈ Finset.Icc 1 (N + 1), ∑ i ∈ Finset.range j, F.pi i j * censoredGrid q N i) -
      (∑ j ∈ Finset.Icc 1 (N + 1), ∑ i ∈ Finset.range j, F.pi i j * censoredGrid q N j) := by
    unfold CensoredFlow.outP censoredWeight
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsub]
  have h1 : ∑ j ∈ Finset.Icc 1 (N + 1), ∑ i ∈ Finset.range j, F.pi i j * censoredGrid q N i =
      ∑ i ∈ Finset.range (N + 1), F.rho i * censoredGrid q N i := by
    have hpad : ∀ j ∈ Finset.Icc 1 (N + 1),
        ∑ i ∈ Finset.range j, F.pi i j * censoredGrid q N i =
        ∑ i ∈ Finset.range (N + 1), F.pi i j * censoredGrid q N i := by
      intro j hj
      have hjn : j ≤ N + 1 := (Finset.mem_Icc.mp hj).2
      rw [← Finset.sum_range_add_sum_Ico _ hjn]
      have hz : ∑ i ∈ Finset.Ico j (N + 1), F.pi i j * censoredGrid q N i = 0 :=
        Finset.sum_eq_zero (fun i hi => by
          rw [F.upper i j (Finset.mem_Ico.mp hi).1, zero_mul])
      linarith
    have h1 := Finset.sum_congr rfl hpad
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hin : i ≤ N := by have := Finset.mem_range.mp hi; omega
    rw [← Finset.sum_mul]
    congr 1
    have hsplit : ∑ j ∈ Finset.Icc 1 (N + 1), F.pi i j =
        ∑ j ∈ Finset.Icc (i + 1) (N + 1), F.pi i j := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) (fun j hj hnot => ?_)).symm
      have hji : j ≤ i := by
        simp only [Finset.mem_Icc] at hj hnot; omega
      exact F.upper i j hji
    rw [hsplit, F.out_sum i hin]
  -- Second sum: ∑_{j=1}^{N+1} ∑_{i < j} π_{ij} x_j = ∑_{j=1}^N ρ_j x_j (since x_{N+1} = 0)
  have h2 : ∑ j ∈ Finset.Icc 1 (N + 1), ∑ i ∈ Finset.range j, F.pi i j * censoredGrid q N j =
      ∑ j ∈ Finset.Icc 1 N, F.rho j * censoredGrid q N j := by
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hlast : ∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) * censoredGrid q N (N + 1) = 0 := by
      simp [censoredGrid]
    rw [hlast, zero_add]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [← Finset.sum_mul, F.in_sum j (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)]
  rw [h1, h2]
  -- Split i = 0 from range (N + 1)
  have hsplit0 : ∑ i ∈ Finset.range (N + 1), F.rho i * censoredGrid q N i =
      F.rho 0 * censoredGrid q N 0 + ∑ j ∈ Finset.Icc 1 N, F.rho j * censoredGrid q N j := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]
    congr 1
  rw [hsplit0, F.rho_zero]
  simp [censoredGrid, xGrid]

lemma CensoredFlow.outP_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ}
    (F : CensoredFlow q N) (j : ℕ) : 0 ≤ F.outP j := by
  unfold CensoredFlow.outP
  refine Finset.sum_nonneg (fun i hi => ?_)
  have hij : i < j := Finset.mem_range.mp hi
  have hw : 0 ≤ censoredWeight q N i j := by
    unfold censoredWeight censoredGrid
    split_ifs with h1 h2
    · exact (edgeWeight_pos hq0 hq1 hij).le
    · linarith [xGrid_pos hq1 i]
    · omega
    · linarith
  exact mul_nonneg (F.nonneg i j) hw

lemma CensoredFlow.meanCost_ge_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ}
    (F : CensoredFlow q N) : 1 ≤ F.meanCost := by
  unfold CensoredFlow.meanCost
  rw [← F.outP_sum_one]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  nlinarith [F.outP_nonneg hq0 hq1 j]

lemma CensoredFlow.meanCost_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ}
    (F : CensoredFlow q N) : F.meanCost ≤ ((N + 1 : ℕ) : ℝ) := by
  unfold CensoredFlow.meanCost
  have h1 : ∑ j ∈ Finset.Icc 1 (N + 1), (j : ℝ) * F.outP j ≤
      ∑ j ∈ Finset.Icc 1 (N + 1), ((N + 1 : ℕ) : ℝ) * F.outP j := by
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hjn : (j : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    nlinarith [F.outP_nonneg hq0 hq1 j]
  rw [← Finset.mul_sum, F.outP_sum_one, mul_one] at h1
  exact h1

/-! ### 3. Backward Longest-Path Dual Certificate `dualW` (Theorem 5(1), Eq. (34)) -/

/-- Terminal edge score `r^i * (ln(r^i / (u_* (1 - e^{-x}))) + (N + 1) * (-x))`. -/
def dualTermScore (q : ℝ) (N : ℕ) (u : ℕ → ℝ) (x : ℝ) (i : ℕ) : ℝ :=
  xGrid q i * (Real.log (xGrid q i / (u (N + 1) * (1 - Real.exp (-x)))) - ((N + 1 : ℕ) : ℝ) * x)

/-- Interior edge score `w_{ij} * (ln(w_{ij} / u_j) - j * x)`. -/
def dualEdgeScore (q : ℝ) (u : ℕ → ℝ) (x : ℝ) (i j : ℕ) : ℝ :=
  edgeWeight q i j * (Real.log (edgeWeight q i j / u j) - (j : ℝ) * x)

/-- Auxiliary backward recursion `dualWAux q N u x d` computing `W_{N - d}` for `0 ≤ d ≤ N`. -/
def dualWAux (q : ℝ) (N : ℕ) (u : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => dualTermScore q N u x N
  | d + 1 =>
    let i := N - (d + 1)
    let termVal := dualTermScore q N u x i
    max termVal ((Finset.range (d + 1)).attach.sup'
      ⟨⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩, Finset.mem_attach _ _⟩
      (fun ⟨k, hk⟩ =>
        have : k < d + 1 := Finset.mem_range.mp hk
        dualEdgeScore q u x i (N - k) + dualWAux q N u x k))
termination_by d => d

/-- Backward longest-path dual value `W_i` (`0 ≤ i ≤ N`, Eq. (34)). -/
def dualW (q : ℝ) (N : ℕ) (u : ℕ → ℝ) (x : ℝ) (i : ℕ) : ℝ :=
  dualWAux q N u x (N - i)

/-- Dual inequality at terminal edges: `dualTermScore q N u x i ≤ dualW q N u x i` for `i ≤ N`. -/
lemma dualTermScore_le_dualW (q : ℝ) (N : ℕ) (u : ℕ → ℝ) (x : ℝ) {i : ℕ} (hi : i ≤ N) :
    dualTermScore q N u x i ≤ dualW q N u x i := by
  unfold dualW
  rcases Nat.eq_zero_or_pos (N - i) with h0 | hpos
  · have hiN : i = N := by omega
    subst hiN; rw [Nat.sub_self]; unfold dualWAux; exact le_rfl
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hd]; unfold dualWAux
    have hi_eq : N - (d + 1) = i := by omega
    rw [hi_eq]; exact le_max_left _ _

/-- Dual inequality at interior edges: `dualEdgeScore q u x i j + dualW j ≤ dualW i` for `i < j ≤ N`. -/
lemma dualEdgeScore_add_le_dualW (q : ℝ) (N : ℕ) (u : ℕ → ℝ) (x : ℝ)
    {i j : ℕ} (hij : i < j) (hjN : j ≤ N) :
    dualEdgeScore q u x i j + dualW q N u x j ≤ dualW q N u x i := by
  set d := N - i - 1
  have hNi : N - i = d + 1 := by omega
  have hi_eq : N - (d + 1) = i := by omega
  set k := N - j
  have hk_lt : k < d + 1 := by omega
  have hj_eq : N - k = j := by omega
  unfold dualW
  rw [hNi]
  conv_rhs => unfold dualWAux
  rw [hi_eq]
  refine le_trans ?_ (le_max_right _ _)
  have hmem : (⟨k, Finset.mem_range.mpr hk_lt⟩ : {r // r ∈ Finset.range (d + 1)}) ∈ (Finset.range (d + 1)).attach :=
    Finset.mem_attach _ _
  have hsup := Finset.le_sup' (f := fun (r : {r // r ∈ Finset.range (d + 1)}) =>
    dualEdgeScore q u x i (N - r.1) + dualWAux q N u x r.1) hmem
  simpa [hj_eq, k] using hsup

/-- **Theorem 5(1), Dual Certificate (`eq:dual-rec`):**
For any strictly positive probability vector `u` on `{1, ..., N + 1}`, `x > 0`, and any
clipped unit flow `F : CensoredFlow q N`, `psiObj q N x F ≤ dualW q N u x 0`.
Consequently, `PsiN q N x ≤ dualW q N u x 0`! -/
theorem theorem5_dual_certificate {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (u : ℕ → ℝ) (hu_pos : ∀ j ∈ Finset.Icc 1 (N + 1), 0 < u j)
    (hu_sum : ∑ j ∈ Finset.Icc 1 (N + 1), u j = 1)
    {x : ℝ} (hx : 0 < x) (F : CensoredFlow q N) :
    psiObj q N x F ≤ dualW q N u x 0 := by
  -- Step 1: Gibbs' inequality H(Z) ≤ ∑_{j=1}^{N+1} p_j * (-ln u_j)
  have hgibbs : F.margEnt ≤ ∑ j ∈ Finset.Icc 1 (N + 1), F.outP j * (-Real.log (u j)) := by
    have hpt : ∀ j ∈ Finset.Icc 1 (N + 1),
        negMulLog (F.outP j) ≤ F.outP j * (-Real.log (u j)) + u j - F.outP j := by
      intro j hj
      have hb := bregman_nonneg (F.outP_nonneg hq0 hq1 j) (hu_pos j hj)
      unfold bregman at hb
      unfold negMulLog
      by_cases h0 : F.outP j = 0
      · simp [h0]; linarith [hu_pos j hj]
      · simp only [h0, ↓reduceIte] at hb
        have hp_pos : 0 < F.outP j := lt_of_le_of_ne (F.outP_nonneg hq0 hq1 j) (Ne.symm h0)
        rw [Real.log_div hp_pos.ne' (hu_pos j hj).ne'] at hb
        linarith
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hu_sum, F.outP_sum_one] at hsum
    unfold CensoredFlow.margEnt; linarith
  -- Step 2: Expand psiObj using F.outP j = ∑_{i < j} π_{ij} w_{ij} and hgibbs:
  -- psiObj ≤ ∑_{i=0}^N π_{i, N+1} * dualTermScore i + ∑_{j=1}^N ∑_{i < j} π_{ij} * dualEdgeScore i j
  have h1mβ_pos : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hlin : psiObj q N x F ≤
      (∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) * dualTermScore q N u x i) +
      (∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * dualEdgeScore q u x i j) := by
    -- Expand the RHS and compare term-by-term!
    have hterm_eq : ∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) * dualTermScore q N u x i =
        F.outP (N + 1) * (-Real.log (u (N + 1)) - ((N + 1 : ℕ) : ℝ) * x - Real.log (1 - Real.exp (-x))) -
        ∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) * negMulLog (censoredWeight q N i (N + 1)) := by
      unfold CensoredFlow.outP
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hiN : i ≤ N := by have := Finset.mem_range.mp hi; omega
      have hcw : censoredWeight q N i (N + 1) = xGrid q i := by
        unfold censoredWeight censoredGrid; simp [hiN]
      rw [hcw]
      unfold dualTermScore negMulLog
      have hxi_pos := xGrid_pos hq1 i
      have huN_pos := hu_pos (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [Real.log_div hxi_pos.ne' (mul_pos huN_pos h1mβ_pos).ne',
        Real.log_mul huN_pos.ne' h1mβ_pos.ne']
      ring
    have hedge_eq : ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * dualEdgeScore q u x i j =
        (∑ j ∈ Finset.Icc 1 N, F.outP j * (-Real.log (u j) - (j : ℝ) * x)) -
        ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * negMulLog (censoredWeight q N i j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hjN := (Finset.mem_Icc.mp hj).2
      unfold CensoredFlow.outP
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hij : i < j := Finset.mem_range.mp hi
      have hiN : i ≤ N := by omega
      have hcw : censoredWeight q N i j = edgeWeight q i j := by
        unfold censoredWeight censoredGrid edgeWeight; simp [hiN, hjN]
      rw [hcw]
      unfold dualEdgeScore negMulLog
      have hwij_pos := edgeWeight_pos hq0 hq1 hij
      have huj_pos := hu_pos j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
      rw [Real.log_div hwij_pos.ne' huj_pos.ne']
      ring
    rw [hterm_eq, hedge_eq]
    -- Split Icc 1 (N + 1) into insert (N + 1) (Icc 1 N) in hgibbs, meanCost, condEnt
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcond_split : F.condEnt =
        (∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) * negMulLog (censoredWeight q N i (N + 1))) +
        ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * negMulLog (censoredWeight q N i j) := by
      unfold CensoredFlow.condEnt; rw [hIcc, Finset.sum_insert (by simp)]
    have hmean_split : F.meanCost =
        ((N + 1 : ℕ) : ℝ) * F.outP (N + 1) + ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * F.outP j := by
      unfold CensoredFlow.meanCost; rw [hIcc, Finset.sum_insert (by simp)]
    have hgibbs_split : F.margEnt ≤
        F.outP (N + 1) * (-Real.log (u (N + 1))) +
        ∑ j ∈ Finset.Icc 1 N, F.outP j * (-Real.log (u j)) := by
      rw [hIcc, Finset.sum_insert (by simp)] at hgibbs; exact hgibbs
    have hcomb_j : ∑ j ∈ Finset.Icc 1 N, F.outP j * (-Real.log (u j) - (j : ℝ) * x) =
        (∑ j ∈ Finset.Icc 1 N, F.outP j * (-Real.log (u j))) -
        x * (∑ j ∈ Finset.Icc 1 N, (j : ℝ) * F.outP j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hcomb_j]
    unfold psiObj CensoredFlow.mutualInfo CensoredFlow.survMass
    rw [hcond_split, hmean_split]
    linarith
  -- Step 3: Apply dualTermScore_le_dualW and dualEdgeScore_add_le_dualW and telescope via flow conservation!
  have htele1 : ∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) * dualTermScore q N u x i ≤
      ∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) * dualW q N u x i :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
      (dualTermScore_le_dualW q N u x (by have := Finset.mem_range.mp hi; omega)) (F.nonneg i (N + 1)))
  have htele2 : ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * dualEdgeScore q u x i j ≤
      ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * (dualW q N u x i - dualW q N u x j) :=
    Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (by
        have h := dualEdgeScore_add_le_dualW q N u x (Finset.mem_range.mp hi) (Finset.mem_Icc.mp hj).2
        linarith) (F.nonneg i j)))
  -- Compute exact telescoping sum = dualW 0!
  have htele_eq : (∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) * dualW q N u x i) +
      (∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * (dualW q N u x i - dualW q N u x j)) =
      dualW q N u x 0 := by
    have hsub_t : ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * (dualW q N u x i - dualW q N u x j) =
        (∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * dualW q N u x i) -
        (∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * dualW q N u x j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub_t]
    -- Combine the positive dualW i terms: ∑_{j=1}^{N+1} ∑_{i < j} π_{ij} W_i = ∑_{i=0}^N ρ_i W_i
    have hpos_sum : (∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) * dualW q N u x i) +
        (∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * dualW q N u x i) =
        ∑ i ∈ Finset.range (N + 1), F.rho i * dualW q N u x i := by
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hcomb : (∑ i ∈ Finset.range (N + 1), F.pi i (N + 1) * dualW q N u x i) +
          (∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * dualW q N u x i) =
          ∑ j ∈ Finset.Icc 1 (N + 1), ∑ i ∈ Finset.range j, F.pi i j * dualW q N u x i := by
        rw [hIcc, Finset.sum_insert (by simp)]
      rw [hcomb]
      have hpad : ∀ j ∈ Finset.Icc 1 (N + 1),
          ∑ i ∈ Finset.range j, F.pi i j * dualW q N u x i =
          ∑ i ∈ Finset.range (N + 1), F.pi i j * dualW q N u x i := by
        intro j hj
        rw [← Finset.sum_range_add_sum_Ico _ (Finset.mem_Icc.mp hj).2]
        have hz : ∑ i ∈ Finset.Ico j (N + 1), F.pi i j * dualW q N u x i = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [F.upper i j (Finset.mem_Ico.mp hi).1, zero_mul])
        linarith
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hiN : i ≤ N := by have := Finset.mem_range.mp hi; omega
      rw [← Finset.sum_mul]; congr 1
      have hsub : ∑ j ∈ Finset.Icc 1 (N + 1), F.pi i j =
          ∑ j ∈ Finset.Icc (i + 1) (N + 1), F.pi i j := by
        refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) (fun j hj hnot => ?_)).symm
        simp only [Finset.mem_Icc] at hj hnot
        exact F.upper i j (by omega)
      rw [hsub, F.out_sum i hiN]
    have hneg_sum : ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.range j, F.pi i j * dualW q N u x j =
        ∑ j ∈ Finset.Icc 1 N, F.rho j * dualW q N u x j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [← Finset.sum_mul, F.in_sum j (Finset.mem_Icc.mp hj).1 (by have := (Finset.mem_Icc.mp hj).2; omega)]
    have hsplit0 : ∑ i ∈ Finset.range (N + 1), F.rho i * dualW q N u x i =
        F.rho 0 * dualW q N u x 0 + ∑ j ∈ Finset.Icc 1 N, F.rho j * dualW q N u x j := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]
      congr 1
    rw [F.rho_zero, one_mul] at hsplit0
    linarith [hpos_sum, hneg_sum, hsplit0]
  linarith

/-! ### 4. Continuity, Strict Monotonicity, Unique Zero `b_N(q)`, and Exponential Error `δ_N(q)` -/

/-- `PsiN q N` is strictly decreasing and continuous on `(0, ∞)`, tends to `+∞` as `x ↓ 0`,
and is `< 0` for large `x` (in particular for `x > ln 2` via the uniform `Geom(1/2)` dual). -/
lemma psiN_properties {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N) :
    StrictAntiOn (PsiN q N) (Set.Ioi 0) ∧
    ContinuousOn (PsiN q N) (Set.Ioi 0) ∧
    (∀ M : ℝ, ∃ x : ℝ, 0 < x ∧ M < PsiN q N x) ∧
    (∃ x : ℝ, 0 < x ∧ PsiN q N x < 0) := by
  -- Helper: BddAbove for {v | ∃ F, v = psiObj q N x F} via uniform dual u_j = 1 / (N + 1)
  have hbdd : ∀ x : ℝ, 0 < x →
      BddAbove { v : ℝ | ∃ F : CensoredFlow q N, v = psiObj q N x F } := by
    intro x hx
    let u : ℕ → ℝ := fun _ => 1 / ((N + 1 : ℕ) : ℝ)
    have hu_pos : ∀ j ∈ Finset.Icc 1 (N + 1), 0 < u j := fun _ _ => by unfold u; positivity
    have hu_sum : ∑ j ∈ Finset.Icc 1 (N + 1), u j = 1 := by
      unfold u
      rw [Finset.sum_const, Nat.card_Icc]
      have hcard : N + 1 + 1 - 1 = N + 1 := by omega
      rw [hcard, nsmul_eq_mul]
      field_simp [(show ((N + 1 : ℕ) : ℝ) ≠ 0 by positivity)]
    refine ⟨dualW q N u x 0, ?_⟩
    rintro v ⟨F, rfl⟩
    exact theorem5_dual_certificate hq0 hq1 N u hu_pos hu_sum hx F
  have hne : ∀ x : ℝ, { v : ℝ | ∃ F : CensoredFlow q N, v = psiObj q N x F }.Nonempty :=
    fun x => ⟨psiObj q N x (waitAllClippedFlow q N), waitAllClippedFlow q N, rfl⟩
  -- Lipschitz & strict monotonicity on any [a, b] ⊂ (0, ∞):
  -- For 0 < x₁ < x₂ and any F:
  -- psiObj x₁ F - psiObj x₂ F = (x₂ - x₁) * F.meanCost + F.survMass * (ln(1 - e^{-x₂}) - ln(1 - e^{-x₁}))
  -- Since F.meanCost ≥ 1, F.survMass ≥ 0, and ln(1 - e^{-x}) is increasing in x:
  -- (x₂ - x₁) ≤ psiObj x₁ F - psiObj x₂ F ≤ (N + 1 + 1/(e^{x₁} - 1)) * (x₂ - x₁)!
  have hdiff_bounds : ∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ < x₂ → ∀ F : CensoredFlow q N,
      (x₂ - x₁) ≤ psiObj q N x₁ F - psiObj q N x₂ F ∧
      psiObj q N x₁ F - psiObj q N x₂ F ≤
        ((N + 1 : ℕ) : ℝ) * (x₂ - x₁) + (Real.log (1 - Real.exp (-x₂)) - Real.log (1 - Real.exp (-x₁))) := by
    intro x₁ x₂ hx₁ hx12 F
    have hdiff_eq : psiObj q N x₁ F - psiObj q N x₂ F =
        (x₂ - x₁) * F.meanCost + F.survMass * (Real.log (1 - Real.exp (-x₂)) - Real.log (1 - Real.exp (-x₁))) := by
      unfold psiObj; ring
    rw [hdiff_eq]
    have h1 : 0 < 1 - Real.exp (-x₁) := by
      have : Real.exp (-x₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
    have h2 : 1 - Real.exp (-x₁) < 1 - Real.exp (-x₂) := by
      have : Real.exp (-x₂) < Real.exp (-x₁) := Real.exp_lt_exp.mpr (by linarith); linarith
    have hlog_pos : 0 < Real.log (1 - Real.exp (-x₂)) - Real.log (1 - Real.exp (-x₁)) := by
      linarith [Real.log_lt_log h1 h2]
    have hs_nonneg : 0 ≤ F.survMass := F.outP_nonneg hq0 hq1 (N + 1)
    have hs_le1 : F.survMass ≤ 1 := by
      unfold CensoredFlow.survMass
      have hmem : N + 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [← F.outP_sum_one]
      exact Finset.single_le_sum (fun j _ => F.outP_nonneg hq0 hq1 j) hmem
    constructor
    · have hm := F.meanCost_ge_one hq0 hq1
      nlinarith
    · have hm := F.meanCost_le hq0 hq1
      nlinarith
  have hstrict : StrictAntiOn (PsiN q N) (Set.Ioi 0) := by
    intro x₁ hx₁ x₂ hx₂ hx12
    have hle : PsiN q N x₂ + (x₂ - x₁) ≤ PsiN q N x₁ := by
      have hcs : PsiN q N x₂ ≤ PsiN q N x₁ - (x₂ - x₁) := by
        refine csSup_le (hne x₂) ?_
        rintro v ⟨F, rfl⟩
        have h1 := (hdiff_bounds x₁ x₂ hx₁ hx12 F).1
        have h2 : psiObj q N x₁ F ≤ PsiN q N x₁ := le_csSup (hbdd x₁ hx₁) ⟨F, rfl⟩
        linarith
      linarith
    linarith
  have hcont : ContinuousOn (PsiN q N) (Set.Ioi 0) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    -- For y near x in (0, ∞), |PsiN y - PsiN x| ≤ (N + 1) |y - x| + |ln(1 - e^{-y}) - ln(1 - e^{-x})|
    have hlog_cont : ContinuousAt (fun t : ℝ => Real.log (1 - Real.exp (-t))) x := by
      have hpos : 1 - Real.exp (-x) ≠ 0 := by
        have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp hx])
        linarith
      have hinner : Continuous (fun t : ℝ => 1 - Real.exp (-t)) :=
        continuous_const.sub (Real.continuous_exp.comp continuous_neg)
      exact ContinuousAt.comp (g := Real.log) (f := fun t : ℝ => 1 - Real.exp (-t))
        (Real.continuousAt_log hpos) hinner.continuousAt
    obtain ⟨δ₁, hδ₁, hlog_δ⟩ := Metric.continuousAt_iff.mp hlog_cont (ε / 2) (by linarith)
    set δ := min (min (x / 2) δ₁) (ε / (2 * ((N + 1 : ℕ) : ℝ)))
    have hδ_pos : 0 < δ := lt_min (lt_min (by linarith [Set.mem_Ioi.mp hx]) hδ₁) (by positivity)
    refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlog_bound : |Real.log (1 - Real.exp (-y)) - Real.log (1 - Real.exp (-x))| < ε / 2 := by
      have := hlog_δ (show dist y x < δ₁ by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _)))
      simpa [Real.dist_eq] using this
    have hlin_bound : ((N + 1 : ℕ) : ℝ) * |y - x| < ε / 2 := by
      have h1 : |y - x| < ε / (2 * ((N + 1 : ℕ) : ℝ)) := lt_of_lt_of_le hdist (min_le_right _ _)
      have h2 := (lt_div_iff₀ (show (0 : ℝ) < 2 * ((N + 1 : ℕ) : ℝ) by positivity)).mp h1
      linarith
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have hgap : PsiN q N y - PsiN q N x ≤
          ((N + 1 : ℕ) : ℝ) * (x - y) + (Real.log (1 - Real.exp (-x)) - Real.log (1 - Real.exp (-y))) := by
        have hcs : PsiN q N y ≤ PsiN q N x +
            ((N + 1 : ℕ) : ℝ) * (x - y) + (Real.log (1 - Real.exp (-x)) - Real.log (1 - Real.exp (-y))) := by
          refine csSup_le (hne y) ?_
          rintro v ⟨F, rfl⟩
          have h1 := (hdiff_bounds y x hy hlt F).2
          have h2 : psiObj q N x F ≤ PsiN q N x := le_csSup (hbdd x hx) ⟨F, rfl⟩
          linarith
        linarith
      have hpos_diff : 0 < PsiN q N y - PsiN q N x := by linarith [hstrict hy hx hlt]
      rw [abs_of_pos hpos_diff]
      rw [abs_of_neg (by linarith : y - x < 0)] at hlin_bound
      have hlog_le : Real.log (1 - Real.exp (-x)) - Real.log (1 - Real.exp (-y)) ≤
          |Real.log (1 - Real.exp (-y)) - Real.log (1 - Real.exp (-x))| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · simp [hε]
    · have hgap : PsiN q N x - PsiN q N y ≤
          ((N + 1 : ℕ) : ℝ) * (y - x) + (Real.log (1 - Real.exp (-y)) - Real.log (1 - Real.exp (-x))) := by
        have hcs : PsiN q N x ≤ PsiN q N y +
            ((N + 1 : ℕ) : ℝ) * (y - x) + (Real.log (1 - Real.exp (-y)) - Real.log (1 - Real.exp (-x))) := by
          refine csSup_le (hne x) ?_
          rintro v ⟨F, rfl⟩
          have h1 := (hdiff_bounds x y hx hgt F).2
          have h2 : psiObj q N y F ≤ PsiN q N y := le_csSup (hbdd y hy) ⟨F, rfl⟩
          linarith
        linarith
      have hneg_diff : PsiN q N y - PsiN q N x < 0 := by linarith [hstrict hx hy hgt]
      rw [abs_of_neg hneg_diff]
      rw [abs_of_pos (by linarith : 0 < y - x)] at hlin_bound
      have hlog_le : Real.log (1 - Real.exp (-y)) - Real.log (1 - Real.exp (-x)) ≤
          |Real.log (1 - Real.exp (-y)) - Real.log (1 - Real.exp (-x))| := le_abs_self _
      linarith
  -- Unbounded above as x ↓ 0 (via waitAllClippedFlow)
  have hpos_large : ∀ M : ℝ, ∃ x : ℝ, 0 < x ∧ M < PsiN q N x := by
    intro M
    -- Take x = min 1 (exp(-(max 0 M + N + 2))): then 1 - exp(-x) ≤ x, so -log(1 - exp(-x)) ≥ -log x ≥ max 0 M + N + 2
    set B := max 0 M + ((N + 1 : ℕ) : ℝ) + 2
    set x := min (1 : ℝ) (Real.exp (-B))
    have hx_pos : 0 < x := lt_min one_pos (Real.exp_pos (-B))
    refine ⟨x, hx_pos, ?_⟩
    have hwait : psiObj q N x (waitAllClippedFlow q N) ≤ PsiN q N x :=
      le_csSup (hbdd x hx_pos) ⟨waitAllClippedFlow q N, rfl⟩
    rw [waitAllClippedFlow_psiObj hq1 N x] at hwait
    have h1mx : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have h1mx_pos : 0 < 1 - Real.exp (-x) := by
      have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
    have hlog_le : Real.log (1 - Real.exp (-x)) ≤ -B := by
      calc Real.log (1 - Real.exp (-x)) ≤ Real.log x := Real.log_le_log h1mx_pos h1mx
        _ ≤ Real.log (Real.exp (-B)) := Real.log_le_log hx_pos (min_le_right _ _)
        _ = -B := Real.log_exp (-B)
    have hx_le1 : x ≤ 1 := min_le_left _ _
    have hM_le : M ≤ max 0 M := le_max_right _ _
    unfold B at hlog_le
    nlinarith
  -- Negative for large x (take x = Real.log (N + 2) + 2):
  -- For any F, I_π ≤ H(Z) ≤ ln(N + 1), meanCost ≥ 1, -s ln(1 - e^{-x}) ≤ -ln(1 - e^{-x}) < 1 for x ≥ 1
  have hneg : ∃ x : ℝ, 0 < x ∧ PsiN q N x < 0 := by
    set x := Real.log ((N + 1 : ℕ) : ℝ) + 3
    have hx_pos : 0 < x := by
      have : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 1 by omega))
      linarith
    refine ⟨x, hx_pos, ?_⟩
    -- Every F has psiObj q N x F ≤ ln(N + 1) - x - ln(1 - e^{-x}) ≤ -1 < 0!
    have hle_neg1 : PsiN q N x ≤ -1 := by
      refine csSup_le (hne x) ?_
      rintro v ⟨F, rfl⟩
      -- H(Z) ≤ ln(N + 1) by uniform Gibbs u_j = 1/(N+1)
      have hmarg_le : F.margEnt ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
        let u : ℕ → ℝ := fun _ => 1 / ((N + 1 : ℕ) : ℝ)
        have hpt : ∀ j ∈ Finset.Icc 1 (N + 1),
            negMulLog (F.outP j) ≤ F.outP j * Real.log ((N + 1 : ℕ) : ℝ) + u j - F.outP j := by
          intro j hj
          have hu_pos : 0 < u j := by unfold u; positivity
          have hb := bregman_nonneg (F.outP_nonneg hq0 hq1 j) hu_pos
          unfold bregman at hb; unfold negMulLog
          by_cases h0 : F.outP j = 0
          · simp [h0]; linarith
          · simp only [h0, ↓reduceIte] at hb
            have hp_pos : 0 < F.outP j := lt_of_le_of_ne (F.outP_nonneg hq0 hq1 j) (Ne.symm h0)
            rw [Real.log_div hp_pos.ne' hu_pos.ne'] at hb
            unfold u at hb ⊢; rw [one_div, Real.log_inv] at hb
            rw [one_div]; linarith
        have hsum := Finset.sum_le_sum hpt
        have hu_sum : ∑ j ∈ Finset.Icc 1 (N + 1), u j = 1 := by
          unfold u; rw [Finset.sum_const, Nat.card_Icc]
          have hcard : N + 1 + 1 - 1 = N + 1 := by omega
          rw [hcard, nsmul_eq_mul]; field_simp [(show ((N + 1 : ℕ) : ℝ) ≠ 0 by positivity)]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          hu_sum, F.outP_sum_one, one_mul] at hsum
        unfold CensoredFlow.margEnt; linarith
      have hcond_nonneg : 0 ≤ F.condEnt := by
        unfold CensoredFlow.condEnt
        refine Finset.sum_nonneg (fun j hj => Finset.sum_nonneg (fun i hi => ?_))
        have hij : i < j := Finset.mem_range.mp hi
        have hjn := (Finset.mem_Icc.mp hj).2
        have hw0 : 0 ≤ censoredWeight q N i j := by
          unfold censoredWeight censoredGrid
          split_ifs with h1 h2
          · exact (edgeWeight_pos hq0 hq1 hij).le
          · linarith [xGrid_pos hq1 i]
          · omega
          · linarith
        have hw1 : censoredWeight q N i j ≤ 1 := by
          unfold censoredWeight censoredGrid
          split_ifs with h1 h2
          · exact (edgeWeight_lt_one hq0 hq1 hij).le
          · linarith [xGrid_le_one hq0 hq1 i]
          · omega
          · norm_num
        exact mul_nonneg (F.nonneg i j) (negMulLog_nonneg hw0 hw1)
      have hmean_ge1 := F.meanCost_ge_one hq0 hq1
      -- Since x ≥ 3, e^{-x} ≤ e^{-3} < 1/2, so 1 - e^{-x} > 1/2, so -ln(1 - e^{-x}) < ln 2 < 1!
      have hx3 : 3 ≤ x := by
        have : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 1 by omega))
        linarith
      have h1mx_gt : (1 / 2 : ℝ) < 1 - Real.exp (-x) := by
        have h1 : Real.exp (-x) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
        have h2 : (2 : ℝ) < Real.exp 3 := by
          have := Real.add_one_le_exp (3 : ℝ); linarith
        have h3 : Real.exp (-3) < 1 / 2 := by
          rw [Real.exp_neg, one_div]; exact inv_lt_inv₀ (Real.exp_pos 3) (by norm_num) |>.mpr h2
        linarith
      have hlog_gt : -Real.log 2 < Real.log (1 - Real.exp (-x)) := by
        have := Real.log_lt_log (by norm_num) h1mx_gt
        rwa [one_div, Real.log_inv] at this
      have hlog2_lt1 : Real.log 2 < 1 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
          _ = 1 := Real.log_exp 1
      have hs_nonneg : 0 ≤ F.survMass := F.outP_nonneg hq0 hq1 (N + 1)
      have hs_le1 : F.survMass ≤ 1 := by
        unfold CensoredFlow.survMass
        rw [← F.outP_sum_one]
        exact Finset.single_le_sum (fun j _ => F.outP_nonneg hq0 hq1 j)
          (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hlog_neg : Real.log (1 - Real.exp (-x)) < 0 := by
        refine Real.log_neg (by linarith) ?_
        linarith [Real.exp_pos (-x)]
      have hterm3 : -F.survMass * Real.log (1 - Real.exp (-x)) ≤ -Real.log (1 - Real.exp (-x)) := by
        nlinarith
      unfold psiObj CensoredFlow.mutualInfo
      nlinarith
    linarith
  exact ⟨hstrict, hcont, hpos_large, hneg⟩

/-- Existence and uniqueness of the positive zero `b_N(q)` of `Ψ_N(x)` (Theorem 5(1)). -/
theorem theorem5_clipped_unique_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃! b : ℝ, 0 < b ∧ PsiN q N b = 0 := by
  obtain ⟨hstrict, hcont, hpos, hneg⟩ := psiN_properties hq0 hq1 hN
  obtain ⟨x₁, hx₁_pos, hx₁_gt⟩ := hpos 1
  obtain ⟨x₂, hx₂_pos, hx₂_lt⟩ := hneg
  have hx12 : x₁ < x₂ := by
    by_contra hge; push_neg at hge
    rcases hge.eq_or_lt with rfl | hlt
    · linarith
    · have := hstrict hx₂_pos hx₁_pos hlt; linarith
  have hcont_Icc : ContinuousOn (PsiN q N) (Set.Icc x₁ x₂) :=
    hcont.mono (fun t ht => lt_of_lt_of_le hx₁_pos ht.1)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (PsiN q N x₂) (PsiN q N x₁) := ⟨hx₂_lt.le, by linarith⟩
  obtain ⟨b, hb_Icc, hb0⟩ := intermediate_value_Icc' hx12.le hcont_Icc h0_mem
  refine ⟨b, ⟨lt_of_lt_of_le hx₁_pos hb_Icc.1, hb0⟩, fun b' ⟨hb'_pos, hb'0⟩ => ?_⟩
  rcases lt_trichotomy b' b with hlt | heq | hgt
  · have := hstrict hb'_pos (lt_of_lt_of_le hx₁_pos hb_Icc.1) hlt; linarith
  · exact heq
  · have := hstrict (lt_of_lt_of_le hx₁_pos hb_Icc.1) hb'_pos hgt; linarith

/-- The clipped capacity `b_N(q)` defined as the unique positive zero of `Ψ_N`. -/
def clippedCapNats (q : ℝ) (N : ℕ) : ℝ :=
  if h : 0 < q ∧ q < 1 ∧ 1 ≤ N then
    Classical.choose (theorem5_clipped_unique_zero h.1 h.2.1 h.2.2)
  else 0

/-- Core algebraic step of Theorem 5(2): the exponential error bound `δ_N(q)` from the
max-coupling `T = max(T', G)` inequalities (Eq. (35)). -/
theorem theorem5_exponential_error_step {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    {c I_clip E_clip I_phys E_phys H_cond pB : ℝ}
    (hc_pos : 0 < c) (hc_lt : c < Real.log 2)
    (hE_clip_ge : (1 - (1 - q) ^ (N + 1)) / q ≤ E_clip)
    (hE_diff : E_phys - E_clip ≤ (1 - q) ^ (N + 1) / q)
    (hI_phys : I_phys ≤ c * E_phys)
    (hI_clip : I_clip ≤ I_phys + H_cond)
    (hpB0 : 0 ≤ pB) (hpB_le : pB ≤ (1 - q) ^ (N + 1))
    (hH_cond : H_cond ≤ pB * (1 - Real.log pB) + (1 - q) ^ (N + 1) * Real.log (1 / q)) :
    I_clip / E_clip - c ≤ deltaN q N := by
  set eps := (1 - q) ^ (N + 1)
  have hrpos : 0 < 1 - q := by linarith
  have heps_pos : 0 < eps := pow_pos hrpos (N + 1)
  have heps_lt1 : eps < 1 := pow_lt_one₀ hrpos.le (by linarith) (Nat.succ_ne_zero N)
  have hE_clip_pos : 0 < E_clip := lt_of_lt_of_le (div_pos (by linarith) hq0) hE_clip_ge
  -- pB * (1 - log pB) ≤ eps * (1 - log eps) since u ↦ u(1 - log u) = u(log(1/u) + 1) is increasing on (0, 1]
  have hpB_bound : pB * (1 - Real.log pB) ≤ eps * (1 - Real.log eps) := by
    rcases hpB0.eq_or_lt with rfl | hpB_pos
    · simp; have : Real.log eps < 0 := Real.log_neg heps_pos heps_lt1; nlinarith
    · -- Use mul_log_inv_add_one_mono? Let's prove directly via deriv (1 - log t - 1) = -log t ≥ 0 on (0, 1]!
      have hcont : ContinuousOn (fun t : ℝ => t * (1 - Real.log t)) (Set.Icc pB eps) := by
        have heq : (fun t : ℝ => t * (1 - Real.log t)) = fun t => t - t * Real.log t := by ext t; ring
        rw [heq]; exact (continuous_id.sub Real.continuous_mul_log).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo pB eps, HasDerivAt (fun s => s * (1 - Real.log s)) (-Real.log t) t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hpB_pos ht.1
        have h1 : HasDerivAt (fun s => 1 - Real.log s) (-(t⁻¹)) t := by
          simpa using (Real.hasDerivAt_log ht_pos.ne').const_sub (1 : ℝ)
        have h2 := (hasDerivAt_id t).mul h1
        have hfun : (fun s => s * (1 - Real.log s)) = id * (fun s => 1 - Real.log s) := rfl
        rw [hfun]; convert h2 using 1; simp only [id_eq]; field_simp [ht_pos.ne']; ring
      have hnonneg : ∀ t ∈ Set.Ioo pB eps, 0 ≤ -Real.log t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hpB_pos ht.1
        have ht_le1 : t ≤ 1 := le_trans ht.2.le heps_lt1.le
        linarith [Real.log_nonpos ht_pos.le ht_le1]
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc pB eps) hcont
        (fun t ht => (hderiv t (by simpa [interior_Icc] using ht)).hasDerivWithinAt)
        (fun t ht => hnonneg t (by simpa [interior_Icc] using ht))
        (Set.left_mem_Icc.mpr hpB_le) (Set.right_mem_Icc.mpr hpB_le) hpB_le
  have hH_le : H_cond ≤ eps * (1 - Real.log eps + Real.log (1 / q)) := by linarith
  have hnum_le : I_clip - c * E_clip ≤
      (eps / q) * Real.log 2 + eps * (1 - Real.log eps + Real.log (1 / q)) := by
    have h1 : I_clip - c * E_clip ≤ c * (E_phys - E_clip) + H_cond := by linarith
    have h2 : c * (E_phys - E_clip) ≤ Real.log 2 * (eps / q) := by
      have h3 : c * (E_phys - E_clip) ≤ c * (eps / q) := mul_le_mul_of_nonneg_left hE_diff hc_pos.le
      have h4 : c * (eps / q) ≤ Real.log 2 * (eps / q) := mul_le_mul_of_nonneg_right hc_lt.le (by positivity)
      linarith
    linarith
  have hnum_nonneg : 0 ≤ (eps / q) * Real.log 2 + eps * (1 - Real.log eps + Real.log (1 / q)) := by
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hlogeps : Real.log eps < 0 := Real.log_neg heps_pos heps_lt1
    have hlogq : 0 < Real.log (1 / q) := Real.log_pos ((one_lt_div hq0).mpr hq1)
    have hpos_br : 0 < 1 - Real.log eps + Real.log (1 / q) := by linarith
    positivity
  have hdiv : (I_clip - c * E_clip) / E_clip ≤
      ((eps / q) * Real.log 2 + eps * (1 - Real.log eps + Real.log (1 / q))) / ((1 - eps) / q) := by
    calc (I_clip - c * E_clip) / E_clip
        ≤ ((eps / q) * Real.log 2 + eps * (1 - Real.log eps + Real.log (1 / q))) / E_clip :=
          div_le_div_of_nonneg_right hnum_le hE_clip_pos.le
      _ ≤ ((eps / q) * Real.log 2 + eps * (1 - Real.log eps + Real.log (1 / q))) / ((1 - eps) / q) :=
          div_le_div_of_nonneg_left hnum_nonneg (div_pos (by linarith) hq0) hE_clip_ge
  have hlhs : (I_clip - c * E_clip) / E_clip = I_clip / E_clip - c := by
    field_simp [hE_clip_pos.ne']
  have hrhs : ((eps / q) * Real.log 2 + eps * (1 - Real.log eps + Real.log (1 / q))) / ((1 - eps) / q) =
      deltaN q N := by
    unfold deltaN
    change ((eps / q) * Real.log 2 + eps * (1 - Real.log eps + Real.log (1 / q))) / ((1 - eps) / q) =
      (eps / (1 - eps)) * (Real.log 2 + q * (1 - Real.log eps + Real.log (1 / q)))
    field_simp [hq0.ne', (show 1 - eps ≠ 0 by linarith)]
  linarith

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity
