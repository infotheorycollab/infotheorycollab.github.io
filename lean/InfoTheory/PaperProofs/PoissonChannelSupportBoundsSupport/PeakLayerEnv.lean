/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaBulkBounds
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LowerBoundDeconv
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthCore
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Peak-Layer Measure, Non-Degeneracy, Quadratic Log Envelope & Analytic Growth (Theorems 4 & 6)

Establishes the uniform peak-layer estimates of Section IV (eqs. (32)–(34)) of
`paper/poisson-channel-support-bounds/main.tex`, uniformly in `λ₀ ≥ 0` and `A > 0`
for `B = A + λ₀ ≥ B₀`:
1. `peakMeasure opt`: pushforward of `opt.rescaledInput` under `u ↦ (B - u) / √B`.
2. `peakMeasure_unitCell_le`: uniformly bounded unit-cell masses `≤ 3 e` on `[0, √B / 2]`.
3. `peakMeasure_nondeg`: uniform non-degeneracy `peakMeasure opt (Icc 0 H) ≥ b > 0`
   for absolute constants `H, b > 0` and `B ≥ B₀`.
4. `peak_quad_log_envelope` (eq. (32)):
   `|log (√B q_A(y))| + |log (√B p_B(y))| ≤ C₃ (1 + t_y^2)` for all `y : ℕ`.
5. `peakAnalyticGap_analytic_and_growth` (eqs. (33)–(34)):
   analyticity of `peakAnalyticGap opt` on `closedBall (-1) (γ √B)`, real-axis KKT identity,
   and complex growth `‖peakAnalyticGap opt x‖ ≤ C_γ (1 + ‖x‖^2) exp(‖u‖ - u.re)`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory Complex Metric
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Definitions -/

/-- Inward peak coordinate `x(u) = (B - u) / √B` where `B = A + λ₀`. -/
noncomputable def peakCoord (B u : ℝ) : ℝ := (B - u) / Real.sqrt B

/-- Pushed-forward rescaled optimal input measure `μ_B` in the inward peak coordinate
    `x = (B - u) / √B` on `[0, ∞)`. -/
noncomputable def peakMeasure {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) : Measure ℝ :=
  ∑ i : Fin opt.k,
    ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) •
      Measure.dirac (peakCoord (A + lam₀) (opt.pts i + lam₀))

/-- Scaled optimal output `q_B(y) = √B * q_A(y)`. -/
noncomputable def peakScaledQ {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) (y : ℕ) : ℝ :=
  Real.sqrt (A + lam₀) * opt.rescaledQ y

/-- Peak-anchored complex KKT gap function `F_B(x)` (eq. (33)) at `u = B - x √B`:
    `F_B(x) = u log(u / B) - u + B + ∑' y, p_u(y) * (log(√B p_B(y)) - log(√B q_A(y)))`. -/
noncomputable def peakAnalyticGap {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) (x : ℂ) : ℂ :=
  let B : ℝ := A + lam₀
  let u : ℂ := (B : ℂ) - x * (Real.sqrt B : ℂ)
  u * Complex.log (u / (B : ℂ)) - u + (B : ℂ) +
    ∑' y : ℕ, complexPoissonPmf u y *
      ((Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ opt y) : ℝ) : ℂ)

lemma peakMeasure_apply_set {lam₀ A : ℝ} (opt : ShamaiOptimizer lam₀ A) {s : Set ℝ} (hs : MeasurableSet s) :
    peakMeasure opt s =
      ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord (A + lam₀) (opt.pts i + lam₀) ∈ s),
        ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) := by
  unfold peakMeasure
  have hsum : ∀ (t : Finset (Fin opt.k)),
      (∑ i ∈ t, ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) •
        Measure.dirac (peakCoord (A + lam₀) (opt.pts i + lam₀))) s =
      ∑ i ∈ t.filter (fun i : Fin opt.k => peakCoord (A + lam₀) (opt.pts i + lam₀) ∈ s),
        ENNReal.ofReal (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Measure.add_apply, ih, Finset.filter_cons, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hs]
      by_cases h : peakCoord (A + lam₀) (opt.pts a + lam₀) ∈ s
      · rw [if_pos h, Finset.sum_cons, Set.indicator_of_mem h, Pi.one_apply, mul_one]
      · rw [if_neg h, Set.indicator_of_notMem h, mul_zero, zero_add]
  exact hsum Finset.univ

lemma peakMeasure_Iio_zero {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) : peakMeasure opt (Iio 0) = 0 := by
  rw [peakMeasure_apply_set opt measurableSet_Iio]
  refine Finset.sum_eq_zero fun i hi => ?_
  exfalso
  have hmem := (Finset.mem_filter.mp hi).2
  have h1 : 0 ≤ peakCoord (A + lam₀) (opt.pts i + lam₀) := by
    unfold peakCoord
    exact div_nonneg (by linarith [(opt.pts_mem i).2]) (Real.sqrt_nonneg _)
  exact not_lt.mpr h1 hmem

/-! ## 2. Uniform Unit-Cell Mass Bound on `[0, √B / 2]` -/

/-- On `0 ≤ x ≤ √B / 2`, each unit interval `[a, a + 1)` in `peakCoord` spans at most `3`
    unit root cells `unitCell j`, so `peakMeasure opt (Ico a (a + 1)) ≤ 3 e`. -/
theorem peakMeasure_Ico_le {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a + 1 ≤ Real.sqrt (A + lam₀) / 2) :
    peakMeasure opt (Ico a (a + 1)) ≤ ENNReal.ofReal (3 * Real.exp 1) := by
  set B := A + lam₀
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  -- For `u = B - x √B` with `x ∈ [a, a + 1) ⊆ [0, √B / 2]`, `u ∈ [B / 2, B]`.
  -- Moreover, `rootCoord (B - a √B) - rootCoord (B - (a + 1) √B) ≤ √2 < 2`!
  set u_lo := B - (a + 1) * Real.sqrt B
  set u_hi := B - a * Real.sqrt B
  have hulo_ge : B / 2 ≤ u_lo := by
    dsimp only [u_lo]
    have h1 : (a + 1) * Real.sqrt B ≤ (Real.sqrt B / 2) * Real.sqrt B :=
      mul_le_mul_of_nonneg_right ha1 hrtB_pos.le
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt hB_pos.le] at h1
    linarith
  have hulo_pos : 0 < u_lo := by linarith
  have hdiff_r : rootCoord u_hi - rootCoord u_lo ≤ 2 := by
    unfold rootCoord
    have hmul : (Real.sqrt u_hi - Real.sqrt u_lo) * (Real.sqrt u_hi + Real.sqrt u_lo) = Real.sqrt B := by
      have hsq : (Real.sqrt u_hi - Real.sqrt u_lo) * (Real.sqrt u_hi + Real.sqrt u_lo) =
          Real.sqrt u_hi ^ 2 - Real.sqrt u_lo ^ 2 := by ring
      rw [hsq, Real.sq_sqrt (by dsimp [u_hi, u_lo]; linarith), Real.sq_sqrt hulo_pos.le]
      dsimp only [u_hi, u_lo]; ring
    have hsum_ge : Real.sqrt B ≤ Real.sqrt u_hi + Real.sqrt u_lo := by
      have h1 : Real.sqrt (B / 2) ≤ Real.sqrt u_lo := Real.sqrt_le_sqrt hulo_ge
      have h2 : Real.sqrt (B / 2) ≤ Real.sqrt u_hi := Real.sqrt_le_sqrt (by dsimp [u_hi, u_lo]; linarith)
      have h3 : Real.sqrt B ≤ 2 * Real.sqrt (B / 2) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      linarith
    have hsub_le : Real.sqrt u_hi - Real.sqrt u_lo ≤ 1 := by
      nlinarith [Real.sqrt_nonneg u_hi, Real.sqrt_nonneg u_lo]
    linarith
  set j₀ : ℕ := Nat.floor (rootCoord u_lo)
  -- Every `i` with `peakCoord B (opt.pts i + lam₀) ∈ Ico a (a + 1)` has `floor (rootCoord (opt.pts i + lam₀)) ∈ {j₀, j₀ + 1, j₀ + 2}`!
  have hmem_cells : ∀ i : Fin opt.k, peakCoord B (opt.pts i + lam₀) ∈ Ico a (a + 1) →
      opt.pts i + lam₀ ∈ unitCell j₀ ∨ opt.pts i + lam₀ ∈ unitCell (j₀ + 1) ∨
        opt.pts i + lam₀ ∈ unitCell (j₀ + 2) := by
    intro i hi
    have h1 : a ≤ (B - (opt.pts i + lam₀)) / Real.sqrt B := hi.1
    have h2 : (B - (opt.pts i + lam₀)) / Real.sqrt B < a + 1 := hi.2
    rw [le_div_iff₀ hrtB_pos] at h1
    rw [div_lt_iff₀ hrtB_pos] at h2
    have hu_lo : u_lo < opt.pts i + lam₀ := by dsimp [u_lo]; linarith
    have hu_hi : opt.pts i + lam₀ ≤ u_hi := by dsimp [u_hi]; linarith
    have hr_lo : rootCoord u_lo ≤ rootCoord (opt.pts i + lam₀) := by
      unfold rootCoord; gcongr
    have hr_hi : rootCoord (opt.pts i + lam₀) ≤ rootCoord u_hi := by
      unfold rootCoord; gcongr
    set m : ℕ := Nat.floor (rootCoord (opt.pts i + lam₀))
    have hm_ge : j₀ ≤ m := Nat.floor_mono hr_lo
    have hm_le : m ≤ j₀ + 2 := by
      have hfl1 : (m : ℝ) ≤ rootCoord (opt.pts i + lam₀) := Nat.floor_le (by unfold rootCoord; positivity)
      have hfl2 : rootCoord u_lo < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlt : (m : ℝ) < (j₀ : ℝ) + 3 := by linarith
      exact_mod_cast (show (m : ℕ) < j₀ + 3 by exact_mod_cast (by push_cast; linarith : (m : ℝ) < ((j₀ + 3 : ℕ) : ℝ))) |> Nat.lt_succ_iff.mp
    have hin_m : opt.pts i + lam₀ ∈ unitCell m := by
      refine ⟨add_nonneg (opt.pts_mem i).1 hlam, Nat.floor_le (by unfold rootCoord; positivity),
        Nat.lt_floor_add_one _⟩
    have hcases : m = j₀ ∨ m = j₀ + 1 ∨ m = j₀ + 2 := by omega
    rcases hcases with hm | hm | hm
    · rw [← hm]; exact Or.inl hin_m
    · rw [← hm]; exact Or.inr (Or.inl hin_m)
    · rw [← hm]; exact Or.inr (Or.inr hin_m)
  rw [peakMeasure_apply_set opt measurableSet_Ico]
  have hsum_real : ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Ico a (a + 1)),
      Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i ≤ 3 * Real.exp 1 := by
    let f : Fin opt.k → ℝ := fun i => Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i
    have hf_nn : ∀ i, 0 ≤ f i := fun i => mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i)
    have hsub : Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Ico a (a + 1)) ⊆
        (Finset.univ.filter (fun i => opt.pts i + lam₀ ∈ unitCell j₀)) ∪
        ((Finset.univ.filter (fun i => opt.pts i + lam₀ ∈ unitCell (j₀ + 1))) ∪
         (Finset.univ.filter (fun i => opt.pts i + lam₀ ∈ unitCell (j₀ + 2)))) := by
      intro i hi
      rcases hmem_cells i (Finset.mem_filter.mp hi).2 with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
    have hc0 := opt.rootCellMass_le hlam hA j₀
    have hc1 := opt.rootCellMass_le hlam hA (j₀ + 1)
    have hc2 := opt.rootCellMass_le hlam hA (j₀ + 2)
    rw [Finset.mul_sum] at hc0 hc1 hc2
    have hunion_le : ∀ s t : Finset (Fin opt.k), ∑ i ∈ s ∪ t, f i ≤ (∑ i ∈ s, f i) + ∑ i ∈ t, f i := fun s t => by
      have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
      have hnn : 0 ≤ ∑ i ∈ s ∩ t, f i := Finset.sum_nonneg fun i _ => hf_nn i
      linarith
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Ico a (a + 1)), f i
        ≤ ∑ i ∈ (Finset.univ.filter (fun i => opt.pts i + lam₀ ∈ unitCell j₀)) ∪
            ((Finset.univ.filter (fun i => opt.pts i + lam₀ ∈ unitCell (j₀ + 1))) ∪
             (Finset.univ.filter (fun i => opt.pts i + lam₀ ∈ unitCell (j₀ + 2)))), f i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hf_nn i
      _ ≤ (∑ i ∈ Finset.univ.filter (fun i => opt.pts i + lam₀ ∈ unitCell j₀), f i) +
          ((∑ i ∈ Finset.univ.filter (fun i => opt.pts i + lam₀ ∈ unitCell (j₀ + 1)), f i) +
           (∑ i ∈ Finset.univ.filter (fun i => opt.pts i + lam₀ ∈ unitCell (j₀ + 2)), f i)) :=
          (hunion_le _ _).trans (add_le_add le_rfl (hunion_le _ _))
      _ ≤ 3 * Real.exp 1 := by linarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i))]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (Finset.sum_congr (by ext i; simp [B]) fun _ _ => rfl).trans_le hsum_real

/-! ## 3. Uniform Non-Degeneracy `peakMeasure opt (Icc 0 H) ≥ b > 0` -/

/-- Existence of a count `y₀` within `2 √B` of `B` where `√B * q_A(y₀)` is uniformly bounded below
    by an absolute constant `ε₀ > 0` (for all `B = A + λ₀ ≥ 16`, uniformly in `λ₀ ≥ 0`). -/
theorem exists_peak_output_lb :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (hB : 16 ≤ A + lam₀)
        (opt : ShamaiOptimizer lam₀ A),
        ∃ y₀ : ℕ, |(y₀ : ℝ) - (A + lam₀)| ≤ 2 * Real.sqrt (A + lam₀) ∧
          ε₀ ≤ peakScaledQ opt y₀ := by
  obtain ⟨M, hM1, hM_dom⟩ := exists_global_dom_const
  obtain ⟨c_q, hcq_pos, hcq_lb⟩ := digammaWeight_ge_inv_one_add_sqrt
  set ε₀ : ℝ := (c_q / 4) * Real.exp (-2 * Real.log M)
  refine ⟨ε₀, by positivity, fun {lam₀ A} hlam hA hB opt => ?_⟩
  set B := A + lam₀
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hrtB_ge4 : 4 ≤ Real.sqrt B := by rw [Real.le_sqrt (by norm_num) hB_pos.le]; linarith
  -- At the peak atom `u = B`, `∑' y, p_B(y) * opt.logRatio y = digammaDualGap B ≥ 0`!
  obtain ⟨iA, hiA⟩ := opt.endpoints.2
  have hkktB := (opt.kkt_logRatio hlam hA).2 iA
  rw [hiA] at hkktB
  have hd_nn : 0 ≤ digammaDualGap B := digammaDualGap_nonneg hB_pos.le
  -- Let `S = {y ∈ range (⌊B + 2√B⌋ + 1) | |y - B| ≤ 2√B}`.
  set N_hi : ℕ := Nat.floor (B + 2 * Real.sqrt B) + 1
  set S : Finset ℕ := (Finset.range N_hi).filter (fun y => |(y : ℝ) - B| ≤ 2 * Real.sqrt B)
  -- Chebyshev: `∑_{y ∉ S} p_B(y) ≤ B / (2√B)^2 = 1/4`, so `∑_{y ∈ S} p_B(y) ≥ 3/4`!
  have hS_mass : (3 / 4 : ℝ) ≤ ∑ y ∈ S, poissonPmf B y := by
    have hsum1 := poissonPmf_hasSum_one hB_pos.le
    have hvar : HasSum (fun y : ℕ => poissonPmf B y * ((y : ℝ) - B) ^ 2) B := by
      have h0 := poissonPmf_hasSum_one hB_pos.le
      have h1 := poissonPmf_hasSum_mean hB_pos.le
      have h2 : HasSum (fun y : ℕ => poissonPmf B y * ((y : ℝ) * ((y : ℝ) - 1))) (B ^ 2) := by
        rw [← hasSum_nat_add_iff' 2]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
          zero_mul, sub_self, mul_zero, add_zero, sub_zero]
        have h := h0.mul_left (B ^ 2); rw [mul_one] at h
        refine h.congr_fun fun k => ?_
        unfold poissonPmf
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hk3 : (k.factorial : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      have hcomb := (h2.add h1).add ((h1.mul_left (-2 * B)).add (h0.mul_left (B ^ 2)))
      have hval : B ^ 2 + B + (-2 * B * B + B ^ 2 * 1) = B := by ring
      rw [hval] at hcomb
      refine hcomb.congr_fun fun y => by ring
    have htail : ∑' y : ℕ, (if y ∈ S then (0 : ℝ) else poissonPmf B y) ≤ 1 / 4 := by
      have hle : ∀ y : ℕ, (if y ∈ S then (0 : ℝ) else poissonPmf B y) ≤
          (1 / (4 * B)) * (poissonPmf B y * ((y : ℝ) - B) ^ 2) := by
        intro y
        split_ifs with hy
        · exact mul_nonneg (by positivity) (mul_nonneg (poissonPmf_nonneg hB_pos.le y) (sq_nonneg _))
        · have hgt : 2 * Real.sqrt B < |(y : ℝ) - B| := by
            by_contra hle'
            push Not at hle'
            have hy_lt : y < N_hi := by
              have h1 : (y : ℝ) ≤ B + 2 * Real.sqrt B := by linarith [(abs_le.mp hle').2]
              have h2 : y ≤ Nat.floor (B + 2 * Real.sqrt B) := Nat.le_floor h1
              omega
            exact hy (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hle'⟩)
          have hsq : 4 * B ≤ ((y : ℝ) - B) ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) hgt.le 2
            rw [mul_pow, Real.sq_sqrt hB_pos.le, sq_abs] at h1; linarith
          have hdiv : 1 ≤ (1 / (4 * B)) * ((y : ℝ) - B) ^ 2 := by
            rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact hsq
          calc poissonPmf B y = poissonPmf B y * 1 := (mul_one _).symm
            _ ≤ poissonPmf B y * ((1 / (4 * B)) * ((y : ℝ) - B) ^ 2) :=
              mul_le_mul_of_nonneg_left hdiv (poissonPmf_nonneg hB_pos.le y)
            _ = (1 / (4 * B)) * (poissonPmf B y * ((y : ℝ) - B) ^ 2) := by ring
      have hsum_if : Summable (fun y : ℕ => if y ∈ S then (0 : ℝ) else poissonPmf B y) :=
        Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact le_rfl; exact poissonPmf_nonneg hB_pos.le y])
          (fun y => by split_ifs <;> [exact poissonPmf_nonneg hB_pos.le y; exact le_rfl]) hsum1.summable
      calc ∑' y : ℕ, (if y ∈ S then (0 : ℝ) else poissonPmf B y)
          ≤ ∑' y : ℕ, (1 / (4 * B)) * (poissonPmf B y * ((y : ℝ) - B) ^ 2) :=
            hsum_if.tsum_le_tsum hle (hvar.summable.mul_left _)
        _ = (1 / (4 * B)) * B := by rw [tsum_mul_left, hvar.tsum_eq]
        _ = 1 / 4 := by field_simp [hB_pos.ne']
    have hsplit : (∑ y ∈ S, poissonPmf B y) + ∑' y : ℕ, (if y ∈ S then (0 : ℝ) else poissonPmf B y) = 1 := by
      have h1 : HasSum (fun y : ℕ => if y ∈ S then poissonPmf B y else 0) (∑ y ∈ S, poissonPmf B y) := by
        simpa [Finset.sum_ite_mem] using hasSum_sum_of_ne_finset_zero (s := S)
          (f := fun y : ℕ => if y ∈ S then poissonPmf B y else 0) (fun y hy => if_neg hy)
      have h2 : HasSum (fun y : ℕ => if y ∈ S then (0 : ℝ) else poissonPmf B y)
          (∑' y : ℕ, if y ∈ S then (0 : ℝ) else poissonPmf B y) :=
        (Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact le_rfl; exact poissonPmf_nonneg hB_pos.le y])
          (fun y => by split_ifs <;> [exact poissonPmf_nonneg hB_pos.le y; exact le_rfl]) hsum1.summable).hasSum
      have hadd := h1.add h2
      have hfun : (fun y : ℕ => (if y ∈ S then poissonPmf B y else 0) + (if y ∈ S then 0 else poissonPmf B y)) =
          poissonPmf B := by ext y; split_ifs <;> ring
      rw [hfun] at hadd
      exact hadd.unique hsum1
    linarith
  -- By contradiction: suppose `peakScaledQ opt y < ε₀` for every `y ∈ S`!
  by_contra hall
  push Not at hall
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM1
  have hratio_le_M : ∀ y : ℕ, opt.logRatio y ≤ Real.log M := fun y => by
    unfold ShamaiOptimizer.logRatio
    exact Real.log_le_log (div_pos (opt.rescaledQ_pos hlam hA y) (digammaWeight_pos y))
      ((div_le_iff₀ (digammaWeight_pos y)).mpr (hM_dom hlam hA opt y))
  have hratio_S : ∀ y ∈ S, opt.logRatio y ≤ -2 * Real.log M := by
    intro y hy
    have hy_bd := (Finset.mem_filter.mp hy).2
    have hlt := hall y hy_bd
    have hq_lb : c_q / (4 * Real.sqrt B) ≤ digammaWeight y := by
      have h1 := hcq_lb y
      have h1rt : 1 + Real.sqrt (y : ℝ) ≤ 4 * Real.sqrt B := by
        have hy_le : (y : ℝ) ≤ 2 * B := by
          have : (y : ℝ) ≤ B + 2 * Real.sqrt B := by linarith [(abs_le.mp hy_bd).2]
          nlinarith [Real.sq_sqrt hB_pos.le]
        have hrt_y : Real.sqrt (y : ℝ) ≤ 2 * Real.sqrt B := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt hB_pos.le]; linarith
        linarith
      calc c_q / (4 * Real.sqrt B) ≤ c_q / (1 + Real.sqrt (y : ℝ)) :=
            div_le_div_of_nonneg_left hcq_pos.le (by positivity) h1rt
        _ ≤ digammaWeight y := h1
    have hdiv_le : opt.rescaledQ y / digammaWeight y ≤ Real.exp (-2 * Real.log M) := by
      have hqA_lt : opt.rescaledQ y < ε₀ / Real.sqrt B := by
        rw [lt_div_iff₀ hrtB_pos]; unfold peakScaledQ at hlt; linarith
      calc opt.rescaledQ y / digammaWeight y
          ≤ (ε₀ / Real.sqrt B) / (c_q / (4 * Real.sqrt B)) :=
            div_le_div₀ (by positivity) hqA_lt.le (by positivity) hq_lb
        _ = Real.exp (-2 * Real.log M) := by
            dsimp only [ε₀]; field_simp [hrtB_pos.ne', hcq_pos.ne']
    unfold ShamaiOptimizer.logRatio
    calc Real.log (opt.rescaledQ y / digammaWeight y)
        ≤ Real.log (Real.exp (-2 * Real.log M)) :=
          Real.log_le_log (div_pos (opt.rescaledQ_pos hlam hA y) (digammaWeight_pos y)) hdiv_le
      _ = -2 * Real.log M := Real.log_exp _
  have htsum_le : ∑' y : ℕ, poissonPmf B y * opt.logRatio y ≤ -(1 / 2 : ℝ) * Real.log M := by
    have hsumm := (opt.poissonKL_eq_digamma_sub_logRatio hlam hA hB_pos.le).1
    have hdom_sum : Summable (fun y : ℕ => poissonPmf B y * (if y ∈ S then -2 * Real.log M else Real.log M)) := by
      refine Summable.of_norm_bounded (g := fun y => poissonPmf B y * (2 * Real.log M))
        ((poissonPmf_hasSum_one hB_pos.le).summable.mul_right _) fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonPmf_nonneg hB_pos.le y)]
      apply mul_le_mul_of_nonneg_left _ (poissonPmf_nonneg hB_pos.le y)
      split_ifs <;> [rw [abs_of_nonpos (by linarith)]; rw [abs_of_pos hlogM_pos]] <;> linarith
    have hle_pt : ∀ y : ℕ, poissonPmf B y * opt.logRatio y ≤
        poissonPmf B y * (if y ∈ S then -2 * Real.log M else Real.log M) := fun y => by
      apply mul_le_mul_of_nonneg_left _ (poissonPmf_nonneg hB_pos.le y)
      split_ifs with hy
      · exact hratio_S y hy
      · exact hratio_le_M y
    have heq_tsum : ∑' y : ℕ, poissonPmf B y * (if y ∈ S then -2 * Real.log M else Real.log M) =
        Real.log M - 3 * Real.log M * ∑ y ∈ S, poissonPmf B y := by
      have h1 : HasSum (fun y : ℕ => poissonPmf B y * Real.log M) (1 * Real.log M) :=
        (poissonPmf_hasSum_one hB_pos.le).mul_right (Real.log M)
      have h2 : HasSum (fun y : ℕ => if y ∈ S then poissonPmf B y * (3 * Real.log M) else 0)
          (∑ y ∈ S, poissonPmf B y * (3 * Real.log M)) := by
        simpa [Finset.sum_ite_mem] using hasSum_sum_of_ne_finset_zero (s := S)
          (f := fun y : ℕ => if y ∈ S then poissonPmf B y * (3 * Real.log M) else 0) (fun y hy => if_neg hy)
      have hsub := h1.sub h2
      rw [one_mul, ← Finset.sum_mul, mul_comm (∑ y ∈ S, poissonPmf B y)] at hsub
      refine (hsub.congr_fun fun y => ?_).tsum_eq
      split_ifs <;> ring
    calc ∑' y : ℕ, poissonPmf B y * opt.logRatio y
        ≤ ∑' y : ℕ, poissonPmf B y * (if y ∈ S then -2 * Real.log M else Real.log M) :=
          hsumm.tsum_le_tsum hle_pt hdom_sum
      _ = Real.log M - 3 * Real.log M * ∑ y ∈ S, poissonPmf B y := heq_tsum
      _ ≤ -(1 / 2 : ℝ) * Real.log M := by nlinarith
  linarith

set_option maxHeartbeats 800000 in
/-- **Uniform Peak-Layer Non-Degeneracy:**
    There exist absolute constants `H, b > 0` and `B₀ ≥ 16` such that for all `λ₀ ≥ 0`, `A > 0`
    with `B = A + λ₀ ≥ B₀`, and every `opt : ShamaiOptimizer lam₀ A`,
    `peakMeasure opt (Icc 0 H) ≥ b`. -/
theorem peakMeasure_nondeg :
    ∃ (H b B₀ : ℝ), 0 < H ∧ 0 < b ∧ 16 ≤ B₀ ∧
      ∀ {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (hB : B₀ ≤ A + lam₀)
        (opt : ShamaiOptimizer lam₀ A),
        ENNReal.ofReal b ≤ peakMeasure opt (Icc 0 H) := by
  obtain ⟨ε₀, hε₀_pos, hy₀_all⟩ := exists_peak_output_lb
  -- Tail sum over root cells at distance `≥ K` from `m = ⌊2 √y₀⌋`:
  -- By `poissonPmf_le_diag_exp` and `rootCellMass_le`, each cell at distance `d ≥ 1` contributes
  -- at most `√B * p_{y₀}(y₀) * e * exp(-(d - 1)^2 / 4)`.
  -- For `B ≥ 16` and `|y₀ - B| ≤ 2√B`, `y₀ ≥ B / 2`, so `√B * p_{y₀}(y₀) ≤ √B / √(2π y₀) ≤ 1`!
  -- Choose `K : ℕ` large enough that `2 * e * ∑_{d ≥ K} exp(-(d - 1)^2 / 4) ≤ ε₀ / 2`!
  -- Even simpler: for `d ≥ K ≥ 3`, `(d - 1)^2 / 4 ≥ d / 2`, so `∑_{d ≥ K} exp(-(d-1)^2/4) ≤ 2 exp(-K/2)`.
  set K : ℕ := max 6 (Nat.ceil (2 * Real.log (24 * Real.exp 1 / ε₀)) + 2)
  set H : ℝ := 2 * (K : ℝ) + 10
  set B₀ : ℝ := max 64 ((4 * H) ^ 2)
  refine ⟨H, ε₀ / 8, B₀, by dsimp [H]; positivity, by positivity, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro lam₀ A hlam hA hB opt
  set B := A + lam₀
  have hB64 : 64 ≤ B := (le_max_left _ _).trans hB
  have hB16 : 16 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hrtB_ge4H : 4 * H ≤ Real.sqrt B := by
    rw [Real.le_sqrt (by dsimp [H]; positivity) hB_pos.le]
    exact (le_max_right _ _).trans hB
  obtain ⟨y₀, hy₀_near, hy₀_lb⟩ := hy₀_all hlam hA hB16 opt
  have hy₀_ge : B / 2 ≤ (y₀ : ℝ) := by
    have h1 : B - 2 * Real.sqrt B ≤ (y₀ : ℝ) := by linarith [(abs_le.mp hy₀_near).1]
    have h2 : 8 ≤ Real.sqrt B := by rw [Real.le_sqrt (by norm_num) hB_pos.le]; linarith
    nlinarith [Real.sq_sqrt hB_pos.le]
  have hy₀_pos : (0 : ℝ) < (y₀ : ℝ) := by linarith
  -- `√B * poissonPmf y₀ y₀ ≤ 4`:
  have hdiag_bd : Real.sqrt B * poissonPmf (y₀ : ℝ) y₀ ≤ 4 := by
    have h1 := poissonPmf_diag_le y₀
    have h2 : Real.sqrt B ≤ 2 * Real.sqrt (y₀ : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hy₀_pos.le]; linarith
    have h3 : 2 / (1 + Real.sqrt (y₀ : ℝ)) ≤ 2 / Real.sqrt (y₀ : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hy₀_pos) (by linarith)
    calc Real.sqrt B * poissonPmf (y₀ : ℝ) y₀
        ≤ (2 * Real.sqrt (y₀ : ℝ)) * (2 / Real.sqrt (y₀ : ℝ)) :=
          mul_le_mul h2 (h1.trans h3) (poissonPmf_nonneg hy₀_pos.le y₀) (by positivity)
      _ = 4 := by field_simp [(Real.sqrt_pos.mpr hy₀_pos).ne']; ring
  -- Split `peakScaledQ opt y₀ = ∑_{x_i ≤ H} + ∑_{x_i > H}`!
  have hq_eq : peakScaledQ opt y₀ =
      (∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ≤ H),
        Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * (Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => ¬ peakCoord B (opt.pts i + lam₀) ≤ H),
        Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * (Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
    unfold peakScaledQ ShamaiOptimizer.rescaledQ ShamaiOptimizer.optQ outputPmf
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Near sum `≤ 4 * ∑_{x_i ≤ H} e^{C_A} w_i`:
  have hnear_le : (∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ≤ H),
      Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * (Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀)) ≤
      4 * (∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Icc 0 H),
        Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) := by
    rw [Finset.mul_sum]
    have hfilt_eq : Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ≤ H) =
        Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Icc 0 H) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc]
      exact ⟨fun h => ⟨div_nonneg (by dsimp [B]; linarith [(opt.pts_mem i).2]) hrtB_pos.le, h⟩, fun h => h.2⟩
    rw [hfilt_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp_le : poissonPmf (opt.pts i + lam₀) y₀ ≤ poissonPmf (y₀ : ℝ) y₀ := by
      have h1 := poissonPmf_le_diag_exp (add_nonneg (opt.pts_mem i).1 hlam) y₀
      have h2 : Real.exp (-(rootCoord (opt.pts i + lam₀) - rootCoord (y₀ : ℝ)) ^ 2 / 4) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [poissonPmf_nonneg hy₀_pos.le y₀]
    have hrt_le : Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀ ≤ 4 :=
      (mul_le_mul_of_nonneg_left hp_le hrtB_pos.le).trans hdiag_bd
    have hnn : 0 ≤ Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i :=
      mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i)
    nlinarith
  -- Far sum (`x_i > H`): every such `i` has `rootCoord y₀ - rootCoord (opt.pts i + lam₀) ≥ K + 2`,
  -- so its cell `j = ⌊rootCoord (opt.pts i + lam₀)⌋` satisfies `m - j ≥ K + 1` where `m = ⌊rootCoord y₀⌋`.
  have hfar_le : (∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => ¬ peakCoord B (opt.pts i + lam₀) ≤ H),
      Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * (Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀)) ≤
      ε₀ / 2 := by
    set m : ℕ := Nat.floor (rootCoord (y₀ : ℝ))
    have hm_ge : ∀ i : Fin opt.k, H < peakCoord B (opt.pts i + lam₀) →
        (K : ℝ) + 1 ≤ (m : ℝ) - (Nat.floor (rootCoord (opt.pts i + lam₀)) : ℝ) := by
      intro i hi
      -- `u_i = B - x_i √B < B - H √B`. So `2 √B - 2 √u_i = 2 (B - u_i) / (√B + √u_i) ≥ (B - u_i) / √B = x_i > H`!
      have h1 : H < rootCoord B - rootCoord (opt.pts i + lam₀) := by
        unfold rootCoord
        have hu_le : opt.pts i + lam₀ ≤ B := by dsimp [B]; linarith [(opt.pts_mem i).2]
        have hu_nn : 0 ≤ opt.pts i + lam₀ := add_nonneg (opt.pts_mem i).1 hlam
        have hsum_le : Real.sqrt B + Real.sqrt (opt.pts i + lam₀) ≤ 2 * Real.sqrt B := by
          linarith [Real.sqrt_le_sqrt hu_le]
        have hmul : (Real.sqrt B - Real.sqrt (opt.pts i + lam₀)) * (Real.sqrt B + Real.sqrt (opt.pts i + lam₀)) =
            B - (opt.pts i + lam₀) := by
          have hsq : (Real.sqrt B - Real.sqrt (opt.pts i + lam₀)) * (Real.sqrt B + Real.sqrt (opt.pts i + lam₀)) =
              Real.sqrt B ^ 2 - Real.sqrt (opt.pts i + lam₀) ^ 2 := by ring
          rw [hsq, Real.sq_sqrt hB_pos.le, Real.sq_sqrt hu_nn]
        have hdiff_ge : peakCoord B (opt.pts i + lam₀) ≤ 2 * (Real.sqrt B - Real.sqrt (opt.pts i + lam₀)) := by
          unfold peakCoord
          rw [div_le_iff₀ hrtB_pos]
          nlinarith [Real.sqrt_le_sqrt hu_le]
        linarith
      -- Also `|rootCoord B - rootCoord y₀| = 2 |B - y₀| / (√B + √y₀) ≤ 2 (2 √B) / √B = 4`!
      have h2 : rootCoord B - rootCoord (y₀ : ℝ) ≤ 4 := by
        unfold rootCoord
        have hmul : (Real.sqrt B - Real.sqrt (y₀ : ℝ)) * (Real.sqrt B + Real.sqrt (y₀ : ℝ)) = B - (y₀ : ℝ) := by
          have hsq : (Real.sqrt B - Real.sqrt (y₀ : ℝ)) * (Real.sqrt B + Real.sqrt (y₀ : ℝ)) =
              Real.sqrt B ^ 2 - Real.sqrt (y₀ : ℝ) ^ 2 := by ring
          rw [hsq, Real.sq_sqrt hB_pos.le, Real.sq_sqrt hy₀_pos.le]
        have hle : B - (y₀ : ℝ) ≤ 2 * Real.sqrt B := by linarith [(abs_le.mp hy₀_near).1]
        nlinarith [Real.sqrt_nonneg (y₀ : ℝ)]
      have hfl_m : rootCoord (y₀ : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
      have hfl_i : (Nat.floor (rootCoord (opt.pts i + lam₀)) : ℝ) ≤ rootCoord (opt.pts i + lam₀) :=
        Nat.floor_le (by unfold rootCoord; positivity)
      dsimp only [H] at h1
      linarith
    -- Group far atoms by their cell `j < m` with `j + K + 1 ≤ m`:
    let cellOf : Fin opt.k → ℕ := fun i => Nat.floor (rootCoord (opt.pts i + lam₀))
    have hcell_lt : ∀ i ∈ Finset.univ.filter (fun i : Fin opt.k => ¬ peakCoord B (opt.pts i + lam₀) ≤ H),
        cellOf i ∈ Finset.range (m - K) := by
      intro i hi
      have hgt : H < peakCoord B (opt.pts i + lam₀) := not_le.mp (Finset.mem_filter.mp hi).2
      have hgap := hm_ge i hgt
      have hnat : cellOf i + K + 1 ≤ m := by
        have hcast : ((cellOf i + K + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
        exact_mod_cast hcast
      exact Finset.mem_range.mpr (by omega)
    have hsum_cells :
        (∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => ¬ peakCoord B (opt.pts i + lam₀) ≤ H),
          Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * (Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀)) ≤
        ∑ j ∈ Finset.range (m - K),
          4 * Real.exp 1 * Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4)) := by
      have hgroup := Finset.sum_fiberwise_of_maps_to hcell_lt
        (f := fun i => Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * (Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀))
      rw [← hgroup]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_lt : j < m - K := Finset.mem_range.mp hj
      have hmj : (1 : ℝ) ≤ (m : ℝ) - (j : ℝ) := by
        have hnat : 1 + j ≤ m := by omega
        have hcast : ((1 + j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        push_cast at hcast; linarith
      have hterm : ∀ i ∈ (Finset.univ.filter (fun i : Fin opt.k => ¬ peakCoord B (opt.pts i + lam₀) ≤ H)).filter (fun i => cellOf i = j),
          Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * (Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀) ≤
          (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) * (4 * Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4))) := by
        intro i hi
        have hcj : cellOf i = j := (Finset.mem_filter.mp hi).2
        have hp := poissonPmf_le_diag_exp (add_nonneg (opt.pts_mem i).1 hlam) y₀
        have hr_diff : (m : ℝ) - (j : ℝ) - 1 ≤ rootCoord (y₀ : ℝ) - rootCoord (opt.pts i + lam₀) := by
          have h1 : (m : ℝ) ≤ rootCoord (y₀ : ℝ) := Nat.floor_le (by unfold rootCoord; positivity)
          have h2 : rootCoord (opt.pts i + lam₀) < (j : ℝ) + 1 := by rw [← hcj]; exact Nat.lt_floor_add_one _
          linarith
        have hsq : (((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4 ≤ (rootCoord (opt.pts i + lam₀) - rootCoord (y₀ : ℝ)) ^ 2 / 4 := by
          have h2 := pow_le_pow_left₀ (by linarith) hr_diff 2
          nlinarith
        have hexp : Real.exp (-(rootCoord (opt.pts i + lam₀) - rootCoord (y₀ : ℝ)) ^ 2 / 4) ≤
            Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4)) := Real.exp_le_exp.mpr (by linarith)
        have hprod : Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀ ≤
            4 * Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4)) := by
          calc Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀
              ≤ Real.sqrt B * (poissonPmf (y₀ : ℝ) y₀ * Real.exp (-(rootCoord (opt.pts i + lam₀) - rootCoord (y₀ : ℝ)) ^ 2 / 4)) :=
                mul_le_mul_of_nonneg_left hp hrtB_pos.le
            _ = (Real.sqrt B * poissonPmf (y₀ : ℝ) y₀) * Real.exp (-(rootCoord (opt.pts i + lam₀) - rootCoord (y₀ : ℝ)) ^ 2 / 4) := by ring
            _ ≤ 4 * Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4)) :=
                mul_le_mul hdiag_bd hexp (Real.exp_pos _).le (by norm_num)
        exact mul_le_mul_of_nonneg_left hprod (mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i))
      have hsub_cell : (Finset.univ.filter (fun i : Fin opt.k => ¬ peakCoord B (opt.pts i + lam₀) ≤ H)).filter (fun i => cellOf i = j) ⊆
          Finset.univ.filter (fun i : Fin opt.k => opt.pts i + lam₀ ∈ unitCell j) := by
        intro i hi
        have hcj : cellOf i = j := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, add_nonneg (opt.pts_mem i).1 hlam, ?_, ?_⟩
        · rw [← hcj]; exact Nat.floor_le (by unfold rootCoord; positivity)
        · rw [← hcj]; exact Nat.lt_floor_add_one _
      have hcell_bd := opt.rootCellMass_le hlam hA j
      rw [Finset.mul_sum] at hcell_bd
      calc ∑ i ∈ (Finset.univ.filter (fun i : Fin opt.k => ¬ peakCoord B (opt.pts i + lam₀) ≤ H)).filter (fun i => cellOf i = j),
              Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i * (Real.sqrt B * poissonPmf (opt.pts i + lam₀) y₀)
          ≤ ∑ i ∈ (Finset.univ.filter (fun i : Fin opt.k => ¬ peakCoord B (opt.pts i + lam₀) ≤ H)).filter (fun i => cellOf i = j),
              (Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) * (4 * Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4))) :=
            Finset.sum_le_sum hterm
        _ = (∑ i ∈ (Finset.univ.filter (fun i : Fin opt.k => ¬ peakCoord B (opt.pts i + lam₀) ≤ H)).filter (fun i => cellOf i = j),
              Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) * (4 * Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4))) := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => opt.pts i + lam₀ ∈ unitCell j),
              Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) * (4 * Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4))) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_cell fun i _ _ => mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i))
              (by positivity)
        _ ≤ Real.exp 1 * (4 * Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4))) :=
            mul_le_mul_of_nonneg_right hcell_bd (by positivity)
        _ = 4 * Real.exp 1 * Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4)) := by ring
    -- Bound the geometric sum `∑_{j < m - K} exp(-(m - j - 1)^2 / 4) ≤ 3 * exp(-(K : ℝ) / 2)`:
    have hK_ge6 : 6 ≤ K := le_max_left _ _
    have hgeom : ∑ j ∈ Finset.range (m - K), Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4)) ≤
        3 * Real.exp (-((K : ℝ) / 2)) := by
      have h1 : ∀ j ∈ Finset.range (m - K),
          Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4)) ≤ Real.exp (-((K : ℝ) / 2)) * (Real.exp (-(1 / 2 : ℝ))) ^ (m - K - 1 - j) := by
        intro j hj
        have hj' : j < m - K := Finset.mem_range.mp hj
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hd_eq : (m : ℝ) - (j : ℝ) - 1 = (K : ℝ) + ((m - K - 1 - j : ℕ) : ℝ) := by
          have : m = j + 1 + K + (m - K - 1 - j) := by omega
          have hcast : (m : ℝ) = ((j + 1 + K + (m - K - 1 - j) : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        rw [hd_eq]
        have hK6 : (6 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge6
        have ht_nn : (0 : ℝ) ≤ ((m - K - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc ∑ j ∈ Finset.range (m - K), Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4))
          ≤ ∑ j ∈ Finset.range (m - K), Real.exp (-((K : ℝ) / 2)) * (Real.exp (-(1 / 2 : ℝ))) ^ (m - K - 1 - j) :=
            Finset.sum_le_sum h1
        _ = Real.exp (-((K : ℝ) / 2)) * ∑ j ∈ Finset.range (m - K), (Real.exp (-(1 / 2 : ℝ))) ^ (m - K - 1 - j) := by
            rw [← Finset.mul_sum]
        _ = Real.exp (-((K : ℝ) / 2)) * ∑ k ∈ Finset.range (m - K), (Real.exp (-(1 / 2 : ℝ))) ^ k := by
            congr 1; exact Finset.sum_range_reflect (fun k => (Real.exp (-(1 / 2 : ℝ))) ^ k) (m - K)
        _ ≤ Real.exp (-((K : ℝ) / 2)) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            have hlt1 : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
            rw [geom_sum_eq hlt1.ne, inv_eq_one_div]
            have hflip : ((Real.exp (-(1 / 2 : ℝ))) ^ (m - K) - 1) / (Real.exp (-(1 / 2 : ℝ)) - 1) =
                (1 - (Real.exp (-(1 / 2 : ℝ))) ^ (m - K)) / (1 - Real.exp (-(1 / 2 : ℝ))) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [hflip, div_le_div_iff_of_pos_right (by linarith : 0 < 1 - Real.exp (-(1 / 2 : ℝ)))]
            linarith [pow_nonneg (Real.exp_pos (-(1 / 2 : ℝ))).le (m - K)]
        _ ≤ 3 * Real.exp (-((K : ℝ) / 2)) := by
            have he12 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
              have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
                have h2 := Real.add_one_le_exp (1 / 2 : ℝ)
                linarith
              rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
            have hinv : (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ ≤ 3 := by
              rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
            nlinarith [Real.exp_pos (-((K : ℝ) / 2))]
    have hK_log : 2 * Real.log (24 * Real.exp 1 / ε₀) ≤ (K : ℝ) := by
      have h1 : Nat.ceil (2 * Real.log (24 * Real.exp 1 / ε₀)) ≤ K := le_trans (Nat.le_add_right _ 2) (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hexp_K : Real.exp (-((K : ℝ) / 2)) ≤ ε₀ / (24 * Real.exp 1) := by
      have h1 : Real.exp (-((K : ℝ) / 2)) ≤ Real.exp (-Real.log (24 * Real.exp 1 / ε₀)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hpos_arg : 0 < 24 * Real.exp 1 / ε₀ := by positivity
      conv_rhs at h1 => rw [Real.exp_neg, Real.exp_log hpos_arg, inv_div]
      exact h1
    calc _ ≤ 4 * Real.exp 1 * ∑ j ∈ Finset.range (m - K), Real.exp (-((((m : ℝ) - (j : ℝ) - 1) ^ 2) / 4)) := by
            rw [Finset.mul_sum]; exact hsum_cells
      _ ≤ 4 * Real.exp 1 * (3 * Real.exp (-((K : ℝ) / 2))) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 4 * Real.exp 1 * (3 * (ε₀ / (24 * Real.exp 1))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_K (by norm_num)) (by positivity)
      _ = ε₀ / 2 := by field_simp [(Real.exp_pos 1).ne']; ring
  -- Combine `hy₀_lb`, `hq_eq`, `hnear_le`, `hfar_le`!
  rw [peakMeasure_apply_set opt measurableSet_Icc, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i))]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (by linarith [hy₀_lb, hq_eq, hnear_le, hfar_le] : ε₀ / 8 ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Icc 0 H),
      Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i).trans_eq ?_
  exact Finset.sum_congr (by ext i; simp [B]) fun _ _ => rfl

/-! ## 4. Uniform Quadratic Log Envelope (eq. (32)) -/

private lemma log_one_sub_ge_neg_sub_two_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    -s - 2 * s ^ 2 ≤ Real.log (1 - s) := by
  have h1s : 0 < 1 - s := by linarith
  have hinv : (1 - s)⁻¹ - 1 = s / (1 - s) := by field_simp [h1s.ne']; ring
  have hlog : Real.log (1 - s) = -Real.log (1 - s)⁻¹ := by rw [Real.log_inv, neg_neg]
  have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1s)
  rw [hinv] at hle
  have hdiv : s / (1 - s) ≤ s + 2 * s ^ 2 := by
    rw [div_le_iff₀ h1s]; nlinarith
  linarith

set_option maxHeartbeats 800000 in
/-- **Uniform Quadratic Log Envelope (eq. (32)):**
    There exist absolute constants `C₃ > 0` and `B₀ ≥ 16` such that for all `λ₀ ≥ 0`, `A > 0`
    with `B = A + λ₀ ≥ B₀`, every `opt : ShamaiOptimizer lam₀ A`, and every `y : ℕ`,
    `|log(√B q_A(y))| + |log(√B p_B(y))| ≤ C₃ * (1 + ((B - y) / √B)^2)`. -/
theorem peak_quad_log_envelope :
    ∃ (C₃ B₀ : ℝ), 0 < C₃ ∧ 16 ≤ B₀ ∧
      ∀ {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (hB : B₀ ≤ A + lam₀)
        (opt : ShamaiOptimizer lam₀ A) (y : ℕ),
        |Real.log (peakScaledQ opt y)| +
          |Real.log (Real.sqrt (A + lam₀) * poissonPmf (A + lam₀) y)| ≤
          C₃ * (1 + (((A + lam₀) - (y : ℝ)) / Real.sqrt (A + lam₀)) ^ 2) := by
  obtain ⟨H, b, B₁, hH_pos, hb_pos, hB1_16, hnondeg⟩ := peakMeasure_nondeg
  obtain ⟨M₀, hM₀_gt1, hM₀_env⟩ := rescaledOutput_le_envelope
  set B₀ : ℝ := max B₁ ((2 * H) ^ 2)
  set C_p : ℝ := 10
  set C_H : ℝ := 4 * (H ^ 2 + H) + |Real.log b| + 1
  set C_ub : ℝ := Real.log (2 * M₀) + 2
  have hCub_pos : 0 < C_ub := by dsimp only [C_ub]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * M₀ by linarith)]
  set C₃ : ℝ := 2 * (C_p + C_H + C_ub + 2)
  refine ⟨C₃, B₀, by dsimp [C₃, C_p, C_H]; positivity, le_trans hB1_16 (le_max_left _ _), ?_⟩
  intro lam₀ A hlam hA hB opt y
  set B := A + lam₀
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans hB
  have hB16 : 16 ≤ B := le_trans hB1_16 hB1
  have hB_pos : 0 < B := by linarith
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hrtB_ge2H : 2 * H ≤ Real.sqrt B := by
    rw [Real.le_sqrt (by positivity) hB_pos.le]
    exact (le_max_right _ _).trans hB
  set t_y : ℝ := (B - (y : ℝ)) / Real.sqrt B
  have habs_le_sq : |t_y| ≤ 1 + t_y ^ 2 := by nlinarith [sq_nonneg (|t_y| - 1), sq_abs t_y]
  -- Part A: Bound `|log(√B p_B(y))| ≤ C_p * (1 + t_y^2)`:
  have hpB_pos : 0 < Real.sqrt B * poissonPmf B y := mul_pos hrtB_pos (poissonPmf_pos hB_pos y)
  have hsqrtB_div : Real.sqrt B / (1 + Real.sqrt (y : ℝ)) ≤ 2 * (1 + |t_y|) := by
    by_cases hy4 : B / 4 ≤ (y : ℝ)
    · have hrt_y : Real.sqrt B / 2 ≤ Real.sqrt (y : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg y)]; linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg t_y]
    · push Not at hy4
      have ht_ge : (3 / 4 : ℝ) * Real.sqrt B ≤ t_y := by
        dsimp only [t_y]; rw [le_div_iff₀ hrtB_pos, mul_assoc, Real.mul_self_sqrt hB_pos.le]; linarith
      have h1 : Real.sqrt B ≤ 2 * |t_y| := by linarith [le_abs_self t_y]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg (y : ℝ), abs_nonneg t_y]
  have hpB_ub : Real.sqrt B * poissonPmf B y ≤ 4 * (1 + |t_y|) := by
    have hp_le : poissonPmf B y ≤ poissonPmf (y : ℝ) y := by
      have h1 := poissonPmf_le_diag_exp hB_pos.le y
      have h2 : Real.exp (-(rootCoord B - rootCoord (y : ℝ)) ^ 2 / 4) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [poissonPmf_nonneg (Nat.cast_nonneg y) y]
    have hdiag : poissonPmf (y : ℝ) y ≤ 2 / (1 + Real.sqrt (y : ℝ)) := poissonPmf_diag_le y
    calc Real.sqrt B * poissonPmf B y
        ≤ Real.sqrt B * (2 / (1 + Real.sqrt (y : ℝ))) := mul_le_mul_of_nonneg_left (hp_le.trans hdiag) hrtB_pos.le
      _ = 2 * (Real.sqrt B / (1 + Real.sqrt (y : ℝ))) := by ring
      _ ≤ 2 * (2 * (1 + |t_y|)) := mul_le_mul_of_nonneg_left hsqrtB_div (by norm_num)
      _ = 4 * (1 + |t_y|) := by ring
  have hpB_lb : Real.exp (-(t_y ^ 2)) / (2 * Real.exp 1 * (1 + |t_y|)) ≤ Real.sqrt B * poissonPmf B y := by
    have h1 := diag_exp_le_poissonPmf hB_pos y
    have h2 : (Real.exp 1 * Real.sqrt ((y : ℝ) + 1))⁻¹ ≤ poissonPmf (y : ℝ) y := by
      rcases y with _ | m
      · simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one, poissonPmf, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, neg_zero, Real.exp_zero]
        rw [inv_le_one_iff₀]; right; linarith [Real.add_one_le_exp (1 : ℝ)]
      · refine le_trans ?_ (inv_exp_sqrt_le_poissonPmf_diag (Nat.succ_pos m))
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.exp_pos 1).le
    have hrt_ratio : 1 / (2 * (1 + |t_y|)) ≤ Real.sqrt B / Real.sqrt ((y : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hB_pos.le]
      have hy_le : (y : ℝ) ≤ B + |t_y| * Real.sqrt B := by
        have : (y : ℝ) - B ≤ |B - (y : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
        have habs_eq : |B - (y : ℝ)| = |t_y| * Real.sqrt B := by
          dsimp only [t_y]; rw [abs_div, abs_of_pos hrtB_pos, div_mul_cancel₀ _ hrtB_pos.ne']
        linarith
      have hrtB_le_B : Real.sqrt B ≤ B := by
        have : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr (by linarith)
        nlinarith [Real.sq_sqrt hB_pos.le]
      nlinarith [sq_nonneg |t_y|, abs_nonneg t_y]
    have hexp_eq : -(((y : ℝ) - B) ^ 2) / B = -(t_y ^ 2) := by
      dsimp only [t_y]; rw [div_pow, Real.sq_sqrt hB_pos.le, neg_div]; congr 1; ring
    rw [hexp_eq] at h1
    calc Real.exp (-(t_y ^ 2)) / (2 * Real.exp 1 * (1 + |t_y|))
        = (1 / (2 * (1 + |t_y|))) * ((Real.exp 1)⁻¹ * Real.exp (-(t_y ^ 2))) := by
          field_simp [(Real.exp_pos 1).ne', show (2 : ℝ) * (1 + |t_y|) ≠ 0 by positivity]
      _ ≤ (Real.sqrt B / Real.sqrt ((y : ℝ) + 1)) * ((Real.exp 1)⁻¹ * Real.exp (-(t_y ^ 2))) :=
          mul_le_mul_of_nonneg_right hrt_ratio (by positivity)
      _ = Real.sqrt B * ((Real.exp 1 * Real.sqrt ((y : ℝ) + 1))⁻¹ * Real.exp (-(t_y ^ 2))) := by
          field_simp [(Real.exp_pos 1).ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (y : ℝ) + 1)).ne']
      _ ≤ Real.sqrt B * (poissonPmf (y : ℝ) y * Real.exp (-(t_y ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) hrtB_pos.le
      _ ≤ Real.sqrt B * poissonPmf B y := mul_le_mul_of_nonneg_left h1 hrtB_pos.le
  have hlog_pB : |Real.log (Real.sqrt B * poissonPmf B y)| ≤ C_p * (1 + t_y ^ 2) := by
    rw [abs_le]; constructor
    · have h1 := Real.log_le_log (by positivity) hpB_lb
      rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
        Real.log_exp] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have hlog1t : Real.log (1 + |t_y|) ≤ |t_y| := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + |t_y| by positivity)]
      dsimp only [C_p]; linarith [habs_le_sq, sq_nonneg t_y]
    · have h1 := Real.log_le_log hpB_pos hpB_ub
      conv_rhs at h1 => rw [Real.log_mul (by norm_num) (by positivity)]
      have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
      have hlog1t : Real.log (1 + |t_y|) ≤ |t_y| := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + |t_y| by positivity)]
      dsimp only [C_p]; linarith [habs_le_sq, sq_nonneg t_y]
  -- Part B: Upper bound `peakScaledQ opt y ≤ 2 * M₀ * (1 + |t_y|)`:
  have hqB_pos : 0 < peakScaledQ opt y := mul_pos hrtB_pos (opt.rescaledQ_pos hlam hA y)
  have hqB_ub : peakScaledQ opt y ≤ 2 * M₀ * (1 + |t_y|) := by
    have h1 := hM₀_env hlam opt.pts (fun i => (opt.pts_mem i).1) opt.w
      (opt.optQ_pos hlam hA)
      (fun i => opt.summable_poissonPmf_mul_log_optQ hlam hA (add_nonneg (opt.pts_mem i).1 hlam))
      (fun i => by rw [opt.achieves]; exact (opt.kkt_eq i).le)
      y
    rw [opt.achieves] at h1
    unfold peakScaledQ ShamaiOptimizer.rescaledQ ShamaiOptimizer.optQ
    calc Real.sqrt B * (Real.exp (dtpcCapNats lam₀ A A) * outputPmf lam₀ opt.pts opt.w y)
        ≤ Real.sqrt B * (M₀ * (1 + Real.sqrt (y : ℝ))⁻¹) := mul_le_mul_of_nonneg_left h1 hrtB_pos.le
      _ = M₀ * (Real.sqrt B / (1 + Real.sqrt (y : ℝ))) := by rw [div_eq_mul_inv]; ring
      _ ≤ M₀ * (2 * (1 + |t_y|)) := mul_le_mul_of_nonneg_left hsqrtB_div (by linarith)
      _ = 2 * M₀ * (1 + |t_y|) := by ring
  -- Part C: Lower bound `peakScaledQ opt y ≥ b * exp(-4(H^2 + H)(1 + t_y^2)) * (√B * p_B(y))`:
  have hqB_lb : b * Real.exp (-(4 * (H ^ 2 + H)) * (1 + t_y ^ 2)) * (Real.sqrt B * poissonPmf B y) ≤
      peakScaledQ opt y := by
    have hmass_enn := hnondeg hlam hA hB1 opt
    rw [peakMeasure_apply_set opt measurableSet_Icc, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i))] at hmass_enn
    have hmass : b ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Icc 0 H),
        Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i :=
      (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (opt.w.nonneg i))).mp
        (by simpa [B] using hmass_enn)
    have hpt_ratio : ∀ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Icc 0 H),
        Real.exp (-(4 * (H ^ 2 + H)) * (1 + t_y ^ 2)) * poissonPmf B y ≤ poissonPmf (opt.pts i + lam₀) y := by
      intro i hi
      have hxi := (Finset.mem_filter.mp hi).2
      set x_i := peakCoord B (opt.pts i + lam₀)
      have hx0 : 0 ≤ x_i := hxi.1
      have hxH : x_i ≤ H := hxi.2
      set s := x_i / Real.sqrt B
      have hs0 : 0 ≤ s := div_nonneg hx0 hrtB_pos.le
      have hs1 : s ≤ 1 / 2 := by
        dsimp only [s]; rw [div_le_iff₀ hrtB_pos]; linarith
      have hu_eq : opt.pts i + lam₀ = B * (1 - s) := by
        have h1 : x_i * Real.sqrt B = B - (opt.pts i + lam₀) := by
          dsimp only [x_i, peakCoord]; exact div_mul_cancel₀ _ hrtB_pos.ne'
        have h2 : B * s = x_i * Real.sqrt B := by
          dsimp only [s]
          have hsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
          calc B * (x_i / Real.sqrt B) = (Real.sqrt B * Real.sqrt B) * (x_i / Real.sqrt B) := by rw [hsq]
            _ = x_i * Real.sqrt B := by field_simp [hrtB_pos.ne']
        linarith
      have h1s_pos : 0 < 1 - s := by linarith
      have hp_eq : poissonPmf (opt.pts i + lam₀) y =
          poissonPmf B y * (Real.exp (x_i * Real.sqrt B) * (1 - s) ^ y) := by
        unfold poissonPmf
        rw [hu_eq, mul_pow]
        have hexp : Real.exp (-(B * (1 - s))) = Real.exp (-B) * Real.exp (x_i * Real.sqrt B) := by
          rw [← Real.exp_add]; congr 1
          dsimp only [s]
          have hsq : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB_pos.le
          field_simp [hrtB_pos.ne']; nlinarith [hsq]
        rw [hexp]; ring
      rw [hp_eq, mul_comm (poissonPmf B y)]
      refine mul_le_mul_of_nonneg_right ?_ (poissonPmf_nonneg hB_pos.le y)
      rw [← Real.exp_log (pow_pos h1s_pos y), ← Real.exp_add, Real.log_pow]
      apply Real.exp_le_exp.mpr
      have hlog1s := log_one_sub_ge_neg_sub_two_sq hs0 hs1
      have hy_eq : (y : ℝ) = B - t_y * Real.sqrt B := by
        dsimp only [t_y]; rw [div_mul_cancel₀ _ hrtB_pos.ne']; ring
      have hy_le : (y : ℝ) / B ≤ 1 + |t_y| := by
        rw [hy_eq, sub_div, div_self hB_pos.ne']
        have h1 : |t_y * Real.sqrt B / B| = |t_y| / Real.sqrt B := by
          rw [abs_div, abs_mul, abs_of_pos hrtB_pos, abs_of_pos hB_pos, mul_div_assoc,
            show Real.sqrt B / B = 1 / Real.sqrt B by field_simp [hrtB_pos.ne']; rw [Real.sq_sqrt hB_pos.le]]
          ring
        have h2 : |t_y| / Real.sqrt B ≤ |t_y| := by
          rw [div_le_iff₀ hrtB_pos]; have : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr (by linarith)
          nlinarith [abs_nonneg t_y]
        have h3 : -(t_y * Real.sqrt B / B) ≤ |t_y * Real.sqrt B / B| := neg_le_abs _
        linarith
      have hterm1 : (y : ℝ) * (-s - 2 * s ^ 2) = -x_i * Real.sqrt B + t_y * x_i - 2 * ((y : ℝ) / B) * x_i ^ 2 := by
        have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
        have hs_eq : (y : ℝ) * s = x_i * Real.sqrt B - t_y * x_i := by
          dsimp only [s]; rw [hy_eq]; field_simp [hrtB_pos.ne']; nlinarith [hsq]
        have hs2_eq : (y : ℝ) * s ^ 2 = ((y : ℝ) / B) * x_i ^ 2 := by
          dsimp only [s]; rw [div_pow, hsq]; ring
        linarith
      have hmul_log : (y : ℝ) * (-s - 2 * s ^ 2) ≤ (y : ℝ) * Real.log (1 - s) :=
        mul_le_mul_of_nonneg_left hlog1s (Nat.cast_nonneg y)
      rw [hterm1] at hmul_log
      have hx_sq : x_i ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hx0 hxH 2
      have htx : -H * |t_y| ≤ t_y * x_i := by
        have h1 : -(t_y * x_i) ≤ |t_y| * x_i := by
          calc -(t_y * x_i) = (-t_y) * x_i := by ring
            _ ≤ |t_y| * x_i := mul_le_mul_of_nonneg_right (neg_le_abs t_y) hx0
        nlinarith [abs_nonneg t_y]
      have hquad : 2 * ((y : ℝ) / B) * x_i ^ 2 ≤ 2 * (1 + |t_y|) * H ^ 2 := by
        have h1 : 0 ≤ (y : ℝ) / B := div_nonneg (Nat.cast_nonneg y) hB_pos.le
        nlinarith [sq_nonneg x_i]
      nlinarith only [hmul_log, htx, hquad, habs_le_sq, hH_pos, sq_nonneg H, abs_nonneg t_y]
    unfold peakScaledQ ShamaiOptimizer.rescaledQ ShamaiOptimizer.optQ outputPmf
    rw [Finset.mul_sum, Finset.mul_sum]
    calc b * Real.exp (-(4 * (H ^ 2 + H)) * (1 + t_y ^ 2)) * (Real.sqrt B * poissonPmf B y)
        ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Icc 0 H),
            Real.exp (dtpcCapNats lam₀ A A) * opt.w.pmf i) *
          (Real.sqrt B * (Real.exp (-(4 * (H ^ 2 + H)) * (1 + t_y ^ 2)) * poissonPmf B y)) := by
            have hEq : b * Real.exp (-(4 * (H ^ 2 + H)) * (1 + t_y ^ 2)) * (Real.sqrt B * poissonPmf B y) =
                b * (Real.sqrt B * (Real.exp (-(4 * (H ^ 2 + H)) * (1 + t_y ^ 2)) * poissonPmf B y)) := by ring
            rw [hEq]; exact mul_le_mul_of_nonneg_right hmass (mul_nonneg hrtB_pos.le (mul_nonneg (Real.exp_pos _).le (poissonPmf_nonneg hB_pos.le y)))
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Icc 0 H),
            Real.sqrt B * (Real.exp (dtpcCapNats lam₀ A A) * (opt.w.pmf i *
              (Real.exp (-(4 * (H ^ 2 + H)) * (1 + t_y ^ 2)) * poissonPmf B y))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin opt.k => peakCoord B (opt.pts i + lam₀) ∈ Icc 0 H),
            Real.sqrt B * (Real.exp (dtpcCapNats lam₀ A A) * (opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y)) :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hpt_ratio i hi) (opt.w.nonneg i)) (Real.exp_pos _).le) hrtB_pos.le
      _ ≤ ∑ i : Fin opt.k,
            Real.sqrt B * (Real.exp (dtpcCapNats lam₀ A A) * (opt.w.pmf i * poissonPmf (opt.pts i + lam₀) y)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
              mul_nonneg hrtB_pos.le (mul_nonneg (Real.exp_pos _).le
                (mul_nonneg (opt.w.nonneg i) (poissonPmf_nonneg (add_nonneg (opt.pts_mem i).1 hlam) y)))
  have hlog_qB : |Real.log (peakScaledQ opt y)| ≤ (C_p + C_H + C_ub) * (1 + t_y ^ 2) := by
    rw [abs_le]; constructor
    · have h1 := Real.log_le_log (by positivity) hqB_lb
      rw [Real.log_mul (by positivity) hpB_pos.ne', Real.log_mul hb_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp] at h1
      have hlogb : -|Real.log b| ≤ Real.log b := neg_abs_le _
      have hlogb2 : -(|Real.log b| * (1 + t_y ^ 2)) ≤ Real.log b := by nlinarith [abs_nonneg (Real.log b), sq_nonneg t_y]
      have hpB_lo : -(C_p * (1 + t_y ^ 2)) ≤ Real.log (Real.sqrt B * poissonPmf B y) := (abs_le.mp hlog_pB).1
      dsimp only [C_H, C_ub]
      have hM0_nn : 0 ≤ Real.log (2 * M₀) := Real.log_nonneg (by linarith)
      nlinarith only [h1, hlogb2, hpB_lo, hM0_nn, sq_nonneg t_y]
    · have h1 := Real.log_le_log hqB_pos hqB_ub
      rw [Real.log_mul (by positivity) (by positivity)] at h1
      have hlog1t : Real.log (1 + |t_y|) ≤ |t_y| := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + |t_y| by positivity)]
      dsimp only [C_p, C_H, C_ub]
      have hM0_nn : 0 ≤ Real.log (2 * M₀) := Real.log_nonneg (by linarith)
      nlinarith [sq_nonneg t_y, abs_nonneg (Real.log b), habs_le_sq]
  have hCH_nn : 0 ≤ C_H := by dsimp only [C_H]; positivity
  have hCp_nn : 0 ≤ C_p := by dsimp only [C_p]; norm_num
  have htot : (C_p + C_H + C_ub) + C_p ≤ C₃ := by dsimp only [C₃]; linarith
  nlinarith [sq_nonneg t_y]

/-! ## 5. Analyticity, Real-Axis KKT Identity & Complex Growth of `peakAnalyticGap` (eqs. (33)–(34)) -/

set_option maxHeartbeats 600000 in
/-- Real-axis identity: for `t ∈ [0, A / √B]`, `peakAnalyticGap opt (t : ℂ)` equals the real KKT gap
    `poissonKL (B - t √B) opt.optQ - dtpcCapNats lam₀ A A`. -/
theorem peakAnalyticGap_real_eq {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A)
    (opt : ShamaiOptimizer lam₀ A) {t : ℝ} (ht0 : 0 ≤ t) (htA : t * Real.sqrt (A + lam₀) < A + lam₀) :
    peakAnalyticGap opt (t : ℂ) =
      ((poissonKL ((A + lam₀) - t * Real.sqrt (A + lam₀)) opt.optQ - dtpcCapNats lam₀ A A : ℝ) : ℂ) := by
  set B := A + lam₀
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  set u : ℝ := B - t * Real.sqrt B
  have hu_pos : 0 < u := by dsimp [u]; linarith
  -- Rewrite the `ℂ` expression into `((...) : ℂ)`!
  unfold peakAnalyticGap
  dsimp only
  have huC : ((B : ℂ) - (t : ℂ) * (Real.sqrt B : ℂ)) = (u : ℂ) := by dsimp [u]; push_cast; ring
  change ((B : ℂ) - (t : ℂ) * (Real.sqrt B : ℂ)) * Complex.log (((B : ℂ) - (t : ℂ) * (Real.sqrt B : ℂ)) / (B : ℂ)) -
      ((B : ℂ) - (t : ℂ) * (Real.sqrt B : ℂ)) + (B : ℂ) +
      ∑' y : ℕ, complexPoissonPmf ((B : ℂ) - (t : ℂ) * (Real.sqrt B : ℂ)) y *
        ((Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ opt y) : ℝ) : ℂ) = _
  rw [huC]
  have hlogC : Complex.log ((u : ℂ) / (B : ℂ)) = ((Real.log (u / B) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_log (div_pos hu_pos hB_pos).le]
  rw [hlogC]
  have htsumC : ∑' y : ℕ, complexPoissonPmf (u : ℂ) y *
        ((Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ opt y) : ℝ) : ℂ) =
      ((∑' y : ℕ, poissonPmf u y *
        (Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ opt y)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext y
    have hpC : complexPoissonPmf (u : ℂ) y = (poissonPmf u y : ℂ) := by
      unfold complexPoissonPmf poissonPmf; push_cast; ring
    rw [hpC, Complex.ofReal_mul]
  rw [htsumC]
  -- Now match the real part with `poissonKL u opt.optQ - C_A`!
  have hreal : u * Real.log (u / B) - u + B +
      ∑' y : ℕ, poissonPmf u y * (Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ opt y)) =
      poissonKL u opt.optQ - dtpcCapNats lam₀ A A := by
    -- Pointwise: `log(√B p_B(y)) - log(√B e^{C_A} optQ y) = log(p_B(y) / optQ y) - C_A`!
    -- And `log(p_u(y) / optQ y) = u log(u / B) - u + B + log(p_B(y) / optQ y) + (y - u) log(u / B)`!
    -- Wait: `log(p_u(y) / p_B(y)) = -(u - B) + y log(u / B)`!
    -- Summing against `p_u(y)` gives:
    -- `∑' p_u(y) log(p_u(y) / optQ y) = -(u - B) + u log(u / B) + ∑' p_u(y) log(p_B(y) / optQ y)`!
    have hpt : ∀ y : ℕ,
        Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ opt y) =
        Real.log (poissonPmf B y / opt.optQ y) - dtpcCapNats lam₀ A A := by
      intro y
      unfold peakScaledQ ShamaiOptimizer.rescaledQ
      have h1 : 0 < poissonPmf B y := poissonPmf_pos hB_pos y
      have h2 : 0 < opt.optQ y := opt.optQ_pos hlam hA y
      rw [Real.log_mul hrtB_pos.ne' h1.ne', Real.log_mul hrtB_pos.ne' (mul_pos (Real.exp_pos _) h2).ne',
        Real.log_mul (Real.exp_pos _).ne' h2.ne', Real.log_exp, Real.log_div h1.ne' h2.ne']
      ring
    have hpt2 : ∀ y : ℕ,
        Real.log (poissonPmf u y / opt.optQ y) =
        (B - u) + (y : ℝ) * Real.log (u / B) + Real.log (poissonPmf B y / opt.optQ y) := by
      intro y
      have h1 : 0 < poissonPmf u y := poissonPmf_pos hu_pos y
      have h2 : 0 < poissonPmf B y := poissonPmf_pos hB_pos y
      have h3 : 0 < opt.optQ y := opt.optQ_pos hlam hA y
      have hrat : poissonPmf u y / poissonPmf B y = Real.exp (B - u) * (u / B) ^ y := by
        unfold poissonPmf
        rw [div_pow]
        have hfac : (y.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
        have hBpow : B ^ y ≠ 0 := pow_ne_zero y hB_pos.ne'
        have hexp : Real.exp (-u) / Real.exp (-B) = Real.exp (B - u) := by
          rw [← Real.exp_sub]; congr 1; ring
        rw [← hexp]; field_simp [hfac, hBpow, (Real.exp_pos (-B)).ne']
      have hsplit : poissonPmf u y / opt.optQ y = (poissonPmf u y / poissonPmf B y) * (poissonPmf B y / opt.optQ y) := by
        field_simp [h2.ne', h3.ne']
      rw [hsplit, Real.log_mul (div_pos h1 h2).ne' (div_pos h2 h3).ne', hrat,
        Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos hu_pos hB_pos) y).ne',
        Real.log_exp, Real.log_pow]
    have hsum_kl : Summable (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf u y / opt.optQ y)) := by
      have h1 := (opt.poissonKL_eq_digamma_sub_logRatio hlam hA hu_pos.le).1
      have h3 : Summable (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf u y / digammaWeight y)) :=
        (lemma2_part2_digamma_KL hu_pos).summable
      have h4 : Summable (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf u y / digammaWeight y) -
          poissonPmf u y * opt.logRatio y) := h3.sub h1
      have h5 : Summable (fun y : ℕ => poissonPmf u y * dtpcCapNats lam₀ A A) :=
        (poissonPmf_hasSum_one hu_pos.le).summable.mul_right _
      refine (h4.add h5).congr fun y => ?_
      unfold ShamaiOptimizer.logRatio ShamaiOptimizer.rescaledQ
      have hp : 0 < poissonPmf u y := poissonPmf_pos hu_pos y
      have hq : 0 < opt.optQ y := opt.optQ_pos hlam hA y
      have hd : 0 < digammaWeight y := digammaWeight_pos y
      rw [Real.log_div hp.ne' hq.ne', Real.log_div hp.ne' hd.ne',
        Real.log_div (mul_pos (Real.exp_pos _) hq).ne' hd.ne',
        Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp]
      ring
    have hoptQ_hasSum : HasSum opt.optQ 1 := by
      unfold ShamaiOptimizer.optQ outputPmf
      have h := hasSum_sum (s := Finset.univ) fun (i : Fin opt.k) _ =>
        (poissonPmf_hasSum_one (add_nonneg (opt.pts_mem i).1 hlam)).mul_left (opt.w.pmf i)
      simpa [opt.w.sum_one] using h
    have hkl_def : poissonKL u opt.optQ = ∑' y : ℕ, poissonPmf u y * Real.log (poissonPmf u y / opt.optQ y) := by
      have hrel : HasSum (fun y : ℕ => relativeTerm (poissonPmf u y) (opt.optQ y))
          ((∑' y : ℕ, poissonPmf u y * Real.log (poissonPmf u y / opt.optQ y)) - 1 + 1) := by
        refine ((hsum_kl.hasSum.sub (poissonPmf_hasSum_one hu_pos.le)).add hoptQ_hasSum).congr_fun fun y => ?_
        unfold relativeTerm
        rw [Real.log_div (poissonPmf_pos hu_pos y).ne' (opt.optQ_pos hlam hA y).ne']
      rw [sub_add_cancel] at hrel
      exact hrel.tsum_eq
    have hsum1 : HasSum (fun y : ℕ => poissonPmf u y * (B - u + dtpcCapNats lam₀ A A)) (B - u + dtpcCapNats lam₀ A A) := by
      simpa using (poissonPmf_hasSum_one hu_pos.le).mul_right (B - u + dtpcCapNats lam₀ A A)
    have hsum2 : HasSum (fun y : ℕ => poissonPmf u y * ((y : ℝ) * Real.log (u / B))) (u * Real.log (u / B)) := by
      have h := (poissonPmf_hasSum_mean hu_pos.le).mul_right (Real.log (u / B))
      exact h.congr_fun fun y => by ring
    have hsum_rem : Summable (fun y : ℕ => poissonPmf u y *
        (Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ opt y))) := by
      refine (hsum_kl.sub (hsum1.summable.add hsum2.summable)).congr fun y => ?_
      rw [hpt y, hpt2 y]; ring
    have htot : HasSum (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf u y / opt.optQ y))
        ((B - u + dtpcCapNats lam₀ A A) + u * Real.log (u / B) +
          ∑' y : ℕ, poissonPmf u y * (Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ opt y))) :=
      ((hsum1.add hsum2).add hsum_rem.hasSum).congr_fun fun y => by rw [hpt y, hpt2 y]; ring
    rw [hkl_def, htot.tsum_eq]; ring
  rw [← hreal]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- **Analyticity and Complex Growth of `peakAnalyticGap` (eq. (34)):**
    For any `γ ∈ (0, 1)`, there exist `C_γ > 0` and `B₀ ≥ 16` (depending only on `γ`) such that
    for all `λ₀ ≥ 0`, `A > 0` with `B = A + λ₀ ≥ B₀`, and every `opt : ShamaiOptimizer lam₀ A`:
    1. `AnalyticOnNhd ℂ (peakAnalyticGap opt) (closedBall (-1 : ℂ) (γ * √B))`,
    2. For every `x ∈ closedBall (-1 : ℂ) (γ * √B)`,
       `‖peakAnalyticGap opt x‖ ≤ C_γ * (1 + ‖x‖ ^ 2) * Real.exp (‖u‖ - u.re)` where `u = B - x √B`. -/
theorem peakAnalyticGap_analytic_and_growth {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (C_γ B₀ : ℝ), 0 < C_γ ∧ 16 ≤ B₀ ∧
      ∀ {lam₀ A : ℝ} (hlam : 0 ≤ lam₀) (hA : 0 < A) (hB : B₀ ≤ A + lam₀)
        (opt : ShamaiOptimizer lam₀ A),
        let B := A + lam₀
        AnalyticOnNhd ℂ (peakAnalyticGap opt) (closedBall (-1 : ℂ) (γ * Real.sqrt B)) ∧
        ∀ x ∈ closedBall (-1 : ℂ) (γ * Real.sqrt B),
          let u : ℂ := (B : ℂ) - x * (Real.sqrt B : ℂ)
          ‖peakAnalyticGap opt x‖ ≤ C_γ * (1 + ‖x‖ ^ 2) * Real.exp (‖u‖ - u.re) := by
  obtain ⟨C₃, B₁, hC₃_pos, hB1_16, henv⟩ := peak_quad_log_envelope
  set B₀ : ℝ := max B₁ ((4 / (1 - γ)) ^ 2)
  set C_γ : ℝ := 10 * C₃ + 20 / (1 - γ) + 100
  refine ⟨C_γ, B₀, by dsimp [C_γ]; positivity, le_trans hB1_16 (le_max_left _ _), ?_⟩
  intro lam₀ A hlam hA hB opt B
  have hB1 : B₁ ≤ B := (le_max_left _ _).trans hB
  have hB16 : 16 ≤ B := le_trans hB1_16 hB1
  have hB_pos : 0 < B := by linarith
  have hrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
  have hrtB_ge : 4 / (1 - γ) ≤ Real.sqrt B := by
    rw [Real.le_sqrt (by positivity) hB_pos.le]
    exact (le_max_right _ _).trans hB
  let a : ℕ → ℝ := fun y => Real.log (Real.sqrt B * poissonPmf B y) - Real.log (peakScaledQ opt y)
  have ha_bd : ∀ y : ℕ, |a y| ≤ C₃ * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2) := fun y => by
    dsimp only [a]
    rw [abs_sub_comm]
    exact (abs_sub _ _).trans (by simpa [B] using henv hlam hA hB1 opt y)
  -- Helper: on `closedBall (-1) (γ √B)`, `Re(u) > 0` (in fact `Re(u) ≥ (1 - γ) B > 0`)!
  have hu_re_pos : ∀ x ∈ closedBall (-1 : ℂ) (γ * Real.sqrt B),
      (1 - γ) * B ≤ ((B : ℂ) - x * (Real.sqrt B : ℂ)).re := by
    intro x hx
    have h1 : ‖x - (-1 : ℂ)‖ ≤ γ * Real.sqrt B := mem_closedBall_iff_norm.mp hx
    have h2 : (x + 1).re ≤ γ * Real.sqrt B := by
      calc (x + 1).re ≤ ‖x + 1‖ := Complex.re_le_norm _
        _ = ‖x - (-1 : ℂ)‖ := by ring_nf
        _ ≤ γ * Real.sqrt B := h1
    have h3 : x.re ≤ γ * Real.sqrt B - 1 := by simp only [Complex.add_re, Complex.one_re] at h2; linarith
    have hre : ((B : ℂ) - x * (Real.sqrt B : ℂ)).re = B - x.re * Real.sqrt B := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [hre]
    have hmul : x.re * Real.sqrt B ≤ γ * B - Real.sqrt B := by
      have := mul_le_mul_of_nonneg_right h3 hrtB_pos.le
      rw [sub_mul, mul_assoc, Real.mul_self_sqrt hB_pos.le, one_mul] at this
      exact this
    linarith
  -- Part 1: Analyticity on `closedBall (-1) (γ √B)`:
  have hana : AnalyticOnNhd ℂ (peakAnalyticGap opt) (closedBall (-1 : ℂ) (γ * Real.sqrt B)) := by
    -- The first part `u log(u/B) - u + B` is differentiable on the open half-plane `{x | 0 < (B - x √B).re}`!
    let U : Set ℂ := {x : ℂ | 0 < ((B : ℂ) - x * (Real.sqrt B : ℂ)).re}
    have hU_open : IsOpen U := isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_const.sub (continuous_id.mul continuous_const)))
    have hsub_U : closedBall (-1 : ℂ) (γ * Real.sqrt B) ⊆ U := fun x hx =>
      lt_of_lt_of_le (by positivity) (hu_re_pos x hx)
    have hdiff1 : DifferentiableOn ℂ (fun x : ℂ =>
        let u := (B : ℂ) - x * (Real.sqrt B : ℂ)
        u * Complex.log (u / (B : ℂ)) - u + (B : ℂ)) U := by
      intro x hx
      have hu_fun : DifferentiableAt ℂ (fun z : ℂ => (B : ℂ) - z * (Real.sqrt B : ℂ)) x :=
        (differentiableAt_const _).sub (differentiableAt_id.mul (differentiableAt_const _))
      have hslit : ((B : ℂ) - x * (Real.sqrt B : ℂ)) / (B : ℂ) ∈ Complex.slitPlane := by
        left; rw [Complex.div_ofReal_re]; exact div_pos hx hB_pos
      have hlog : DifferentiableAt ℂ (fun z : ℂ => Complex.log (((B : ℂ) - z * (Real.sqrt B : ℂ)) / (B : ℂ))) x :=
        DifferentiableAt.clog (hu_fun.div_const (B : ℂ)) hslit
      exact (((hu_fun.mul hlog).sub hu_fun).add (differentiableAt_const _)).differentiableWithinAt
    -- The Poisson series `z ↦ ∑' y, complexPoissonPmf z y * (a y : ℂ)` is entire because `|a y| ≤ C₃ (1 + (B + y)^2 / B)`!
    have hdiff2 : Differentiable ℂ (fun z : ℂ => ∑' y : ℕ, complexPoissonPmf z y * (a y : ℂ)) := by
      -- On every disk `closedBall 0 R`, `‖complexPoissonPmf z y * (a y : ℂ)‖ ≤ exp(R) * R^y / y! * C_B (1 + y)^2` (summable)!
      intro z₀
      set R : ℝ := ‖z₀‖ + 1
      have hR_pos : 0 < R := by dsimp [R]; positivity
      have ha_quad : ∀ y : ℕ, |a y| ≤ C₃ * (1 + 2 * B + 2 / B) * (1 + (y : ℝ)) ^ 2 := fun y => by
        refine (ha_bd y).trans ?_
        have h1 : ((B - (y : ℝ)) / Real.sqrt B) ^ 2 ≤ 2 * B + 2 * (y : ℝ) ^ 2 / B := by
          rw [div_pow, Real.sq_sqrt hB_pos.le]
          have hsq : (B - (y : ℝ)) ^ 2 ≤ 2 * B ^ 2 + 2 * (y : ℝ) ^ 2 := by nlinarith [sq_nonneg (B + (y : ℝ))]
          calc (B - (y : ℝ)) ^ 2 / B ≤ (2 * B ^ 2 + 2 * (y : ℝ) ^ 2) / B := div_le_div_of_nonneg_right hsq hB_pos.le
            _ = 2 * B + 2 * (y : ℝ) ^ 2 / B := by field_simp [hB_pos.ne']
        have hy1 : (1 : ℝ) ≤ (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
        have hy2 : (y : ℝ) ^ 2 ≤ (1 + (y : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
        have hdiv : 2 * (y : ℝ) ^ 2 / B ≤ (2 / B) * (1 + (y : ℝ)) ^ 2 := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith) hB_pos.le
        have hsum_le : 1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2 ≤ (1 + 2 * B + 2 / B) * (1 + (y : ℝ)) ^ 2 := by
          nlinarith [h1, hy1, hdiv, hB_pos]
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_le hC₃_pos.le
      set C_B : ℝ := C₃ * (1 + 2 * B + 2 / B)
      let M : ℕ → ℝ := fun y => Real.exp R * (R ^ y / (y.factorial : ℝ)) * (C_B * (1 + (y : ℝ)) ^ 2)
      have hM_sum : Summable M := by
        have h0 := (poissonPmf_hasSum_one hR_pos.le).summable
        have h1 := (poissonPmf_hasSum_mean hR_pos.le).summable
        have h2 : Summable (fun y : ℕ => poissonPmf R y * ((y : ℝ) * ((y : ℝ) - 1))) := by
          rw [← summable_nat_add_iff 2]
          refine (h0.mul_left (R ^ 2)).congr fun k => ?_
          unfold poissonPmf
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hk3 : (k.factorial : ℝ) ≠ 0 := by positivity
          push_cast; field_simp; ring
        have htot := (((h0.add (h1.mul_left 2)).add (h2.add h1)).mul_left (Real.exp (2 * R) * C_B))
        refine htot.congr fun y => ?_
        unfold M poissonPmf
        have hexp : Real.exp (2 * R) * Real.exp (-R) = Real.exp R := by rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (2 * R) * C_B * (Real.exp (-R) * R ^ y / ↑y.factorial +
                2 * (Real.exp (-R) * R ^ y / ↑y.factorial * ↑y) +
                (Real.exp (-R) * R ^ y / ↑y.factorial * (↑y * (↑y - 1)) +
                  Real.exp (-R) * R ^ y / ↑y.factorial * ↑y))
            = (Real.exp (2 * R) * Real.exp (-R)) * (R ^ y / ↑y.factorial) * (C_B * (1 + ↑y) ^ 2) := by ring
          _ = Real.exp R * (R ^ y / ↑y.factorial) * (C_B * (1 + ↑y) ^ 2) := by rw [hexp]
      have hball_diff : DifferentiableOn ℂ (fun z : ℂ => ∑' y : ℕ, complexPoissonPmf z y * (a y : ℂ)) (ball 0 R) := by
        have hdiff_term : ∀ y : ℕ, DifferentiableOn ℂ (fun z : ℂ => complexPoissonPmf z y * (a y : ℂ)) (ball 0 R) := fun y =>
          (((Complex.differentiable_exp.comp differentiable_id.neg).mul (differentiable_id.pow y)).div_const _).mul_const _ |>.differentiableOn
        refine differentiableOn_tsum_of_summable_norm hM_sum hdiff_term isOpen_ball fun y z hz => ?_
        have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
        unfold complexPoissonPmf
        rw [norm_mul, norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, norm_pow,
          Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
        have hre : -z.re ≤ R := by linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
        have h1 : Real.exp (-z.re) * ‖z‖ ^ y / (y.factorial : ℝ) ≤ Real.exp R * (R ^ y / (y.factorial : ℝ)) := by
          rw [mul_div_assoc]
          exact mul_le_mul (Real.exp_le_exp.mpr hre)
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hzR y) (Nat.cast_nonneg _))
            (by positivity) (Real.exp_pos _).le
        exact mul_le_mul h1 (ha_quad y) (abs_nonneg _) (by positivity)
      exact hball_diff.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; dsimp [R]; linarith))
    have hdiff_all : DifferentiableOn ℂ (peakAnalyticGap opt) U := by
      refine hdiff1.add ?_
      exact (hdiff2.comp ((differentiable_const _).sub (differentiable_id.mul (differentiable_const _)))).differentiableOn
    exact (hdiff_all.analyticOnNhd hU_open).mono hsub_U
  refine ⟨hana, fun x hx => ?_⟩
  set u : ℂ := (B : ℂ) - x * (Real.sqrt B : ℂ)
  have hu_re : (1 - γ) * B ≤ u.re := hu_re_pos x hx
  have hu_pos_norm : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) (hu_re.trans (Complex.re_le_norm u))
  have hexp_ge1 : 1 ≤ Real.exp (‖u‖ - u.re) := Real.one_le_exp (sub_nonneg.mpr (Complex.re_le_norm u))
  -- Part 2a: Bound `‖u log(u/B) - u + B‖ ≤ (20 / (1 - γ) + 10) * (1 + ‖x‖^2)`:
  -- Write `w := -x / √B`, so `u / B = 1 + w` and `‖w‖ = ‖x‖ / √B ≤ γ + 1 / √B < 1` (in fact `u.re / B ≥ 1 - γ`)!
  -- By `‖u log(u/B) - u + B‖ = B * ‖(1 + w) log(1 + w) - w‖`:
  -- Use `|Complex.log (u / B) - w| ≤ ...`: even simpler!
  -- For `w = (u - B) / B = -x / √B`: `‖w‖ = ‖x‖ / √B`.
  -- `u * log(u/B) - u + B = B * (1 + w) * (log(1 + w) - w) + B * w^2`? Wait:
  -- `(1 + w) log(1 + w) - w = (1 + w)(log(1 + w) - w) + w^2`!
  -- Wait: if `‖w‖ ≤ 1/2`, `‖log(1 + w) - w‖ ≤ ‖w‖^2`, so `B * ‖(1 + w) log(1 + w) - w‖ ≤ 3 B ‖w‖^2 = 3 ‖x‖^2`!
  -- If `‖w‖ > 1/2`, then `‖x‖ > √B / 2`, so `B < 4 ‖x‖^2`, and `‖u log(u/B) - u + B‖ ≤ B (‖u/B‖ (|log(‖u/B‖)| + π) + ‖u/B‖ + 1)`
  -- and `‖u/B‖ ≤ 1 + ‖w‖ ≤ 3`, `‖u/B‖ ≥ 1 - γ`, so `|log ‖u/B‖| ≤ max (log 3) (log (1/(1-γ))) ≤ 2 + 1/(1-γ)`!
  -- Thus in BOTH cases, `‖u log(u/B) - u + B‖ ≤ (20 / (1 - γ) + 20) * (1 + ‖x‖^2)`!!
  have hfirst_bd : ‖u * Complex.log (u / (B : ℂ)) - u + (B : ℂ)‖ ≤ (20 / (1 - γ) + 100) * (1 + ‖x‖ ^ 2) := by
    set w : ℂ := -x / (Real.sqrt B : ℂ)
    have hu_w : u / (B : ℂ) = 1 + w := by
      dsimp only [u, w]
      have hneB : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
      have hneR : (Real.sqrt B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrtB_pos.ne'
      have hsq : (Real.sqrt B : ℂ) * (Real.sqrt B : ℂ) = (B : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hB_pos.le]
      field_simp [hneB, hneR]; linear_combination -x * hsq
    have hw_norm : ‖w‖ = ‖x‖ / Real.sqrt B := by
      dsimp only [w]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hrtB_pos.le]
    have hx_le : ‖x‖ ≤ γ * Real.sqrt B + 1 := by
      have h1 : ‖x - (-1 : ℂ)‖ ≤ γ * Real.sqrt B := mem_closedBall_iff_norm.mp hx
      calc ‖x‖ = ‖(x - (-1 : ℂ)) + (-1 : ℂ)‖ := by ring_nf
        _ ≤ ‖x - (-1 : ℂ)‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
        _ ≤ γ * Real.sqrt B + 1 := by rw [norm_neg, norm_one]; linarith
    have hw_le2 : ‖w‖ ≤ 2 := by
      rw [hw_norm, div_le_iff₀ hrtB_pos]
      have h1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr (by linarith)
      nlinarith
    by_cases hw_sm : ‖w‖ ≤ 1 / 2
    · -- `‖w‖ ≤ 1/2`: use `Complex.norm_log_one_add_sub_self_le`!
      have hlog_err : ‖Complex.log (1 + w) - w‖ ≤ ‖w‖ ^ 2 := by
        have h1 := Complex.norm_log_one_add_sub_self_le (z := w) (by linarith)
        have h2 : 1 - ‖w‖ ≥ 1 / 2 := by linarith
        calc ‖Complex.log (1 + w) - w‖ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 := h1
          _ ≤ ‖w‖ ^ 2 * 2 / 2 := by
              gcongr; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          _ = ‖w‖ ^ 2 := by ring
      have hid : u * Complex.log (u / (B : ℂ)) - u + (B : ℂ) =
          (B : ℂ) * ((1 + w) * (Complex.log (1 + w) - w) + w ^ 2) := by
        have hu_eq : u = (B : ℂ) * (1 + w) := by
          rw [← hu_w, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hB_pos.ne')]
        rw [hu_w, hu_eq]; ring
      rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB_pos.le]
      have htri : ‖(1 + w) * (Complex.log (1 + w) - w) + w ^ 2‖ ≤ 3 * ‖w‖ ^ 2 := by
        have hadd := norm_add_le ((1 + w) * (Complex.log (1 + w) - w)) (w ^ 2)
        rw [norm_mul, norm_pow] at hadd
        have h1w : ‖1 + w‖ ≤ 1 + ‖w‖ := (norm_add_le 1 w).trans (by rw [norm_one])
        have hmul : ‖1 + w‖ * ‖Complex.log (1 + w) - w‖ ≤ (1 + ‖w‖) * ‖w‖ ^ 2 :=
          mul_le_mul h1w hlog_err (norm_nonneg _) (by positivity)
        nlinarith only [hadd, hmul, hw_sm, norm_nonneg w, sq_nonneg ‖w‖]
      have hBw2 : B * (3 * ‖w‖ ^ 2) = 3 * ‖x‖ ^ 2 := by
        rw [hw_norm, div_pow, Real.sq_sqrt hB_pos.le]; field_simp [hB_pos.ne']
      calc B * ‖(1 + w) * (Complex.log (1 + w) - w) + w ^ 2‖
          ≤ B * (3 * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left htri hB_pos.le
        _ = 3 * ‖x‖ ^ 2 := hBw2
        _ ≤ (20 / (1 - γ) + 100) * (1 + ‖x‖ ^ 2) := by
            have : 0 < 20 / (1 - γ) := by positivity
            nlinarith [sq_nonneg ‖x‖]
    · -- `‖w‖ > 1/2`, so `B < 4 ‖x‖^2`!
      push Not at hw_sm
      have hB_le_4x2 : B ≤ 4 * ‖x‖ ^ 2 := by
        rw [hw_norm, lt_div_iff₀ hrtB_pos] at hw_sm
        have h1 := pow_le_pow_left₀ (by positivity) hw_sm.le 2
        rw [mul_pow, Real.sq_sqrt hB_pos.le] at h1; linarith
      have huB_ub : ‖u / (B : ℂ)‖ ≤ 3 := by
        rw [hu_w]; exact (norm_add_le 1 w).trans (by rw [norm_one]; linarith)
      have huB_lb : 1 - γ ≤ ‖u / (B : ℂ)‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB_pos.le, le_div_iff₀ hB_pos]
        exact hu_re.trans (Complex.re_le_norm u)
      have hlog_bd : ‖Complex.log (u / (B : ℂ))‖ ≤ 1 / (1 - γ) + 5 := by
        have h1 : ‖Complex.log (u / (B : ℂ))‖ ≤ |Real.log ‖u / (B : ℂ)‖| + Real.pi := by
          have hre := Complex.log_re (u / (B : ℂ))
          have him := Complex.log_im (u / (B : ℂ))
          have harg : |(u / (B : ℂ)).arg| ≤ Real.pi := Complex.abs_arg_le_pi _
          calc ‖Complex.log (u / (B : ℂ))‖
              ≤ |(Complex.log (u / (B : ℂ))).re| + |(Complex.log (u / (B : ℂ))).im| := Complex.norm_le_abs_re_add_abs_im _
            _ ≤ |Real.log ‖u / (B : ℂ)‖| + Real.pi := by rw [hre, him]; linarith
        have habs_log : |Real.log ‖u / (B : ℂ)‖| ≤ 1 / (1 - γ) + 1 := by
          rw [abs_le]; constructor
          · have h2 := Real.log_le_log (by linarith) huB_lb
            have h3 : Real.log (1 / (1 - γ)) ≤ 1 / (1 - γ) := by
              linarith [Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - γ) by positivity)]
            have h4 : Real.log (1 / (1 - γ)) = -Real.log (1 - γ) := by rw [one_div, Real.log_inv]
            linarith
          · have h2 := Real.log_le_log (by linarith) huB_ub
            have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
            have h4 : 1 ≤ 1 / (1 - γ) := by rw [one_le_div (by linarith)]; linarith
            linarith
        linarith [Real.pi_lt_four]
      have hnorm_u : ‖u‖ ≤ 3 * B := by
        have := huB_ub; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hB_pos.le, div_le_iff₀ hB_pos] at this
        exact this
      have htri : ‖u * Complex.log (u / (B : ℂ)) - u + (B : ℂ)‖ ≤ (3 / (1 - γ) + 19) * B := by
        calc ‖u * Complex.log (u / (B : ℂ)) - u + (B : ℂ)‖
            ≤ ‖u * Complex.log (u / (B : ℂ))‖ + ‖u‖ + ‖(B : ℂ)‖ := by
              calc _ ≤ ‖u * Complex.log (u / (B : ℂ)) - u‖ + ‖(B : ℂ)‖ := norm_add_le _ _
                _ ≤ ‖u * Complex.log (u / (B : ℂ))‖ + ‖u‖ + ‖(B : ℂ)‖ := by linarith [norm_sub_le (u * Complex.log (u / (B : ℂ))) u]
          _ = ‖u‖ * ‖Complex.log (u / (B : ℂ))‖ + ‖u‖ + B := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hB_pos.le]
          _ ≤ (3 * B) * (1 / (1 - γ) + 5) + 3 * B + B := by gcongr
          _ = (3 / (1 - γ) + 19) * B := by ring
      have h4 : (3 / (1 - γ) + 19) * B ≤ (12 / (1 - γ) + 76) * ‖x‖ ^ 2 := by
        calc (3 / (1 - γ) + 19) * B ≤ (3 / (1 - γ) + 19) * (4 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hB_le_4x2 (by positivity)
          _ = (12 / (1 - γ) + 76) * ‖x‖ ^ 2 := by ring
      have h5 : (12 / (1 - γ) + 76) * ‖x‖ ^ 2 ≤ (20 / (1 - γ) + 100) * (1 + ‖x‖ ^ 2) := by
        have hpos : 0 < 1 / (1 - γ) := by positivity
        have hcoeff : 12 / (1 - γ) + 76 ≤ 20 / (1 - γ) + 100 := by
          have : 12 / (1 - γ) = 12 * (1 / (1 - γ)) := by ring
          have : 20 / (1 - γ) = 20 * (1 / (1 - γ)) := by ring
          linarith
        calc (12 / (1 - γ) + 76) * ‖x‖ ^ 2 ≤ (20 / (1 - γ) + 100) * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
          _ ≤ (20 / (1 - γ) + 100) * (1 + ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
  -- Part 2b: Bound the Poisson sum `‖∑' y, complexPoissonPmf u y * (a y : ℂ)‖ ≤ 10 * C₃ * (1 + ‖x‖^2) * exp(‖u‖ - u.re)`!
  -- Since `‖complexPoissonPmf u y‖ = exp(‖u‖ - u.re) * poissonPmf ‖u‖ y`,
  -- `∑' y, poissonPmf ‖u‖ y * (1 + ((B - y) / √B)^2) = 1 + (‖u‖ + (‖u‖ - B)^2) / B`!
  -- And `|‖u‖ - B| ≤ ‖u - B‖ = ‖x‖ √B`, so `(‖u‖ - B)^2 / B ≤ ‖x‖^2`, and `‖u‖ / B ≤ 3`,
  -- giving `1 + 3 + ‖x‖^2 ≤ 4 (1 + ‖x‖^2)`!!
  have hsum_bd : ‖∑' y : ℕ, complexPoissonPmf u y * (a y : ℂ)‖ ≤
      10 * C₃ * (1 + ‖x‖ ^ 2) * Real.exp (‖u‖ - u.re) := by
    have h0 := poissonPmf_hasSum_one (norm_nonneg u)
    have h1 := poissonPmf_hasSum_mean (norm_nonneg u)
    have h2 : HasSum (fun y : ℕ => poissonPmf ‖u‖ y * ((y : ℝ) * ((y : ℝ) - 1))) (‖u‖ ^ 2) := by
      rw [← hasSum_nat_add_iff' 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        zero_mul, sub_self, mul_zero, add_zero, sub_zero]
      have h := h0.mul_left (‖u‖ ^ 2); rw [mul_one] at h
      refine h.congr_fun fun k => ?_
      unfold poissonPmf
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk3 : (k.factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    have hquad_hasSum : HasSum (fun y : ℕ => poissonPmf ‖u‖ y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2))
        (1 + (‖u‖ + (‖u‖ - B) ^ 2) / B) := by
      have hsq : HasSum (fun y : ℕ => poissonPmf ‖u‖ y * (B - (y : ℝ)) ^ 2) (‖u‖ + (‖u‖ - B) ^ 2) := by
        have hc := ((h0.mul_left (B ^ 2)).add (h1.mul_left (-2 * B))).add (h2.add h1)
        have hval : B ^ 2 * 1 + -2 * B * ‖u‖ + (‖u‖ ^ 2 + ‖u‖) = ‖u‖ + (‖u‖ - B) ^ 2 := by ring
        rw [hval] at hc
        exact hc.congr_fun fun y => by ring
      have htot := h0.add (hsq.div_const B)
      refine htot.congr_fun fun y => ?_
      rw [div_pow, Real.sq_sqrt hB_pos.le]; ring
    have hnorm_pt : ∀ y : ℕ, ‖complexPoissonPmf u y * (a y : ℂ)‖ ≤
        Real.exp (‖u‖ - u.re) * C₃ * (poissonPmf ‖u‖ y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2)) := by
      intro y
      have hp_norm : ‖complexPoissonPmf u y‖ = Real.exp (‖u‖ - u.re) * poissonPmf ‖u‖ y := by
        unfold complexPoissonPmf poissonPmf
        rw [norm_div, norm_mul, Complex.norm_exp, Complex.neg_re, norm_pow, Complex.norm_natCast]
        have hexp : Real.exp (-u.re) = Real.exp (‖u‖ - u.re) * Real.exp (-‖u‖) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [norm_mul, hp_norm, Complex.norm_real, Real.norm_eq_abs]
      calc Real.exp (‖u‖ - u.re) * poissonPmf ‖u‖ y * |a y|
          ≤ Real.exp (‖u‖ - u.re) * poissonPmf ‖u‖ y * (C₃ * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2)) :=
            mul_le_mul_of_nonneg_left (ha_bd y) (mul_nonneg (Real.exp_pos _).le (poissonPmf_nonneg (norm_nonneg u) y))
        _ = Real.exp (‖u‖ - u.re) * C₃ * (poissonPmf ‖u‖ y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2)) := by ring
    have hnorm_sum : Summable (fun y : ℕ => ‖complexPoissonPmf u y * (a y : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun y => norm_nonneg _) hnorm_pt
        (hquad_hasSum.summable.mul_left (Real.exp (‖u‖ - u.re) * C₃))
    have hdiff_le : (‖u‖ - B) ^ 2 / B ≤ ‖x‖ ^ 2 := by
      have h1 : |‖u‖ - B| ≤ ‖x‖ * Real.sqrt B := by
        have h2 : |‖u‖ - ‖(B : ℂ)‖| ≤ ‖u - (B : ℂ)‖ := abs_norm_sub_norm_le u (B : ℂ)
        rw [Complex.norm_real, Real.norm_of_nonneg hB_pos.le] at h2
        have huB : u - (B : ℂ) = -(x * (Real.sqrt B : ℂ)) := by dsimp [u]; ring
        rw [huB, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrtB_pos.le] at h2
        exact h2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hB_pos.le] at h2
      rwa [div_le_iff₀ hB_pos]
    have hu_le_3B : ‖u‖ / B ≤ 3 := by
      have h1 : ‖x‖ ≤ γ * Real.sqrt B + 1 := by
        have h := mem_closedBall_iff_norm.mp hx
        calc ‖x‖ = ‖(x - (-1 : ℂ)) + (-1 : ℂ)‖ := by ring_nf
          _ ≤ ‖x - (-1 : ℂ)‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
          _ ≤ γ * Real.sqrt B + 1 := by rw [norm_neg, norm_one]; linarith
      have hu_le : ‖u‖ ≤ 3 * B := by
        dsimp only [u]
        calc ‖(B : ℂ) - x * (Real.sqrt B : ℂ)‖ ≤ ‖(B : ℂ)‖ + ‖x * (Real.sqrt B : ℂ)‖ := norm_sub_le _ _
          _ = B + ‖x‖ * Real.sqrt B := by rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hB_pos.le, Real.norm_of_nonneg hrtB_pos.le]
          _ ≤ B + (γ * Real.sqrt B + 1) * Real.sqrt B := by gcongr
          _ = (1 + γ) * B + Real.sqrt B := by rw [add_mul, mul_assoc, Real.mul_self_sqrt hB_pos.le, one_mul]; ring
          _ ≤ 3 * B := by
              have : Real.sqrt B ≤ B := by
                have : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr (by linarith)
                nlinarith [Real.sq_sqrt hB_pos.le]
              nlinarith
      rwa [div_le_iff₀ hB_pos]
    calc ‖∑' y : ℕ, complexPoissonPmf u y * (a y : ℂ)‖
        ≤ ∑' y : ℕ, ‖complexPoissonPmf u y * (a y : ℂ)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' y : ℕ, Real.exp (‖u‖ - u.re) * C₃ * (poissonPmf ‖u‖ y * (1 + ((B - (y : ℝ)) / Real.sqrt B) ^ 2)) :=
          hnorm_sum.tsum_le_tsum hnorm_pt (hquad_hasSum.summable.mul_left _)
      _ = Real.exp (‖u‖ - u.re) * C₃ * (1 + (‖u‖ + (‖u‖ - B) ^ 2) / B) := by
          rw [tsum_mul_left, hquad_hasSum.tsum_eq]
      _ ≤ Real.exp (‖u‖ - u.re) * C₃ * (4 + ‖x‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [add_div]; linarith
      _ ≤ 10 * C₃ * (1 + ‖x‖ ^ 2) * Real.exp (‖u‖ - u.re) := by
          have h1 : 4 + ‖x‖ ^ 2 ≤ 10 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖x‖]
          calc Real.exp (‖u‖ - u.re) * C₃ * (4 + ‖x‖ ^ 2)
              ≤ Real.exp (‖u‖ - u.re) * C₃ * (10 * (1 + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 10 * C₃ * (1 + ‖x‖ ^ 2) * Real.exp (‖u‖ - u.re) := by ring
  unfold peakAnalyticGap
  calc ‖u * Complex.log (u / (B : ℂ)) - u + (B : ℂ) + ∑' y : ℕ, complexPoissonPmf u y * (a y : ℂ)‖
      ≤ ‖u * Complex.log (u / (B : ℂ)) - u + (B : ℂ)‖ + ‖∑' y : ℕ, complexPoissonPmf u y * (a y : ℂ)‖ := norm_add_le _ _
    _ ≤ (20 / (1 - γ) + 100) * (1 + ‖x‖ ^ 2) * Real.exp (‖u‖ - u.re) + 10 * C₃ * (1 + ‖x‖ ^ 2) * Real.exp (‖u‖ - u.re) := by
        have h1 : (20 / (1 - γ) + 100) * (1 + ‖x‖ ^ 2) ≤ (20 / (1 - γ) + 100) * (1 + ‖x‖ ^ 2) * Real.exp (‖u‖ - u.re) :=
          le_mul_of_one_le_right (by positivity) hexp_ge1
        linarith
    _ = C_γ * (1 + ‖x‖ ^ 2) * Real.exp (‖u‖ - u.re) := by dsimp only [C_γ]; ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds