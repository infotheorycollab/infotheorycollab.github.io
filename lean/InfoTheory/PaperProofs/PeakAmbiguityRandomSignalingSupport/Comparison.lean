import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.ComparisonTools
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lemma 1 (`lem:compare`): Threshold Sandwich and Uniform Comparison

This module completes the proof of Lemma 1 (`lemma1_compare`):
1. `cdf_sandwich`: for `N ≥ 4`, `0 ≤ u ≤ (log(2N))²`, any unitary `U`, and all three
   searches `kind`, `P(M_Z ≤ u - e_N) - r_N ≤ P(M ≤ u) ≤ P(M_Z ≤ u + e_N) + r_N`.
2. `tendsto_lemma1ErrE`, `tendsto_L2_mul_lemma1ErrR`, `tendsto_lemma1ErrR`: asymptotic
   vanishing of the error terms `e_N = O(L⁻³)` and `L² r_N = O(L²² / √N)`.
3. `expect_diff_bound`: uniform expectation comparison via layercake integration.
4. `lemma1_compare`: full statement of Lemma 1 (uniform expectation comparison and
   convergence-in-law transfer for `c_N = O(log N)`).
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Error Rates and Threshold Sandwich -/

/-- Explicit shift error `e_N = O(L⁻³)` for the Lemma 1 threshold sandwich. -/
def lemma1ErrE (N : ℕ) : ℝ :=
  let L : ℝ := Real.log (2 * (N : ℝ))
  let K : ℕ := Nat.ceil (L ^ 4)
  let δ : ℝ := L ^ (-4 : ℤ)
  let β : ℝ := L ^ (6 : ℕ)
  let η : ℝ := Real.log (2 * (N : ℝ) ^ 2 * (K : ℝ)) / β
  let cK : ℝ := Real.cos (Real.pi / (K : ℝ))
  ((L + η + δ) / cK) ^ 2 - L ^ 2

/-- Explicit probability error `r_N = O(L²⁰ / √N)` for the Lemma 1 threshold sandwich. -/
def lemma1ErrR (μ : SymbolLaw) (N : ℕ) : ℝ :=
  let L : ℝ := Real.log (2 * (N : ℝ))
  let K : ℕ := Nat.ceil (L ^ 4)
  let δ : ℝ := L ^ (-4 : ℤ)
  let β : ℝ := L ^ (6 : ℕ)
  let m : ℕ := (N * N) * K
  lindebergConst μ * (1 / δ ^ 3 + β / δ ^ 2 + β ^ 2 / δ) *
    (2 * Real.log (2 * (m : ℝ)) + 2) ^ (3 / 2 : ℝ) / Real.sqrt (N : ℝ) +
  (5 * (5040 / δ ^ 2 + 8 * β / δ) + 4) *
    Real.sqrt ((Real.log (2 * ((m : ℝ) ^ 2)) + 1) / (N : ℝ))

private lemma log_two_mul_ge_two {N : ℕ} (hN : 4 ≤ N) : (2 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
  have hexp2 : Real.exp 2 ≤ 8 := by
    have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)

private lemma lemma1ErrR_nonneg (μ : SymbolLaw) {N : ℕ} (hN : 4 ≤ N) : 0 ≤ lemma1ErrR μ N := by
  have hNpos : 0 < N := by omega
  have hL_ge : (2 : ℝ) ≤ Real.log (2 * (N : ℝ)) := log_two_mul_ge_two hN
  have hL_pos : 0 < Real.log (2 * (N : ℝ)) := by linarith
  let K : ℕ := Nat.ceil ((Real.log (2 * (N : ℝ))) ^ 4)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    exact_mod_cast this
  have hlc_nn : 0 ≤ lindebergConst μ := lindebergConst_nonneg μ
  have hlog1_nn : 0 ≤ 2 * Real.log (2 * ((N * N * K : ℕ) : ℝ)) + 2 := by
    have h1 : 1 ≤ N * N * K := Nat.mul_pos (Nat.mul_pos hNpos hNpos) hK_pos
    have h2 : (1 : ℝ) ≤ ((N * N * K : ℕ) : ℝ) := Nat.one_le_cast.mpr h1
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * ((N * N * K : ℕ) : ℝ))]
  have hlog2_nn : 0 ≤ Real.log (2 * (((N * N * K : ℕ) : ℝ)) ^ 2) + 1 := by
    have h1 : 1 ≤ N * N * K := Nat.mul_pos (Nat.mul_pos hNpos hNpos) hK_pos
    have h2 : (1 : ℝ) ≤ ((N * N * K : ℕ) : ℝ) := Nat.one_le_cast.mpr h1
    linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 2 * (((N * N * K : ℕ) : ℝ)) ^ 2)]
  dsimp [lemma1ErrR]
  have hδ_pos : 0 < Real.log (2 * (N : ℝ)) ^ (-4 : ℤ) := zpow_pos hL_pos _
  have hβ_pos : 0 < Real.log (2 * (N : ℝ)) ^ (6 : ℕ) := pow_pos hL_pos _
  have hrp_nn : 0 ≤ (2 * Real.log (2 * ((N * N * K : ℕ) : ℝ)) + 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg hlog1_nn _
  positivity

private lemma lemma1ErrE_nonneg {N : ℕ} (hN : 4 ≤ N) : 0 ≤ lemma1ErrE N := by
  let L : ℝ := Real.log (2 * (N : ℝ))
  have hL_ge : (2 : ℝ) ≤ L := log_two_mul_ge_two hN
  have hL_pos : 0 < L := by linarith
  let K : ℕ := Nat.ceil (L ^ 4)
  have hL4 : (16 : ℝ) ≤ L ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL_ge 4
  have hK_ge : (16 : ℝ) ≤ (K : ℝ) := hL4.trans (Nat.le_ceil _)
  have hcK_pos : 0 < Real.cos (Real.pi / (K : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hpiK : Real.pi / (K : ℝ) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    exact ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by linarith : (0 : ℝ) < (K : ℝ))], hpiK⟩
  have hcK_le1 : Real.cos (Real.pi / (K : ℝ)) ≤ 1 := Real.cos_le_one _
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hη_nn : 0 ≤ Real.log (2 * (N : ℝ) ^ 2 * (K : ℝ)) / L ^ 6 :=
    div_nonneg (Real.log_nonneg (by nlinarith)) (by positivity)
  have hδ_nn : 0 ≤ L ^ (-4 : ℤ) := zpow_nonneg hL_pos.le _
  have hge : L ≤ (L + Real.log (2 * (N : ℝ) ^ 2 * (K : ℝ)) / L ^ 6 + L ^ (-4 : ℤ)) /
      Real.cos (Real.pi / (K : ℝ)) :=
    (le_div_iff₀ hcK_pos).mpr (by nlinarith)
  dsimp [lemma1ErrE]
  nlinarith

private lemma thresh_up_helper {t L η δ cK : ℝ} (ht0 : 0 ≤ t) (htL : t ≤ L)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hcK0 : 0 < cK) (hcK1 : cK ≤ 1) :
    ((t + η + δ) / cK) ^ 2 ≤ t ^ 2 + (((L + η + δ) / cK) ^ 2 - L ^ 2) := by
  have h1 : (t + η + δ) / cK - t ≤ (L + η + δ) / cK - L := by
    have hf : ∀ x : ℝ, (x + η + δ) / cK - x = x * (1 / cK - 1) + (η + δ) / cK := fun x => by
      field_simp [hcK0.ne']; ring
    rw [hf t, hf L]
    have hnn : 0 ≤ 1 / cK - 1 := by rw [sub_nonneg, one_le_div hcK0]; exact hcK1
    nlinarith
  have h2 : (t + η + δ) / cK + t ≤ (L + η + δ) / cK + L := by
    have : (t + η + δ) / cK ≤ (L + η + δ) / cK := div_le_div_of_nonneg_right (by linarith) hcK0.le
    linarith
  have hdiff_nn : 0 ≤ (t + η + δ) / cK - t := by
    have : t ≤ (t + η + δ) / cK := (le_div_iff₀ hcK0).mpr (by nlinarith)
    linarith
  have hmul : ((t + η + δ) / cK - t) * ((t + η + δ) / cK + t) ≤
      ((L + η + δ) / cK - L) * ((L + η + δ) / cK + L) :=
    mul_le_mul h1 h2 (by positivity) (by linarith)
  nlinarith

private lemma thresh_lo_helper {x t L η δ cK : ℝ} (hx0 : 0 ≤ x) (ht0 : 0 ≤ t) (htL : t ≤ L)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hcK0 : 0 < cK) (hcK1 : cK ≤ 1)
    (hxu : x ≤ t ^ 2 - (((L + η + δ) / cK) ^ 2 - L ^ 2)) :
    Real.sqrt x ≤ t * cK - δ - η := by
  have hcKsq_pos : 0 < cK ^ 2 := sq_pos_of_pos hcK0
  have hcKsq_le : cK ^ 2 ≤ 1 := by nlinarith
  have hinv_ge : 1 - cK ^ 2 ≤ (1 / cK) ^ 2 - 1 := by
    rw [div_pow, one_pow]
    have h : (1 - cK ^ 2) * cK ^ 2 ≤ 1 - cK ^ 2 := by nlinarith
    have h2 : 1 - cK ^ 2 ≤ (1 - cK ^ 2) / cK ^ 2 := (le_div_iff₀ hcKsq_pos).mpr h
    have h3 : (1 - cK ^ 2) / cK ^ 2 = 1 / cK ^ 2 - 1 := by field_simp [hcKsq_pos.ne']
    linarith
  have hLsq_ge : t ^ 2 * (1 - cK ^ 2) ≤ L ^ 2 * ((1 / cK) ^ 2 - 1) := by
    have ht2 : t ^ 2 ≤ L ^ 2 := by nlinarith
    have h1 : t ^ 2 * (1 - cK ^ 2) ≤ L ^ 2 * (1 - cK ^ 2) := mul_le_mul_of_nonneg_right ht2 (by linarith)
    have h2 : L ^ 2 * (1 - cK ^ 2) ≤ L ^ 2 * ((1 / cK) ^ 2 - 1) := mul_le_mul_of_nonneg_left hinv_ge (sq_nonneg L)
    linarith
  have hcross : 2 * t * cK * (δ + η) ≤ 2 * L * (η + δ) / cK ^ 2 := by
    have hL0 : 0 ≤ L := ht0.trans htL
    have h1 : t * cK ≤ L := by nlinarith
    have h2 : 2 * L * (η + δ) ≤ 2 * L * (η + δ) / cK ^ 2 :=
      (le_div_iff₀ hcKsq_pos).mpr (mul_le_of_le_one_right (by positivity) hcKsq_le)
    nlinarith
  have hexp_rhs : ((L + η + δ) / cK) ^ 2 - L ^ 2 =
      L ^ 2 * ((1 / cK) ^ 2 - 1) + 2 * L * (η + δ) / cK ^ 2 + ((η + δ) / cK) ^ 2 := by
    field_simp [hcK0.ne']; ring
  have heE_ge : t ^ 2 - (t * cK - δ - η) ^ 2 ≤ ((L + η + δ) / cK) ^ 2 - L ^ 2 := by
    rw [hexp_rhs]; nlinarith [sq_nonneg ((η + δ) / cK), sq_nonneg (δ + η)]
  have hsq_ge : x ≤ (t * cK - δ - η) ^ 2 := by linarith
  have htc_nn : 0 ≤ t * cK - δ - η := by
    by_contra hneg; push Not at hneg
    have hL0 : 0 ≤ L := ht0.trans htL
    have ht_lt : t < (δ + η) / cK := (lt_div_iff₀ hcK0).mpr (by linarith)
    have hpos : 0 ≤ (δ + η) / cK := div_nonneg (by linarith) hcK0.le
    have hu_lt : t ^ 2 < ((δ + η) / cK) ^ 2 := sq_lt_sq' (by linarith) ht_lt
    have heE_ge2 : ((δ + η) / cK) ^ 2 ≤ ((L + η + δ) / cK) ^ 2 - L ^ 2 := by
      have h1 : L ^ 2 ≤ (L / cK) ^ 2 := by
        rw [div_pow]; exact (le_div_iff₀ hcKsq_pos).mpr (by nlinarith)
      have h2 : ((L + η + δ) / cK) ^ 2 = (L / cK) ^ 2 + 2 * L * (η + δ) / cK ^ 2 + ((δ + η) / cK) ^ 2 := by
        field_simp [hcK0.ne']; ring
      rw [h2]; linarith [show 0 ≤ 2 * L * (η + δ) / cK ^ 2 by positivity]
    linarith
  calc Real.sqrt x ≤ Real.sqrt ((t * cK - δ - η) ^ 2) := Real.sqrt_le_sqrt hsq_ge
    _ = t * cK - δ - η := Real.sqrt_sq htc_nn

/-- **Threshold sandwich (Step 3 of Lemma 1):**
For `N ≥ 4`, `0 ≤ u ≤ (log(2N))²`, any unitary `U`, and any of the three searches `kind`:
```
P(M_Z ≤ u - e_N) - r_N ≤ P(M ≤ u) ≤ P(M_Z ≤ u + e_N) + r_N.
``` -/
theorem cdf_sandwich (μ : SymbolLaw) {N : ℕ} (hN : 4 ≤ N) (kind : SearchKind)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {u : ℝ} (hu0 : 0 ≤ u) (huL : u ≤ (Real.log (2 * (N : ℝ))) ^ 2) :
    (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N U ω ≤ u - lemma1ErrE N} -
        lemma1ErrR μ N ≤
      (μ.payloadMeasure N).real {s | normPeakSq kind N U s ≤ u} ∧
    (μ.payloadMeasure N).real {s | normPeakSq kind N U s ≤ u} ≤
      (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N U ω ≤ u + lemma1ErrE N} +
        lemma1ErrR μ N := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let L : ℝ := Real.log (2 * (N : ℝ))
  have hL_ge : (2 : ℝ) ≤ L := log_two_mul_ge_two hN
  have hL_pos : 0 < L := by linarith
  let K : ℕ := Nat.ceil (L ^ 4)
  have hL4 : (16 : ℝ) ≤ L ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL_ge 4
  have hK_ge : (16 : ℝ) ≤ (K : ℝ) := hL4.trans (Nat.le_ceil _)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := by linarith
    exact_mod_cast this
  let δ : ℝ := L ^ (-4 : ℤ)
  let β : ℝ := L ^ (6 : ℕ)
  have hδ_pos : 0 < δ := zpow_pos hL_pos _
  have hβ_pos : 0 < β := pow_pos hL_pos _
  have hS_ne : (searchShifts kind N).Nonempty := by
    let z₀ : Fin N × Fin N := (⟨1, by omega⟩, ⟨0, by omega⟩)
    refine ⟨z₀, ?_⟩
    cases kind <;> simp [searchShifts, z₀]
  let Slist := (searchShifts kind N).equivFin
  let m0 : ℕ := (searchShifts kind N).card * K
  have hm0_pos : 0 < m0 := Nat.mul_pos hS_ne.card_pos hK_pos
  have hm0_le : m0 ≤ (N * N) * K := by
    have h1 : (searchShifts kind N).card ≤ N * N := by
      have h := Finset.card_le_univ (searchShifts kind N)
      simpa using h
    exact Nat.mul_le_mul_right K h1
  let eIdx : Fin m0 ≃ Fin (searchShifts kind N).card × Fin K := finProdFinEquiv.symm
  let H : Fin m0 → Matrix (Fin N) (Fin N) ℂ := fun j =>
    let p := eIdx j
    let z := (Slist.symm p.1).1
    let θ := 2 * Real.pi * (p.2.val : ℝ) / (K : ℝ)
    rotHerm θ (modShiftMat kind N U z)
  have hH_herm : ∀ j, (H j).IsHermitian := fun j => rotHerm_isHermitian _ _
  have hH_tr : ∀ j, Matrix.trace (H j) = 0 := fun j =>
    rotHerm_trace _ (modShiftMat_trace_zero kind hU (Slist.symm (eIdx j).1).2)
  have hH_op : ∀ j (w : Fin N → ℂ), ∑ i : Fin N, ‖((H j).mulVec w) i‖ ^ 2 ≤ ∑ i : Fin N, ‖w i‖ ^ 2 :=
    fun j w => rotHerm_opNorm _ (modShiftMat_opNorm_le kind hU _)
      (modShiftMat_conjTranspose_opNorm_le kind hU _) w
  have hcomp_bound : ∀ a : ℝ,
      |(∫ s, psiCutoff a δ β
          (fun j => (Real.sqrt (N : ℝ))⁻¹ * (dotProduct (star s) ((H j).mulVec s)).re)
          ∂(μ.payloadMeasure N)) -
        (∫ ξ, psiCutoff a δ β (fun j => (ZField μ.energyVar N (H j) ξ).re) ∂(gaussMeasure N))| ≤
      lemma1ErrR μ N := by
    intro a
    refine (smooth_comparison_bound hNpos hm0_pos H hH_herm hH_tr hH_op a hδ_pos hβ_pos).trans ?_
    dsimp only [lemma1ErrR]
    have hm0_real : (m0 : ℝ) ≤ ((N * N * K : ℕ) : ℝ) := by exact_mod_cast hm0_le
    have h2m0_pos : (0 : ℝ) < 2 * (m0 : ℝ) := by positivity
    have hlog1 : Real.log (2 * (m0 : ℝ)) ≤ Real.log (2 * (((N * N * K : ℕ) : ℝ))) :=
      Real.log_le_log h2m0_pos (by linarith)
    have hlog2 : Real.log (2 * ((m0 : ℝ) ^ 2)) ≤ Real.log (2 * ((((N * N * K : ℕ) : ℝ)) ^ 2)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hlc_nn : 0 ≤ lindebergConst μ := lindebergConst_nonneg μ
    have hlog1_nn : 0 ≤ 2 * Real.log (2 * (m0 : ℝ)) + 2 := by
      have hm1 : (1 : ℝ) ≤ (m0 : ℝ) := Nat.one_le_cast.mpr hm0_pos
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (m0 : ℝ))]
    refine add_le_add ?_ ?_
    · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hlog1_nn (by linarith) (by norm_num)) (by positivity)) (Real.sqrt_nonneg _)
    · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (by linarith) hNreal.le)) (by positivity)
  let cK : ℝ := Real.cos (Real.pi / (K : ℝ))
  have hcK_pos : 0 < cK := by
    apply Real.cos_pos_of_mem_Ioo
    have hpiK : Real.pi / (K : ℝ) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    exact ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by linarith : (0 : ℝ) < (K : ℝ))], hpiK⟩
  have hcK_le1 : cK ≤ 1 := Real.cos_le_one _
  let η0 : ℝ := Real.log (m0 : ℝ) / β
  let η : ℝ := Real.log (2 * (N : ℝ) ^ 2 * (K : ℝ)) / β
  have hη0_le : η0 ≤ η := by
    dsimp [η0, η]
    have hm0_le2 : (m0 : ℝ) ≤ 2 * (N : ℝ) ^ 2 * (K : ℝ) := by
      have h1 : (m0 : ℝ) ≤ ((N * N * K : ℕ) : ℝ) := by exact_mod_cast hm0_le
      push_cast at h1; nlinarith
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hm0_le2) hβ_pos.le
  have hη_nn : 0 ≤ η := by
    dsimp [η]
    exact div_nonneg (Real.log_nonneg (by nlinarith)) hβ_pos.le
  have hη0_nn : 0 ≤ η0 := by
    dsimp [η0]
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hm0_pos)) hβ_pos.le
  let Qvec : (Fin N → ℂ) → Fin m0 → ℝ := fun s j =>
    (Real.sqrt (N : ℝ))⁻¹ * (dotProduct (star s) ((H j).mulVec s)).re
  let Zvec : GaussOmega N → Fin m0 → ℝ := fun ξ j =>
    (ZField μ.energyVar N (H j) ξ).re
  have hne_m0 : (Finset.univ : Finset (Fin m0)).Nonempty := ⟨⟨0, hm0_pos⟩, Finset.mem_univ _⟩
  let Qmax : (Fin N → ℂ) → ℝ := fun s => Finset.univ.sup' hne_m0 (Qvec s)
  let Zmax : GaussOmega N → ℝ := fun ξ => Finset.univ.sup' hne_m0 (Zvec ξ)
  have hQmax_bounds : ∀ s : Fin N → ℂ,
      cK * Real.sqrt (normPeakSq kind N U s) ≤ Qmax s ∧
        Qmax s ≤ Real.sqrt (normPeakSq kind N U s) := by
    intro s
    constructor
    · have hsq : ∀ z ∈ searchShifts kind N,
          cK * (‖ambiguityVal kind N U z s‖ / Real.sqrt (N : ℝ)) ≤ Qmax s := by
        intro z hz
        obtain ⟨r, hr⟩ := angle_grid_approx hK_pos (ambiguityVal kind N U z s)
        let j : Fin m0 := eIdx.symm (Slist ⟨z, hz⟩, r)
        have hval : Qvec s j = (Real.sqrt (N : ℝ))⁻¹ *
            (Complex.exp (((2 * Real.pi * (r.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) *
              ambiguityVal kind N U z s).re := by
          dsimp [Qvec, H, j]
          simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          rw [rotHerm_quadForm_re, ambiguityVal_eq_quadForm]
        have hle := Finset.le_sup' (f := Qvec s) (Finset.mem_univ j)
        rw [hval] at hle
        calc cK * (‖ambiguityVal kind N U z s‖ / Real.sqrt (N : ℝ))
            = (Real.sqrt (N : ℝ))⁻¹ * (cK * ‖ambiguityVal kind N U z s‖) := by ring
          _ ≤ (Real.sqrt (N : ℝ))⁻¹ *
              (Complex.exp (((2 * Real.pi * (r.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) *
                ambiguityVal kind N U z s).re :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ ≤ Qmax s := hle
      have hQnn : 0 ≤ Qmax s := by
        obtain ⟨z, hz⟩ := hS_ne
        exact (mul_nonneg hcK_pos.le (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).trans (hsq z hz)
      have hfold_le : (searchShifts kind N).fold max (0 : ℝ) (fun z => ‖ambiguityVal kind N U z s‖ ^ 2) ≤
          (Qmax s / cK) ^ 2 * (N : ℝ) := by
        refine (Finset.fold_max_le _).mpr ⟨by positivity, fun z hz => ?_⟩
        have h1 : ‖ambiguityVal kind N U z s‖ / Real.sqrt (N : ℝ) ≤ Qmax s / cK :=
          (le_div_iff₀ hcK_pos).mpr (by linarith [hsq z hz])
        have h2 : (‖ambiguityVal kind N U z s‖ / Real.sqrt (N : ℝ)) ^ 2 ≤ (Qmax s / cK) ^ 2 :=
          sq_le_sq' (by linarith [div_nonneg (norm_nonneg (ambiguityVal kind N U z s)) (Real.sqrt_nonneg (N : ℝ))]) h1
        rw [div_pow, Real.sq_sqrt hNreal.le, div_le_iff₀ hNreal] at h2
        exact h2
      have hM_le : normPeakSq kind N U s ≤ (Qmax s / cK) ^ 2 := by
        unfold normPeakSq; exact (div_le_iff₀ hNreal).mpr hfold_le
      have hsqrt_le : Real.sqrt (normPeakSq kind N U s) ≤ Qmax s / cK := by
        calc Real.sqrt (normPeakSq kind N U s)
            ≤ Real.sqrt ((Qmax s / cK) ^ 2) := Real.sqrt_le_sqrt hM_le
          _ = Qmax s / cK := Real.sqrt_sq (div_nonneg hQnn hcK_pos.le)
      exact (le_div_iff₀ hcK_pos).mp hsqrt_le |> fun h => by linarith
    · refine Finset.sup'_le hne_m0 _ fun j _ => ?_
      dsimp [Qvec, H]
      rw [rotHerm_quadForm_re, ← ambiguityVal_eq_quadForm]
      let z := (Slist.symm (eIdx j).1).1
      have hz : z ∈ searchShifts kind N := (Slist.symm (eIdx j).1).2
      have hle_norm : (Real.sqrt (N : ℝ))⁻¹ *
          (Complex.exp (((2 * Real.pi * ((eIdx j).2.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) *
            ambiguityVal kind N U z s).re ≤
          ‖ambiguityVal kind N U z s‖ / Real.sqrt (N : ℝ) := by
        calc (Real.sqrt (N : ℝ))⁻¹ *
              (Complex.exp (((2 * Real.pi * ((eIdx j).2.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) *
                ambiguityVal kind N U z s).re
            ≤ (Real.sqrt (N : ℝ))⁻¹ * ‖ambiguityVal kind N U z s‖ :=
              mul_le_mul_of_nonneg_left (rotHerm_re_le_norm _ _) (by positivity)
          _ = ‖ambiguityVal kind N U z s‖ / Real.sqrt (N : ℝ) := by ring
      refine hle_norm.trans ?_
      have hsq : (‖ambiguityVal kind N U z s‖ / Real.sqrt (N : ℝ)) ^ 2 ≤ normPeakSq kind N U s := by
        rw [div_pow, Real.sq_sqrt hNreal.le]
        unfold normPeakSq
        exact div_le_div_of_nonneg_right
          (le_fold_max_of_mem hz (fun z => ‖ambiguityVal kind N U z s‖ ^ 2)) hNreal.le
      calc ‖ambiguityVal kind N U z s‖ / Real.sqrt (N : ℝ)
          = Real.sqrt ((‖ambiguityVal kind N U z s‖ / Real.sqrt (N : ℝ)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (normPeakSq kind N U s) := Real.sqrt_le_sqrt hsq
  have hZmax_bounds : ∀ ξ : GaussOmega N,
      cK * Real.sqrt (gaussPeakSq kind μ.energyVar N U ξ) ≤ Zmax ξ ∧
        Zmax ξ ≤ Real.sqrt (gaussPeakSq kind μ.energyVar N U ξ) := by
    intro ξ
    constructor
    · have hsq : ∀ z ∈ searchShifts kind N,
          cK * ‖ZField μ.energyVar N (modShiftMat kind N U z) ξ‖ ≤ Zmax ξ := by
        intro z hz
        obtain ⟨r, hr⟩ := angle_grid_approx hK_pos (ZField μ.energyVar N (modShiftMat kind N U z) ξ)
        let j : Fin m0 := eIdx.symm (Slist ⟨z, hz⟩, r)
        have hval : Zvec ξ j =
            (Complex.exp (((2 * Real.pi * (r.val : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I) *
              ZField μ.energyVar N (modShiftMat kind N U z) ξ).re := by
          dsimp [Zvec, H, j]
          simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          exact rotHerm_ZField_re _ _ _ _
        have hle := Finset.le_sup' (f := Zvec ξ) (Finset.mem_univ j)
        rw [hval] at hle
        exact hr.trans hle
      have hZnn : 0 ≤ Zmax ξ := by
        obtain ⟨z, hz⟩ := hS_ne
        exact (mul_nonneg hcK_pos.le (norm_nonneg _)).trans (hsq z hz)
      have hM_le : gaussPeakSq kind μ.energyVar N U ξ ≤ (Zmax ξ / cK) ^ 2 := by
        unfold gaussPeakSq
        refine (Finset.fold_max_le _).mpr ⟨by positivity, fun z hz => ?_⟩
        have h1 : ‖ZField μ.energyVar N (modShiftMat kind N U z) ξ‖ ≤ Zmax ξ / cK :=
          (le_div_iff₀ hcK_pos).mpr (by linarith [hsq z hz])
        exact sq_le_sq' (by linarith [norm_nonneg (ZField μ.energyVar N (modShiftMat kind N U z) ξ)]) h1
      have hsqrt_le : Real.sqrt (gaussPeakSq kind μ.energyVar N U ξ) ≤ Zmax ξ / cK := by
        calc Real.sqrt (gaussPeakSq kind μ.energyVar N U ξ)
            ≤ Real.sqrt ((Zmax ξ / cK) ^ 2) := Real.sqrt_le_sqrt hM_le
          _ = Zmax ξ / cK := Real.sqrt_sq (div_nonneg hZnn hcK_pos.le)
      exact (le_div_iff₀ hcK_pos).mp hsqrt_le |> fun h => by linarith
    · refine Finset.sup'_le hne_m0 _ fun j _ => ?_
      dsimp [Zvec, H]
      rw [rotHerm_ZField_re]
      let z := (Slist.symm (eIdx j).1).1
      have hz : z ∈ searchShifts kind N := (Slist.symm (eIdx j).1).2
      refine (rotHerm_re_le_norm _ _).trans ?_
      have hsq : ‖ZField μ.energyVar N (modShiftMat kind N U z) ξ‖ ^ 2 ≤
          gaussPeakSq kind μ.energyVar N U ξ :=
        le_fold_max_of_mem hz (fun z => ‖ZField μ.energyVar N (modShiftMat kind N U z) ξ‖ ^ 2)
      calc ‖ZField μ.energyVar N (modShiftMat kind N U z) ξ‖
          = Real.sqrt (‖ZField μ.energyVar N (modShiftMat kind N U z) ξ‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (gaussPeakSq kind μ.energyVar N U ξ) := Real.sqrt_le_sqrt hsq
  have hpsi_le_ind : ∀ (a : ℝ) (y : Fin m0 → ℝ),
      psiCutoff a δ β y ≤ Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a + δ} (fun _ => (1 : ℝ)) y := by
    intro a y
    by_cases h : Finset.univ.sup' hne_m0 y ≤ a + δ
    · have hmem : y ∈ {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a + δ} := h
      rw [Set.indicator_of_mem hmem]; exact (psiCutoff_mem_Icc a δ β y).2
    · have hnmem : y ∉ {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a + δ} := h
      rw [Set.indicator_of_notMem hnmem]
      push Not at h
      have hsm : a + δ ≤ smoothMax β y :=
        h.le.trans (smoothMax_bounds hm0_pos hβ_pos y).1
      have hge1 : 1 ≤ (smoothMax β y - a) / δ := (one_le_div hδ_pos).mpr (by linarith)
      have hnot0 : ¬ (smoothMax β y - a) / δ ≤ 0 := by linarith
      simp [psiCutoff, smoothCutoff, hnot0, hge1]
  have hind_le_psi : ∀ (a : ℝ) (y : Fin m0 → ℝ),
      Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a - η0} (fun _ => (1 : ℝ)) y ≤
        psiCutoff a δ β y := by
    intro a y
    by_cases h : Finset.univ.sup' hne_m0 y ≤ a - η0
    · have hmem : y ∈ {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a - η0} := h
      rw [Set.indicator_of_mem hmem]
      have hsm : smoothMax β y ≤ a := by
        have hb := (smoothMax_bounds hm0_pos hβ_pos y).2
        have hη0_eq : η0 = β⁻¹ * Real.log (m0 : ℝ) := by dsimp [η0]; ring
        rw [hη0_eq] at h; linarith
      have hle0 : (smoothMax β y - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
      unfold psiCutoff smoothCutoff
      simp [hle0]
    · have hnmem : y ∉ {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a - η0} := h
      rw [Set.indicator_of_notMem hnmem]; exact (psiCutoff_mem_Icc a δ β y).1
  let t : ℝ := Real.sqrt u
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg u
  have ht_le_L : t ≤ L := by
    calc t = Real.sqrt u := rfl
      _ ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt huL
      _ = L := Real.sqrt_sq hL_pos.le
  have htsq : t ^ 2 = u := Real.sq_sqrt hu0
  have hZvec_cont : Continuous Zvec := by
    refine continuous_pi fun j => ?_
    change Continuous (fun ξ : GaussOmega N => (ZField μ.energyVar N (H j) ξ).re)
    simp_rw [ZField_re_eq_sum]
    have : ∀ (s : Finset (GaussIdx N)),
        Continuous (fun ξ : GaussOmega N => ∑ idx ∈ s, coeffZRe μ.energyVar N (H j) idx * ξ idx) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (continuous_apply a)).add ih
    exact this Finset.univ
  have hZmax_cont : Continuous Zmax := by
    have : ∀ (s : Finset (Fin m0)) (hs : s.Nonempty),
        Continuous (fun ξ : GaussOmega N => s.sup' hs (Zvec ξ)) := by
      intro s hs; induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact (continuous_apply a).comp hZvec_cont
      | cons a s ha hs ih =>
        have heq : (fun ξ : GaussOmega N => (Finset.cons a s ha).sup' (Finset.cons_nonempty _) (Zvec ξ)) =
            fun ξ => max (Zvec ξ a) (s.sup' hs (Zvec ξ)) := funext fun ξ => Finset.sup'_cons hs _
        rw [heq]; exact ((continuous_apply a).comp hZvec_cont).max ih
    exact this Finset.univ hne_m0
  have hQvec_cont : Continuous Qvec := by
    refine continuous_pi fun j => continuous_const.mul (Complex.continuous_re.comp ?_)
    change Continuous (fun s : Fin N → ℂ => ∑ a : Fin N, star (s a) * ∑ b : Fin N, H j a b * s b)
    have hsum : ∀ (S : Finset (Fin N)) (g : Fin N → (Fin N → ℂ) → ℂ),
        (∀ a ∈ S, Continuous (g a)) → Continuous (fun s => ∑ a ∈ S, g a s) := by
      intro S g hg; classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a S)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    exact hsum Finset.univ _ fun a _ =>
      (continuous_star.comp (continuous_apply a)).mul
        (hsum Finset.univ _ fun b _ => continuous_const.mul (continuous_apply b))
  have hQmax_cont : Continuous Qmax := by
    have : ∀ (s : Finset (Fin m0)) (hs : s.Nonempty),
        Continuous (fun x : Fin N → ℂ => s.sup' hs (Qvec x)) := by
      intro s hs; induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact (continuous_apply a).comp hQvec_cont
      | cons a s ha hs ih =>
        have heq : (fun x : Fin N → ℂ => (Finset.cons a s ha).sup' (Finset.cons_nonempty _) (Qvec x)) =
            fun x => max (Qvec x a) (s.sup' hs (Qvec x)) := funext fun x => Finset.sup'_cons hs _
        rw [heq]; exact ((continuous_apply a).comp hQvec_cont).max ih
    exact this Finset.univ hne_m0
  have hint_psiQ : ∀ a : ℝ, Integrable (fun s => psiCutoff a δ β (Qvec s)) (μ.payloadMeasure N) := fun a =>
    (integrable_const (1 : ℝ)).mono'
      ((psiCutoff_continuous hm0_pos a δ β).comp hQvec_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by
        have hb := psiCutoff_mem_Icc a δ β (Qvec s)
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
  have hint_psiZ : ∀ a : ℝ, Integrable (fun ξ => psiCutoff a δ β (Zvec ξ)) (gaussMeasure N) := fun a =>
    (integrable_const (1 : ℝ)).mono'
      ((psiCutoff_continuous hm0_pos a δ β).comp hZvec_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by
        have hb := psiCutoff_mem_Icc a δ β (Zvec ξ)
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
  have hind_Q : ∀ b : ℝ,
      (μ.payloadMeasure N).real {s | Qmax s ≤ b} =
        ∫ s, Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ b} (fun _ => (1 : ℝ)) (Qvec s)
          ∂(μ.payloadMeasure N) := fun b => by
    have hms : MeasurableSet {s : Fin N → ℂ | Qmax s ≤ b} :=
      isClosed_le hQmax_cont continuous_const |>.measurableSet
    have hrew : (fun s => Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ b} (fun _ => (1 : ℝ)) (Qvec s)) =
        Set.indicator {s : Fin N → ℂ | Qmax s ≤ b} 1 := by
      funext s; by_cases hs : Qmax s ≤ b <;> simp [Set.indicator, hs, Qmax]
    rw [hrew, integral_indicator_one hms]
  have hind_Z : ∀ b : ℝ,
      (gaussMeasure N).real {ξ | Zmax ξ ≤ b} =
        ∫ ξ, Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ b} (fun _ => (1 : ℝ)) (Zvec ξ)
          ∂(gaussMeasure N) := fun b => by
    have hms : MeasurableSet {ξ : GaussOmega N | Zmax ξ ≤ b} :=
      isClosed_le hZmax_cont continuous_const |>.measurableSet
    have hrew : (fun ξ => Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ b} (fun _ => (1 : ℝ)) (Zvec ξ)) =
        Set.indicator {ξ : GaussOmega N | Zmax ξ ≤ b} 1 := by
      funext ξ; by_cases hξ : Zmax ξ ≤ b <;> simp [Set.indicator, hξ, Zmax]
    rw [hrew, integral_indicator_one hms]
  have hup_thresh : ((t + η + δ) / cK) ^ 2 ≤ u + lemma1ErrE N := by
    rw [← htsq]; exact thresh_up_helper ht_nn ht_le_L hη_nn hδ_pos.le hcK_pos hcK_le1
  have hlo_thresh : ∀ x : ℝ, 0 ≤ x → x ≤ u - lemma1ErrE N → Real.sqrt x ≤ t * cK - δ - η := by
    intro x hx0 hxu
    rw [← htsq] at hxu
    exact thresh_lo_helper hx0 ht_nn ht_le_L hη_nn hδ_pos.le hcK_pos hcK_le1 hxu
  constructor
  · -- Lower bound
    by_cases hneg : u - lemma1ErrE N < 0
    · have hempty : {ω : GaussOmega N | gaussPeakSq kind μ.energyVar N U ω ≤ u - lemma1ErrE N} = ∅ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hnn : 0 ≤ gaussPeakSq kind μ.energyVar N U ω := by
          unfold gaussPeakSq; exact zero_le_fold_max _ _
        linarith
      rw [hempty, measureReal_empty, zero_sub]
      linarith [lemma1ErrR_nonneg μ hN,
        measureReal_nonneg (μ := μ.payloadMeasure N) (s := {s | normPeakSq kind N U s ≤ u})]
    · push Not at hneg
      let a : ℝ := t * cK - δ
      have hsubZ : {ω : GaussOmega N | gaussPeakSq kind μ.energyVar N U ω ≤ u - lemma1ErrE N} ⊆
          {ω : GaussOmega N | Zmax ω ≤ a - η0} := by
        intro ω hω
        have hZnn : 0 ≤ gaussPeakSq kind μ.energyVar N U ω := by
          unfold gaussPeakSq; exact zero_le_fold_max _ _
        calc Zmax ω ≤ Real.sqrt (gaussPeakSq kind μ.energyVar N U ω) := (hZmax_bounds ω).2
          _ ≤ t * cK - δ - η := hlo_thresh _ hZnn hω
          _ ≤ a - η0 := by dsimp [a]; linarith
      have hsubQ : {s : Fin N → ℂ | Qmax s ≤ a + δ} ⊆ {s : Fin N → ℂ | normPeakSq kind N U s ≤ u} := by
        intro s hs
        have h1 : cK * Real.sqrt (normPeakSq kind N U s) ≤ t * cK := by
          have := (hQmax_bounds s).1; dsimp [a] at hs; linarith
        have h2 : Real.sqrt (normPeakSq kind N U s) ≤ t := by nlinarith
        have hnn : 0 ≤ normPeakSq kind N U s := by
          unfold normPeakSq; exact div_nonneg (zero_le_fold_max _ _) hNreal.le
        have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (normPeakSq kind N U s)]) h2
        rw [Real.sq_sqrt hnn, htsq] at hsq
        exact hsq
      have h1 : (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N U ω ≤ u - lemma1ErrE N} ≤
          ∫ ξ, psiCutoff a δ β (Zvec ξ) ∂(gaussMeasure N) := by
        calc (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N U ω ≤ u - lemma1ErrE N}
            ≤ (gaussMeasure N).real {ω | Zmax ω ≤ a - η0} := measureReal_mono hsubZ
          _ = ∫ ξ, Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a - η0} (fun _ => (1 : ℝ)) (Zvec ξ)
                ∂(gaussMeasure N) := hind_Z (a - η0)
          _ ≤ ∫ ξ, psiCutoff a δ β (Zvec ξ) ∂(gaussMeasure N) := by
              refine integral_mono ?_ (hint_psiZ a) (fun ξ => hind_le_psi a (Zvec ξ))
              have hms : MeasurableSet {ξ : GaussOmega N | Zmax ξ ≤ a - η0} :=
                isClosed_le hZmax_cont continuous_const |>.measurableSet
              have hrew : (fun ξ => Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a - η0}
                  (fun _ => (1 : ℝ)) (Zvec ξ)) = Set.indicator {ξ | Zmax ξ ≤ a - η0} (fun _ => (1 : ℝ)) := by
                funext ξ; by_cases hξ : Zmax ξ ≤ a - η0 <;> simp [Set.indicator, hξ, Zmax]
              rw [hrew]; exact (integrable_const (1 : ℝ)).indicator hms
      have h2 : ∫ s, psiCutoff a δ β (Qvec s) ∂(μ.payloadMeasure N) ≤
          (μ.payloadMeasure N).real {s | normPeakSq kind N U s ≤ u} := by
        calc ∫ s, psiCutoff a δ β (Qvec s) ∂(μ.payloadMeasure N)
            ≤ ∫ s, Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a + δ} (fun _ => (1 : ℝ)) (Qvec s)
                ∂(μ.payloadMeasure N) := by
              refine integral_mono (hint_psiQ a) ?_ (fun s => hpsi_le_ind a (Qvec s))
              have hrew : (fun s => Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a + δ}
                  (fun _ => (1 : ℝ)) (Qvec s)) = Set.indicator {s | Qmax s ≤ a + δ} (fun _ => (1 : ℝ)) := by
                funext s; by_cases hs : Qmax s ≤ a + δ <;> simp [Set.indicator, hs, Qmax]
              rw [hrew]; exact (integrable_const (1 : ℝ)).indicator
                (isClosed_le hQmax_cont continuous_const |>.measurableSet)
          _ = (μ.payloadMeasure N).real {s | Qmax s ≤ a + δ} := (hind_Q (a + δ)).symm
          _ ≤ (μ.payloadMeasure N).real {s | normPeakSq kind N U s ≤ u} := measureReal_mono hsubQ
      have hdiff := (abs_le.mp (hcomp_bound a)).1
      linarith
  · -- Upper bound
    let a : ℝ := t + η0
    have hsubQ : {s : Fin N → ℂ | normPeakSq kind N U s ≤ u} ⊆ {s : Fin N → ℂ | Qmax s ≤ a - η0} := by
      intro s hs
      calc Qmax s ≤ Real.sqrt (normPeakSq kind N U s) := (hQmax_bounds s).2
        _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hs
        _ = a - η0 := by dsimp [a, t]; ring
    have hsubZ : {ω : GaussOmega N | Zmax ω ≤ a + δ} ⊆
        {ω : GaussOmega N | gaussPeakSq kind μ.energyVar N U ω ≤ u + lemma1ErrE N} := by
      intro ω hω
      have h1 : cK * Real.sqrt (gaussPeakSq kind μ.energyVar N U ω) ≤ t + η + δ := by
        have := (hZmax_bounds ω).1; dsimp [a] at hω; linarith
      have h2 : Real.sqrt (gaussPeakSq kind μ.energyVar N U ω) ≤ (t + η + δ) / cK :=
        (le_div_iff₀ hcK_pos).mpr (by linarith)
      have hnn : 0 ≤ gaussPeakSq kind μ.energyVar N U ω := by
        unfold gaussPeakSq; exact zero_le_fold_max _ _
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (gaussPeakSq kind μ.energyVar N U ω)]) h2
      rw [Real.sq_sqrt hnn] at hsq
      exact hsq.trans hup_thresh
    have h1 : (μ.payloadMeasure N).real {s | normPeakSq kind N U s ≤ u} ≤
        ∫ s, psiCutoff a δ β (Qvec s) ∂(μ.payloadMeasure N) := by
      calc (μ.payloadMeasure N).real {s | normPeakSq kind N U s ≤ u}
          ≤ (μ.payloadMeasure N).real {s | Qmax s ≤ a - η0} := measureReal_mono hsubQ
        _ = ∫ s, Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a - η0} (fun _ => (1 : ℝ)) (Qvec s)
              ∂(μ.payloadMeasure N) := hind_Q (a - η0)
        _ ≤ ∫ s, psiCutoff a δ β (Qvec s) ∂(μ.payloadMeasure N) := by
            refine integral_mono ?_ (hint_psiQ a) (fun s => hind_le_psi a (Qvec s))
            have hrew : (fun s => Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a - η0}
                (fun _ => (1 : ℝ)) (Qvec s)) = Set.indicator {s | Qmax s ≤ a - η0} (fun _ => (1 : ℝ)) := by
              funext s; by_cases hs : Qmax s ≤ a - η0 <;> simp [Set.indicator, hs, Qmax]
            rw [hrew]; exact (integrable_const (1 : ℝ)).indicator
              (isClosed_le hQmax_cont continuous_const |>.measurableSet)
    have h2 : ∫ ξ, psiCutoff a δ β (Zvec ξ) ∂(gaussMeasure N) ≤
        (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N U ω ≤ u + lemma1ErrE N} := by
      calc ∫ ξ, psiCutoff a δ β (Zvec ξ) ∂(gaussMeasure N)
          ≤ ∫ ξ, Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a + δ} (fun _ => (1 : ℝ)) (Zvec ξ)
              ∂(gaussMeasure N) := by
            refine integral_mono (hint_psiZ a) ?_ (fun ξ => hpsi_le_ind a (Zvec ξ))
            have hms : MeasurableSet {ξ : GaussOmega N | Zmax ξ ≤ a + δ} :=
              isClosed_le hZmax_cont continuous_const |>.measurableSet
            have hrew : (fun ξ => Set.indicator {y' : Fin m0 → ℝ | Finset.univ.sup' hne_m0 y' ≤ a + δ}
                (fun _ => (1 : ℝ)) (Zvec ξ)) = Set.indicator {ξ | Zmax ξ ≤ a + δ} (fun _ => (1 : ℝ)) := by
              funext ξ; by_cases hξ : Zmax ξ ≤ a + δ <;> simp [Set.indicator, hξ, Zmax]
            rw [hrew]; exact (integrable_const (1 : ℝ)).indicator hms
        _ = (gaussMeasure N).real {ξ | Zmax ξ ≤ a + δ} := (hind_Z (a + δ)).symm
        _ ≤ (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N U ω ≤ u + lemma1ErrE N} :=
            measureReal_mono hsubZ
    have hdiff := (abs_le.mp (hcomp_bound a)).2
    linarith

/-! ### 2. Asymptotics of Error Terms -/

lemma tendsto_lemma1ErrE : Tendsto lemma1ErrE atTop (𝓝 0) := by
  have hL_top : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hL3 : Tendsto (fun N : ℕ => (100 : ℝ) / (Real.log (2 * (N : ℝ))) ^ 3) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (100 : ℝ) / x ^ 3) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    exact h1.comp hL_top
  refine squeeze_zero_norm' ?_ hL3
  filter_upwards [Filter.eventually_ge_atTop 100] with N hN
  let L : ℝ := Real.log (2 * (N : ℝ))
  have hNreal : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL_ge : (5 : ℝ) ≤ L := by
    dsimp [L]
    have hexp5 : Real.exp 5 ≤ 200 := by
      have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]; exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le h1 5) (by norm_num)
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hL_pos : 0 < L := by linarith
  let K : ℕ := Nat.ceil (L ^ 4)
  have hK_ge : L ^ 4 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ L ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : (0 : ℝ) < L ^ 4 := by positivity
    linarith
  let δ : ℝ := L ^ (-4 : ℤ)
  let β : ℝ := L ^ (6 : ℕ)
  let η : ℝ := Real.log (2 * (N : ℝ) ^ 2 * (K : ℝ)) / β
  let cK : ℝ := Real.cos (Real.pi / (K : ℝ))
  have hcK_ge : 1 - (Real.pi / (K : ℝ)) ^ 2 / 2 ≤ cK := by
    have := one_sub_cos_le_half_sq (Real.pi / (K : ℝ)); linarith
  have hpi_le : Real.pi / (K : ℝ) ≤ 4 / L ^ 4 := by
    calc Real.pi / (K : ℝ) ≤ 4 / (K : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hK_pos.le
      _ ≤ 4 / L ^ 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hK_ge
  have h1mcK : 1 - cK ≤ 8 / L ^ 8 := by
    have hsq : (Real.pi / (K : ℝ)) ^ 2 ≤ (4 / L ^ 4) ^ 2 :=
      sq_le_sq' (by linarith [div_pos Real.pi_pos hK_pos]) hpi_le
    have h2 : (4 / L ^ 4) ^ 2 / 2 = 8 / L ^ 8 := by ring
    linarith
  have hcK_ge_half : (1 / 2 : ℝ) ≤ cK := by
    have hL8 : (16 : ℝ) ≤ L ^ 8 := by
      calc (16 : ℝ) ≤ 5 ^ 8 := by norm_num
        _ ≤ L ^ 8 := pow_le_pow_left₀ (by norm_num) hL_ge 8
    have : 8 / L ^ 8 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hlog_le : Real.log (2 * (N : ℝ) ^ 2 * (K : ℝ)) ≤ 10 * L := by
    have hK_le_N : (K : ℝ) ≤ (2 * (N : ℝ)) ^ 4 := by
      have hL_half : L ≤ (N : ℝ) := by
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hmul : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
          Real.log_mul (by norm_num) (by positivity)
        have hNlog : Real.log (N : ℝ) ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        dsimp [L]; linarith
      have h1 : L ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ hL_pos.le hL_half 4
      have hN4 : (100 : ℝ) ≤ (N : ℝ) ^ 4 := by
        calc (100 : ℝ) ≤ 100 ^ 4 := by norm_num
          _ ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hNreal 4
      have h2N4 : (2 * (N : ℝ)) ^ 4 = 16 * (N : ℝ) ^ 4 := by ring
      linarith
    have hprod : 2 * (N : ℝ) ^ 2 * (K : ℝ) ≤ (2 * (N : ℝ)) ^ 10 := by
      have h2N2 : 2 * (N : ℝ) ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := by nlinarith
      calc 2 * (N : ℝ) ^ 2 * (K : ℝ)
          ≤ (2 * (N : ℝ)) ^ 2 * (2 * (N : ℝ)) ^ 4 :=
            mul_le_mul h2N2 hK_le_N hK_pos.le (by positivity)
        _ = (2 * (N : ℝ)) ^ 6 := by ring
        _ ≤ (2 * (N : ℝ)) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc Real.log (2 * (N : ℝ) ^ 2 * (K : ℝ))
        ≤ Real.log ((2 * (N : ℝ)) ^ 10) := Real.log_le_log (by positivity) hprod
      _ = 10 * L := by rw [Real.log_pow]; simp [L]
  have hη_le : η ≤ 10 / L ^ 5 := by
    dsimp [η, β]
    calc Real.log (2 * (N : ℝ) ^ 2 * (K : ℝ)) / L ^ 6
        ≤ 10 * L / L ^ 6 := div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 10 / L ^ 5 := by field_simp [hL_pos.ne']
  have hδ_eq : δ = 1 / L ^ 4 := by
    dsimp [δ]; rw [zpow_neg, one_div]; norm_cast
  have hηδ_le : η + δ ≤ 3 / L ^ 4 := by
    rw [hδ_eq]
    have h10 : 10 / L ^ 5 ≤ 2 / L ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : L ^ 5 = L * L ^ 4 := by ring
      nlinarith [pow_pos hL_pos 4]
    linarith [show 2 / L ^ 4 + 1 / L ^ 4 = 3 / L ^ 4 by ring]
  have he_nn : 0 ≤ lemma1ErrE N := lemma1ErrE_nonneg (by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg he_nn]
  dsimp [lemma1ErrE]
  have hdiff : (L + η + δ) / cK - L ≤ 10 / L ^ 4 := by
    have h1 : (L + η + δ) / cK - L = (L * (1 - cK) + (η + δ)) / cK := by
      field_simp [show cK ≠ 0 by linarith]; ring
    rw [h1]
    have hnum : L * (1 - cK) + (η + δ) ≤ 5 / L ^ 4 := by
      have hL1 : L * (1 - cK) ≤ 8 / L ^ 7 := by
        calc L * (1 - cK) ≤ L * (8 / L ^ 8) := mul_le_mul_of_nonneg_left h1mcK hL_pos.le
          _ = 8 / L ^ 7 := by field_simp [hL_pos.ne']
      have hL3 : (4 : ℝ) ≤ L ^ 3 := by
        calc (4 : ℝ) ≤ 5 ^ 3 := by norm_num
          _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL_ge 3
      have hL2 : 8 / L ^ 7 ≤ 2 / L ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : L ^ 7 = L ^ 3 * L ^ 4 := by ring
        nlinarith [pow_pos hL_pos 4]
      linarith [show 2 / L ^ 4 + 3 / L ^ 4 = 5 / L ^ 4 by ring]
    calc (L * (1 - cK) + (η + δ)) / cK
        ≤ (5 / L ^ 4) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hcK_ge_half
      _ = 10 / L ^ 4 := by ring
  have hsum : (L + η + δ) / cK + L ≤ 4 * L := by
    have : (L + η + δ) / cK ≤ 3 * L := by
      have : 10 / L ^ 4 ≤ 2 * L := by
        rw [div_le_iff₀ (by positivity)]
        have hL5 : (10 : ℝ) ≤ L ^ 5 := by
          calc (10 : ℝ) ≤ 5 ^ 5 := by norm_num
            _ ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL_ge 5
        have : 2 * L * L ^ 4 = 2 * L ^ 5 := by ring
        linarith
      linarith
    linarith
  have hdiff_nn : 0 ≤ (L + η + δ) / cK - L := by
    have hge1 : (1 : ℝ) ≤ 2 * (N : ℝ) ^ 2 * (K : ℝ) := by
      have h1 : (1 : ℝ) ≤ (K : ℝ) := le_trans (by
        calc (1 : ℝ) ≤ 5 ^ 4 := by norm_num
          _ ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL_ge 4) hK_ge
      nlinarith
    have hη_nn : 0 ≤ η := div_nonneg (Real.log_nonneg hge1) (by positivity)
    have hδ_nn : 0 ≤ δ := by rw [hδ_eq]; positivity
    have hge : L ≤ (L + η + δ) / cK := (le_div_iff₀ (by linarith)).mpr (by nlinarith [Real.cos_le_one (Real.pi / (K : ℝ))])
    linarith
  have hsum_nn : 0 ≤ (L + η + δ) / cK + L := by linarith
  have hmul : ((L + η + δ) / cK - L) * ((L + η + δ) / cK + L) ≤ (10 / L ^ 4) * (4 * L) :=
    mul_le_mul hdiff hsum hsum_nn (by positivity)
  have heq_rhs : (10 / L ^ 4) * (4 * L) = 40 / L ^ 3 := by field_simp [hL_pos.ne']; ring
  have h40 : 40 / L ^ 3 ≤ 100 / L ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  nlinarith

/-- `L^k / √N → 0` as `N → ∞` for any `k : ℕ`. -/
lemma tendsto_log_pow_div_sqrt (k : ℕ) :
    Tendsto (fun N : ℕ => (Real.log (2 * (N : ℝ))) ^ k / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hpow := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity)
    have hpow2 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / (2 * ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using hpow.tendsto_div_nhds_zero
    have hpowk : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / (2 * ((k : ℝ) + 1)))) ^ k) atTop (𝓝 (0 ^ k)) :=
      hpow2.pow k
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [pow_zero]
      exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    · rw [zero_pow hk] at hpowk
      refine squeeze_zero_norm' ?_ hpowk
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hxpos : 0 < x := by linarith
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hlog_nn k) (Real.rpow_nonneg hxpos.le _))]
      rw [div_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]
      refine div_le_div_of_nonneg_left (pow_nonneg hlog_nn k) (Real.rpow_pos_of_pos hxpos _) ?_
      refine Real.rpow_le_rpow_of_exponent_le hx ?_
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  have h2 : Tendsto (fun N : ℕ => (Real.log (2 * (N : ℝ))) ^ k / (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h3 : Tendsto (fun N : ℕ => Real.sqrt 2 * ((Real.log (2 * (N : ℝ))) ^ k / (2 * (N : ℝ)) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by simpa using h2.const_mul (Real.sqrt 2)
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hs2]

lemma tendsto_L2_mul_lemma1ErrR (μ : SymbolLaw) :
    Tendsto (fun N : ℕ => (Real.log (2 * (N : ℝ))) ^ 2 * lemma1ErrR μ N) atTop (𝓝 0) := by
  let C : ℝ := 100000 * (lindebergConst μ + 1)
  have hlim : Tendsto (fun N : ℕ => C * ((Real.log (2 * (N : ℝ))) ^ 22 / Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_sqrt 22).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 100] with N hN
  let L : ℝ := Real.log (2 * (N : ℝ))
  have hNpos : 0 < N := by omega
  have hNreal : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL_ge : (5 : ℝ) ≤ L := by
    dsimp [L]
    have hexp5 : Real.exp 5 ≤ 200 := by
      have h1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5]; exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le h1 5) (by norm_num)
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hL_pos : 0 < L := by linarith
  let K : ℕ := Nat.ceil (L ^ 4)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    exact_mod_cast this
  let m : ℕ := N * N * K
  have hm_le : (2 * (m : ℝ)) ≤ (2 * (N : ℝ)) ^ 10 := by
    have hK_le : (K : ℝ) ≤ (2 * (N : ℝ)) ^ 4 := by
      have hL_half : L ≤ (N : ℝ) := by
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hmul : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
          Real.log_mul (by norm_num) (by positivity)
        have hNlog : Real.log (N : ℝ) ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        dsimp [L]; linarith
      have h1 : L ^ 4 ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ hL_pos.le hL_half 4
      have h2 : (K : ℝ) ≤ L ^ 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hN4 : (100 : ℝ) ≤ (N : ℝ) ^ 4 := by
        calc (100 : ℝ) ≤ 100 ^ 4 := by norm_num
          _ ≤ (N : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hNreal 4
      have h2N4 : (2 * (N : ℝ)) ^ 4 = 16 * (N : ℝ) ^ 4 := by ring
      linarith
    have hm_eq : (m : ℝ) = (N : ℝ) ^ 2 * (K : ℝ) := by dsimp [m]; push_cast; ring
    rw [hm_eq]
    have h2N2 : 2 * (N : ℝ) ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := by nlinarith
    calc 2 * ((N : ℝ) ^ 2 * (K : ℝ))
        = (2 * (N : ℝ) ^ 2) * (K : ℝ) := by ring
      _ ≤ (2 * (N : ℝ)) ^ 2 * (2 * (N : ℝ)) ^ 4 :=
          mul_le_mul h2N2 hK_le (by positivity) (by positivity)
      _ = (2 * (N : ℝ)) ^ 6 := by ring
      _ ≤ (2 * (N : ℝ)) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hlogm_le : Real.log (2 * (m : ℝ)) ≤ 10 * L := by
    calc Real.log (2 * (m : ℝ)) ≤ Real.log ((2 * (N : ℝ)) ^ 10) := Real.log_le_log (by positivity) hm_le
      _ = 10 * L := by rw [Real.log_pow]; simp [L]
  have hlogm2_le : Real.log (2 * ((m : ℝ) ^ 2)) ≤ 20 * L := by
    have h2 : 2 * ((m : ℝ) ^ 2) ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
    calc Real.log (2 * ((m : ℝ) ^ 2)) ≤ Real.log ((2 * (m : ℝ)) ^ 2) := Real.log_le_log (by positivity) h2
      _ = 2 * Real.log (2 * (m : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 20 * L := by linarith
  have hlc_nn : 0 ≤ lindebergConst μ := lindebergConst_nonneg μ
  have hR_nn : 0 ≤ lemma1ErrR μ N := lemma1ErrR_nonneg μ (by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hR_nn)]
  dsimp only [lemma1ErrR]
  have hδ_pos : 0 < L ^ (-4 : ℤ) := zpow_pos hL_pos _
  have hδ_inv : 1 / (L ^ (-4 : ℤ)) = L ^ 4 := by rw [zpow_neg, one_div, inv_inv]; norm_cast
  have hpoly1 : 1 / (L ^ (-4 : ℤ)) ^ 3 + L ^ 6 / (L ^ (-4 : ℤ)) ^ 2 + (L ^ 6) ^ 2 / L ^ (-4 : ℤ) ≤
      3 * L ^ 16 := by
    have h1 : 1 / (L ^ (-4 : ℤ)) ^ 3 = L ^ 12 := by rw [← one_div_pow, hδ_inv]; ring
    have h2 : L ^ 6 / (L ^ (-4 : ℤ)) ^ 2 = L ^ 14 := by
      rw [div_eq_mul_inv, ← inv_pow, ← one_div, hδ_inv]; ring
    have h3 : (L ^ 6) ^ 2 / L ^ (-4 : ℤ) = L ^ 16 := by
      rw [div_eq_mul_inv, ← one_div, hδ_inv]; ring
    rw [h1, h2, h3]
    have hL12 : L ^ 12 ≤ L ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hL14 : L ^ 14 ≤ L ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hlog1_nn : 0 ≤ 2 * Real.log (2 * ((N * N * K : ℕ) : ℝ)) + 2 := by
    have h1 : 1 ≤ N * N * K := Nat.mul_pos (Nat.mul_pos hNpos hNpos) hK_pos
    have h2 : (1 : ℝ) ≤ ((N * N * K : ℕ) : ℝ) := Nat.one_le_cast.mpr h1
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * ((N * N * K : ℕ) : ℝ))]
  have hlog32 : (2 * Real.log (2 * ((N * N * K : ℕ) : ℝ)) + 2) ^ (3 / 2 : ℝ) ≤ 125 * L ^ 2 := by
    have hle : 2 * Real.log (2 * ((N * N * K : ℕ) : ℝ)) + 2 ≤ 25 * L := by
      change 2 * Real.log (2 * (m : ℝ)) + 2 ≤ 25 * L; linarith
    calc (2 * Real.log (2 * ((N * N * K : ℕ) : ℝ)) + 2) ^ (3 / 2 : ℝ)
        ≤ (25 * L) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hlog1_nn hle (by norm_num)
      _ = (25 : ℝ) ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hL_pos.le
      _ ≤ 125 * L ^ 2 := by
          have h25 : (25 : ℝ) ^ (3 / 2 : ℝ) = 125 := by
            rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (5 : ℝ) 2,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
            norm_num
          have hL32 : L ^ (3 / 2 : ℝ) ≤ L ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          rw [Real.rpow_two] at hL32
          rw [h25]
          nlinarith
  have hpoly2 : 5 * (5040 / (L ^ (-4 : ℤ)) ^ 2 + 8 * L ^ 6 / L ^ (-4 : ℤ)) + 4 ≤ 26000 * L ^ 10 := by
    have h1 : 5040 / (L ^ (-4 : ℤ)) ^ 2 = 5040 * L ^ 8 := by
      rw [div_eq_mul_inv, ← inv_pow, ← one_div, hδ_inv]; ring
    have h2 : 8 * L ^ 6 / L ^ (-4 : ℤ) = 8 * L ^ 10 := by
      rw [div_eq_mul_inv, ← one_div, hδ_inv]; ring
    rw [h1, h2]
    have hL10 : (1 : ℝ) ≤ L ^ 10 := one_le_pow₀ (by linarith)
    nlinarith [pow_pos hL_pos 8, show (25 : ℝ) ≤ L ^ 2 by nlinarith]
  have hsqrt_le : Real.sqrt ((Real.log (2 * (((N * N * K : ℕ) : ℝ)) ^ 2) + 1) / (N : ℝ)) ≤
      5 * L / Real.sqrt (N : ℝ) := by
    have hlog2_nn : 0 ≤ Real.log (2 * (((N * N * K : ℕ) : ℝ)) ^ 2) + 1 := by
      have h1 : 1 ≤ N * N * K := Nat.mul_pos (Nat.mul_pos hNpos hNpos) hK_pos
      have h2 : (1 : ℝ) ≤ ((N * N * K : ℕ) : ℝ) := Nat.one_le_cast.mpr h1
      linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 2 * (((N * N * K : ℕ) : ℝ)) ^ 2)]
    rw [Real.sqrt_div hlog2_nn]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hle : Real.log (2 * (((N * N * K : ℕ) : ℝ)) ^ 2) + 1 ≤ (5 * L) ^ 2 := by
      change Real.log (2 * ((m : ℝ) ^ 2)) + 1 ≤ (5 * L) ^ 2
      nlinarith
    calc Real.sqrt (Real.log (2 * (((N * N * K : ℕ) : ℝ)) ^ 2) + 1)
        ≤ Real.sqrt ((5 * L) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 5 * L := Real.sqrt_sq (by positivity)
  have ht1 : L ^ 2 * (lindebergConst μ * (1 / (L ^ (-4 : ℤ)) ^ 3 + L ^ 6 / (L ^ (-4 : ℤ)) ^ 2 +
      (L ^ 6) ^ 2 / L ^ (-4 : ℤ)) *
      (2 * Real.log (2 * ((N * N * K : ℕ) : ℝ)) + 2) ^ (3 / 2 : ℝ) / Real.sqrt (N : ℝ)) ≤
      375 * lindebergConst μ * (L ^ 20 / Real.sqrt (N : ℝ)) := by
    have hrp_nn : 0 ≤ (2 * Real.log (2 * ((N * N * K : ℕ) : ℝ)) + 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_nonneg hlog1_nn _
    have hprod : lindebergConst μ * (1 / (L ^ (-4 : ℤ)) ^ 3 + L ^ 6 / (L ^ (-4 : ℤ)) ^ 2 +
        (L ^ 6) ^ 2 / L ^ (-4 : ℤ)) *
        (2 * Real.log (2 * ((N * N * K : ℕ) : ℝ)) + 2) ^ (3 / 2 : ℝ) ≤
        lindebergConst μ * (3 * L ^ 16) * (125 * L ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpoly1 hlc_nn) hlog32 hrp_nn (by positivity)
    have hdiv := div_le_div_of_nonneg_right hprod (Real.sqrt_nonneg (N : ℝ))
    have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg L)
    refine hmul.trans_eq ?_; ring
  have ht2 : L ^ 2 * ((5 * (5040 / (L ^ (-4 : ℤ)) ^ 2 + 8 * L ^ 6 / L ^ (-4 : ℤ)) + 4) *
      Real.sqrt ((Real.log (2 * (((N * N * K : ℕ) : ℝ)) ^ 2) + 1) / (N : ℝ))) ≤
      130000 * (L ^ 13 / Real.sqrt (N : ℝ)) := by
    have hprod : (5 * (5040 / (L ^ (-4 : ℤ)) ^ 2 + 8 * L ^ 6 / L ^ (-4 : ℤ)) + 4) *
        Real.sqrt ((Real.log (2 * (((N * N * K : ℕ) : ℝ)) ^ 2) + 1) / (N : ℝ)) ≤
        (26000 * L ^ 10) * (5 * L / Real.sqrt (N : ℝ)) :=
      mul_le_mul hpoly2 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (sq_nonneg L)
    refine hmul.trans_eq ?_; ring
  rw [mul_add]
  have hL20 : L ^ 20 / Real.sqrt (N : ℝ) ≤ L ^ 22 / Real.sqrt (N : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h130 : 130000 * (L ^ 13 / Real.sqrt (N : ℝ)) ≤ 100000 * (L ^ 22 / Real.sqrt (N : ℝ)) := by
    have hpow : 130000 * L ^ 13 ≤ 100000 * L ^ 22 := by
      have h9 : (2 : ℝ) ≤ L ^ 9 := by
        calc (2 : ℝ) ≤ 5 := by norm_num
          _ ≤ L := hL_ge
          _ = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : L ^ 22 = L ^ 9 * L ^ 13 := by ring
      nlinarith [pow_pos hL_pos 13]
    have hdiv := div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg (N : ℝ))
    linarith [show 130000 * (L ^ 13 / Real.sqrt (N : ℝ)) = 130000 * L ^ 13 / Real.sqrt (N : ℝ) by ring,
      show 100000 * (L ^ 22 / Real.sqrt (N : ℝ)) = 100000 * L ^ 22 / Real.sqrt (N : ℝ) by ring]
  dsimp [C]
  nlinarith [div_nonneg (pow_nonneg hL_pos.le 22) (Real.sqrt_nonneg (N : ℝ))]

lemma tendsto_lemma1ErrR (μ : SymbolLaw) : Tendsto (lemma1ErrR μ) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_L2_mul_lemma1ErrR μ)
  filter_upwards [Filter.eventually_ge_atTop 4] with N hN
  have hL_ge : (2 : ℝ) ≤ Real.log (2 * (N : ℝ)) := log_two_mul_ge_two hN
  have hL2 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 2 := by nlinarith
  have hR_nn : 0 ≤ lemma1ErrR μ N := lemma1ErrR_nonneg μ hN
  rw [Real.norm_eq_abs, abs_of_nonneg hR_nn]
  nlinarith

/-! ### 3. Uniform Expectation Comparison and Main Lemma 1 Theorem -/

/-- Uniform expectation comparison bound for `N ≥ 4`. -/
lemma expect_diff_bound (μ : SymbolLaw) {N : ℕ} (hN : 4 ≤ N) (kind : SearchKind)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    |(∫ s, normPeakSq kind N U s ∂(μ.payloadMeasure N)) -
      (∫ ω, gaussPeakSq kind μ.energyVar N U ω ∂(gaussMeasure N))| ≤
      lemma1ErrE N + (Real.log (2 * (N : ℝ))) ^ 2 * lemma1ErrR μ N +
        2048 * (μ.maxModulus ^ 2 + 1) ^ 2 * (N : ℝ) ^ 2 *
          Real.exp (-(Real.log (2 * (N : ℝ))) ^ 2 / (256 * (μ.maxModulus ^ 2 + 1) ^ 2)) +
        2 * (N : ℝ) ^ 2 * Real.exp (-(Real.log (2 * (N : ℝ))) ^ 2 / 2) := by
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let L : ℝ := Real.log (2 * (N : ℝ))
  have hL_pos : 0 < L := by linarith [log_two_mul_ge_two hN]
  let A : ℝ := L ^ 2
  have hA_pos : 0 < A := sq_pos_of_pos hL_pos
  have hv0 : 0 ≤ μ.energyVar := μ.energyVar_nonneg
  have hv1 : μ.energyVar ≤ 1 := μ.energyVar_le_one
  have hM_nn : ∀ s, 0 ≤ normPeakSq kind N U s := fun s => by
    unfold normPeakSq; exact div_nonneg (zero_le_fold_max _ _) hNreal.le
  have hMZ_nn : ∀ ω, 0 ≤ gaussPeakSq kind μ.energyVar N U ω := fun ω => by
    unfold gaussPeakSq; exact zero_le_fold_max _ _
  have hM_int : Integrable (normPeakSq kind N U) (μ.payloadMeasure N) :=
    integrable_of_payloadMeasure μ N (continuous_normPeakSq kind N U).measurable
  have hMZ_int : Integrable (gaussPeakSq kind μ.energyVar N U) (gaussMeasure N) :=
    integrable_gaussPeakSq hv0 hv1 hNpos kind hU
  rw [expect_eq_integral_tail hM_nn hM_int, expect_eq_integral_tail hMZ_nn hMZ_int]
  let fM : ℝ → ℝ := fun u => (μ.payloadMeasure N).real {s | u < normPeakSq kind N U s}
  let fZ : ℝ → ℝ := fun u => (gaussMeasure N).real {ω | u < gaussPeakSq kind μ.energyVar N U ω}
  have hfM_int : IntegrableOn fM (Set.Ioi 0) volume := by
    have hanti : Antitone fM := fun a b hab => measureReal_mono fun s hs => lt_of_le_of_lt hab hs
    refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlc := MeasureTheory.lintegral_eq_lintegral_meas_lt (μ.payloadMeasure N)
      (ae_of_all _ hM_nn) (continuous_normPeakSq kind N U).measurable.aemeasurable
    have heq : ∫⁻ u in Set.Ioi (0 : ℝ), ‖fM u‖ₑ = ∫⁻ u in Set.Ioi (0 : ℝ), (μ.payloadMeasure N) {s | u < normPeakSq kind N U s} :=
      lintegral_congr fun u => by
        rw [Real.eNorm_eq_ofReal measureReal_nonneg]
        exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [heq, ← hlc]
    have hrew : (∫⁻ ω, ENNReal.ofReal (normPeakSq kind N U ω) ∂(μ.payloadMeasure N)) =
        ∫⁻ ω, ‖normPeakSq kind N U ω‖ₑ ∂(μ.payloadMeasure N) :=
      lintegral_congr fun ω => (Real.eNorm_eq_ofReal (hM_nn ω)).symm
    rw [hrew]; exact hM_int.2
  have hfZ_int : IntegrableOn fZ (Set.Ioi 0) volume := by
    have hanti : Antitone fZ := fun a b hab => measureReal_mono fun ω hω => lt_of_le_of_lt hab hω
    refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlc := MeasureTheory.lintegral_eq_lintegral_meas_lt (gaussMeasure N)
      (ae_of_all _ hMZ_nn) hMZ_int.aemeasurable
    have heq : ∫⁻ u in Set.Ioi (0 : ℝ), ‖fZ u‖ₑ = ∫⁻ u in Set.Ioi (0 : ℝ), (gaussMeasure N) {ω | u < gaussPeakSq kind μ.energyVar N U ω} :=
      lintegral_congr fun u => by
        rw [Real.eNorm_eq_ofReal measureReal_nonneg]
        exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [heq, ← hlc]
    have hrew : (∫⁻ ω, ENNReal.ofReal (gaussPeakSq kind μ.energyVar N U ω) ∂(gaussMeasure N)) =
        ∫⁻ ω, ‖gaussPeakSq kind μ.energyVar N U ω‖ₑ ∂(gaussMeasure N) :=
      lintegral_congr fun ω => (Real.eNorm_eq_ofReal (hMZ_nn ω)).symm
    rw [hrew]; exact hMZ_int.2
  have hsplit : ∀ (f : ℝ → ℝ), IntegrableOn f (Set.Ioi 0) volume →
      ∫ u in Set.Ioi (0 : ℝ), f u = (∫ u in Set.Ioc 0 A, f u) + ∫ u in Set.Ioi A, f u := by
    intro f hf
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 A ∪ Set.Ioi A := (Set.Ioc_union_Ioi_eq_Ioi hA_pos.le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) A) (Set.Ioi A) := Set.Ioc_disjoint_Ioi le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi hA_pos.le))]
  rw [hsplit fM hfM_int, hsplit fZ hfZ_int]
  let cM : ℝ := 1 / (256 * (μ.maxModulus ^ 2 + 1) ^ 2)
  have hcM_pos : 0 < cM := by dsimp [cM]; positivity
  have htailM : ∫ u in Set.Ioi A, fM u ≤
      2048 * (μ.maxModulus ^ 2 + 1) ^ 2 * (N : ℝ) ^ 2 * Real.exp (-cM * A) := by
    have hdom_int : IntegrableOn (fun u : ℝ => 8 * (N : ℝ) ^ 2 * Real.exp (-cM * u)) (Set.Ioi A) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -cM < 0) A).const_mul _
    calc ∫ u in Set.Ioi A, fM u
        ≤ ∫ u in Set.Ioi A, 8 * (N : ℝ) ^ 2 * Real.exp (-cM * u) := by
          refine setIntegral_mono_on (hfM_int.mono_set (Set.Ioi_subset_Ioi hA_pos.le)) hdom_int
            measurableSet_Ioi fun u hu => ?_
          have hu_nn : 0 ≤ u := le_of_lt (hA_pos.trans hu)
          have h := prob_normPeakSq_gt_le (μ := μ) hNpos kind hU hu_nn
          have heq : -cM * u = -u / (256 * (μ.maxModulus ^ 2 + 1) ^ 2) := by dsimp [cM]; ring
          rwa [heq]
      _ = 8 * (N : ℝ) ^ 2 * (Real.exp (-cM * A) / cM) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -cM < 0) A]
          ring
      _ = 2048 * (μ.maxModulus ^ 2 + 1) ^ 2 * (N : ℝ) ^ 2 * Real.exp (-cM * A) := by
          dsimp [cM]; field_simp; ring
  have htailZ : ∫ u in Set.Ioi A, fZ u ≤ 2 * (N : ℝ) ^ 2 * Real.exp (-A / 2) := by
    have hdom_int : IntegrableOn (fun u : ℝ => (N : ℝ) ^ 2 * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi A) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) A).const_mul _
    calc ∫ u in Set.Ioi A, fZ u
        ≤ ∫ u in Set.Ioi A, (N : ℝ) ^ 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
          refine setIntegral_mono_on (hfZ_int.mono_set (Set.Ioi_subset_Ioi hA_pos.le)) hdom_int
            measurableSet_Ioi fun u hu => ?_
          have hu_nn : 0 ≤ u := le_of_lt (hA_pos.trans hu)
          have h := prob_gaussPeakSq_gt_le hv0 hv1 hNpos kind hU hu_nn
          have heq : -(1 / 2 : ℝ) * u = -u / 2 := by ring
          rwa [heq]
      _ = (N : ℝ) ^ 2 * (Real.exp (-(1 / 2 : ℝ) * A) / (1 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) A]
          ring
      _ = 2 * (N : ℝ) ^ 2 * Real.exp (-A / 2) := by ring_nf
  have hcomp_tail : ∀ (u : ℝ), 0 ≤ u → u ≤ A →
      fZ (u + lemma1ErrE N) - lemma1ErrR μ N ≤ fM u ∧
      fM u ≤ fZ (u - lemma1ErrE N) + lemma1ErrR μ N := by
    intro u hu0 huA
    have ⟨hlo, hhi⟩ := cdf_sandwich μ hN kind hU hu0 huA
    have hcomplM : fM u = 1 - (μ.payloadMeasure N).real {s | normPeakSq kind N U s ≤ u} := by
      have hset : {s : Fin N → ℂ | u < normPeakSq kind N U s} = {s | normPeakSq kind N U s ≤ u}ᶜ := by
        ext s; simp
      dsimp [fM]; rw [hset, probReal_compl_eq_one_sub
        (isClosed_le (continuous_normPeakSq kind N U) continuous_const |>.measurableSet)]
    have hcomplZ : ∀ x : ℝ, fZ x = 1 - (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N U ω ≤ x} := by
      intro x
      have hset : {ω : GaussOmega N | x < gaussPeakSq kind μ.energyVar N U ω} =
          {ω | gaussPeakSq kind μ.energyVar N U ω ≤ x}ᶜ := by ext ω; simp
      have hms : MeasurableSet {ω : GaussOmega N | gaussPeakSq kind μ.energyVar N U ω ≤ x} :=
        isClosed_le (continuous_gaussPeakSq μ.energyVar N kind U) continuous_const |>.measurableSet
      dsimp [fZ]; rw [hset, probReal_compl_eq_one_sub hms]
    rw [hcomplM, hcomplZ, hcomplZ]
    constructor <;> linarith
  let e : ℝ := lemma1ErrE N
  let r : ℝ := lemma1ErrR μ N
  have he_nn : 0 ≤ e := lemma1ErrE_nonneg hN
  have hfZ_bd : ∀ u : ℝ, 0 ≤ fZ u ∧ fZ u ≤ 1 := fun u =>
    ⟨measureReal_nonneg, by
      dsimp [fZ]; rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩
  have hfZ_anti : Antitone fZ := fun a b hab => measureReal_mono fun ω hω => lt_of_le_of_lt hab hω
  have hfZ_int_all : ∀ a b : ℝ, IntervalIntegrable fZ volume a b := fun a b =>
    hfZ_anti.intervalIntegrable
  have hsh_sub : IntegrableOn (fun u => fZ (u - e)) (Set.Ioc 0 A) volume := by
    have h := ((hfZ_int_all (-e) (A - e)).comp_sub_right e).1
    simpa only [neg_add_cancel, sub_add_cancel] using h
  have hsh_add : IntegrableOn (fun u => fZ (u + e)) (Set.Ioc 0 A) volume := by
    have h := ((hfZ_int_all e (A + e)).comp_add_right e).1
    simpa only [sub_self, add_sub_cancel_right] using h
  have hbody_hi : (∫ u in Set.Ioc 0 A, fM u) - (∫ u in Set.Ioc 0 A, fZ u) ≤ e + A * r := by
    have h1 : ∫ u in Set.Ioc 0 A, fM u ≤ ∫ u in Set.Ioc 0 A, (fZ (u - e) + r) :=
      setIntegral_mono_on (hfM_int.mono_set Set.Ioc_subset_Ioi_self)
        (hsh_sub.add (integrableOn_const (by simp))) measurableSet_Ioc
        fun u hu => (hcomp_tail u hu.1.le hu.2).2
    have h2 : ∫ u in Set.Ioc 0 A, (fZ (u - e) + r) = (∫ u in Set.Ioc (-e) (A - e), fZ u) + A * r := by
      rw [integral_add hsh_sub (integrableOn_const (by simp)), setIntegral_const,
          Real.volume_real_Ioc_of_le hA_pos.le, sub_zero, smul_eq_mul]
      congr 1
      rw [← intervalIntegral.integral_of_le hA_pos.le,
          ← intervalIntegral.integral_of_le (by linarith : -e ≤ A - e)]
      simpa using intervalIntegral.integral_comp_sub_right fZ e (a := (0 : ℝ)) (b := A)
    have h3 : (∫ u in Set.Ioc (-e) (A - e), fZ u) - (∫ u in Set.Ioc 0 A, fZ u) ≤ e := by
      rw [← intervalIntegral.integral_of_le (by linarith : -e ≤ A - e),
          ← intervalIntegral.integral_of_le hA_pos.le]
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals (hfZ_int_all (-e) 0) (hfZ_int_all 0 (A - e))
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hfZ_int_all 0 (A - e)) (hfZ_int_all (A - e) A)
      have hsub_eq : (∫ u in (-e)..(A - e), fZ u) - (∫ u in (0 : ℝ)..A, fZ u) =
          (∫ u in (-e)..(0 : ℝ), fZ u) - (∫ u in (A - e)..A, fZ u) := by linarith
      rw [hsub_eq]
      have hle_e : ∫ u in (-e)..(0 : ℝ), fZ u ≤ e := by
        calc ∫ u in (-e)..(0 : ℝ), fZ u
            ≤ ∫ _u in (-e)..(0 : ℝ), (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by linarith) (hfZ_int_all (-e) 0) intervalIntegrable_const
                fun u _ => (hfZ_bd u).2
          _ = e := by simp
      have hnn_end : 0 ≤ ∫ u in (A - e)..A, fZ u :=
        intervalIntegral.integral_nonneg (by linarith) fun u _ => (hfZ_bd u).1
      linarith
    linarith
  have hbody_lo : (∫ u in Set.Ioc 0 A, fZ u) - (∫ u in Set.Ioc 0 A, fM u) ≤ e + A * r := by
    have h1 : ∫ u in Set.Ioc 0 A, (fZ (u + e) - r) ≤ ∫ u in Set.Ioc 0 A, fM u :=
      setIntegral_mono_on (hsh_add.sub (integrableOn_const (by simp)))
        (hfM_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
        fun u hu => (hcomp_tail u hu.1.le hu.2).1
    have h2 : ∫ u in Set.Ioc 0 A, (fZ (u + e) - r) = (∫ u in Set.Ioc e (A + e), fZ u) - A * r := by
      rw [integral_sub hsh_add (integrableOn_const (by simp)), setIntegral_const,
          Real.volume_real_Ioc_of_le hA_pos.le, sub_zero, smul_eq_mul]
      congr 1
      rw [← intervalIntegral.integral_of_le hA_pos.le,
          ← intervalIntegral.integral_of_le (by linarith : e ≤ A + e)]
      simpa using intervalIntegral.integral_comp_add_right fZ e (a := (0 : ℝ)) (b := A)
    have h3 : (∫ u in Set.Ioc 0 A, fZ u) - (∫ u in Set.Ioc e (A + e), fZ u) ≤ e := by
      rw [← intervalIntegral.integral_of_le hA_pos.le,
          ← intervalIntegral.integral_of_le (by linarith : e ≤ A + e)]
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals (hfZ_int_all 0 e) (hfZ_int_all e A)
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hfZ_int_all e A) (hfZ_int_all A (A + e))
      have hsub_eq : (∫ u in (0 : ℝ)..A, fZ u) - (∫ u in e..(A + e), fZ u) =
          (∫ u in (0 : ℝ)..e, fZ u) - (∫ u in A..(A + e), fZ u) := by linarith
      rw [hsub_eq]
      have hle_e : ∫ u in (0 : ℝ)..e, fZ u ≤ e := by
        calc ∫ u in (0 : ℝ)..e, fZ u
            ≤ ∫ _u in (0 : ℝ)..e, (1 : ℝ) :=
              intervalIntegral.integral_mono_on he_nn (hfZ_int_all 0 e) intervalIntegrable_const
                fun u _ => (hfZ_bd u).2
          _ = e := by simp
      have hnn_end : 0 ≤ ∫ u in A..(A + e), fZ u :=
        intervalIntegral.integral_nonneg (by linarith) fun u _ => (hfZ_bd u).1
      linarith
    linarith
  have htailM_nn : 0 ≤ ∫ u in Set.Ioi A, fM u := setIntegral_nonneg measurableSet_Ioi fun _ _ => measureReal_nonneg
  have htailZ_nn : 0 ≤ ∫ u in Set.Ioi A, fZ u := setIntegral_nonneg measurableSet_Ioi fun _ _ => measureReal_nonneg
  have hcMA : -cM * A = -(Real.log (2 * (N : ℝ))) ^ 2 / (256 * (μ.maxModulus ^ 2 + 1) ^ 2) := by
    dsimp [cM, A, L]; ring
  rw [hcMA] at htailM
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma 1 (`lem:compare`):**
1. Uniformly in `U ∈ U(N)` and all three searches `kind`, `E[M] - E[M_Z] → 0` as `N → ∞`.
2. If `M_Z - c_N` converges in law to a continuous distribution `F` for deterministic
   `c_N = O(log N)`, then `M - c_N` converges in law to the same `F`. -/
theorem lemma1_compare (μ : SymbolLaw) :
    -- Part (a): Uniform expectation comparison
    (∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (kind : SearchKind) (U : Matrix (Fin N) (Fin N) ℂ),
      U ∈ Matrix.unitaryGroup (Fin N) ℂ →
        |(∫ s, normPeakSq kind N U s ∂(μ.payloadMeasure N)) -
          (∫ ω, gaussPeakSq kind μ.energyVar N U ω ∂(gaussMeasure N))| < ε) ∧
    -- Part (b): Convergence in law transfer for deterministic shifts c_N = O(log N)
    (∀ (kind : SearchKind) (U : ∀ N, Matrix (Fin N) (Fin N) ℂ)
      (_hU : ∀ N, U N ∈ Matrix.unitaryGroup (Fin N) ℂ)
      (c : ℕ → ℝ) (_hc : ∃ C > 0, ∀ N ≥ 2, |c N| ≤ C * Real.log (N : ℝ))
      (F : ℝ → ℝ) (_hF_cont : Continuous F)
      (_hZ_lim : ∀ x : ℝ, Tendsto (fun N =>
        (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N (U N) ω - c N ≤ x}) atTop (𝓝 (F x))),
      ∀ x : ℝ, Tendsto (fun N =>
        (μ.payloadMeasure N).real {s | normPeakSq kind N (U N) s - c N ≤ x}) atTop (𝓝 (F x))) := by
  constructor
  · have htail_lim : ∀ a > 0,
        Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * Real.exp (-a * (Real.log (2 * (N : ℝ))) ^ 2)) atTop (𝓝 0) := by
      intro a ha
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      refine squeeze_zero_norm' ?_ hinv
      have hL_top : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ))) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      filter_upwards [Filter.eventually_ge_atTop 2, hL_top.eventually_ge_atTop (3 / a)] with N hN hLa
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h3L : 3 * Real.log (2 * (N : ℝ)) ≤ a * (Real.log (2 * (N : ℝ))) ^ 2 := by
        have hL_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
        have h1 : 3 ≤ Real.log (2 * (N : ℝ)) * a := (div_le_iff₀ ha).mp hLa
        nlinarith
      calc (N : ℝ) ^ 2 * Real.exp (-a * (Real.log (2 * (N : ℝ))) ^ 2)
          ≤ (2 * (N : ℝ)) ^ 2 * Real.exp (-3 * Real.log (2 * (N : ℝ))) := by
            refine mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
        _ = (2 * (N : ℝ)) ^ 2 * ((2 * (N : ℝ)) ^ 3)⁻¹ := by
            rw [neg_mul, Real.exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                ← Real.log_pow, Real.exp_log (by positivity)]
        _ = 1 / (2 * (N : ℝ)) := by field_simp [hNpos.ne']
    let err : ℕ → ℝ := fun N =>
      lemma1ErrE N + (Real.log (2 * (N : ℝ))) ^ 2 * lemma1ErrR μ N +
        2048 * (μ.maxModulus ^ 2 + 1) ^ 2 *
          ((N : ℝ) ^ 2 * Real.exp (-(1 / (256 * (μ.maxModulus ^ 2 + 1) ^ 2)) * (Real.log (2 * (N : ℝ))) ^ 2)) +
        2 * ((N : ℝ) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2))
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have h1 := tendsto_lemma1ErrE
      have h2 := tendsto_L2_mul_lemma1ErrR μ
      have h3 := (htail_lim (1 / (256 * (μ.maxModulus ^ 2 + 1) ^ 2)) (by positivity)).const_mul
        (2048 * (μ.maxModulus ^ 2 + 1) ^ 2)
      have h4 := (htail_lim (1 / 2) (by norm_num)).const_mul 2
      simpa [err] using ((h1.add h2).add h3).add h4
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp herr_lim ε hε
    refine ⟨max N₁ 4, fun N hN kind U hU => ?_⟩
    have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
    have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hbd := expect_diff_bound μ hN4 kind hU
    have herr_eq : lemma1ErrE N + (Real.log (2 * (N : ℝ))) ^ 2 * lemma1ErrR μ N +
        2048 * (μ.maxModulus ^ 2 + 1) ^ 2 * (N : ℝ) ^ 2 *
          Real.exp (-(Real.log (2 * (N : ℝ))) ^ 2 / (256 * (μ.maxModulus ^ 2 + 1) ^ 2)) +
        2 * (N : ℝ) ^ 2 * Real.exp (-(Real.log (2 * (N : ℝ))) ^ 2 / 2) = err N := by
      dsimp [err]; ring_nf
    rw [herr_eq] at hbd
    have hlt := hN₁ N hN1
    rw [Real.dist_eq, sub_zero] at hlt
    exact lt_of_le_of_lt (hbd.trans (le_abs_self _)) hlt
  · intro kind U hU c ⟨C, hC_pos, hc_le⟩ F hF_cont hZ_lim x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := x)) (ε / 3) (by positivity)
    obtain ⟨η, hη_pos, hη⟩ := hcont
    have hF_plus : |F (x + η / 2) - F x| < ε / 3 := by
      simpa [Real.dist_eq] using hη (by rw [Real.dist_eq, show x + η / 2 - x = η / 2 by ring, abs_of_pos (by positivity)]; linarith)
    have hF_minus : |F (x - η / 2) - F x| < ε / 3 := by
      simpa [Real.dist_eq] using hη (by rw [Real.dist_eq, show x - η / 2 - x = -(η / 2) by ring, abs_neg, abs_of_pos (by positivity)]; linarith)
    have hev_e : ∀ᶠ N in atTop, lemma1ErrE N ≤ η / 2 :=
      (tendsto_lemma1ErrE.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 2))).mono fun _ h => h.le
    have hev_r : ∀ᶠ N in atTop, lemma1ErrR μ N < ε / 3 :=
      (tendsto_lemma1ErrR μ).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))
    have hev_Zplus : ∀ᶠ N in atTop,
        |(gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N (U N) ω - c N ≤ x + η / 2} -
          F (x + η / 2)| < ε / 3 :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hZ_lim (x + η / 2)) (ε / 3) (by positivity))).mono
        fun _ h => by simpa [Real.dist_eq] using h
    have hev_Zminus : ∀ᶠ N in atTop,
        |(gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N (U N) ω - c N ≤ x - η / 2} -
          F (x - η / 2)| < ε / 3 :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hZ_lim (x - η / 2)) (ε / 3) (by positivity))).mono
        fun _ h => by simpa [Real.dist_eq] using h
    have hev_Z0 : ∀ᶠ N in atTop,
        |(gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N (U N) ω - c N ≤ x} - F x| < ε :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hZ_lim x) ε hε)).mono
        fun _ h => by simpa [Real.dist_eq] using h
    have hL_top : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have hev_L : ∀ᶠ N : ℕ in atTop, x + C * Real.log (N : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hL_top.eventually_ge_atTop (C + |x| + 1)] with N hN hL
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hlog_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log hNpos (by linarith)
      have hL1 : 1 ≤ Real.log (2 * (N : ℝ)) := by linarith [abs_nonneg x]
      have h1 : x + C * Real.log (N : ℝ) ≤ (|x| + C) * Real.log (2 * (N : ℝ)) := by
        nlinarith [le_abs_self x, abs_nonneg x]
      nlinarith [abs_nonneg x]
    have hall := (Filter.eventually_ge_atTop 4).and (hev_e.and (hev_r.and (hev_Zplus.and (hev_Zminus.and (hev_Z0.and hev_L)))))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hall
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨hN4, he_le, hr_lt, hZp, hZm, hZ0, hL_bd⟩ := hN₀ N hN
    rw [Real.dist_eq]
    by_cases hneg : x + c N < 0
    · have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hemptyM : {s : Fin N → ℂ | normPeakSq kind N (U N) s - c N ≤ x} = ∅ := by
        ext s; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hnn : 0 ≤ normPeakSq kind N (U N) s := by
          unfold normPeakSq; exact div_nonneg (zero_le_fold_max _ _) hNreal.le
        linarith
      have hemptyZ : {ω : GaussOmega N | gaussPeakSq kind μ.energyVar N (U N) ω - c N ≤ x} = ∅ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hnn : 0 ≤ gaussPeakSq kind μ.energyVar N (U N) ω := by
          unfold gaussPeakSq; exact zero_le_fold_max _ _
        linarith
      rw [hemptyM, measureReal_empty]
      rw [hemptyZ, measureReal_empty] at hZ0
      exact hZ0
    · push Not at hneg
      have huL : x + c N ≤ (Real.log (2 * (N : ℝ))) ^ 2 := by
        have hcN : c N ≤ C * Real.log (N : ℝ) := (abs_le.mp (hc_le N (by omega))).2
        linarith
      have ⟨hlo, hhi⟩ := cdf_sandwich μ hN4 kind (hU N) hneg huL
      have hsetM : {s : Fin N → ℂ | normPeakSq kind N (U N) s - c N ≤ x} =
          {s | normPeakSq kind N (U N) s ≤ x + c N} := by ext s; simp [sub_le_iff_le_add]
      rw [hsetM]
      have hmono_hi : (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N (U N) ω ≤ x + c N + lemma1ErrE N} ≤
          (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N (U N) ω - c N ≤ x + η / 2} :=
        measureReal_mono fun ω hω => by dsimp at hω ⊢; linarith
      have hmono_lo : (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N (U N) ω - c N ≤ x - η / 2} ≤
          (gaussMeasure N).real {ω | gaussPeakSq kind μ.energyVar N (U N) ω ≤ x + c N - lemma1ErrE N} :=
        measureReal_mono fun ω hω => by dsimp at hω ⊢; linarith
      rw [abs_lt]
      constructor
      · linarith [(abs_lt.mp hZm).1, (abs_lt.mp hF_minus).1]
      · linarith [(abs_lt.mp hZp).2, (abs_lt.mp hF_plus).2]

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
