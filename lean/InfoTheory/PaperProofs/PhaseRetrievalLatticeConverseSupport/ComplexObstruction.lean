import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.LatticeGram
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.MinkowskiSharpness
import Mathlib.Analysis.MeanInequalitiesPow

/-! Theorem 4 (`thm:complex-obstruction`): Complex Gaussian-integer lattice-decoding obstruction —
    AM-GM covolume bound, tiny-distance implication (`u_0 ≠ 0` and relative-phase closeness),
    exact `H^{2m} = N^{2k}` dyadic-shell cancellation, and large-distance `λ`-net Markov bound. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Finset Matrix Real
open scoped BigOperators

/-- Theorem 4, Step 1 (AM-GM covolume bound):
    If `μ_1, ..., μ_k ≥ 0` satisfy `∑ μ_ℓ ≤ 4 m N²`, then
    `∏_{ℓ=1}^k (1 + μ_ℓ) ≤ (1 + 4 m N² / k)^k`. -/
theorem complex_covolume_am_gm_le {k : ℕ} (hk : 1 ≤ k) (μ : Fin k → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) {m N : ℝ} (hm : 0 ≤ m)
    (hsum : ∑ i : Fin k, μ i ≤ 4 * m * N ^ 2) :
    ∏ i : Fin k, (1 + μ i) ≤ (1 + 4 * m * N ^ 2 / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 : ∏ i : Fin k, (1 + μ i) ≤ ((∑ i : Fin k, (1 + μ i)) / k) ^ k := by
    have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin k => (k : ℝ)⁻¹) (fun i : Fin k => 1 + μ i)
      (fun _ _ => inv_nonneg.mpr hk_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne'])
      (fun i _ => by linarith [hμ i])
    have hpow := pow_le_pow_left₀ (by
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by linarith [hμ i]) _) ham k
    have hlhs : (∏ i : Fin k, (1 + μ i) ^ (k : ℝ)⁻¹) ^ k = ∏ i : Fin k, (1 + μ i) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hμ i]),
        inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
    have hrhs : ∑ i : Fin k, (k : ℝ)⁻¹ * (1 + μ i) = (∑ i : Fin k, (1 + μ i)) / k := by
      rw [← Finset.mul_sum, div_eq_inv_mul]
    rw [hlhs, hrhs] at hpow
    exact hpow
  refine h1.trans (pow_le_pow_left₀ (by
    exact div_nonneg (Finset.sum_nonneg fun i _ => by linarith [hμ i]) hk_pos.le) ?_ k)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, add_div, div_self hk_pos.ne']
  gcongr

/-- Theorem 4, Step 2 (deterministic tiny-distance implication):
    On `min_j D_jj ≥ m^{-2}`, if `u ∈ ℤ[i]^m \ {0}` satisfies `‖D (u - t s)‖₂ < b` with
    `2 m² b < 1`, then `u_0 ≠ 0`, and setting `t_1 = u_0 / s_0` yields
    `‖u_j - t_1 s_j‖ < 2 m² b` for every `j : Fin m`. -/
theorem complex_tiny_distance_implies_close {m : ℕ} (hm : 1 ≤ m)
    (D : Fin m → ℝ) (hD_min : ∀ j, ((m : ℝ) ^ 2)⁻¹ ≤ D j)
    (s : Fin m → ℂ) (hs_unit : ∀ j, ‖s j‖ = 1)
    (u : Fin m → GaussianInt) (hu_ne : u ≠ 0)
    (t : ℂ) {b : ℝ} (hb_small : 2 * (m : ℝ) ^ 2 * b < 1)
    (hr : Real.sqrt (complexEnergy (fun j => (D j : ℂ) * ((u j : ℂ) - t * s j))) < b) :
    let i0 : Fin m := ⟨0, by omega⟩
    u i0 ≠ 0 ∧ ∀ j : Fin m, ‖(u j : ℂ) - ((u i0 : ℂ) / s i0) * s j‖ < 2 * (m : ℝ) ^ 2 * b := by
  intro i0
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hD_pos : ∀ j, 0 < D j := fun j => lt_of_lt_of_le (by positivity) (hD_min j)
  -- Coordinatewise bound: ‖u_j - t s_j‖ < m² b
  have hcoord : ∀ j : Fin m, ‖(u j : ℂ) - t * s j‖ < (m : ℝ) ^ 2 * b := by
    intro j
    have hj_le : D j * ‖(u j : ℂ) - t * s j‖ ≤
        Real.sqrt (complexEnergy (fun i => (D i : ℂ) * ((u i : ℂ) - t * s i))) := by
      have h1 : (D j * ‖(u j : ℂ) - t * s j‖) ^ 2 =
          ‖(D j : ℂ) * ((u j : ℂ) - t * s j)‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hD_pos j)]
      rw [← Real.sqrt_sq (mul_nonneg (hD_pos j).le (norm_nonneg _)), h1]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun i : Fin m => ‖(D i : ℂ) * ((u i : ℂ) - t * s i)‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j))
    have hlt : ((m : ℝ) ^ 2)⁻¹ * ‖(u j : ℂ) - t * s j‖ < b :=
      (mul_le_mul_of_nonneg_right (hD_min j) (norm_nonneg _)).trans_lt (hj_le.trans_lt hr)
    have hmul := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hm_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hm_pos).ne', one_mul] at hmul
  -- Every nonzero Gaussian integer has norm ≥ 1
  have hgauss_ge1 : ∀ g : GaussianInt, g ≠ 0 → (1 : ℝ) ≤ ‖(g : ℂ)‖ := by
    intro g hg
    have hsq : (1 : ℝ) ≤ ‖(g : ℂ)‖ ^ 2 := by
      have hre : (g : ℂ).re = (g.re : ℝ) := by simp
      have him : (g : ℂ).im = (g.im : ℝ) := by simp
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hne : g.re ≠ 0 ∨ g.im ≠ 0 := by
        by_contra h; push Not at h; apply hg; ext <;> simp [h.1, h.2]
      rcases hne with h | h
      · have h1 : (1 : ℝ) ≤ |(g.re : ℝ)| := by exact_mod_cast Int.one_le_abs h
        nlinarith [sq_abs (g.re : ℝ), sq_nonneg (g.im : ℝ)]
      · have h1 : (1 : ℝ) ≤ |(g.im : ℝ)| := by exact_mod_cast Int.one_le_abs h
        nlinarith [sq_abs (g.im : ℝ), sq_nonneg (g.re : ℝ)]
    nlinarith [norm_nonneg (g : ℂ)]
  have hu0_ne : u i0 ≠ 0 := by
    intro h0
    have ht : ‖t‖ < (m : ℝ) ^ 2 * b := by
      have h := hcoord i0
      rw [h0, map_zero, zero_sub, norm_neg, norm_mul, hs_unit i0, mul_one] at h
      exact h
    apply hu_ne
    ext j
    · by_contra hj_ne
      have huj_ne : u j ≠ 0 := fun h => hj_ne (by simp [h])
      have h1 : (1 : ℝ) ≤ ‖(u j : ℂ)‖ := hgauss_ge1 (u j) huj_ne
      have h2 : ‖(u j : ℂ)‖ ≤ ‖(u j : ℂ) - t * s j‖ + ‖t * s j‖ := by
        have : (u j : ℂ) = ((u j : ℂ) - t * s j) + t * s j := by ring
        conv_lhs => rw [this]
        exact norm_add_le _ _
      rw [norm_mul, hs_unit j, mul_one] at h2
      linarith [hcoord j]
    · by_contra hj_ne
      have huj_ne : u j ≠ 0 := fun h => hj_ne (by simp [h])
      have h1 : (1 : ℝ) ≤ ‖(u j : ℂ)‖ := hgauss_ge1 (u j) huj_ne
      have h2 : ‖(u j : ℂ)‖ ≤ ‖(u j : ℂ) - t * s j‖ + ‖t * s j‖ := by
        have : (u j : ℂ) = ((u j : ℂ) - t * s j) + t * s j := by ring
        conv_lhs => rw [this]
        exact norm_add_le _ _
      rw [norm_mul, hs_unit j, mul_one] at h2
      linarith [hcoord j]
  refine ⟨hu0_ne, fun j => ?_⟩
  have hs0_ne : s i0 ≠ 0 := norm_pos_iff.mp (by rw [hs_unit i0]; exact zero_lt_one)
  have ht1_diff : ‖(u i0 : ℂ) / s i0 - t‖ < (m : ℝ) ^ 2 * b := by
    have heq : (u i0 : ℂ) / s i0 - t = ((u i0 : ℂ) - t * s i0) / s i0 := by
      field_simp [hs0_ne]
    rw [heq, norm_div, hs_unit i0, div_one]
    exact hcoord i0
  have htri : ‖(u j : ℂ) - ((u i0 : ℂ) / s i0) * s j‖ ≤
      ‖(u j : ℂ) - t * s j‖ + ‖(u i0 : ℂ) / s i0 - t‖ := by
    have heq : (u j : ℂ) - ((u i0 : ℂ) / s i0) * s j =
        ((u j : ℂ) - t * s j) - ((u i0 : ℂ) / s i0 - t) * s j := by ring
    rw [heq]
    calc
      ‖((u j : ℂ) - t * s j) - ((u i0 : ℂ) / s i0 - t) * s j‖
        ≤ ‖(u j : ℂ) - t * s j‖ + ‖((u i0 : ℂ) / s i0 - t) * s j‖ := norm_sub_le _ _
      _ = ‖(u j : ℂ) - t * s j‖ + ‖(u i0 : ℂ) / s i0 - t‖ := by rw [norm_mul, hs_unit j, mul_one]
  linarith [hcoord j]

/-- Theorem 4, Step 3 (exact `H^{2m} = N^{2k}` dyadic-shell exponent cancellation):
    When `m = d + k` and `H = N^{k / m}`, the shell probability term simplifies identically:
    `H^{2k + 2} * N^{-2k} * q^{2m - 2k - 2} = (q / H)^{2d - 2}`. -/
theorem complex_obstruction_shell_cancellation {d k : ℕ} (hd : 1 ≤ d)
    {N q : ℝ} (hN : 0 < N) (hq : 0 < q) :
    let m : ℕ := d + k
    let H : ℝ := N ^ ((k : ℝ) / (m : ℝ))
    H ^ (2 * k + 2) * N ^ (-(2 * (k : ℝ))) * q ^ (2 * d - 2) = (q / H) ^ (2 * d - 2) := by
  intro m H
  have hm_pos : (0 : ℝ) < m := by dsimp [m]; positivity
  have hH_pos : 0 < H := Real.rpow_pos_of_pos hN _
  have hH2m : H ^ (2 * m) = N ^ (2 * (k : ℝ)) := by
    dsimp [H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    congr 1; push_cast; field_simp [hm_pos.ne']
  have hNinv : N ^ (-(2 * (k : ℝ))) = (H ^ (2 * m))⁻¹ := by
    rw [Real.rpow_neg hN.le, hH2m]
  rw [hNinv, div_pow]
  have hpow_split : H ^ (2 * m) = H ^ (2 * k + 2) * H ^ (2 * d - 2) := by
    rw [← pow_add]; congr 1; dsimp [m]; omega
  rw [hpow_split]
  have h1 : H ^ (2 * k + 2) ≠ 0 := (pow_pos hH_pos _).ne'
  have h2 : H ^ (2 * d - 2) ≠ 0 := (pow_pos hH_pos _).ne'
  field_simp [h1, h2]

/-- Theorem 4, Step 4 (deterministic Markov coordinate count for phase alignment):
    If `‖phase(u) - a₀ s‖₂ ≤ 2 λ √m` with `λ ∈ (0, 1/4)`, then at least `⌈m / 2⌉` coordinates
    satisfy `u_j ≠ 0` and `‖phase(u)_j - a₀ s_j‖ ≤ 3 λ`. -/
theorem complex_phase_alignment_half_coords {m : ℕ} (u : Fin m → ℂ) (s : Fin m → ℂ)
    (hs : ∀ j, ‖s j‖ = 1) (a₀ : ℂ) (ha₀ : ‖a₀‖ = 1) {lam : ℝ} (hlam0 : 0 < lam) (hlam4 : lam < 1 / 4)
    (herr : complexEnergy (fun j => latticePhase (u j) - a₀ * s j) ≤ (2 * lam) ^ 2 * (m : ℝ)) :
    let good := Finset.univ.filter (fun j : Fin m => u j ≠ 0 ∧ ‖latticePhase (u j) - a₀ * s j‖ ≤ 3 * lam)
    (m : ℝ) / 2 ≤ (good.card : ℝ) := by
  intro good
  let bad := Finset.univ.filter (fun j : Fin m => 3 * lam < ‖latticePhase (u j) - a₀ * s j‖)
  have hbad_le : (bad.card : ℝ) * (3 * lam) ^ 2 ≤ (2 * lam) ^ 2 * (m : ℝ) := by
    calc
      (bad.card : ℝ) * (3 * lam) ^ 2
        = ∑ _j ∈ bad, (3 * lam) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ bad, ‖latticePhase (u j) - a₀ * s j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hlt := (Finset.mem_filter.mp hj).2
          exact pow_le_pow_left₀ (by positivity) hlt.le 2
      _ ≤ complexEnergy (fun j => latticePhase (u j) - a₀ * s j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ (2 * lam) ^ 2 * (m : ℝ) := herr
  have hbad_card : (bad.card : ℝ) ≤ (4 / 9 : ℝ) * (m : ℝ) := by
    have h9 : 0 < (3 * lam) ^ 2 := by positivity
    have h1 : (bad.card : ℝ) ≤ (2 * lam) ^ 2 * (m : ℝ) / (3 * lam) ^ 2 := (le_div_iff₀ h9).mpr hbad_le
    have h2 : (2 * lam) ^ 2 * (m : ℝ) / (3 * lam) ^ 2 = (4 / 9 : ℝ) * (m : ℝ) := by
      field_simp [hlam0.ne']; ring
    linarith
  -- Every j ∉ bad has ‖phase(u)_j - a₀ s_j‖ ≤ 3 λ < 3/4 < 1, which forces u_j ≠ 0
  have hcompl_sub : (Finset.univ \ bad) ⊆ good := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    have hle : ‖latticePhase (u j) - a₀ * s j‖ ≤ 3 * lam := by
      by_contra hgt
      push Not at hgt
      exact hj.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩)
    have huj_ne : u j ≠ 0 := by
      intro h0
      rw [h0, latticePhase, norm_zero, _root_.inv_zero, zero_smul, zero_sub, norm_neg, norm_mul,
        ha₀, hs j, mul_one] at hle
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, huj_ne, hle⟩
  have hcard_ge : m - bad.card ≤ good.card := by
    have h1 := Finset.card_le_card hcompl_sub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hbad_le_m : bad.card ≤ m := by
    calc bad.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Fintype.card_fin m
  have hcard_r : (m : ℝ) - (bad.card : ℝ) ≤ (good.card : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hcard_ge
    rwa [Nat.cast_sub hbad_le_m] at h
  linarith

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
