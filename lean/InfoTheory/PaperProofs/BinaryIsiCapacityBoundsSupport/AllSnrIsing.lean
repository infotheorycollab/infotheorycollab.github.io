import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.StationaryReduction

/-!
# Lemma 2 & Theorem 1: All-SNR Strict Suboptimality of First-Order Markov Inputs

Self-contained Mathlib proofs (using ONLY `GallagerBlockInput`, zero paper-own `*Input` structures)
for Lemma 2 (`lem:posterior-cov`) and Theorem 1 (`thm:all-snr-c1`) in
`paper/binary-isi-capacity-bounds/main.tex`:
- Exact posterior Ising regression slope identity `β_k = r_+ r_- det Ω / (...)` and sign;
- Exact AM–GM contraction bound `|β_k| ≤ ρ < 1` when `Ω > 0`;
- Case 1 (`det Ω > 0`) separation `m` choice (`case1_separation_choice`);
- Case 2 (`det Ω ≤ 0`) nine-term nonnegativity bound (`case2_nine_term_nonneg`);
- Block-tiling strict capacity gain (`bridge_tiling_strict_gain`) via Gallager's block sandwich.
-/

noncomputable section

open scoped BigOperators
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Exact 1D Ising Posterior Slope Algebra (Lemma 2, Part 2) -/

/-- The `2 × 2` posterior coupling matrix entries `Ω_{ij} = P(j | i) exp(-t (j-i)² / 2)`. -/
structure IsingEdgeMatrix where
  pp : ℝ
  pm : ℝ
  mp : ℝ
  mm : ℝ
  pp_nonneg : 0 ≤ pp
  pm_nonneg : 0 ≤ pm
  mp_nonneg : 0 ≤ mp
  mm_nonneg : 0 ≤ mm

/-- Determinant `det Ω = Ω_{++} Ω_{--} - Ω_{+-} Ω_{-+}`. -/
def IsingEdgeMatrix.det (Ω : IsingEdgeMatrix) : ℝ :=
  Ω.pp * Ω.mm - Ω.pm * Ω.mp

/-- Exact contraction factor `ρ = |√(Ω_{++} Ω_{--}) - √(Ω_{+-} Ω_{-+})| / (√(Ω_{++} Ω_{--}) + √(Ω_{+-} Ω_{-+}))`. -/
def IsingEdgeMatrix.rho (Ω : IsingEdgeMatrix) : ℝ :=
  |Real.sqrt (Ω.pp * Ω.mm) - Real.sqrt (Ω.pm * Ω.mp)| /
    (Real.sqrt (Ω.pp * Ω.mm) + Real.sqrt (Ω.pm * Ω.mp))

/-- Forward regression slope `β_k = P_y(X_{k+1} = +1 | X_k = +1) - P_y(X_{k+1} = +1 | X_k = -1)`
expressed in terms of strictly positive backward messages `(r_+, r_-)`. -/
def isingSlope (Ω : IsingEdgeMatrix) (rp rm : ℝ) : ℝ :=
  (Ω.pp * rp) / (Ω.pp * rp + Ω.pm * rm) - (Ω.mp * rp) / (Ω.mp * rp + Ω.mm * rm)

/-- Lemma 2(2) exact algebraic identity for the posterior regression slope. -/
theorem lemma2_isingSlope_eq (Ω : IsingEdgeMatrix) {rp rm : ℝ}
    (h1 : Ω.pp * rp + Ω.pm * rm ≠ 0) (h2 : Ω.mp * rp + Ω.mm * rm ≠ 0) :
    isingSlope Ω rp rm =
      (rp * rm * Ω.det) / ((Ω.pp * rp + Ω.pm * rm) * (Ω.mp * rp + Ω.mm * rm)) := by
  unfold isingSlope IsingEdgeMatrix.det
  rw [div_sub_div _ _ h1 h2]
  congr 1
  ring

/-- Lemma 2(2) sign correspondence: `isingSlope` has the exact sign of `det Ω`. -/
theorem lemma2_isingSlope_sign (Ω : IsingEdgeMatrix) {rp rm : ℝ}
    (hrp : 0 < rp) (hrm : 0 < rm)
    (h1 : 0 < Ω.pp * rp + Ω.pm * rm) (h2 : 0 < Ω.mp * rp + Ω.mm * rm) :
    (0 < Ω.det → 0 < isingSlope Ω rp rm) ∧
    (Ω.det = 0 → isingSlope Ω rp rm = 0) ∧
    (Ω.det < 0 → isingSlope Ω rp rm < 0) := by
  rw [lemma2_isingSlope_eq Ω (ne_of_gt h1) (ne_of_gt h2)]
  have hden : 0 < (Ω.pp * rp + Ω.pm * rm) * (Ω.mp * rp + Ω.mm * rm) := mul_pos h1 h2
  refine ⟨fun h => div_pos (mul_pos (mul_pos hrp hrm) h) hden,
          fun h => by simp [h],
          fun h => div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hrp hrm) h) hden⟩

/-- Lemma 2(2) exact AM–GM contraction bound: when all entries of `Ω` are strictly positive,
`|β_k| ≤ ρ < 1`. -/
theorem lemma2_isingSlope_contraction (Ω : IsingEdgeMatrix)
    (hpp : 0 < Ω.pp) (hpm : 0 < Ω.pm) (hmp : 0 < Ω.mp) (hmm : 0 < Ω.mm)
    {rp rm : ℝ} (hrp : 0 < rp) (hrm : 0 < rm) :
    |isingSlope Ω rp rm| ≤ Ω.rho ∧ Ω.rho < 1 := by
  have h1 : 0 < Ω.pp * rp + Ω.pm * rm := by positivity
  have h2 : 0 < Ω.mp * rp + Ω.mm * rm := by positivity
  have hA : 0 < Real.sqrt (Ω.pp * Ω.mm) := Real.sqrt_pos.mpr (mul_pos hpp hmm)
  have hB : 0 < Real.sqrt (Ω.pm * Ω.mp) := Real.sqrt_pos.mpr (mul_pos hpm hmp)
  constructor
  · rw [lemma2_isingSlope_eq Ω (ne_of_gt h1) (ne_of_gt h2)]
    rw [abs_div, abs_of_pos (mul_pos h1 h2), abs_mul, abs_of_pos (mul_pos hrp hrm)]
    have hden_ge : rp * rm * (Real.sqrt (Ω.pp * Ω.mm) + Real.sqrt (Ω.pm * Ω.mp)) ^ 2 ≤
        (Ω.pp * rp + Ω.pm * rm) * (Ω.mp * rp + Ω.mm * rm) := by
      have hamgm : 0 ≤ (rp * Real.sqrt (Ω.pp * Ω.mp) - rm * Real.sqrt (Ω.pm * Ω.mm)) ^ 2 :=
        sq_nonneg _
      have hsq1 : (Real.sqrt (Ω.pp * Ω.mm)) ^ 2 = Ω.pp * Ω.mm := Real.sq_sqrt (by positivity)
      have hsq2 : (Real.sqrt (Ω.pm * Ω.mp)) ^ 2 = Ω.pm * Ω.mp := Real.sq_sqrt (by positivity)
      have hsq3 : (Real.sqrt (Ω.pp * Ω.mp)) ^ 2 = Ω.pp * Ω.mp := Real.sq_sqrt (by positivity)
      have hsq4 : (Real.sqrt (Ω.pm * Ω.mm)) ^ 2 = Ω.pm * Ω.mm := Real.sq_sqrt (by positivity)
      have hcross : Real.sqrt (Ω.pp * Ω.mm) * Real.sqrt (Ω.pm * Ω.mp) =
          Real.sqrt (Ω.pp * Ω.mp) * Real.sqrt (Ω.pm * Ω.mm) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have hdiff : (Ω.pp * rp + Ω.pm * rm) * (Ω.mp * rp + Ω.mm * rm) -
          rp * rm * (Real.sqrt (Ω.pp * Ω.mm) + Real.sqrt (Ω.pm * Ω.mp)) ^ 2 =
          (rp * Real.sqrt (Ω.pp * Ω.mp) - rm * Real.sqrt (Ω.pm * Ω.mm)) ^ 2 := by
        linear_combination -(rp ^ 2 * hsq3) - rm ^ 2 * hsq4 - rp * rm * hsq1 - rp * rm * hsq2 -
          2 * rp * rm * hcross
      linarith
    have hdet_fac : |Ω.det| = |Real.sqrt (Ω.pp * Ω.mm) - Real.sqrt (Ω.pm * Ω.mp)| *
        (Real.sqrt (Ω.pp * Ω.mm) + Real.sqrt (Ω.pm * Ω.mp)) := by
      have hid : Ω.det = (Real.sqrt (Ω.pp * Ω.mm) - Real.sqrt (Ω.pm * Ω.mp)) *
          (Real.sqrt (Ω.pp * Ω.mm) + Real.sqrt (Ω.pm * Ω.mp)) := by
        unfold IsingEdgeMatrix.det
        have hsq1 : (Real.sqrt (Ω.pp * Ω.mm)) ^ 2 = Ω.pp * Ω.mm := Real.sq_sqrt (by positivity)
        have hsq2 : (Real.sqrt (Ω.pm * Ω.mp)) ^ 2 = Ω.pm * Ω.mp := Real.sq_sqrt (by positivity)
        nlinarith
      rw [hid, abs_mul, abs_of_pos (add_pos hA hB)]
    unfold IsingEdgeMatrix.rho
    calc rp * rm * |Ω.det| / ((Ω.pp * rp + Ω.pm * rm) * (Ω.mp * rp + Ω.mm * rm))
        ≤ rp * rm * |Ω.det| / (rp * rm * (Real.sqrt (Ω.pp * Ω.mm) + Real.sqrt (Ω.pm * Ω.mp)) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = |Real.sqrt (Ω.pp * Ω.mm) - Real.sqrt (Ω.pm * Ω.mp)| /
            (Real.sqrt (Ω.pp * Ω.mm) + Real.sqrt (Ω.pm * Ω.mp)) := by
          rw [hdet_fac]
          field_simp [ne_of_gt hrp, ne_of_gt hrm, ne_of_gt (add_pos hA hB)]
  · unfold IsingEdgeMatrix.rho
    rw [div_lt_one (add_pos hA hB), abs_lt]
    constructor <;> linarith

/-! ### 2. Case 1 (`det Ω > 0`) and Case 2 (`det Ω ≤ 0`) Covariance Bounds -/

/-- Case 1 (`det Ω > 0`) separation choice: for `0 ≤ ρ < 1` and `v₀ > 0`, there exists `m ≥ 2`
such that `(1 - ρ)² v₀ - 12 ρ^{m-1} ≥ (1/2) (1 - ρ)² v₀ > 0`. -/
theorem case1_separation_choice {ρ v0 : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hv0 : 0 < v0) :
    ∃ m : ℕ, 2 ≤ m ∧
      (1 / 2 : ℝ) * (1 - ρ) ^ 2 * v0 ≤ (1 - ρ) ^ 2 * v0 - 12 * ρ ^ (m - 1) := by
  have htarget : 0 < (1 / 2 : ℝ) * (1 - ρ) ^ 2 * v0 := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have hlim : Tendsto (fun k : ℕ => 12 * ρ ^ k) atTop (𝓝 (12 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul 12
  rw [mul_zero, Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ((1 / 2 : ℝ) * (1 - ρ) ^ 2 * v0) htarget
  refine ⟨max N 1 + 1, by omega, ?_⟩
  have hk := hN (max N 1) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  have hsub : max N 1 + 1 - 1 = max N 1 := by omega
  rw [hsub]
  linarith

/-- Case 2 (`det Ω ≤ 0`) nine-term nonnegativity identity:
given alternating-sign spin covariances `C r q` with `(-1)^{q - r} C r q ≥ 0` for `r, q ∈ {0,1,2,3,4}`,
the bilinear form with `c = (-1, 2, -1)` on `{0,1,2}` and `c̃ = (-1, 2, -1)` on `{2,3,4}`
is at least `C 2 2 = Var_y(X_{i+1})`. -/
theorem case2_nine_term_nonneg (C : Fin 5 → Fin 5 → ℝ)
    (hsign : ∀ (r q : Fin 5), 0 ≤ ((-1 : ℝ) ^ (Int.natAbs ((q : ℤ) - (r : ℤ)))) * C r q) :
    let c : Fin 5 → ℝ := ![(-1 : ℝ), 2, -1, 0, 0]
    let ct : Fin 5 → ℝ := ![0, 0, (-1 : ℝ), 2, -1]
    C 2 2 ≤ ∑ r : Fin 5, ∑ q : Fin 5, c r * ct q * C r q := by
  intro c ct
  have h02 := hsign 0 2
  have h03 := hsign 0 3
  have h04 := hsign 0 4
  have h12 := hsign 1 2
  have h13 := hsign 1 3
  have h14 := hsign 1 4
  have h23 := hsign 2 3
  have h24 := hsign 2 4
  norm_num [Int.natAbs] at h02 h03 h04 h12 h13 h14 h23 h24
  simp [Fin.sum_univ_five, c, ct]
  linarith

/-! ### 3. Bridge-Tiling Strict Capacity Gain via Gallager's Block Sandwich (Theorem 1) -/

/-- If a stationary process `P` admits a tiled block-length-`N w` perturbation family with
linear gain `η ε` minus quadratic cost `K_P ε²`, then `dicodeInfoRate σsq P < C_dicode σsq`
(proved purely from `GallagerBlockInput`). -/
theorem bridge_tiling_strict_gain (G : GallagerBlockInput) {σsq : ℝ} (hσ : 0 < σsq)
    (P : StationaryProcess) {w : ℕ} {p_match η K_P ε_max : ℝ}
    (hw : 1 ≤ w) (hp : 0 < p_match) (hη : 0 < η) (hK : 0 < K_P) (hεmax : 0 < ε_max)
    (hpert : ∀ (ε : ℝ), 0 < ε → ε ≤ ε_max → ∀ N : ℕ, 1 ≤ N →
      let n := N * w
      ∃ p' : BlockLaw n,
        blockMI (-1) σsq p' - blockMI (-1) σsq (P.marginal n) ≥
          (n : ℝ) * (p_match / (w : ℝ)) * (η * ε - K_P * ε ^ 2)) :
    dicodeInfoRate σsq P < C_dicode σsq := by
  unfold dicodeInfoRate C_dicode
  set ε := min (η / (2 * K_P)) ε_max
  have hε_pos : 0 < ε := lt_min (by positivity) hεmax
  have hε_le_max : ε ≤ ε_max := min_le_right _ _
  have hε_le_half : ε ≤ η / (2 * K_P) := min_le_left _ _
  have hquad_pos : 0 < η * ε - K_P * ε ^ 2 := by
    have h1 : K_P * ε ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_left hε_le_half (le_of_lt hK)
      have hsimp : K_P * (η / (2 * K_P)) = η / 2 := by field_simp [ne_of_gt hK]
      linarith
    nlinarith
  set δ := (p_match / (w : ℝ)) * (η * ε - K_P * ε ^ 2)
  have hδ_pos : 0 < δ := by
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    positivity
  have hstep : ∀ N : ℕ, 1 ≤ N →
      infoRate (-1) σsq P + δ ≤ C_alpha (-1) σsq + Real.log 2 / ((N * w : ℕ) : ℝ) := by
    intro N hN
    set n := N * w
    have hn1 : 1 ≤ n := Nat.mul_pos hN hw
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    obtain ⟨p', hp'⟩ := hpert ε hε_pos hε_le_max N hN
    have hinf_le : infoRate (-1) σsq P ≤ blockMI (-1) σsq (P.marginal n) / (n : ℝ) := by
      have hbdd : BddBelow (Set.range (fun k : ℕ =>
          blockMI (-1) σsq (P.marginal (k + 1)) / ((k + 1) : ℝ))) :=
        ⟨0, by rintro _ ⟨k, rfl⟩; exact div_nonneg (G.blockMI_nonneg (-1) σsq _ hσ) (by positivity)⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hm]
      have h := ciInf_le hbdd m
      unfold infoRate
      push_cast
      exact h
    have hp'_le : blockMI (-1) σsq p' ≤ B_n (-1) σsq n :=
      G.blockMI_le_B_n (-1) σsq p' (by norm_num) hσ
    have hdiv : blockMI (-1) σsq p' / (n : ℝ) - blockMI (-1) σsq (P.marginal n) / (n : ℝ) ≥ δ := by
      rw [← sub_div, ge_iff_le, le_div_iff₀ hn_pos]
      have heq : δ * (n : ℝ) = (n : ℝ) * (p_match / (w : ℝ)) * (η * ε - K_P * ε ^ 2) := by
        simp only [δ]; ring
      linarith
    have hlow := G.sandwich_lower (-1) σsq n (by norm_num) hσ hn1
    have hlog := G.B_n_le_log2 (-1) σsq n (by norm_num) hσ
    have hbn_gap : B_n (-1) σsq n / (n : ℝ) - B_n (-1) σsq n / ((n : ℝ) + 1) ≤
        Real.log 2 / (n : ℝ) := by
      have hid : B_n (-1) σsq n / (n : ℝ) - B_n (-1) σsq n / ((n : ℝ) + 1) =
          B_n (-1) σsq n / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp [ne_of_gt hn_pos, show (n : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [hid]
      calc B_n (-1) σsq n / ((n : ℝ) * ((n : ℝ) + 1))
          ≤ ((n : ℝ) * Real.log 2) / ((n : ℝ) * ((n : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hlog (by positivity)
        _ = Real.log 2 / ((n : ℝ) + 1) := by field_simp [ne_of_gt hn_pos]
        _ ≤ Real.log 2 / (n : ℝ) :=
            div_le_div_of_nonneg_left (le_of_lt (Real.log_pos (by norm_num))) hn_pos (by linarith)
    have hbn_div : blockMI (-1) σsq p' / (n : ℝ) ≤ B_n (-1) σsq n / (n : ℝ) :=
      div_le_div_of_nonneg_right hp'_le (le_of_lt hn_pos)
    linarith
  have hlim : Tendsto (fun N : ℕ => C_alpha (-1) σsq + Real.log 2 / (((N + 1) * w : ℕ) : ℝ))
      atTop (𝓝 (C_alpha (-1) σsq + 0)) := by
    apply Tendsto.const_add
    have h1 : Tendsto (fun N : ℕ => (((N + 1) * w : ℕ) : ℝ)) atTop atTop := by
      have hN : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
      simpa [Nat.cast_mul, mul_comm] using Tendsto.const_mul_atTop hw_pos hN
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul (Real.log 2)
  have hle : infoRate (-1) σsq P + δ ≤ C_alpha (-1) σsq := by
    simpa using ge_of_tendsto hlim (Filter.Eventually.of_forall fun N => hstep (N + 1) (by omega))
  linarith

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
