import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.MinkowskiSharpness
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.Perturbation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Theorem 1 (`thm:real-precision`): Real finite-precision lattice recovery —
    distance lower bound for shifted integer vectors, dyadic shell union bound (`≤ m^{-m}`),
    perturbation-to-exact-sign-recovery deduction, and deterministic norm-guard MSE bound. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Finset Matrix Real
open scoped BigOperators Matrix.Norms.L2Operator

/-- Theorem 1, Step 1 (distance lower bound):
    For `s ∈ {±1}^m`, `u ∈ ℤ^m \ ℤ s`, let `v_i = s_i u_i - s_0 u_0` (`v_0 = 0`).
    If `|z_i| ≥ m^{-2}` for all `i`, then for every `c : ℝ`,
    `(1/2) * m^{-2} * ‖v‖_∞ ≤ ‖diag(z) (v - c • 1)‖₂`. -/
theorem real_shifted_distance_ge {m : ℕ} (hm : 1 ≤ m) (s u : Fin m → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hu_not_line : ∀ c : ℤ, u ≠ c • s)
    (z : Fin m → ℝ) (hz_min : ∀ i, ((m : ℝ) ^ 2)⁻¹ ≤ |z i|) :
    let i0 : Fin m := ⟨0, by omega⟩
    let v : Fin m → ℤ := fun i => s i * u i - s i0 * u i0
    v i0 = 0 ∧ (∃ i_star : Fin m, 1 ≤ |v i_star| ∧ ∀ i, |v i| ≤ |v i_star|) ∧
    ∀ (i_star : Fin m) (c : ℝ),
      (∀ i, |v i| ≤ |v i_star|) →
      2⁻¹ * ((m : ℝ) ^ 2)⁻¹ * (|v i_star| : ℝ) ≤
        Real.sqrt (realEnergy (fun i => z i * ((v i : ℝ) - c))) := by
  intro i0 v
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hv0 : v i0 = 0 := by dsimp [v]; ring
  have hv_ne : ∃ i : Fin m, v i ≠ 0 := by
    by_contra h
    push Not at h
    apply hu_not_line (s i0 * u i0)
    ext i
    have hi : s i * u i = s i0 * u i0 := sub_eq_zero.mp (h i)
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases hs i with h1 | h1
    · rw [h1, one_mul] at hi; rw [h1, mul_one]; exact hi
    · rw [h1] at hi; rw [h1]; linarith
  have hex_max : ∃ i_star : Fin m, 1 ≤ |v i_star| ∧ ∀ i, |v i| ≤ |v i_star| := by
    haveI : Nonempty (Fin m) := ⟨i0⟩
    obtain ⟨i_star, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin m => |v i|)
      Finset.univ_nonempty
    obtain ⟨j, hj⟩ := hv_ne
    have h1 : 1 ≤ |v j| := Int.one_le_abs hj
    exact ⟨i_star, h1.trans (hmax j (Finset.mem_univ j)), fun i => hmax i (Finset.mem_univ i)⟩
  refine ⟨hv0, hex_max, fun i_star c _ => ?_⟩
  -- |c| + |(v i_star : ℝ) - c| ≥ |(v i_star : ℝ)|, so max(|0 - c|, |v i_star - c|) ≥ |v i_star| / 2
  have htri : |(v i_star : ℝ)| ≤ |c| + |(v i_star : ℝ) - c| := by
    have : (v i_star : ℝ) = c + ((v i_star : ℝ) - c) := by ring
    conv_lhs => rw [this]
    exact abs_add_le c ((v i_star : ℝ) - c)
  have hmax_ge : 2⁻¹ * |(v i_star : ℝ)| ≤ max |(v i0 : ℝ) - c| |(v i_star : ℝ) - c| := by
    rw [hv0, Int.cast_zero, zero_sub, abs_neg]
    rcases le_total |c| |(v i_star : ℝ) - c| with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hcast : (|v i_star| : ℝ) = |(v i_star : ℝ)| := by exact_mod_cast (Int.cast_abs (a := v i_star)).symm
  rw [hcast]
  have hcoord : ∀ j : Fin m,
      ((m : ℝ) ^ 2)⁻¹ * |(v j : ℝ) - c| ≤ Real.sqrt (realEnergy (fun i => z i * ((v i : ℝ) - c))) := by
    intro j
    have h1 : ((m : ℝ) ^ 2)⁻¹ * |(v j : ℝ) - c| ≤ |z j * ((v j : ℝ) - c)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hz_min j) (abs_nonneg _)
    have h2 : |z j * ((v j : ℝ) - c)| ≤ Real.sqrt (realEnergy (fun i => z i * ((v i : ℝ) - c))) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun i : Fin m => (z i * ((v i : ℝ) - c)) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j))
    exact h1.trans h2
  rcases le_total |(v i0 : ℝ) - c| |(v i_star : ℝ) - c| with h | h
  · rw [max_eq_right h] at hmax_ge
    calc
      2⁻¹ * ((m : ℝ) ^ 2)⁻¹ * |(v i_star : ℝ)|
        = ((m : ℝ) ^ 2)⁻¹ * (2⁻¹ * |(v i_star : ℝ)|) := by ring
      _ ≤ ((m : ℝ) ^ 2)⁻¹ * |(v i_star : ℝ) - c| :=
          mul_le_mul_of_nonneg_left hmax_ge (by positivity)
      _ ≤ Real.sqrt (realEnergy (fun i => z i * ((v i : ℝ) - c))) := hcoord i_star
  · rw [max_eq_left h] at hmax_ge
    calc
      2⁻¹ * ((m : ℝ) ^ 2)⁻¹ * |(v i_star : ℝ)|
        = ((m : ℝ) ^ 2)⁻¹ * (2⁻¹ * |(v i_star : ℝ)|) := by ring
      _ ≤ ((m : ℝ) ^ 2)⁻¹ * |(v i0 : ℝ) - c| :=
          mul_le_mul_of_nonneg_left hmax_ge (by positivity)
      _ ≤ Real.sqrt (realEnergy (fun i => z i * ((v i : ℝ) - c))) := hcoord i0

/-- Theorem 1, Step 1 (dyadic shell sum bound):
    For `m = d + k` with `d ≥ 3`, `1 ≤ k ≤ d`, `T ≥ 1`, and `N^k ≥ m^{10 m} * T^{m - 1}`,
    the dyadic shell sum of Lemma 1's Beta tail bounds is at most `m^{-m}`. -/
theorem real_dyadic_shell_sum_le {d k J : ℕ} (hd : 3 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {T N : ℝ} (hT : 1 ≤ T) (hN : 0 < N)
    (hJ : (2 : ℝ) ^ J ≤ 2 * T)
    (hNk : ((d + k : ℕ) : ℝ) ^ (10 * (d + k)) * T ^ (d + k - 1) ≤ N ^ k) :
    let m : ℕ := d + k
    ∑ j ∈ Finset.range (J + 1),
      (4 * (2 : ℝ) ^ j) ^ (m - 1) * (7 * (m : ℝ) ^ (5 / 2 : ℝ) * T / (N * (2 : ℝ) ^ j)) ^ k ≤
      ((m : ℝ) ^ m)⁻¹ := by
  intro m
  have hm4 : 4 ≤ m := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm4_r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  -- Factor each summand: (4 * 2^j)^{m-1} * (7 m^{5/2} T / (N * 2^j))^k = 4^{m-1} * (7 m^{5/2} T / N)^k * (2^j)^{d-1}
  have hterm : ∀ j : ℕ,
      (4 * (2 : ℝ) ^ j) ^ (m - 1) * (7 * (m : ℝ) ^ (5 / 2 : ℝ) * T / (N * (2 : ℝ) ^ j)) ^ k =
        4 ^ (m - 1) * (7 * (m : ℝ) ^ (5 / 2 : ℝ) * T / N) ^ k * ((2 : ℝ) ^ (d - 1)) ^ j := by
    intro j
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hmk : m - 1 = (d - 1) + k := by dsimp [m]; omega
    rw [mul_pow, div_pow, mul_pow, div_pow, mul_pow, hmk, pow_add ((2 : ℝ) ^ j) (d - 1) k,
      ← pow_mul 2 j (d - 1), mul_comm j (d - 1), pow_mul 2 (d - 1) j]
    field_simp [h2j.ne', hN.ne']
    rw [mul_pow, mul_pow, mul_pow]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  -- Geometric sum bound: ∑_{j=0}^J (2^{d-1})^j ≤ 2 * (2^{d-1})^J ≤ 2 * (2 T)^{d-1}
  have hgeom : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (d - 1)) ^ j ≤ 2 * (2 * T) ^ (d - 1) := by
    let r : ℝ := (2 : ℝ) ^ (d - 1)
    have hr2 : (4 : ℝ) ≤ r := by
      dsimp [r]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hr1 : 1 < r := by linarith
    have hsum : (r - 1) * ∑ j ∈ Finset.range (J + 1), r ^ j = r ^ (J + 1) - 1 := by
      rw [mul_comm, geom_sum_mul]
    have hle1 : ∑ j ∈ Finset.range (J + 1), r ^ j ≤ 2 * r ^ J := by
      have h1 : (r - 1) * ∑ j ∈ Finset.range (J + 1), r ^ j ≤ (r - 1) * (2 * r ^ J) := by
        rw [hsum, pow_succ]
        have hrJ : 0 < r ^ J := by positivity
        nlinarith
      exact le_of_mul_le_mul_left h1 (by linarith)
    have hle2 : r ^ J ≤ (2 * T) ^ (d - 1) := by
      dsimp [r]
      rw [← pow_mul, mul_comm (d - 1) J, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hJ (d - 1)
    linarith [show T / N + T / N = 2 * T / N by ring]
  have hconst_le : 4 ^ (m - 1) * (7 : ℝ) ^ k * (2 * 2 ^ (d - 1)) ≤ 28 ^ m := by
    have h1 : (4 : ℝ) ^ (m - 1) * 7 ^ k * (2 * 2 ^ (d - 1)) =
        4 ^ (d - 1) * 4 ^ k * 7 ^ k * (2 * 2 ^ (d - 1)) := by
      have hmk : m - 1 = (d - 1) + k := by dsimp [m]; omega
      rw [hmk, pow_add]
    have h2 : (4 : ℝ) ^ (d - 1) * (2 * 2 ^ (d - 1)) ≤ 8 ^ d := by
      calc
        (4 : ℝ) ^ (d - 1) * (2 * 2 ^ (d - 1))
          = 2 * (4 * 2 : ℝ) ^ (d - 1) := by rw [mul_pow]; ring
        _ = 2 * 8 ^ (d - 1) := by norm_num
        _ ≤ 8 * 8 ^ (d - 1) := by gcongr; norm_num
        _ = 8 ^ d := by rw [← pow_succ', show d - 1 + 1 = d by omega]
    have h3 : (8 : ℝ) ^ d * 28 ^ k ≤ 28 ^ m := by
      calc
        (8 : ℝ) ^ d * 28 ^ k ≤ 28 ^ d * 28 ^ k := by gcongr; norm_num
        _ = 28 ^ (d + k) := (pow_add 28 d k).symm
        _ = 28 ^ m := rfl
    calc
      (4 : ℝ) ^ (m - 1) * 7 ^ k * (2 * 2 ^ (d - 1))
        = ((4 : ℝ) ^ (d - 1) * (2 * 2 ^ (d - 1))) * (4 * 7 : ℝ) ^ k := by
            rw [h1, mul_pow]; ring
      _ ≤ 8 ^ d * 28 ^ k := by norm_num; gcongr
      _ ≤ 28 ^ m := h3
  have hmain : 4 ^ (m - 1) * (7 * (m : ℝ) ^ (5 / 2 : ℝ) * T / N) ^ k * (2 * (2 * T) ^ (d - 1)) ≤
      28 ^ m * (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * T ^ (m - 1) / N ^ k := by
    have hmk : m - 1 = k + (d - 1) := by dsimp [m]; omega
    have hTsplit : T ^ (m - 1) = T ^ k * T ^ (d - 1) := by rw [hmk, pow_add]
    rw [div_pow, mul_pow, mul_pow, mul_pow (2 : ℝ) T (d - 1), hTsplit,
      ← Real.rpow_natCast ((m : ℝ) ^ (5 / 2 : ℝ)) k, ← Real.rpow_mul hm_pos.le]
    have hNpow : 0 < N ^ k := pow_pos hN k
    rw [le_div_iff₀ hNpow]
    have hfactor : 4 ^ (m - 1) * (7 ^ k * (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * T ^ k / N ^ k) *
        (2 * (2 ^ (d - 1) * T ^ (d - 1))) * N ^ k =
        (4 ^ (m - 1) * 7 ^ k * (2 * 2 ^ (d - 1))) * (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) *
          (T ^ k * T ^ (d - 1)) := by
      field_simp [hNpow.ne']
    rw [hfactor]
    gcongr
  have hstep1 : 4 ^ (m - 1) * (7 * (m : ℝ) ^ (5 / 2 : ℝ) * T / N) ^ k *
      ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ (d - 1)) ^ j ≤
      28 ^ m * (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * T ^ (m - 1) / N ^ k :=
    (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans hmain
  refine hstep1.trans ?_
  -- Using N^k ≥ m^{10 m} * T^{m - 1} and k ≤ m/2, 28^m * m^{5k/2} / m^{10 m} ≤ m^{-m}
  have hdiv_Nk : 28 ^ m * (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * T ^ (m - 1) / N ^ k ≤
      28 ^ m * (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) / (m : ℝ) ^ (10 * m) := by
    have hTpos : 0 < T ^ (m - 1) := by positivity
    rw [div_le_div_iff₀ (pow_pos hN k) (by positivity)]
    have hNk' : (m : ℝ) ^ (10 * m) * T ^ (m - 1) ≤ N ^ k := hNk
    calc
      28 ^ m * (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * T ^ (m - 1) * (m : ℝ) ^ (10 * m)
        = 28 ^ m * (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * ((m : ℝ) ^ (10 * m) * T ^ (m - 1)) := by ring
      _ ≤ 28 ^ m * (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * N ^ k := by gcongr
  refine hdiv_Nk.trans ?_
  have hpow_k : (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) ≤ (m : ℝ) ^ (3 * m) := by
    rw [← Real.rpow_natCast (m : ℝ) (3 * m)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by dsimp [m]; omega)
    push_cast; linarith
  have h28 : (28 : ℝ) ^ m ≤ (m : ℝ) ^ (6 * m) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by norm_num)
    calc (28 : ℝ) ≤ 4 ^ 6 := by norm_num
      _ ≤ (m : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hm4_r 6
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    28 ^ m * (m : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (m : ℝ) ^ m
      ≤ (m : ℝ) ^ (6 * m) * (m : ℝ) ^ (3 * m) * (m : ℝ) ^ m := by gcongr
    _ = (m : ℝ) ^ (6 * m + 3 * m + m) := by rw [← pow_add, ← pow_add]
    _ = (m : ℝ) ^ (10 * m) := by congr 1; omega

/-- Theorem 1, Step 2 (deterministic exact sign recovery from perturbation + no spurious short vectors):
    On `‖P̃ D̃ - P D‖_op ≤ 1/N` and `P D s = 0`, any `F`-approximate shortest nonzero vector `u ∈ ℤ^m`
    of `L̃_N` satisfies `‖u‖₂ ≤ T = 2 F √m` and `‖P D u‖₂ ≤ 2 T / N`, so on `B^c` we get `u ∈ ℤ s \ {0}`,
    hence `signBit(u_i) = signBit(s_i)` (or its complement) for every `i`. -/
theorem real_perturbed_approx_svp_recovers_signs {m : ℕ} (hm : 1 ≤ m)
    (P D Ptilde Dtilde : Matrix (Fin m) (Fin m) ℝ)
    (s : Fin m → ℤ) (hs_sign : ∀ i, s i = 1 ∨ s i = -1)
    (hs_null : P *ᵥ (D *ᵥ fun i => (s i : ℝ)) = 0)
    {N F : ℝ} (hN : 0 < N) (hF : 1 ≤ F)
    (hPD_err : ‖Ptilde * Dtilde - P * D‖ ≤ N⁻¹)
    (u : Fin m → ℤ) (hu_ne : u ≠ 0)
    (happrox : Real.sqrt (realLatticeEnergy Ptilde Dtilde N (fun i => (u i : ℝ))) ≤
      F * Real.sqrt (realLatticeEnergy Ptilde Dtilde N (fun i => (s i : ℝ))))
    (hno_spurious : ∀ w : Fin m → ℤ,
      Real.sqrt (realEnergy (fun i => (w i : ℝ))) ≤ 2 * F * Real.sqrt m →
      Real.sqrt (realEnergy (P *ᵥ (D *ᵥ fun i => (w i : ℝ)))) ≤ 2 * (2 * F * Real.sqrt m) / N →
      ∃ c : ℤ, w = c • s) :
    ∃ c : ℤ, c ≠ 0 ∧ u = c • s ∧
      ((∀ i, signBit (u i : ℝ) = signBit (s i : ℝ)) ∨
       (∀ i, signBit (u i : ℝ) = 1 - signBit (s i : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let T : ℝ := 2 * F * Real.sqrt m
  have hT_pos : 0 < T := by dsimp [T]; positivity
  -- Bound ‖L̃_N(s)‖₂² ≤ 2 m
  have hs_energy : realEnergy (fun i => (s i : ℝ)) = m := by
    unfold realEnergy
    have : ∀ i : Fin m, ((s i : ℝ)) ^ 2 = 1 := fun i => by rcases hs_sign i with h | h <;> simp [h]
    simp [this]
  have hs_lat : realLatticeEnergy Ptilde Dtilde N (fun i => (s i : ℝ)) ≤ 2 * m := by
    unfold realLatticeEnergy
    rw [hs_energy]
    have hdiff : Ptilde *ᵥ (Dtilde *ᵥ fun i => (s i : ℝ)) =
        (Ptilde * Dtilde - P * D) *ᵥ fun i => (s i : ℝ) := by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hs_null, sub_zero]
    rw [hdiff]
    have herr := realEnergy_mulVec_le (Ptilde * Dtilde - P * D) (fun i => (s i : ℝ))
    rw [hs_energy] at herr
    have hnorm2 : ‖Ptilde * Dtilde - P * D‖ ^ 2 ≤ (N⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hPD_err 2
    have hle : N ^ 2 * realEnergy ((Ptilde * Dtilde - P * D) *ᵥ fun i => (s i : ℝ)) ≤ m := by
      calc
        N ^ 2 * realEnergy ((Ptilde * Dtilde - P * D) *ᵥ fun i => (s i : ℝ))
          ≤ N ^ 2 * (‖Ptilde * Dtilde - P * D‖ ^ 2 * m) :=
            mul_le_mul_of_nonneg_left herr (sq_nonneg N)
        _ ≤ N ^ 2 * ((N⁻¹) ^ 2 * m) := by gcongr
        _ = m := by field_simp [hN.ne']
    linarith [show T / N + T / N = 2 * T / N by ring]
  have hu_lat_sqrt : Real.sqrt (realLatticeEnergy Ptilde Dtilde N (fun i => (u i : ℝ))) ≤ T := by
    calc
      Real.sqrt (realLatticeEnergy Ptilde Dtilde N (fun i => (u i : ℝ)))
        ≤ F * Real.sqrt (realLatticeEnergy Ptilde Dtilde N (fun i => (s i : ℝ))) := happrox
      _ ≤ F * Real.sqrt (2 * m) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs_lat) (by linarith)
      _ ≤ 2 * F * Real.sqrt m := by
          rw [Real.sqrt_mul zero_le_two]
          have hsq2 : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_iff]; norm_num
          nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have hu_norm : Real.sqrt (realEnergy (fun i => (u i : ℝ))) ≤ T := by
    have hle : realEnergy (fun i => (u i : ℝ)) ≤
        realLatticeEnergy Ptilde Dtilde N (fun i => (u i : ℝ)) := by
      unfold realLatticeEnergy
      linarith [mul_nonneg (sq_nonneg N) (show 0 ≤ realEnergy (Ptilde *ᵥ (Dtilde *ᵥ fun i => (u i : ℝ))) from
        sum_nonneg fun _ _ => sq_nonneg _)]
    exact (Real.sqrt_le_sqrt hle).trans hu_lat_sqrt
  have hu_PDtilde : Real.sqrt (realEnergy (Ptilde *ᵥ (Dtilde *ᵥ fun i => (u i : ℝ)))) ≤ T / N := by
    have hle : N ^ 2 * realEnergy (Ptilde *ᵥ (Dtilde *ᵥ fun i => (u i : ℝ))) ≤
        realLatticeEnergy Ptilde Dtilde N (fun i => (u i : ℝ)) := by
      unfold realLatticeEnergy
      linarith [show 0 ≤ realEnergy (fun i => (u i : ℝ)) from sum_nonneg fun _ _ => sq_nonneg _]
    have h1 : N * Real.sqrt (realEnergy (Ptilde *ᵥ (Dtilde *ᵥ fun i => (u i : ℝ)))) ≤ T := by
      have hsq := Real.sqrt_le_sqrt hle
      rw [Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN.le] at hsq
      exact hsq.trans hu_lat_sqrt
    exact (le_div_iff₀ hN).mpr (by linarith)
  have hu_PD : Real.sqrt (realEnergy (P *ᵥ (D *ᵥ fun i => (u i : ℝ)))) ≤ 2 * T / N := by
    have hnorm_eq : ∀ v : Fin m → ℝ, ‖WithLp.toLp 2 v‖ = Real.sqrt (realEnergy v) := fun v => by
      rw [← norm_toLp_sq_eq_realEnergy, Real.sqrt_sq (norm_nonneg _)]
    have htri : Real.sqrt (realEnergy (P *ᵥ (D *ᵥ fun i => (u i : ℝ)))) ≤
        Real.sqrt (realEnergy (Ptilde *ᵥ (Dtilde *ᵥ fun i => (u i : ℝ)))) +
        Real.sqrt (realEnergy ((Ptilde * Dtilde - P * D) *ᵥ fun i => (u i : ℝ))) := by
      rw [← hnorm_eq _, ← hnorm_eq _, ← hnorm_eq _]
      have heq : WithLp.toLp 2 (P *ᵥ (D *ᵥ fun i => (u i : ℝ))) =
          WithLp.toLp 2 (Ptilde *ᵥ (Dtilde *ᵥ fun i => (u i : ℝ))) -
          WithLp.toLp 2 ((Ptilde * Dtilde - P * D) *ᵥ fun i => (u i : ℝ)) := by
        ext i; simp [sub_mulVec, ← mulVec_mulVec]
      rw [heq]
      exact norm_sub_le _ _
    have herr : Real.sqrt (realEnergy ((Ptilde * Dtilde - P * D) *ᵥ fun i => (u i : ℝ))) ≤ T / N := by
      calc
        Real.sqrt (realEnergy ((Ptilde * Dtilde - P * D) *ᵥ fun i => (u i : ℝ)))
          ≤ Real.sqrt (‖Ptilde * Dtilde - P * D‖ ^ 2 * realEnergy (fun i => (u i : ℝ))) :=
            Real.sqrt_le_sqrt (realEnergy_mulVec_le _ _)
        _ = ‖Ptilde * Dtilde - P * D‖ * Real.sqrt (realEnergy (fun i => (u i : ℝ))) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        _ ≤ N⁻¹ * T := mul_le_mul hPD_err hu_norm (Real.sqrt_nonneg _) (inv_nonneg.mpr hN.le)
        _ = T / N := by ring
    linarith [show T / N + T / N = 2 * T / N by ring]
  obtain ⟨c, hc_eq⟩ := hno_spurious u hu_norm hu_PD
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc_eq; exact hu_ne hc_eq
  refine ⟨c, hc_ne, hc_eq, ?_⟩
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · right
    intro i
    have hui : (u i : ℝ) = (c : ℝ) * (s i : ℝ) := by simp [hc_eq]
    rw [hui]
    have hc_r : (c : ℝ) < 0 := by exact_mod_cast hc_neg
    rcases hs_sign i with h | h
    · rw [h]; simp only [Int.cast_one, mul_one, signBit, zero_le_one, ↓reduceIte,
        show ¬ (0 : ℝ) ≤ c by linarith]; decide
    · rw [h]; simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, signBit,
        show (0 : ℝ) ≤ -c by linarith, ↓reduceIte, show ¬ (0 : ℝ) ≤ -1 by norm_num]; decide
  · left
    intro i
    have hui : (u i : ℝ) = (c : ℝ) * (s i : ℝ) := by simp [hc_eq]
    rw [hui]
    have hc_r : (0 : ℝ) < c := by exact_mod_cast hc_pos
    rcases hs_sign i with h | h
    · rw [h]; simp only [Int.cast_one, mul_one, signBit, hc_r.le, zero_le_one, ↓reduceIte]
    · rw [h]; simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, signBit,
        show ¬ (0 : ℝ) ≤ -c by linarith, show ¬ (0 : ℝ) ≤ -1 by norm_num, ↓reduceIte]

/-- Theorem 1, Step 3 (deterministic norm-guard bound):
    Whenever `‖x̂‖₂² ≤ 9 d`, `min_± ‖x̂ ± x‖₂² ≤ 18 d + 2 ‖x‖₂²`. -/
theorem norm_guard_loss_le {d : ℕ} (x xhat : Fin d → ℝ)
    (hguard : realEnergy xhat ≤ 9 * (d : ℝ)) :
    min (realEnergy (xhat - x)) (realEnergy (xhat + x)) ≤ 18 * (d : ℝ) + 2 * realEnergy x := by
  have h1 : realEnergy (xhat - x) ≤ 2 * realEnergy xhat + 2 * realEnergy x := by
    unfold realEnergy
    calc
      ∑ i : Fin d, (xhat i - x i) ^ 2
        ≤ ∑ i : Fin d, (2 * (xhat i) ^ 2 + 2 * (x i) ^ 2) :=
          Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (xhat i + x i)]
      _ = 2 * ∑ i : Fin d, (xhat i) ^ 2 + 2 * ∑ i : Fin d, (x i) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact (min_le_left _ _).trans (by linarith)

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
