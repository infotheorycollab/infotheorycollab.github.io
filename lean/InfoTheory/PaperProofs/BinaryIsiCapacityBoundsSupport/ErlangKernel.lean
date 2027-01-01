import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Erlang-`K` Exact Closed Form, Monotonicity, Strict Upper Bound, and Renewal Identities

Self-contained Mathlib proofs for Theorem 4(2) and Appendix C:
- Exact central binomial recurrence & monotonicity of `g_K = √K · C(2K, K) / 4^K`;
- Exact telescoping bound `0 < 1/π - g_K² ≤ 1/(4π K)` and `C(2K, K)/4^K < 1/√(π K)` for all `K ≥ 1`;
- Strict non-asymptotic upper bound `C_Erlang(K) < 1/6 + 1/(3 √π K^{3/2})` for all `K ≥ 1`;
- Asymptotic expansion `|C_Erlang(K) - (1/6 + 1/(3 √π K^{3/2}) - 1/(6 K²))| = O(K^{-5/2})`;
- Sharp state-complexity bound `8 √(C_Erlang(K)) < 4 √(2/3) (1 + 1/(√π K^{3/2}))`;
- Exact Beta-moment integral `∫_0^1 v³ (1 - v²)^{K-1} dv = 1/(2 K (K+1))` and renewal integrand identity.
-/

noncomputable section

open scoped BigOperators
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-- Scaled central binomial sequence `g_K = √K · (C(2K, K) / 4^K)`. -/
def gSeq (K : ℕ) : ℝ :=
  Real.sqrt (K : ℝ) * ((Nat.choose (2 * K) K : ℝ) / (4 : ℝ) ^ K)

lemma gSeq_pos {K : ℕ} (hK : 1 ≤ K) : 0 < gSeq K := by
  unfold gSeq
  have h1 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h2 : (0 : ℝ) < (Nat.choose (2 * K) K : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : K ≤ 2 * K)
  positivity

/-- Exact ratio identity `C(2(K+1), K+1) / 4^{K+1} = ((2K+1)/(2K+2)) · C(2K, K) / 4^K`. -/
lemma centralBinom_div_four_succ (K : ℕ) :
    ((Nat.choose (2 * (K + 1)) (K + 1) : ℝ) / (4 : ℝ) ^ (K + 1)) =
      ((2 * (K : ℝ) + 1) / (2 * (K : ℝ) + 2)) *
        ((Nat.choose (2 * K) K : ℝ) / (4 : ℝ) ^ K) := by
  have hnat : (K + 1) * Nat.choose (2 * (K + 1)) (K + 1) =
      2 * (2 * K + 1) * Nat.choose (2 * K) K := by
    have hfac1 : Nat.choose (2 * (K + 1)) (K + 1) * ((K + 1).factorial * (K + 1).factorial) =
        (2 * (K + 1)).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show K + 1 ≤ 2 * (K + 1) by omega)
      have hsub : 2 * (K + 1) - (K + 1) = K + 1 := by omega
      rw [hsub] at h; linarith
    have hfac2 : Nat.choose (2 * K) K * (K.factorial * K.factorial) = (2 * K).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show K ≤ 2 * K by omega)
      have hsub : 2 * K - K = K := by omega
      rw [hsub] at h; linarith
    have h2K2 : (2 * (K + 1)).factorial = (2 * K + 2) * ((2 * K + 1) * (2 * K).factorial) := by
      have : 2 * (K + 1) = (2 * K + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
    have hK1 : (K + 1).factorial = (K + 1) * K.factorial := Nat.factorial_succ K
    have hpos : 0 < (K + 1) * K.factorial * K.factorial := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos K) (Nat.factorial_pos K)) (Nat.factorial_pos K)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hlhs : (K + 1) * Nat.choose (2 * (K + 1)) (K + 1) * ((K + 1) * K.factorial * K.factorial) =
        Nat.choose (2 * (K + 1)) (K + 1) * ((K + 1).factorial * (K + 1).factorial) := by
      rw [hK1]; ring
    have hrhs : 2 * (2 * K + 1) * Nat.choose (2 * K) K * ((K + 1) * K.factorial * K.factorial) =
        (2 * K + 2) * ((2 * K + 1) * (Nat.choose (2 * K) K * (K.factorial * K.factorial))) := by
      ring
    rw [hlhs, hfac1, h2K2, hrhs, hfac2]
  have hreal : ((K : ℝ) + 1) * (Nat.choose (2 * (K + 1)) (K + 1) : ℝ) =
      2 * (2 * (K : ℝ) + 1) * (Nat.choose (2 * K) K : ℝ) := by
    exact_mod_cast hnat
  have hK1 : (2 * (K : ℝ) + 2) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ K ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hK1, h4]
  linarith

/-- Exact squared ratio `g_{K+1}² = ((4K² + 4K + 1) / (4K² + 4K)) · g_K²` for `K ≥ 1`. -/
lemma gSeq_sq_succ {K : ℕ} (hK : 1 ≤ K) :
    (gSeq (K + 1)) ^ 2 =
      ((4 * (K : ℝ) ^ 2 + 4 * (K : ℝ) + 1) / (4 * (K : ℝ) ^ 2 + 4 * (K : ℝ))) *
        (gSeq K) ^ 2 := by
  unfold gSeq
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      centralBinom_div_four_succ]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hden : 4 * (K : ℝ) ^ 2 + 4 * (K : ℝ) ≠ 0 := by positivity
  have h2K2 : 2 * (K : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [hden, h2K2]
  ring

/-- `gSeq K` is strictly increasing on `K ≥ 1`. -/
lemma gSeq_strictMono {K : ℕ} (hK : 1 ≤ K) : gSeq K < gSeq (K + 1) := by
  have hpos1 := gSeq_pos hK
  have hpos2 := gSeq_pos (by omega : 1 ≤ K + 1)
  have hsq : (gSeq K) ^ 2 < (gSeq (K + 1)) ^ 2 := by
    rw [gSeq_sq_succ hK]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hratio : 1 < (4 * (K : ℝ) ^ 2 + 4 * (K : ℝ) + 1) / (4 * (K : ℝ) ^ 2 + 4 * (K : ℝ)) := by
      rw [one_lt_div (by positivity)]; linarith
    have hgsq : 0 < (gSeq K) ^ 2 := sq_pos_of_pos hpos1
    nlinarith
  nlinarith

/-- `gSeq K` converges to `1 / √π` via Stirling's formula (`Stirling.tendsto_stirlingSeq_sqrt_pi`). -/
lemma tendsto_gSeq : Tendsto gSeq atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst2 : Tendsto (fun K : ℕ => Stirling.stirlingSeq (2 * K)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hst.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hquot : Tendsto (fun K : ℕ => Stirling.stirlingSeq (2 * K) / (Stirling.stirlingSeq K) ^ 2)
      atTop (𝓝 (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2)) :=
    hst2.div (hst.pow 2) (ne_of_gt (sq_pos_of_pos (Real.sqrt_pos.mpr Real.pi_pos)))
  have hlim_eq : Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 = 1 / Real.sqrt Real.pi := by
    have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp [hsp]
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  unfold gSeq Stirling.stirlingSeq
  have hchoose : (Nat.choose (2 * K) K : ℝ) =
      (Nat.factorial (2 * K) : ℝ) / ((Nat.factorial K : ℝ) ^ 2) := by
    have hnat : Nat.choose (2 * K) K * (Nat.factorial K * Nat.factorial K) = Nat.factorial (2 * K) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show K ≤ 2 * K by omega)
      have hsub : 2 * K - K = K := by omega
      rw [hsub] at h; linarith
    have hr : (Nat.choose (2 * K) K : ℝ) * ((Nat.factorial K : ℝ) ^ 2) =
        (Nat.factorial (2 * K) : ℝ) := by
      have : (Nat.choose (2 * K) K : ℝ) * ((Nat.factorial K : ℝ) * (Nat.factorial K : ℝ)) =
          (Nat.factorial (2 * K) : ℝ) := by exact_mod_cast hnat
      linarith [sq (Nat.factorial K : ℝ)]
    have hfac : (Nat.factorial K : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero K
    field_simp [hfac]; linarith
  rw [hchoose]
  have h4K : (4 : ℝ) ^ K = (2 : ℝ) ^ (2 * K) := by
    rw [pow_mul]; norm_num
  have hpow : ((2 * (K : ℝ)) / Real.exp 1) ^ (2 * K) =
      (2 : ℝ) ^ (2 * K) * (((K : ℝ) / Real.exp 1) ^ K) ^ 2 := by
    rw [← pow_mul, mul_div_assoc, mul_pow]
    ring_nf
  have hsqrt4 : Real.sqrt (2 * (2 * (K : ℝ))) = 2 * Real.sqrt (K : ℝ) := by
    have : 2 * (2 * (K : ℝ)) = 2 ^ 2 * (K : ℝ) := by ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrt2 : (Real.sqrt (2 * (K : ℝ))) ^ 2 = 2 * (K : ℝ) := Real.sq_sqrt (by positivity)
  have hfacK : (Nat.factorial K : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero K
  have hke : ((K : ℝ) / Real.exp 1) ^ K ≠ 0 := by positivity
  have hsk : Real.sqrt (K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hKpos)
  have hs2k : Real.sqrt (2 * (K : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  push_cast
  rw [h4K, hpow, hsqrt4]
  field_simp [hfacK, hke, hsk, hs2k]
  rw [hsqrt2, Real.sq_sqrt (le_of_lt hKpos)]

/-- Monotonicity of `gSeq` on `K ≥ 1`. -/
lemma gSeq_mono {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) : gSeq n ≤ gSeq m := by
  induction hnm with
  | refl => exact le_rfl
  | @step m hnm ih => exact ih.trans (le_of_lt (gSeq_strictMono (le_trans hn hnm)))

/-- `gSeq K < 1 / √π` for every `K ≥ 1`. -/
theorem gSeq_lt_inv_sqrt_pi {K : ℕ} (hK : 1 ≤ K) : gSeq K < 1 / Real.sqrt Real.pi := by
  have hle : gSeq (K + 1) ≤ 1 / Real.sqrt Real.pi :=
    ge_of_tendsto tendsto_gSeq (by
      filter_upwards [Filter.eventually_ge_atTop (K + 1)] with m hm
      exact gSeq_mono (by omega) hm)
  exact lt_of_lt_of_le (gSeq_strictMono hK) hle

/-- Strict central binomial bound `(1 / 4^K) C(2K, K) < 1 / √(π K)` for all `K ≥ 1`. -/
theorem centralBinom_div_four_pow_lt {K : ℕ} (hK : 1 ≤ K) :
    (Nat.choose (2 * K) K : ℝ) / (4 : ℝ) ^ K < 1 / Real.sqrt (Real.pi * (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlt := gSeq_lt_inv_sqrt_pi hK
  unfold gSeq at hlt
  rw [Real.sqrt_mul (le_of_lt Real.pi_pos)]
  have hsk : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [lt_div_iff₀ (mul_pos hsp hsk)]
  have hmul := mul_lt_mul_of_pos_left hlt hsp
  have hsimp : Real.sqrt Real.pi * (1 / Real.sqrt Real.pi) = 1 := by
    field_simp [ne_of_gt hsp]
  linarith

/-- Strict non-asymptotic upper bound `C_Erlang(K) < 1/6 + 1 / (3 √π K^{3/2})` for all `K ≥ 1`
(Theorem 4(2), eq. (13)). -/
theorem C_erlang_strict_ub {K : ℕ} (hK : 1 ≤ K) :
    C_erlang K < 1 / 6 + 1 / (3 * Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ))) := by
  unfold C_erlang
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcb := centralBinom_div_four_pow_lt hK
  rw [Real.sqrt_mul (le_of_lt Real.pi_pos)] at hcb
  have hcoef : 0 < (2 * (K : ℝ) + 1) / (6 * (K : ℝ) ^ 2) := by positivity
  have h1 : ((2 * (K : ℝ) + 1) / (6 * (K : ℝ) ^ 2)) *
      ((Nat.choose (2 * K) K : ℝ) / (4 : ℝ) ^ K) <
      ((2 * (K : ℝ) + 1) / (6 * (K : ℝ) ^ 2)) *
        (1 / (Real.sqrt Real.pi * Real.sqrt (K : ℝ))) :=
    mul_lt_mul_of_pos_left hcb hcoef
  have hpiK : 1 < Real.sqrt Real.pi * Real.sqrt (K : ℝ) := by
    have hpi : 1 < Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
    have hK1 : 1 ≤ Real.sqrt (K : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
    nlinarith
  have h2 : 1 / (6 * (K : ℝ) ^ 2 * (Real.sqrt Real.pi * Real.sqrt (K : ℝ))) < 1 / (6 * (K : ℝ) ^ 2) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    nlinarith [show (0 : ℝ) < 6 * (K : ℝ) ^ 2 by positivity]
  have hsplit : ((2 * (K : ℝ) + 1) / (6 * (K : ℝ) ^ 2)) *
      (1 / (Real.sqrt Real.pi * Real.sqrt (K : ℝ))) =
      1 / (3 * Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ))) +
        1 / (6 * (K : ℝ) ^ 2 * (Real.sqrt Real.pi * Real.sqrt (K : ℝ))) := by
    have hsp : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have hsk : Real.sqrt (K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hKpos)
    field_simp [ne_of_gt hKpos, hsp, hsk]
    ring
  linarith

/-- Nonnegativity of `C_erlang K` (in fact `C_erlang K > 1/6`) for all `K ≥ 1`. -/
lemma C_erlang_gt_sixth {K : ℕ} (hK : 1 ≤ K) : 1 / 6 < C_erlang K := by
  unfold C_erlang
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcb_ge : 1 / (2 * (K : ℝ) + 1) < (Nat.choose (2 * K) K : ℝ) / (4 : ℝ) ^ K := by
    have hg1 : gSeq 1 = 1 / 2 := by unfold gSeq; norm_num
    have hgK : 1 / 2 ≤ gSeq K := by rw [← hg1]; exact gSeq_mono le_rfl hK
    unfold gSeq at hgK
    have hsk : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
    have h1 : 1 / (2 * Real.sqrt (K : ℝ)) ≤ (Nat.choose (2 * K) K : ℝ) / (4 : ℝ) ^ K := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : 1 / (2 * (K : ℝ) + 1) < 1 / (2 * Real.sqrt (K : ℝ)) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      have hsq : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        calc Real.sqrt (K : ℝ) ≤ Real.sqrt ((K : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (K : ℝ) := Real.sqrt_sq (le_of_lt hKpos)
      linarith
    exact lt_of_lt_of_le h2 h1
  have hmul : 1 / (6 * (K : ℝ) ^ 2) <
      ((2 * (K : ℝ) + 1) / (6 * (K : ℝ) ^ 2)) * ((Nat.choose (2 * K) K : ℝ) / (4 : ℝ) ^ K) := by
    have := mul_lt_mul_of_pos_left hcb_ge (show 0 < (2 * (K : ℝ) + 1) / (6 * (K : ℝ) ^ 2) by positivity)
    have hsimp : ((2 * (K : ℝ) + 1) / (6 * (K : ℝ) ^ 2)) * (1 / (2 * (K : ℝ) + 1)) =
        1 / (6 * (K : ℝ) ^ 2) := by
      field_simp [show (2 * (K : ℝ) + 1) ≠ 0 by positivity, ne_of_gt hKpos]
    linarith
  linarith

/-- Sharp state-complexity bound `8 √(C_Erlang(K)) < 4 √(2/3) (1 + 1/(√π K^{3/2}))` (Theorem 4(2)). -/
theorem eight_sqrt_C_erlang_lt {K : ℕ} (hK : 1 ≤ K) :
    8 * Real.sqrt (C_erlang K) <
      4 * Real.sqrt (2 / 3) * (1 + 1 / (Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ)))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hCpos : 0 < C_erlang K := lt_trans (by norm_num) (C_erlang_gt_sixth hK)
  have hub := C_erlang_strict_ub hK
  set δ := 1 / (Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ)))
  have hδ : 0 < δ := by positivity
  have hsq_lt : (8 * Real.sqrt (C_erlang K)) ^ 2 < (4 * Real.sqrt (2 / 3) * (1 + δ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hCpos), mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    have h1 : 64 * C_erlang K < 64 * (1 / 6 + δ / 3) := by
      have : 1 / (3 * Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ))) = δ / 3 := by
        simp only [δ]; ring
      linarith
    have h2 : 64 * (1 / 6 + δ / 3) < 16 * (2 / 3) * (1 + δ) ^ 2 := by nlinarith [sq_pos_of_pos hδ]
    linarith
  have hrhs_pos : 0 < 4 * Real.sqrt (2 / 3) * (1 + δ) := by positivity
  nlinarith [Real.sqrt_nonneg (C_erlang K)]

/-- Quantitative telescoping error bound `0 < 1/π - gSeq(K)² ≤ 1 / (4π K)` for all `K ≥ 1`. -/
lemma gSeq_sq_gap_le {K : ℕ} (hK : 1 ≤ K) :
    1 / Real.pi - (gSeq K) ^ 2 ≤ 1 / (4 * Real.pi * (K : ℝ)) := by
  have hstep : ∀ m ≥ 1, (gSeq (m + 1)) ^ 2 - (gSeq m) ^ 2 ≤
      (1 / (4 * Real.pi)) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
    intro m hm
    rw [gSeq_sq_succ hm]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hlt := gSeq_lt_inv_sqrt_pi hm
    have hgsq_le : (gSeq m) ^ 2 ≤ 1 / Real.pi := by
      have h1 : (gSeq m) ^ 2 < (1 / Real.sqrt Real.pi) ^ 2 :=
        sq_lt_sq' (by linarith [gSeq_pos hm, Real.sqrt_pos.mpr Real.pi_pos]) hlt
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)] at h1
      exact le_of_lt h1
    have hdiff : ((4 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1) / (4 * (m : ℝ) ^ 2 + 4 * (m : ℝ))) *
        (gSeq m) ^ 2 - (gSeq m) ^ 2 =
        (gSeq m) ^ 2 / (4 * (m : ℝ) * ((m : ℝ) + 1)) := by
      have hden : 4 * (m : ℝ) ^ 2 + 4 * (m : ℝ) ≠ 0 := by positivity
      field_simp [hden, ne_of_gt hmpos, show (m : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [hdiff]
    have htel : (1 / (4 * Real.pi)) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
        (1 / Real.pi) / (4 * (m : ℝ) * ((m : ℝ) + 1)) := by
      push_cast
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hmpos, show (m : ℝ) + 1 ≠ 0 by positivity]
      ring
    rw [htel]
    exact div_le_div_of_nonneg_right hgsq_le (by positivity)
  have hsum : ∀ n : ℕ, (gSeq (K + n)) ^ 2 - (gSeq K) ^ 2 ≤
      1 / (4 * Real.pi * (K : ℝ)) - 1 / (4 * Real.pi * ((K + n : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hkn : 1 ≤ K + n := by omega
      have hs := hstep (K + n) hkn
      have h1 : K + (n + 1) = (K + n) + 1 := by omega
      rw [h1]
      have heq : (1 / (4 * Real.pi)) * (1 / ((K + n : ℕ) : ℝ) - 1 / (((K + n) + 1 : ℕ) : ℝ)) =
          1 / (4 * Real.pi * ((K + n : ℕ) : ℝ)) - 1 / (4 * Real.pi * (((K + n) + 1 : ℕ) : ℝ)) := by
        ring
      linarith
  have haddK : Tendsto (fun n : ℕ => K + n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have hlim_lhs : Tendsto (fun n : ℕ => (gSeq (K + n)) ^ 2 - (gSeq K) ^ 2)
      atTop (𝓝 (1 / Real.pi - (gSeq K) ^ 2)) := by
    have hshift : Tendsto (fun n : ℕ => gSeq (K + n)) atTop (𝓝 (1 / Real.sqrt Real.pi)) :=
      tendsto_gSeq.comp haddK
    have hsq := hshift.pow 2
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)] at hsq
    exact hsq.sub_const _
  have hlim_rhs : Tendsto (fun n : ℕ => 1 / (4 * Real.pi * (K : ℝ)) - 1 / (4 * Real.pi * ((K + n : ℕ) : ℝ)))
      atTop (𝓝 (1 / (4 * Real.pi * (K : ℝ)) - 0)) := by
    apply Tendsto.const_sub
    have h1 : Tendsto (fun n : ℕ => 4 * Real.pi * ((K + n : ℕ) : ℝ)) atTop atTop := by
      have hn : Tendsto (fun n : ℕ => ((K + n : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp haddK
      exact Tendsto.const_mul_atTop (by positivity) hn
    have h2 : Tendsto (fun n : ℕ => (4 * Real.pi * ((K + n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa only [one_div] using h2
  have hle := le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hsum
  linarith

/-- Asymptotic expansion of `C_Erlang(K)` to `O(K^{-5/2})` (Theorem 4(2)):
for all `K ≥ 1`, `|C_Erlang(K) - (1/6 + 1/(3 √π K^{3/2}) - 1/(6 K²))| ≤ 1 / (2 √π K^{5/2})`. -/
theorem C_erlang_asymp_bound {K : ℕ} (hK : 1 ≤ K) :
    |C_erlang K - (1 / 6 + 1 / (3 * Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ))) -
      1 / (6 * (K : ℝ) ^ 2))| ≤
      1 / (2 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsk : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgap := gSeq_sq_gap_le hK
  have hlt := gSeq_lt_inv_sqrt_pi hK
  have hg1 : 1 / 2 ≤ gSeq K := by
    have h1 : gSeq 1 = 1 / 2 := by unfold gSeq; norm_num
    rw [← h1]; exact gSeq_mono le_rfl hK
  have hdiff_le : 1 / Real.sqrt Real.pi - gSeq K ≤ 1 / (2 * Real.sqrt Real.pi * (K : ℝ)) := by
    have hprod : (1 / Real.sqrt Real.pi - gSeq K) * (1 / Real.sqrt Real.pi + gSeq K) =
        1 / Real.pi - (gSeq K) ^ 2 := by
      have hsq : (1 / Real.sqrt Real.pi) ^ 2 = 1 / Real.pi := by
        rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]
      rw [← hsq]; ring
    have hsum_ge : 1 / (2 * Real.sqrt Real.pi) ≤ 1 / Real.sqrt Real.pi + gSeq K := by
      have h1 : 1 / (2 * Real.sqrt Real.pi) ≤ 1 / Real.sqrt Real.pi :=
        div_le_div_of_nonneg_left (by norm_num) hsp (by linarith)
      linarith [gSeq_pos hK]
    have h1 : (1 / Real.sqrt Real.pi - gSeq K) * (1 / (2 * Real.sqrt Real.pi)) ≤
        1 / (4 * Real.pi * (K : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsum_ge (show 0 ≤ 1 / Real.sqrt Real.pi - gSeq K by linarith)
      linarith
    have h2 : (1 / (2 * Real.sqrt Real.pi * (K : ℝ))) * (1 / (2 * Real.sqrt Real.pi)) =
        1 / (4 * Real.pi * (K : ℝ)) := by
      have : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt (le_of_lt Real.pi_pos)
      field_simp [ne_of_gt hsp, ne_of_gt hKpos, ne_of_gt Real.pi_pos]
      nlinarith
    rw [← h2] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  -- Express C_erlang K - main in terms of gSeq K
  have hcb_eq : (Nat.choose (2 * K) K : ℝ) / (4 : ℝ) ^ K = gSeq K / Real.sqrt (K : ℝ) := by
    unfold gSeq; field_simp [ne_of_gt hsk]
  have hid : C_erlang K - (1 / 6 + 1 / (3 * Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ))) -
      1 / (6 * (K : ℝ) ^ 2)) =
      (gSeq K - 1 / Real.sqrt Real.pi) / (3 * (K : ℝ) * Real.sqrt (K : ℝ)) +
        gSeq K / (6 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ)) := by
    unfold C_erlang
    rw [hcb_eq]
    field_simp [ne_of_gt hKpos, ne_of_gt hsk, ne_of_gt hsp]
    ring
  rw [hid]
  have hA : |(gSeq K - 1 / Real.sqrt Real.pi) / (3 * (K : ℝ) * Real.sqrt (K : ℝ))| ≤
      1 / (6 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) := by
    rw [abs_div, abs_of_neg (by linarith : gSeq K - 1 / Real.sqrt Real.pi < 0),
        abs_of_pos (by positivity : 0 < 3 * (K : ℝ) * Real.sqrt (K : ℝ))]
    have h1 : -(gSeq K - 1 / Real.sqrt Real.pi) ≤ 1 / (2 * Real.sqrt Real.pi * (K : ℝ)) := by linarith
    calc -(gSeq K - 1 / Real.sqrt Real.pi) / (3 * (K : ℝ) * Real.sqrt (K : ℝ))
        ≤ (1 / (2 * Real.sqrt Real.pi * (K : ℝ))) / (3 * (K : ℝ) * Real.sqrt (K : ℝ)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / (6 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) := by ring
  have hB : |gSeq K / (6 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ))| ≤
      1 / (6 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) := by
    rw [abs_of_pos (div_pos (gSeq_pos hK) (by positivity))]
    calc gSeq K / (6 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ))
        ≤ (1 / Real.sqrt Real.pi) / (6 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ)) :=
          div_le_div_of_nonneg_right (le_of_lt hlt) (by positivity)
      _ = 1 / (6 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) := by ring
  calc |(gSeq K - 1 / Real.sqrt Real.pi) / (3 * (K : ℝ) * Real.sqrt (K : ℝ)) +
          gSeq K / (6 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ))|
      ≤ |(gSeq K - 1 / Real.sqrt Real.pi) / (3 * (K : ℝ) * Real.sqrt (K : ℝ))| +
          |gSeq K / (6 * (K : ℝ) ^ 2 * Real.sqrt (K : ℝ))| := abs_add_le _ _
    _ ≤ 1 / (6 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) +
          1 / (6 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) := add_le_add hA hB
    _ ≤ 1 / (2 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) := by
        have hpos : 0 < Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ)) := by positivity
        have hsum_eq : 1 / (6 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) +
            1 / (6 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) =
            1 / (3 * (Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ)))) := by ring
        have h32 : 1 / (3 * (Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ)))) ≤
            1 / (2 * (Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ)))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
        have hrhs_eq : 1 / (2 * (Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ)))) =
            1 / (2 * Real.sqrt Real.pi * ((K : ℝ) ^ 2 * Real.sqrt (K : ℝ))) := by ring
        linarith

/-! ### Exact Beta-Moment Integral and Renewal Integrand Identity (Appendix C) -/

/-- Exact integral `∫_0^1 v³ (1 - v²)^{K-1} dv = 1 / (2 K (K + 1))` for all `K ≥ 1`. -/
theorem beta_abs_cube_integral {K : ℕ} (hK : 1 ≤ K) :
    ∫ v in (0 : ℝ)..1, v ^ 3 * (1 - v ^ 2) ^ (K - 1) =
      1 / (2 * (K : ℝ) * ((K : ℝ) + 1)) := by
  let F : ℝ → ℝ := fun v =>
    -((1 - v ^ 2) ^ K) / (2 * (K : ℝ)) + ((1 - v ^ 2) ^ (K + 1)) / (2 * ((K : ℝ) + 1))
  have hderiv : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt F (v ^ 3 * (1 - v ^ 2) ^ (K - 1)) v := by
    intro v _
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hu : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * v) v := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
      convert (hasDerivAt_const v (1 : ℝ)).sub hsq using 1; ring
    have h1 : HasDerivAt (fun u : ℝ => -((1 - u ^ 2) ^ K) / (2 * (K : ℝ)))
        (v * (1 - v ^ 2) ^ (K - 1)) v := by
      have hp := (hu.pow K).neg.div_const (2 * (K : ℝ))
      convert hp using 1
      field_simp [ne_of_gt hKpos]
    have h2 : HasDerivAt (fun u : ℝ => ((1 - u ^ 2) ^ (K + 1)) / (2 * ((K : ℝ) + 1)))
        (-v * (1 - v ^ 2) ^ K) v := by
      have hp := (hu.pow (K + 1)).div_const (2 * ((K : ℝ) + 1))
      convert hp using 1
      have hK1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      have hsub : K + 1 - 1 = K := by omega
      rw [hK1, hsub]
      field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]
    convert h1.add h2 using 1
    have hpow : (1 - v ^ 2) ^ K = (1 - v ^ 2) * (1 - v ^ 2) ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F]
  have h0K : (0 : ℝ) ^ K = 0 := zero_pow (by omega)
  have h0K1 : (0 : ℝ) ^ (K + 1) = 0 := zero_pow (by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  norm_num [h0K, h0K1]
  field_simp [ne_of_gt hKpos, show (K : ℝ) + 1 ≠ 0 by positivity]
  ring

/-- Exact pointwise renewal integral identity (Appendix C, eq. (12)):
for `L₁, L₂ ≥ 0`, `∫_0^{min L₁ L₂} (L₁ - t)(L₂ - t) dt = S³/3 - S D² + 2 D³/3`,
where `S = (L₁ + L₂)/2` and `D = |L₁ - L₂|/2`. -/
theorem renewal_pointwise_integral (L1 L2 : ℝ) :
    let m := min L1 L2
    let S := (L1 + L2) / 2
    let D := |L1 - L2| / 2
    ∫ t in (0 : ℝ)..m, (L1 - t) * (L2 - t) =
      (1 / 3 : ℝ) * S ^ 3 - S * D ^ 2 + (2 / 3 : ℝ) * D ^ 3 := by
  intro m S D
  let F : ℝ → ℝ := fun t => L1 * L2 * t - (L1 + L2) * t ^ 2 / 2 + t ^ 3 / 3
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) m, HasDerivAt F ((L1 - t) * (L2 - t)) t := by
    intro t _
    have h1 := (hasDerivAt_id' t).const_mul (L1 * L2)
    have h2 := ((hasDerivAt_pow 2 t).const_mul (L1 + L2)).div_const 2
    have h3 := (hasDerivAt_pow 3 t).div_const 3
    have hcomb : HasDerivAt F (L1 * L2 * 1 - (L1 + L2) * ((2 : ℕ) * t ^ (2 - 1)) / 2 +
        (3 : ℕ) * t ^ (3 - 1) / 3) t := (h1.sub h2).add h3
    convert hcomb using 1
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)]
  rcases le_total L1 L2 with hle | hle
  · have hm : m = L1 := min_eq_left hle
    have hD : D = (L2 - L1) / 2 := by simp only [D, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    rw [hm, hD]; simp only [S]; ring
  · have hm : m = L2 := min_eq_right hle
    have hD : D = (L1 - L2) / 2 := by simp only [D, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hm, hD]; simp only [S]; ring

/-- Exact Table II rational values for `C_Erlang(K)` at `K = 2, 3, 4`. -/
theorem C_erlang_values :
    C_erlang 2 = 13 / 64 ∧ C_erlang 3 = 163 / 864 ∧ C_erlang 4 = 745 / 4096 := by
  unfold C_erlang
  norm_num [Nat.choose]

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
