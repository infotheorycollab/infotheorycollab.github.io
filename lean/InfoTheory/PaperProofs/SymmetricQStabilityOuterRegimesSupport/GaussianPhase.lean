import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.Rademacher
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.MajorityPhases

/-!
# Gaussian-Phase Optimality and `Ω(q^2)` Fourier Rigidity for `c ≥ 17 / 5`

Proves Theorem 4 (`thm:gaussian-phase`) of `paper/symmetric-q-stability-outer-regimes/main.tex`:
1. Leading order: `V(c) = c^2 / π` for all `c ≥ 17 / 5`, with strict inequality
   `∑ log cosh(c a_i) < c^2 / π` for every finite-dimensional balanced sign function `f`,
   while odd majorities approach `c^2 / π` as `m → ∞`.
2. Second-order asymptotics: `U_q(c) = exp(v / 2) (1 - v (1 + v) / (2 q)) + O_c(q^{-2})`
   and `0 ≤ U_q(c) - B_q(c) = O_c(q^{-2})` where `v = 2 c^2 / π`.
3. Fourier-support rigidity: if `U_q(c) - Z_q(f_q, c) ≤ A / q^2`, then
   `|W_1[f_q] - 2 / π| = O_{c,A}(q^{-1})`, `∑ a_i^4 = O_{c,A}(q^{-2})`,
   `max_i |a_i| = O_{c,A}(q^{-1/2})`, and `|{i | a_i ≠ 0}| = Ω_{c,A}(q^2)`.
-/

namespace InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes

open scoped BigOperators

/-! ### 1. Certified Rational Bounds on `C_F(b_0)` and `κ_{17/5}` -/

/-- Helper: `Kpi < 0.05758` certified from `π ∈ (3.14159265, 3.14159266)`. -/
lemma Kpi_lt_cert : Kpi < 0.05758 := by
  unfold Kpi
  have hpi_lo := pi_gt_lo
  have hpi_hi := pi_lt_hi
  rw [div_lt_iff₀ (by positivity)]
  have h1 : 3 * (Real.pi ^ 2 - 8) < 3 * ((3.14159266 : ℝ) ^ 2 - 8) := by nlinarith
  have h2 : (3.14159265 : ℝ) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have h3 : 3 * ((3.14159266 : ℝ) ^ 2 - 8) < 0.05758 * (3.14159265 : ℝ) ^ 4 := by norm_num
  nlinarith

/-- Helper: lower bound on `Real.exp (4 * y)` via `(exp_lower_taylor y 11)^4`. -/
private lemma exp_quad_lower {y L : ℝ} (hy : 0 ≤ y) (hL : 0 ≤ L)
    (h1 : L < ∑ k ∈ Finset.range 11, y ^ k / (Nat.factorial k : ℝ)) :
    L ^ 4 < Real.exp (4 * y) := by
  have hexp : L < Real.exp y := lt_of_lt_of_le h1 (exp_lower_taylor hy 11)
  have hpow : L ^ 4 < (Real.exp y) ^ 4 := pow_lt_pow_left₀ hexp hL (by norm_num)
  rw [← Real.exp_nat_mul] at hpow
  simpa using hpow

/-- Helper: lower bound on `Real.exp (2 * y)` via `(exp_lower_taylor y 11)^2`. -/
private lemma exp_dbl_lower {y L : ℝ} (hy : 0 ≤ y) (hL : 0 ≤ L)
    (h1 : L < ∑ k ∈ Finset.range 11, y ^ k / (Nat.factorial k : ℝ)) :
    L ^ 2 < Real.exp (2 * y) := by
  have hexp : L < Real.exp y := lt_of_lt_of_le h1 (exp_lower_taylor hy 11)
  have hpow : L ^ 2 < (Real.exp y) ^ 2 := pow_lt_pow_left₀ hexp hL (by norm_num)
  rw [← Real.exp_nat_mul] at hpow
  simpa using hpow

/-- Certified upper bound `C_F(125 / 323) < 0.36477` (clean margin; still gives `κ_{17/5} > 0.011453`). -/
lemma CF_125_323_lt : CF (125 / 323) < 0.36477 := by
  unfold CF
  have hpi_lo := pi_gt_lo
  have hpi_hi := pi_lt_hi
  have hmu_hi := mu_lt_hi
  have hK_hi := Kpi_lt_cert
  have hK_nn := Kpi_pos.le
  have ht1 : mu / (12 * (1 - (125 / 323 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) < 0.084815 := by
    have hbase : 1 - (125 / 323 : ℝ) ^ 2 = 88704 / 104329 := by norm_num
    rw [hbase]
    have hpow : (88704 / 104329 : ℝ) ^ ((3 : ℝ) / 2) =
        (88704 / 104329 : ℝ) * Real.sqrt (88704 / 104329) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqrt_gt : (0.92208 : ℝ) < Real.sqrt (88704 / 104329) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.92208)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hpow]
    have hden_gt : (9.4077 : ℝ) < 12 * (88704 / 104329 * Real.sqrt (88704 / 104329)) := by nlinarith
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have ht2 : 2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * (125 / 323 : ℝ))) *
      Real.exp (-((Real.pi / (2 * (125 / 323 : ℝ))) ^ 2) / 2) < 0.000228 := by
    set t0 := Real.pi / (2 * (125 / 323 : ℝ))
    have ht0_lo : (4.05893 : ℝ) < t0 := by dsimp [t0]; rw [lt_div_iff₀ (by norm_num)]; linarith
    have ht0_hi : t0 < (4.05895 : ℝ) := by dsimp [t0]; rw [div_lt_iff₀ (by norm_num)]; linarith
    have hexp_lo : (3750 : ℝ) < Real.exp (t0 ^ 2 / 2) := by
      have h4 := exp_quad_lower (y := (2.059 : ℝ)) (L := (7.83 : ℝ)) (by norm_num) (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      have hlt : 4 * (2.059 : ℝ) < t0 ^ 2 / 2 := by nlinarith
      have hpow : (3750 : ℝ) < (7.83 : ℝ) ^ 4 := by norm_num
      linarith [Real.exp_lt_exp.mpr hlt]
    have hexp_inv : Real.exp (-(t0 ^ 2) / 2) < (3750 : ℝ)⁻¹ := by
      rw [show -(t0 ^ 2) / 2 = -(t0 ^ 2 / 2) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp_lo
    have hpow5 : (2 / Real.pi) ^ 5 < (2 / 3.14159265 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo) (by positivity) (by norm_num)
    have hcoeff : 2 * (2 / Real.pi) ^ 5 * t0 < 2 * (2 / 3.14159265 : ℝ) ^ 5 * 4.05895 := by
      have : 0 < 2 * (2 / Real.pi) ^ 5 := by positivity
      nlinarith
    have hnum : 2 * (2 / 3.14159265 : ℝ) ^ 5 * 4.05895 * (3750 : ℝ)⁻¹ < 0.000228 := by norm_num
    nlinarith [Real.exp_pos (-(t0 ^ 2) / 2)]
  have ht3 : 2 * mu * (1 / 6 + Kpi * (125 / 323 : ℝ) ^ 2) < 0.279725 := by nlinarith
  linarith

/-- Certified `κ_{17/5} > 0.01145 > 0`. -/
lemma kappa_cstar_gt :
    (0.01145 : ℝ) < 1 / 12 - CF (125 / 323) / ((76 / 100 : ℝ) ^ 3 * (17 / 5 : ℝ) ^ 2) := by
  have hCF := CF_125_323_lt
  have hden : (0 : ℝ) < (76 / 100 : ℝ) ^ 3 * (17 / 5 : ℝ) ^ 2 := by positivity
  have h1 : CF (125 / 323) / ((76 / 100 : ℝ) ^ 3 * (17 / 5 : ℝ) ^ 2) <
      0.36477 / ((76 / 100 : ℝ) ^ 3 * (17 / 5 : ℝ) ^ 2) :=
    div_lt_div_of_pos_right hCF hden
  have h2 : (0.36477 : ℝ) / ((76 / 100 : ℝ) ^ 3 * (17 / 5 : ℝ) ^ 2) < 1 / 12 - 0.01145 := by norm_num
  linarith

/-- Certified upper bound `C_F(10 / 17) < 440 / 1000`. -/
lemma CF_10_17_lt : CF (10 / 17) < 440 / 1000 := by
  unfold CF
  have hpi_lo := pi_gt_lo
  have hpi_hi := pi_lt_hi
  have hmu_hi := mu_lt_hi
  have hK_hi := Kpi_lt_cert
  have hK_nn := Kpi_pos.le
  have ht1 : mu / (12 * (1 - (10 / 17 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) < 0.1258 := by
    have hbase : 1 - (10 / 17 : ℝ) ^ 2 = 189 / 289 := by norm_num
    rw [hbase]
    have hpow : (189 / 289 : ℝ) ^ ((3 : ℝ) / 2) = (189 / 289 : ℝ) * Real.sqrt (189 / 289) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqrt_gt : (0.8086 : ℝ) < Real.sqrt (189 / 289) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.8086)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hpow]
    have hden_gt : (6.345 : ℝ) < 12 * (189 / 289 * Real.sqrt (189 / 289)) := by nlinarith
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have ht2 : 2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * (10 / 17 : ℝ))) *
      Real.exp (-((Real.pi / (2 * (10 / 17 : ℝ))) ^ 2) / 2) < 0.0160 := by
    set t0 := Real.pi / (2 * (10 / 17 : ℝ))
    have ht0_lo : (2.6703 : ℝ) < t0 := by dsimp [t0]; rw [lt_div_iff₀ (by norm_num)]; linarith
    have ht0_hi : t0 < (2.6704 : ℝ) := by dsimp [t0]; rw [div_lt_iff₀ (by norm_num)]; linarith
    have hexp_lo : (35.1 : ℝ) < Real.exp (t0 ^ 2 / 2) := by
      have h2 := exp_dbl_lower (y := (1.78 : ℝ)) (L := (5.929 : ℝ)) (by norm_num) (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      have hlt : 2 * (1.78 : ℝ) < t0 ^ 2 / 2 := by nlinarith
      have hpow : (35.1 : ℝ) < (5.929 : ℝ) ^ 2 := by norm_num
      linarith [Real.exp_lt_exp.mpr hlt]
    have hexp_inv : Real.exp (-(t0 ^ 2) / 2) < (35.1 : ℝ)⁻¹ := by
      rw [show -(t0 ^ 2) / 2 = -(t0 ^ 2 / 2) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp_lo
    have hpow5 : (2 / Real.pi) ^ 5 < (2 / 3.14159265 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo) (by positivity) (by norm_num)
    have hcoeff : 2 * (2 / Real.pi) ^ 5 * t0 < 2 * (2 / 3.14159265 : ℝ) ^ 5 * 2.6704 := by
      have : 0 < 2 * (2 / Real.pi) ^ 5 := by positivity
      nlinarith
    have hnum : 2 * (2 / 3.14159265 : ℝ) ^ 5 * 2.6704 * (35.1 : ℝ)⁻¹ < 0.0160 := by norm_num
    nlinarith [Real.exp_pos (-(t0 ^ 2) / 2)]
  have ht3 : 2 * mu * (1 / 6 + Kpi * (10 / 17 : ℝ) ^ 2) < 0.2980 := by nlinarith
  linarith

/-- Certified upper bound `C_F(250 / 493) < 399 / 1000`. -/
lemma CF_250_493_lt : CF (250 / 493) < 399 / 1000 := by
  unfold CF
  have hpi_lo := pi_gt_lo
  have hpi_hi := pi_lt_hi
  have hmu_hi := mu_lt_hi
  have hK_hi := Kpi_lt_cert
  have hK_nn := Kpi_pos.le
  have ht1 : mu / (12 * (1 - (250 / 493 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) < 0.1039 := by
    have hbase : 1 - (250 / 493 : ℝ) ^ 2 = 180549 / 243049 := by norm_num
    rw [hbase]
    have hpow : (180549 / 243049 : ℝ) ^ ((3 : ℝ) / 2) =
        (180549 / 243049 : ℝ) * Real.sqrt (180549 / 243049) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqrt_gt : (0.8618 : ℝ) < Real.sqrt (180549 / 243049) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.8618)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hpow]
    have hden_gt : (7.68 : ℝ) < 12 * (180549 / 243049 * Real.sqrt (180549 / 243049)) := by nlinarith
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have ht2 : 2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * (250 / 493 : ℝ))) *
      Real.exp (-((Real.pi / (2 * (250 / 493 : ℝ))) ^ 2) / 2) < 0.0054 := by
    set t0 := Real.pi / (2 * (250 / 493 : ℝ))
    have ht0_lo : (3.0976 : ℝ) < t0 := by dsimp [t0]; rw [lt_div_iff₀ (by norm_num)]; linarith
    have ht0_hi : t0 < (3.0977 : ℝ) := by dsimp [t0]; rw [div_lt_iff₀ (by norm_num)]; linarith
    have hexp_lo : (120 : ℝ) < Real.exp (t0 ^ 2 / 2) := by
      have h2 := exp_dbl_lower (y := (2.395 : ℝ)) (L := (10.96 : ℝ)) (by norm_num) (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      have hlt : 2 * (2.395 : ℝ) < t0 ^ 2 / 2 := by nlinarith
      have hpow : (120 : ℝ) < (10.96 : ℝ) ^ 2 := by norm_num
      linarith [Real.exp_lt_exp.mpr hlt]
    have hexp_inv : Real.exp (-(t0 ^ 2) / 2) < (120 : ℝ)⁻¹ := by
      rw [show -(t0 ^ 2) / 2 = -(t0 ^ 2 / 2) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp_lo
    have hpow5 : (2 / Real.pi) ^ 5 < (2 / 3.14159265 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo) (by positivity) (by norm_num)
    have hcoeff : 2 * (2 / Real.pi) ^ 5 * t0 < 2 * (2 / 3.14159265 : ℝ) ^ 5 * 3.0977 := by
      have : 0 < 2 * (2 / Real.pi) ^ 5 := by positivity
      nlinarith
    have hnum : 2 * (2 / 3.14159265 : ℝ) ^ 5 * 3.0977 * (120 : ℝ)⁻¹ < 0.0054 := by norm_num
    nlinarith [Real.exp_pos (-(t0 ^ 2) / 2)]
  have ht3 : 2 * mu * (1 / 6 + Kpi * (250 / 493 : ℝ) ^ 2) < 0.28965 := by nlinarith
  linarith

/-- Certified upper bound `C_F(250 / 561) < 379 / 1000`. -/
lemma CF_250_561_lt : CF (250 / 561) < 379 / 1000 := by
  unfold CF
  have hpi_lo := pi_gt_lo
  have hpi_hi := pi_lt_hi
  have hmu_hi := mu_lt_hi
  have hK_hi := Kpi_lt_cert
  have hK_nn := Kpi_pos.le
  have ht1 : mu / (12 * (1 - (250 / 561 : ℝ) ^ 2) ^ ((3 : ℝ) / 2)) < 0.0928 := by
    have hbase : 1 - (250 / 561 : ℝ) ^ 2 = 252221 / 314721 := by norm_num
    rw [hbase]
    have hpow : (252221 / 314721 : ℝ) ^ ((3 : ℝ) / 2) =
        (252221 / 314721 : ℝ) * Real.sqrt (252221 / 314721) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsqrt_gt : (0.895 : ℝ) < Real.sqrt (252221 / 314721) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.895)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hpow]
    have hden_gt : (8.60 : ℝ) < 12 * (252221 / 314721 * Real.sqrt (252221 / 314721)) := by nlinarith
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have ht2 : 2 * (2 / Real.pi) ^ 5 * (Real.pi / (2 * (250 / 561 : ℝ))) *
      Real.exp (-((Real.pi / (2 * (250 / 561 : ℝ))) ^ 2) / 2) < 0.0016 := by
    set t0 := Real.pi / (2 * (250 / 561 : ℝ))
    have ht0_lo : (3.5248 : ℝ) < t0 := by dsimp [t0]; rw [lt_div_iff₀ (by norm_num)]; linarith
    have ht0_hi : t0 < (3.5249 : ℝ) := by dsimp [t0]; rw [div_lt_iff₀ (by norm_num)]; linarith
    have hexp_lo : (480 : ℝ) < Real.exp (t0 ^ 2 / 2) := by
      have h4 := exp_quad_lower (y := (1.55 : ℝ)) (L := (4.70 : ℝ)) (by norm_num) (by norm_num) (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num)
      have hlt : 4 * (1.55 : ℝ) < t0 ^ 2 / 2 := by nlinarith
      have hpow : (480 : ℝ) < (4.70 : ℝ) ^ 4 := by norm_num
      linarith [Real.exp_lt_exp.mpr hlt]
    have hexp_inv : Real.exp (-(t0 ^ 2) / 2) < (480 : ℝ)⁻¹ := by
      rw [show -(t0 ^ 2) / 2 = -(t0 ^ 2 / 2) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp_lo
    have hpow5 : (2 / Real.pi) ^ 5 < (2 / 3.14159265 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo) (by positivity) (by norm_num)
    have hcoeff : 2 * (2 / Real.pi) ^ 5 * t0 < 2 * (2 / 3.14159265 : ℝ) ^ 5 * 3.5249 := by
      have : 0 < 2 * (2 / Real.pi) ^ 5 := by positivity
      nlinarith
    have hnum : 2 * (2 / 3.14159265 : ℝ) ^ 5 * 3.5249 * (480 : ℝ)⁻¹ < 0.0016 := by norm_num
    nlinarith [Real.exp_pos (-(t0 ^ 2) / 2)]
  have ht3 : 2 * mu * (1 / 6 + Kpi * (250 / 561 : ℝ) ^ 2) < 0.2845 := by nlinarith
  linarith

/-! ### 2. Regime 3 Exact Rational Certificate (`39/100 ≤ x ≤ 76/100`) -/

/-- `N`-term partial sum of `ψ(t)` in `ℚ`. -/
def psiPartialQ (N : ℕ) (t : ℚ) : ℚ :=
  ∑ k ∈ Finset.range N, t ^ (k + 1) / (((2 * (k + 2) : ℕ) : ℚ) * ((2 * (k + 2) - 1 : ℕ) : ℚ))

/-- `N`-term partial sum of `ψ'(t)` in `ℚ`. -/
def psiPrimePartialQ (N : ℕ) (t : ℚ) : ℚ :=
  ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℚ) * t ^ k / (((2 * (k + 2) : ℕ) : ℚ) * ((2 * (k + 2) - 1 : ℕ) : ℚ))

/-- 6-digit rational lower bounds `p_lo(m) / 10^6 ≤ psiPartialQ 12 (m / 16)`. -/
def pLoTable (m : Fin 16) : ℕ :=
  match m.val with
  | 0 => 0 | 1 => 5343 | 2 => 10975 | 3 => 16930
  | 4 => 23248 | 5 => 29977 | 6 => 37176 | 7 => 44920
  | 8 => 53303 | 9 => 62446 | 10 => 72514 | 11 => 83729
  | 12 => 96402 | 13 => 110981 | 14 => 128111 | _ => 148744

/-- 6-digit rational lower bounds `d_lo(m) / 10^6 ≤ psiPrimePartialQ 12 (m / 16)`. -/
def dLoTable (m : Fin 16) : ℕ :=
  match m.val with
  | 0 => 83333 | 1 => 87720 | 2 => 92600 | 3 => 98065
  | 4 => 104232 | 5 => 111251 | 6 => 119326 | 7 => 128728
  | 8 => 139835 | 9 => 153187 | 10 => 169565 | 11 => 190127
  | 12 => 216604 | 13 => 251605 | 14 => 299063 | _ => 364886

def pLoQ (m : Fin 16) : ℚ := (pLoTable m : ℚ) / 1000000
def dLoQ (m : Fin 16) : ℚ := (dLoTable m : ℚ) / 1000000

/-- Numerator `Cnum(j) = 1000 * CxQ(j)` in `ℕ`. -/
def CxNum (j : Fin 37) : ℕ :=
  if j.val < 11 then 470
  else if j.val < 19 then 440
  else if j.val < 27 then 399
  else 379

/-- Piecewise constant upper bound `C_hi(j)` for `x ∈ [(39+j)/100, (40+j)/100]`. -/
def CxQ (j : Fin 37) : ℚ := (CxNum j : ℚ) / 1000

/-- Verified table check that `pLoQ m ≤ psiPartialQ 12 (m / 16)` and
    `dLoQ m ≤ psiPrimePartialQ 12 (m / 16)` for all `m : Fin 16`. -/
private lemma table_le_psiPartial :
    ∀ m : Fin 16, pLoQ m ≤ psiPartialQ 12 ((m.val : ℚ) / 16) ∧
      dLoQ m ≤ psiPrimePartialQ 12 ((m.val : ℚ) / 16) := by
  intro m
  fin_cases m <;> norm_num [pLoQ, dLoQ, pLoTable, dLoTable, psiPartialQ, psiPrimePartialQ, Finset.sum_range_succ]

/-- Pure-integer cleared-denominator Regime-3 grid check across all `37 × 16` cells at both endpoints. -/
private lemma regime3_grid_cert_int :
    ∀ (j : Fin 37) (m : Fin 16),
      let a : ℤ := (39 + j.val : ℕ)
      let Cnum : ℤ := CxNum j
      let p : ℤ := pLoTable m
      let d : ℤ := dLoTable m
      let mv : ℤ := m.val
      (7978845 - 100000 * (a + 1)) ^ 2 * 289 * a * 16 - Cnum * 500000000000000 * mv +
          a ^ 3 * (16 * p) * 5780000 > 717 * 200000000 * 289 * a * 16 ∧
      (7978845 - 100000 * (a + 1)) ^ 2 * 289 * a * 16 - Cnum * 500000000000000 * (mv + 1) +
          a ^ 3 * (16 * p + d) * 5780000 > 717 * 200000000 * 289 * a * 16 := by
  intro j; fin_cases j <;> decide

/-- Rational Regime-3 grid certificate deduced from `regime3_grid_cert_int`. -/
private lemma regime3_grid_cert (j : Fin 37) (m : Fin 16) :
    let xj : ℝ := ((39 + j.val : ℕ) : ℝ) / 100
    let xj1 : ℝ := ((40 + j.val : ℕ) : ℝ) / 100
    let tm : ℝ := (m.val : ℝ) / 16
    let tm1 : ℝ := ((m.val + 1 : ℕ) : ℝ) / 16
    let muLo : ℝ := 7978845 / 10000000
    let cstar : ℝ := 17 / 5
    (muLo - xj1) ^ 2 / 2 - ((CxQ j : ℝ) / (cstar ^ 2 * xj) * tm - xj ^ 2 * ((pLoQ m : ℝ) + (dLoQ m : ℝ) * (tm - tm))) > 717 / 1000000 ∧
    (muLo - xj1) ^ 2 / 2 - ((CxQ j : ℝ) / (cstar ^ 2 * xj) * tm1 - xj ^ 2 * ((pLoQ m : ℝ) + (dLoQ m : ℝ) * (tm1 - tm))) > 717 / 1000000 := by
  intro xj xj1 tm tm1 muLo cstar
  have hint := regime3_grid_cert_int j m
  set a : ℝ := (39 : ℝ) + (j.val : ℝ)
  set mv : ℝ := (m.val : ℝ)
  set C : ℝ := (CxNum j : ℝ)
  set P : ℝ := (pLoTable m : ℝ)
  set D : ℝ := (dLoTable m : ℝ)
  have ha_pos' : a ≠ 0 := by dsimp [a]; positivity
  have h1R : (7978845 - 100000 * (a + 1)) ^ 2 * 289 * a * 16 -
      C * 500000000000000 * mv + a ^ 3 * (16 * P) * 5780000 >
      717 * 200000000 * 289 * a * 16 := by
    have h := (Int.cast_lt (R := ℝ)).mpr hint.1
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
      Nat.cast_add, Nat.cast_ofNat] at h
    exact h
  have h2R : (7978845 - 100000 * (a + 1)) ^ 2 * 289 * a * 16 -
      C * 500000000000000 * (mv + 1) + a ^ 3 * (16 * P + D) * 5780000 >
      717 * 200000000 * 289 * a * 16 := by
    have h := (Int.cast_lt (R := ℝ)).mpr hint.2
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
      Nat.cast_add, Nat.cast_ofNat] at h
    exact h
  have hxj_eq : xj = a / 100 := by dsimp [xj, a]; push_cast; rfl
  have hxj1_eq : xj1 = (a + 1) / 100 := by dsimp [xj1, a]; push_cast; ring
  have htm_eq : tm = mv / 16 := rfl
  have htm1_eq : tm1 = (mv + 1) / 16 := by dsimp [tm1, mv]; push_cast; rfl
  have hCx_eq : (CxQ j : ℝ) = C / 1000 := by dsimp [CxQ, C]; push_cast; rfl
  have hp_eq : (pLoQ m : ℝ) = P / 1000000 := by dsimp [pLoQ, P]; push_cast; rfl
  have hd_eq : (dLoQ m : ℝ) = D / 1000000 := by dsimp [dLoQ, D]; push_cast; rfl
  have hsp : (0 : ℝ) < 2 * 100000000000000 * 289 * a * 16 := by dsimp [a]; positivity
  -- Stepwise denominator clearing (no combined field_simp on huge numerals)
  have hsym1 : ∀ (a mv C P : ℝ), a ≠ 0 →
      (((7978845 / 10000000 : ℝ) - (a + 1) / 100) ^ 2 / 2 -
        ((C / 1000) / ((17 / 5 : ℝ) ^ 2 * (a / 100)) * (mv / 16) -
          (a / 100) ^ 2 * (P / 1000000 + (D / 1000000) * (mv / 16 - mv / 16))) - 717 / 1000000) *
        (2 * 100000000000000 * 289 * a * 16) =
      ((7978845 - 100000 * (a + 1)) ^ 2 * 289 * a * 16 -
        C * 500000000000000 * mv + a ^ 3 * (16 * P) * 5780000) -
      717 * 200000000 * 289 * a * 16 := fun a' mv' C' P' ha' => by
    have t1 : ((7978845 / 10000000 : ℝ) - (a' + 1) / 100) ^ 2 / 2 * (2 * 100000000000000 * 289 * a' * 16) =
        (7978845 - 100000 * (a' + 1)) ^ 2 * 289 * a' * 16 := by ring
    have t2 : (C' / 1000) / ((17 / 5 : ℝ) ^ 2 * (a' / 100)) * (mv' / 16) * (2 * 100000000000000 * 289 * a' * 16) =
        C' * 500000000000000 * mv' := by field_simp [ha']; ring
    have t3 : (a' / 100) ^ 2 * (P' / 1000000 + (D / 1000000) * (mv' / 16 - mv' / 16)) *
        (2 * 100000000000000 * 289 * a' * 16) = a' ^ 3 * (16 * P') * 5780000 := by ring
    have t4 : (717 / 1000000 : ℝ) * (2 * 100000000000000 * 289 * a' * 16) =
        717 * 200000000 * 289 * a' * 16 := by ring
    rw [sub_mul, sub_mul, sub_mul, t1, t2, t3, t4]
    ring
  have hsym2 : ∀ (a mv C P D : ℝ), a ≠ 0 →
      (((7978845 / 10000000 : ℝ) - (a + 1) / 100) ^ 2 / 2 -
        ((C / 1000) / ((17 / 5 : ℝ) ^ 2 * (a / 100)) * ((mv + 1) / 16) -
          (a / 100) ^ 2 * (P / 1000000 + (D / 1000000) * ((mv + 1) / 16 - mv / 16))) - 717 / 1000000) *
        (2 * 100000000000000 * 289 * a * 16) =
      ((7978845 - 100000 * (a + 1)) ^ 2 * 289 * a * 16 -
        C * 500000000000000 * (mv + 1) + a ^ 3 * (16 * P + D) * 5780000) -
      717 * 200000000 * 289 * a * 16 := fun a' mv' C' P' D' ha' => by
    have t1 : ((7978845 / 10000000 : ℝ) - (a' + 1) / 100) ^ 2 / 2 * (2 * 100000000000000 * 289 * a' * 16) =
        (7978845 - 100000 * (a' + 1)) ^ 2 * 289 * a' * 16 := by ring
    have t2 : (C' / 1000) / ((17 / 5 : ℝ) ^ 2 * (a' / 100)) * ((mv' + 1) / 16) * (2 * 100000000000000 * 289 * a' * 16) =
        C' * 500000000000000 * (mv' + 1) := by field_simp [ha']; ring
    have t3 : (a' / 100) ^ 2 * (P' / 1000000 + (D' / 1000000) * ((mv' + 1) / 16 - mv' / 16)) *
        (2 * 100000000000000 * 289 * a' * 16) = a' ^ 3 * (16 * P' + D') * 5780000 := by ring
    have t4 : (717 / 1000000 : ℝ) * (2 * 100000000000000 * 289 * a' * 16) =
        717 * 200000000 * 289 * a' * 16 := by ring
    rw [sub_mul, sub_mul, sub_mul, t1, t2, t3, t4]
    ring
  constructor
  · rw [gt_iff_lt, ← sub_pos, hxj_eq, hxj1_eq, htm_eq, hCx_eq, hp_eq, hd_eq]
    have hmul := hsym1 a mv C P ha_pos'
    have hpos_rhs : 0 < ((7978845 - 100000 * (a + 1)) ^ 2 * 289 * a * 16 -
        C * 500000000000000 * mv + a ^ 3 * (16 * P) * 5780000) -
        717 * 200000000 * 289 * a * 16 := sub_pos.mpr h1R
    dsimp [muLo, cstar]
    rw [← hmul] at hpos_rhs
    exact pos_of_mul_pos_left hpos_rhs hsp.le
  · rw [gt_iff_lt, ← sub_pos, hxj_eq, hxj1_eq, htm_eq, htm1_eq, hCx_eq, hp_eq, hd_eq]
    have hmul := hsym2 a mv C P D ha_pos'
    have hpos_rhs : 0 < ((7978845 - 100000 * (a + 1)) ^ 2 * 289 * a * 16 -
        C * 500000000000000 * (mv + 1) + a ^ 3 * (16 * P + D) * 5780000) -
        717 * 200000000 * 289 * a * 16 := sub_pos.mpr h2R
    dsimp [muLo, cstar]
    rw [← hmul] at hpos_rhs
    exact pos_of_mul_pos_left hpos_rhs hsp.le

/-- Tangent lower bound for `u ↦ u^{k+1}` on `[0, ∞)`: `t^{k+1} + (k+1) t^k (u - t) ≤ u^{k+1}`. -/
private lemma pow_ge_tangent (k : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    t ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * t ^ k * (u - t) ≤ u ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- `u^{k+2} - t^{k+2} - (k+2) t^{k+1} (u - t) = (u - t) * (u^{k+1} - t^{k+1}) + t * (u^{k+1} - t^{k+1} - (k+1) t^k (u - t))`
    have hprod : 0 ≤ (u - t) * (u ^ (k + 1) - t ^ (k + 1)) := by
      rcases le_or_gt t u with h | h
      · exact mul_nonneg (by linarith) (sub_nonneg.mpr (pow_le_pow_left₀ ht h _))
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (pow_le_pow_left₀ hu h.le _))
    have hstep := mul_le_mul_of_nonneg_left ih ht
    have hid : u ^ (k + 2) - (t ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * t ^ (k + 1) * (u - t)) =
        (u - t) * (u ^ (k + 1) - t ^ (k + 1)) +
        t * (u ^ (k + 1) - (t ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * t ^ k * (u - t))) := by
      push_cast; ring
    linarith

/-- Lower bound `psiEntropy θ ≥ (psiPartialQ N t : ℝ) + (psiPrimePartialQ N t : ℝ) * (θ - t)`
    for any `θ ∈ [0, 1]` and rational `t ∈ [0, 1]`. -/
lemma psiEntropy_ge_tangent (N : ℕ) {t : ℚ} (ht0 : (0 : ℚ) ≤ t) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (psiPartialQ N t : ℝ) + (psiPrimePartialQ N t : ℝ) * (θ - (t : ℝ)) ≤ psiEntropy θ := by
  have ht0R : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
  have hsumm : Summable (fun k : ℕ => θ ^ (k + 1) / (((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ))) := by
    have h1 : Summable (fun k : ℕ => (1 : ℝ) / (((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ))) :=
      Summable.of_nonneg_of_le (fun k => by positivity) (fun k => by
        have hsub : 2 * (k + 2) - 1 = 2 * (k + 1) + 1 := by omega
        rw [hsub]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith))
        (hasSum_inv_odd_sq.summable.comp_injective
          (show Function.Injective (fun k : ℕ => k + 1) from fun a b h => by dsimp only at h; omega))
    exact Summable.of_nonneg_of_le (fun k => div_nonneg (pow_nonneg hθ.1 _) (by positivity))
      (fun k => div_le_div_of_nonneg_right (pow_le_one₀ hθ.1 hθ.2) (by positivity)) h1
  have hpartial : ∑ k ∈ Finset.range N, θ ^ (k + 1) / (((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ)) ≤
      psiEntropy θ := by
    unfold psiEntropy
    exact Summable.sum_le_tsum (Finset.range N) (fun k _ => div_nonneg (pow_nonneg hθ.1 _) (by positivity)) hsumm
  refine le_trans ?_ hpartial
  unfold psiPartialQ psiPrimePartialQ
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hden : (0 : ℝ) < ((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ) := by
    have : 0 < 2 * (k + 2) - 1 := by omega
    positivity
  have hcast_den : (2 : ℝ) * ((k : ℝ) + 2) * ((2 * (k + 2) - 1 : ℕ) : ℝ) =
      ((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) - 1 : ℕ) : ℝ) := by push_cast; ring
  have hcast_num : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hEq : (t : ℝ) ^ (k + 1) / ((2 : ℝ) * ((k : ℝ) + 2) * ((2 * (k + 2) - 1 : ℕ) : ℝ)) +
      ((k : ℝ) + 1) * (t : ℝ) ^ k / ((2 : ℝ) * ((k : ℝ) + 2) * ((2 * (k + 2) - 1 : ℕ) : ℝ)) * (θ - (t : ℝ)) =
      ((t : ℝ) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (t : ℝ) ^ k * (θ - (t : ℝ))) /
        ((2 : ℝ) * ((k : ℝ) + 2) * ((2 * (k + 2) - 1 : ℕ) : ℝ)) := by
    rw [hcast_num]; ring
  rw [hEq, hcast_den]
  exact div_le_div_of_nonneg_right (pow_ge_tangent k ht0R hθ.1) hden.le

/-! ### 3. Unified Three-Regime Deficit Bound for `c ≥ 17 / 5` -/

set_option maxHeartbeats 800000 in
/-- Unified leading-order deficit bound for any balanced sign function `f` at `c ≥ 17 / 5`.
    Writing `s_i = tanh(c a_i)`, `r = (∑ s_i^2)^{1/2}`, `Q = ∑ s_i^4`, `H_0 = c^2 / π`:
    - If `r < (76 / 100) * c`, then `H_0 - ∑ log cosh(c a_i) ≥ 7.17e-4 * c^2`.
    - If `r ≥ (76 / 100) * c`, then `H_0 - ∑ log cosh(c a_i) ≥ (r - μ c)^2 / 2 + 0.011453 * Q`. -/
lemma gaussian_phase_deficit {c : ℝ} (hc : 17 / 5 ≤ c) {n : ℕ} (f : BoolCube n → ℝ) (hf : IsBalancedSign f) :
    let s : Fin n → ℝ := fun i => Real.tanh (c * deg1Coeff f i)
    let r : ℝ := Real.sqrt (∑ i : Fin n, s i ^ 2)
    let Q : ℝ := ∑ i : Fin n, s i ^ 4
    let H : ℝ := ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))
    let H0 : ℝ := c ^ 2 / Real.pi
    (r < (76 / 100 : ℝ) * c → (717 / 1000000 : ℝ) * c ^ 2 ≤ H0 - H) ∧
    ((76 / 100 : ℝ) * c ≤ r → (r - mu * c) ^ 2 / 2 + (0.01145 : ℝ) * Q ≤ H0 - H) := by
  intro s r Q H H0
  have hc_pos : 0 < c := by linarith
  have hs_lt1 : ∀ i : Fin n, |s i| < 1 := fun i => abs_tanh_lt_one _
  have hs_mem : ∀ i : Fin n, s i ∈ Set.Icc (-1 : ℝ) 1 := fun i =>
    ⟨(abs_lt.mp (hs_lt1 i)).1.le, (abs_lt.mp (hs_lt1 i)).2.le⟩
  have hH_le_D : H ≤ c * expect (fun x : BoolCube n => |∑ i : Fin n, s i * bitSign (x i)|) -
      ∑ i : Fin n, binEntI (s i) := by
    have hleg : H = c * expect (fun x : BoolCube n => f x * ∑ i : Fin n, s i * bitSign (x i)) -
        ∑ i : Fin n, binEntI (s i) := by
      have h1 : ∀ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) =
          s i * (c * deg1Coeff f i) - binEntI (s i) := fun i =>
        (legendre_log_cosh (c * deg1Coeff f i)).2.2.symm
      have hsum : H = ∑ i : Fin n, (s i * (c * deg1Coeff f i) - binEntI (s i)) :=
        Finset.sum_congr rfl fun i _ => h1 i
      rw [hsum, Finset.sum_sub_distrib]; congr 1
      have hexp : expect (fun x : BoolCube n => f x * ∑ i : Fin n, s i * bitSign (x i)) =
          ∑ i : Fin n, s i * deg1Coeff f i := by
        have hrew : (fun x : BoolCube n => f x * ∑ i : Fin n, s i * bitSign (x i)) =
            fun x => ∑ i : Fin n, s i * (f x * bitSign (x i)) := by
          ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew, expect_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [expect_mul_left]; congr 1
        unfold deg1Coeff fourierCoeff chi
        simp only [Finset.prod_singleton]
      rw [hexp, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hleg]; gcongr
    refine expect_mono fun x => ?_
    have hfx : |f x| = 1 := by rcases hf.1 x with h | h <;> simp [h]
    calc f x * ∑ i : Fin n, s i * bitSign (x i)
        ≤ |f x * ∑ i : Fin n, s i * bitSign (x i)| := le_abs_self _
      _ = |∑ i : Fin n, s i * bitSign (x i)| := by rw [abs_mul, hfx, one_mul]
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = ∑ i : Fin n, s i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmu_sq : mu ^ 2 = 2 / Real.pi := by unfold mu; exact Real.sq_sqrt (by positivity)
  have hH0_eq : H0 = (mu * c) ^ 2 / 2 := by
    dsimp [H0]; rw [mul_pow, hmu_sq]; ring
  constructor
  · -- Regimes 1 & 3 (`r < (76 / 100) * c`)
    intro hr_lt
    set x := r / c
    have hx_nn : 0 ≤ x := div_nonneg hr_nn hc_pos.le
    have hx_lt : x < 76 / 100 := (div_lt_iff₀ hc_pos).mpr hr_lt
    by_cases hx1 : x ≤ 39 / 100
    · -- Regime 1: `0 ≤ x ≤ 39 / 100`, Cauchy-Schwarz + `I(s_i) ≥ s_i^2 / 2`
      have hE_le : expect (fun y : BoolCube n => |∑ i : Fin n, s i * bitSign (y i)|) ≤ r := by
        have hcs := abs_expect_mul_le_lpNorm_two (fun _ : BoolCube n => (1 : ℝ))
          (fun y : BoolCube n => |∑ i : Fin n, s i * bitSign (y i)|)
        have h1 : lpNorm 2 (fun _ : BoolCube n => (1 : ℝ)) = 1 := by
          rw [lpNorm_two_eq_sqrt]; simp [expect_const]
        have h2 : lpNorm 2 (fun y : BoolCube n => |∑ i : Fin n, s i * bitSign (y i)|) = r := by
          rw [lpNorm_two_eq_sqrt]; dsimp [r]; congr 1; simp_rw [sq_abs]
          have hsq : ∀ y : BoolCube n, (∑ i, s i * bitSign (y i)) ^ 2 =
              ∑ i : Fin n, ∑ j : Fin n, (s i * s j) * (bitSign (y i) * bitSign (y j)) := fun y => by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hsq]; rw [expect_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [expect_sum]
          have hdiag : ∀ j : Fin n, expect (fun y : BoolCube n => (s i * s j) * (bitSign (y i) * bitSign (y j))) =
              if j = i then s i ^ 2 else 0 := fun j => by
            rw [expect_mul_left]
            by_cases hji : j = i
            · subst hji
              rw [show (fun y : BoolCube n => bitSign (y j) * bitSign (y j)) = fun _ => 1 from
                funext fun y => by rw [← sq]; exact bitSign_sq (y j), expect_const, if_pos rfl]; ring
            · rw [if_neg hji]
              have hchi : (fun y : BoolCube n => bitSign (y i) * bitSign (y j)) = chi ({i, j} : Finset (Fin n)) := by
                ext y; unfold chi; rw [Finset.prod_pair (Ne.symm hji)]
              rw [hchi, expect_chi, if_neg (by simp), mul_zero]
          simp_rw [hdiag]; simp
        rw [h1, h2, one_mul] at hcs
        have hnn : 0 ≤ expect (fun y : BoolCube n => |∑ i, s i * bitSign (y i)|) := expect_nonneg fun _ => abs_nonneg _
        simpa [abs_of_nonneg hnn] using hcs
      have hI_ge : r ^ 2 / 2 ≤ ∑ i : Fin n, binEntI (s i) := by
        rw [hr2, Finset.sum_div]; exact Finset.sum_le_sum fun i _ => binEntI_ge_half_sq (hs_mem i)
      have hr_eq : r = c * x := by dsimp [x]; field_simp [hc_pos.ne']
      have hD_le : H ≤ c ^ 2 * (x - x ^ 2 / 2) := by
        have h1 := mul_le_mul_of_nonneg_left hE_le hc_pos.le
        rw [hr_eq] at h1 hI_ge; nlinarith
      have hquad : x - x ^ 2 / 2 ≤ 39 / 100 - (39 / 100 : ℝ) ^ 2 / 2 := by nlinarith
      have hpi_hi := pi_lt_hi
      have hinv_pi : (1 / 3.14159266 : ℝ) < 1 / Real.pi :=
        div_lt_div_of_pos_left one_pos Real.pi_pos hpi_hi
      have hgap : (717 / 1000000 : ℝ) < 1 / Real.pi - (39 / 100 - (39 / 100 : ℝ) ^ 2 / 2) := by
        have : (717 / 1000000 : ℝ) < 1 / 3.14159266 - (39 / 100 - (39 / 100 : ℝ) ^ 2 / 2) := by norm_num
        linarith
      have hH0_div : H0 = c ^ 2 * (1 / Real.pi) := by dsimp [H0]; ring
      nlinarith [sq_pos_of_pos hc_pos]
    · -- Regime 3: `39 / 100 < x < 76 / 100`
      push Not at hx1
      have hr_pos : 0 < r := by
        have : 0 < x := by linarith
        exact (div_pos_iff_of_pos_right hc_pos).mp this
      have hr2_pos : 0 < ∑ i : Fin n, s i ^ 2 := by rw [← hr2]; exact sq_pos_of_pos hr_pos
      -- Locate cell `j : Fin 37` with `xj ≤ x ≤ xj1`
      let j_nat : ℕ := min 36 (Nat.floor (100 * x) - 39)
      have hj_lt : j_nat < 37 := Nat.lt_succ_of_le (min_le_left _ _)
      let j : Fin 37 := ⟨j_nat, hj_lt⟩
      have hfl_ge : 39 ≤ Nat.floor (100 * x) := Nat.le_floor (by norm_num; linarith)
      have hfl_lt : Nat.floor (100 * x) < 76 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
      have hj_eq : j.val = Nat.floor (100 * x) - 39 := min_eq_right (by omega)
      set xj : ℝ := ((39 + j.val : ℕ) : ℝ) / 100
      set xj1 : ℝ := ((40 + j.val : ℕ) : ℝ) / 100
      have hxj_le : xj ≤ x := by
        have h1 : (39 + j.val : ℕ) = Nat.floor (100 * x) := by omega
        have h2 : ((Nat.floor (100 * x) : ℕ) : ℝ) ≤ 100 * x := Nat.floor_le (by linarith)
        dsimp [xj]; rw [h1]; linarith
      have hx_le_xj1 : x ≤ xj1 := by
        have h1 : (40 + j.val : ℕ) = Nat.floor (100 * x) + 1 := by omega
        have h2 : 100 * x < ((Nat.floor (100 * x) : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (100 * x)
        dsimp [xj1]; rw [h1]; push_cast; linarith
      have hxj_pos : 0 < xj := by
        have : (39 : ℝ) / 100 ≤ xj := by dsimp [xj]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j.val]
        linarith
      -- Unit vector `b_i = s_i / r`, `Q_b = Q / r^4 = θ / r^2`
      let b : Fin n → ℝ := fun i => s i / r
      have hb_unit : ∑ i : Fin n, b i ^ 2 = 1 := by
        dsimp [b]; simp_rw [div_pow, ← Finset.sum_div, ← hr2, div_self (sq_pos_of_pos hr_pos).ne']
      have hb_le_inv_r : ∀ i : Fin n, |b i| ≤ 1 / r := fun i => by
        dsimp [b]; rw [abs_div, abs_of_pos hr_pos]
        exact div_le_div_of_nonneg_right (hs_lt1 i).le hr_pos.le
      have hrad_Cx : expect (fun y : BoolCube n => |∑ i : Fin n, b i * bitSign (y i)|) ≤
          mu + (CxQ j : ℝ) * ∑ i : Fin n, b i ^ 4 := by
        have h1_le : 1 / r ≤ 1 / ((17 / 5 : ℝ) * xj) :=
          div_le_div_of_nonneg_left one_pos.le (by positivity) (by
            have hr_eq : r = c * x := by dsimp [x]; field_simp [hc_pos.ne']
            rw [hr_eq]; nlinarith)
        unfold CxQ CxNum
        split_ifs with h11 h19 h27
        · push_cast; convert thm_rademacher_global b hb_unit using 2; norm_num
        · have hxj_ge : (50 / 100 : ℝ) ≤ xj := by
            have : (50 : ℕ) ≤ 39 + j.val := by omega
            have hcast : (50 : ℝ) ≤ ((39 + j.val : ℕ) : ℝ) := by exact_mod_cast this
            dsimp [xj]; linarith
          have hb_le : ∀ i, |b i| ≤ 10 / 17 := fun i => le_trans (hb_le_inv_r i) (le_trans h1_le (by
            rw [div_le_iff₀ (by positivity)]; nlinarith))
          have had := thm_rademacher_adaptive b hb_unit (b0 := 10 / 17) (by norm_num) (by norm_num) hb_le
          have hCF := CF_10_17_lt
          have hQ4_nn : 0 ≤ ∑ i : Fin n, b i ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
          push_cast; nlinarith
        · have hxj_ge : (58 / 100 : ℝ) ≤ xj := by
            have : (58 : ℕ) ≤ 39 + j.val := by omega
            have hcast : (58 : ℝ) ≤ ((39 + j.val : ℕ) : ℝ) := by exact_mod_cast this
            dsimp [xj]; linarith
          have hb_le : ∀ i, |b i| ≤ 250 / 493 := fun i => le_trans (hb_le_inv_r i) (le_trans h1_le (by
            rw [div_le_iff₀ (by positivity)]; nlinarith))
          have had := thm_rademacher_adaptive b hb_unit (b0 := 250 / 493) (by norm_num) (by norm_num) hb_le
          have hCF := CF_250_493_lt
          have hQ4_nn : 0 ≤ ∑ i : Fin n, b i ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
          push_cast; nlinarith
        · have hxj_ge : (66 / 100 : ℝ) ≤ xj := by
            have : (66 : ℕ) ≤ 39 + j.val := by omega
            have hcast : (66 : ℝ) ≤ ((39 + j.val : ℕ) : ℝ) := by exact_mod_cast this
            dsimp [xj]; linarith
          have hb_le : ∀ i, |b i| ≤ 250 / 561 := fun i => le_trans (hb_le_inv_r i) (le_trans h1_le (by
            rw [div_le_iff₀ (by positivity)]; nlinarith))
          have had := thm_rademacher_adaptive b hb_unit (b0 := 250 / 561) (by norm_num) (by norm_num) hb_le
          have hCF := CF_250_561_lt
          have hQ4_nn : 0 ≤ ∑ i : Fin n, b i ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
          have hmul := mul_le_mul_of_nonneg_right hCF.le hQ4_nn
          push_cast; linarith only [had, hmul]
      -- Apply Lemma 1 (`lem_jensen_entropy`)
      have hjen := lem_jensen_entropy s hs_mem hr2_pos
      set θ := Q / (∑ i : Fin n, s i ^ 2)
      have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hjen.1.1.le, hjen.1.2⟩
      have hI_ge : r ^ 2 * (1 / 2 + psiEntropy θ) ≤ ∑ i : Fin n, binEntI (s i) := by
        rw [hr2, ← hjen.2.1]; exact hjen.2.2.1
      -- Scale `hrad_Cx` by `r`
      have hE_s : expect (fun y : BoolCube n => |∑ i : Fin n, s i * bitSign (y i)|) ≤
          r * mu + (CxQ j : ℝ) * θ / r := by
        have hsc : expect (fun y : BoolCube n => |∑ i : Fin n, s i * bitSign (y i)|) =
            r * expect (fun y : BoolCube n => |∑ i : Fin n, b i * bitSign (y i)|) := by
          rw [← expect_mul_left]; congr 1; ext y
          rw [← abs_of_pos hr_pos, ← abs_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ => by dsimp [b]; field_simp [hr_pos.ne']
        have hQb : ∑ i : Fin n, b i ^ 4 = θ / r ^ 2 := by
          dsimp [b, θ, Q]; simp_rw [div_pow, ← Finset.sum_div, ← hr2]
          field_simp [hr_pos.ne']
        rw [hsc]
        rw [hQb] at hrad_Cx
        have hmul := mul_le_mul_of_nonneg_left hrad_Cx hr_pos.le
        have hEq : r * (mu + (CxQ j : ℝ) * (θ / r ^ 2)) = r * mu + (CxQ j : ℝ) * θ / r := by
          field_simp [hr_pos.ne']
        linarith only [hmul, hEq]
      -- Locate `m : Fin 16` with `tm ≤ θ ≤ tm1`
      let m_nat : ℕ := min 15 (Nat.floor (16 * θ))
      let m : Fin 16 := ⟨m_nat, Nat.lt_succ_of_le (min_le_left _ _)⟩
      set tm : ℝ := (m.val : ℝ) / 16
      set tm1 : ℝ := ((m.val + 1 : ℕ) : ℝ) / 16
      have htm_le : tm ≤ θ := by
        by_cases h15 : Nat.floor (16 * θ) ≤ 15
        · have hm_eq : m.val = Nat.floor (16 * θ) := min_eq_right h15
          have hfl : ((Nat.floor (16 * θ) : ℕ) : ℝ) ≤ 16 * θ := Nat.floor_le (by linarith [hθ_mem.1])
          dsimp [tm]; rw [hm_eq]; linarith
        · have hm_eq : m.val = 15 := min_eq_left (by omega)
          have h16 : (16 : ℝ) ≤ 16 * θ := by
            have : (16 : ℕ) ≤ Nat.floor (16 * θ) := by omega
            have hcast : (16 : ℝ) ≤ ((Nat.floor (16 * θ) : ℕ) : ℝ) := by exact_mod_cast this
            linarith [Nat.floor_le (by linarith [hθ_mem.1] : 0 ≤ 16 * θ)]
          dsimp [tm]; rw [hm_eq]; linarith
      have hθ_le_tm1 : θ ≤ tm1 := by
        by_cases h15 : Nat.floor (16 * θ) ≤ 15
        · have hm_eq : m.val = Nat.floor (16 * θ) := min_eq_right h15
          have hfl : 16 * θ < ((Nat.floor (16 * θ) : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (16 * θ)
          dsimp [tm1]; rw [hm_eq]; push_cast; linarith
        · have hm_eq : m.val = 15 := min_eq_left (by omega)
          dsimp [tm1]; rw [hm_eq]; norm_num; exact hθ_mem.2
      -- Lower bound `psiEntropy θ ≥ pLoQ m + dLoQ m * (θ - tm) ≥ 0`
      have htab := table_le_psiPartial m
      have hpsi_ge : (pLoQ m : ℝ) + (dLoQ m : ℝ) * (θ - tm) ≤ psiEntropy θ := by
        have ht := psiEntropy_ge_tangent 12 (t := (m.val : ℚ) / 16) (by positivity) hθ_mem
        have hp_le : (pLoQ m : ℝ) ≤ (psiPartialQ 12 ((m.val : ℚ) / 16) : ℝ) := by exact_mod_cast htab.1
        have hd_le : (dLoQ m : ℝ) ≤ (psiPrimePartialQ 12 ((m.val : ℚ) / 16) : ℝ) := by exact_mod_cast htab.2
        have hdiff_nn : 0 ≤ θ - tm := by linarith
        have hmul_le := mul_le_mul_of_nonneg_right hd_le hdiff_nn
        have htm_cast : (((m.val : ℚ) / 16 : ℚ) : ℝ) = tm := by dsimp [tm]; push_cast; rfl
        rw [htm_cast] at ht; linarith
      have htan_nn : 0 ≤ (pLoQ m : ℝ) + (dLoQ m : ℝ) * (θ - tm) := by
        have hp_nn : (0 : ℝ) ≤ (pLoQ m : ℝ) := by unfold pLoQ; positivity
        have hd_nn : (0 : ℝ) ≤ (dLoQ m : ℝ) := by unfold dLoQ; positivity
        nlinarith
      -- Bound `(H0 - H) / c^2 ≥ (mu - x)^2 / 2 - (CxQ j / (c^2 x) * θ - x^2 * psiEntropy θ)`
      have hCx_nn : (0 : ℝ) ≤ (CxQ j : ℝ) := by unfold CxQ CxNum; split_ifs <;> norm_num
      have hterm1 : (CxQ j : ℝ) / (c ^ 2 * x) * θ ≤ (CxQ j : ℝ) / ((17 / 5 : ℝ) ^ 2 * xj) * θ := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hCx_nn (by positivity) ?_) hθ_mem.1
        exact mul_le_mul (by nlinarith) hxj_le hxj_pos.le (sq_nonneg c)
      have hterm2 : xj ^ 2 * ((pLoQ m : ℝ) + (dLoQ m : ℝ) * (θ - tm)) ≤ x ^ 2 * psiEntropy θ :=
        mul_le_mul (pow_le_pow_left₀ hxj_pos.le hxj_le 2) hpsi_ge htan_nn (sq_nonneg x)
      -- Affine function of `θ ∈ [tm, tm1]` attains max at an endpoint `tm` or `tm1`
      have hgrid := regime3_grid_cert j m
      have haff_le : ∀ (A B : ℝ), A * θ + B ≤ max (A * tm + B) (A * tm1 + B) := fun A B => by
        rcases le_or_gt 0 A with hA | hA
        · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hθ_le_tm1 hA) le_rfl) (le_max_right _ _)
        · exact le_trans (add_le_add (mul_le_mul_of_nonpos_left htm_le hA.le) le_rfl) (le_max_left _ _)
      have hA_bound : (CxQ j : ℝ) / ((17 / 5 : ℝ) ^ 2 * xj) * θ -
          xj ^ 2 * ((pLoQ m : ℝ) + (dLoQ m : ℝ) * (θ - tm)) <
          ((7978845 / 10000000 : ℝ) - xj1) ^ 2 / 2 - 717 / 1000000 := by
        have hrew : ∀ u : ℝ, (CxQ j : ℝ) / ((17 / 5 : ℝ) ^ 2 * xj) * u -
            xj ^ 2 * ((pLoQ m : ℝ) + (dLoQ m : ℝ) * (u - tm)) =
            ((CxQ j : ℝ) / ((17 / 5 : ℝ) ^ 2 * xj) - xj ^ 2 * (dLoQ m : ℝ)) * u +
            (xj ^ 2 * (dLoQ m : ℝ) * tm - xj ^ 2 * (pLoQ m : ℝ)) := fun u => by ring
        rw [hrew θ]
        refine lt_of_le_of_lt (haff_le _ _) (max_lt ?_ ?_)
        · rw [← hrew tm]; have hg1 := hgrid.1; dsimp only [xj, xj1, tm] at hg1 ⊢; linarith only [hg1]
        · rw [← hrew tm1]; have hg2 := hgrid.2; dsimp only [xj, xj1, tm, tm1] at hg2 ⊢; linarith only [hg2]
      -- Compare `(mu - x)^2 / 2 ≥ (7978845/10000000 - xj1)^2 / 2`
      have hxj1_le_76 : xj1 ≤ 76 / 100 := by
        have : 40 + j.val ≤ 76 := by omega
        have hcast : ((40 + j.val : ℕ) : ℝ) ≤ 76 := by exact_mod_cast this
        dsimp [xj1]; linarith
      have hmu_lo := mu_gt_lo
      have hsq_ge : ((7978845 / 10000000 : ℝ) - xj1) ^ 2 / 2 ≤ (mu - x) ^ 2 / 2 := by
        have h1 : 0 ≤ (7978845 / 10000000 : ℝ) - xj1 := by linarith
        have h2 : (7978845 / 10000000 : ℝ) - xj1 ≤ mu - x := by linarith
        nlinarith
      -- Assemble `H0 - H ≥ 717/1000000 * c^2`
      have hr_eq : r = c * x := by dsimp [x]; field_simp [hc_pos.ne']
      have hH0_sub : H0 - H ≥ c ^ 2 * ((mu - x) ^ 2 / 2 - ((CxQ j : ℝ) / (c ^ 2 * x) * θ - x ^ 2 * psiEntropy θ)) := by
        have h1 := mul_le_mul_of_nonneg_left hE_s hc_pos.le
        have h2 : c * ((CxQ j : ℝ) * θ / r) = c ^ 2 * ((CxQ j : ℝ) / (c ^ 2 * x) * θ) := by
          rw [hr_eq]; field_simp [hc_pos.ne', (by linarith : (0 : ℝ) < x).ne']
        have h3 : r ^ 2 * (1 / 2 + psiEntropy θ) = c ^ 2 * (x ^ 2 / 2 + x ^ 2 * psiEntropy θ) := by
          rw [hr_eq]; ring
        have h4 : c * (r * mu) = c ^ 2 * (mu * x) := by rw [hr_eq]; ring
        have h5 : H0 - c ^ 2 * (mu * x) + c ^ 2 * (x ^ 2 / 2) = c ^ 2 * ((mu - x) ^ 2 / 2) := by
          rw [hH0_eq]; ring
        linarith only [hH_le_D, hI_ge, h1, h2, h3, h4, h5]
      have hbr : (717 / 1000000 : ℝ) ≤ (mu - x) ^ 2 / 2 - ((CxQ j : ℝ) / (c ^ 2 * x) * θ - x ^ 2 * psiEntropy θ) := by
        linarith only [hterm1, hterm2, hA_bound, hsq_ge]
      have hmul := mul_le_mul_of_nonneg_left hbr (sq_nonneg c)
      linarith only [hH0_sub, hmul]
  · -- Regime 2 (`r ≥ (76 / 100) * c`)
    intro hr_ge
    have hr_pos : 0 < r := by linarith
    have hr2_pos : 0 < ∑ i : Fin n, s i ^ 2 := by rw [← hr2]; exact sq_pos_of_pos hr_pos
    let b : Fin n → ℝ := fun i => s i / r
    have hb_unit : ∑ i : Fin n, b i ^ 2 = 1 := by
      dsimp [b]; simp_rw [div_pow, ← Finset.sum_div, ← hr2, div_self (sq_pos_of_pos hr_pos).ne']
    have hb_le : ∀ i : Fin n, |b i| ≤ 125 / 323 := fun i => by
      dsimp [b]; rw [abs_div, abs_of_pos hr_pos]
      have h1 : |s i| / r ≤ 1 / r := div_le_div_of_nonneg_right (hs_lt1 i).le hr_pos.le
      refine le_trans h1 ?_
      rw [div_le_iff₀ hr_pos]
      nlinarith
    have had := thm_rademacher_adaptive b hb_unit (b0 := 125 / 323) (by norm_num) (by norm_num) hb_le
    have hE_s : expect (fun y : BoolCube n => |∑ i : Fin n, s i * bitSign (y i)|) ≤
        r * mu + CF (125 / 323) * Q / r ^ 3 := by
      have hsc : expect (fun y : BoolCube n => |∑ i : Fin n, s i * bitSign (y i)|) =
          r * expect (fun y : BoolCube n => |∑ i : Fin n, b i * bitSign (y i)|) := by
        rw [← expect_mul_left]; congr 1; ext y
        rw [← abs_of_pos hr_pos, ← abs_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => by dsimp [b]; field_simp [hr_pos.ne']
      have hQb : ∑ i : Fin n, b i ^ 4 = Q / r ^ 4 := by
        dsimp [b, Q]; simp_rw [div_pow, ← Finset.sum_div]
      rw [hQb] at had
      have hmul := mul_le_mul_of_nonneg_left had hr_pos.le
      have : r * (mu + CF (125 / 323) * (Q / r ^ 4)) = r * mu + CF (125 / 323) * Q / r ^ 3 := by
        field_simp [hr_pos.ne']
      rw [hsc]; linarith
    have hI_ge : r ^ 2 / 2 + Q / 12 ≤ ∑ i : Fin n, binEntI (s i) := by
      rw [hr2, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => binEntI_ge_quad_quartic (hs_mem i)
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
    have hCF_pos : 0 ≤ CF (125 / 323) := by
      unfold CF; have := Kpi_pos; have := mu_gt_lo; positivity
    have hr3_ge : ((76 / 100 : ℝ) * c) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hr_ge 3
    have hcoeff_le : c * (CF (125 / 323) / r ^ 3) ≤
        CF (125 / 323) / ((76 / 100 : ℝ) ^ 3 * (17 / 5 : ℝ) ^ 2) := by
      calc c * (CF (125 / 323) / r ^ 3)
          ≤ c * (CF (125 / 323) / ((76 / 100 : ℝ) * c) ^ 3) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hCF_pos (by positivity) hr3_ge) hc_pos.le
        _ = CF (125 / 323) / ((76 / 100 : ℝ) ^ 3 * c ^ 2) := by field_simp [hc_pos.ne']
        _ ≤ CF (125 / 323) / ((76 / 100 : ℝ) ^ 3 * (17 / 5 : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left hCF_pos (by positivity) (by nlinarith)
    have hkap := kappa_cstar_gt
    have h1 := mul_le_mul_of_nonneg_left hE_s hc_pos.le
    have h2 : c * (CF (125 / 323) * Q / r ^ 3) = (c * (CF (125 / 323) / r ^ 3)) * Q := by ring
    have h3 : (c * (CF (125 / 323) / r ^ 3)) * Q ≤ (1 / 12 - 0.01145) * Q :=
      mul_le_mul_of_nonneg_right (by linarith) hQ_nn
    have h4 : H0 - c * (r * mu) + r ^ 2 / 2 = (r - mu * c) ^ 2 / 2 := by rw [hH0_eq]; ring
    linarith

/-! ### 4. Second-Order Term `J = E[L^2 cosh L]` and Perturbation Bound -/

set_option maxHeartbeats 400000 in
/-- Exact formula for `E[(∑ u_i X_i)^2 cosh(∑ u_i X_i)]`:
    `E[L^2 cosh L] = (∏ cosh u_i) * (∑ u_i^2 / cosh^2 u_i + (∑ u_i tanh u_i)^2)`. -/
lemma expect_sq_cosh_linear : ∀ (n : ℕ) (u : Fin n → ℝ),
    expect (fun x : BoolCube n => (∑ i : Fin n, u i * bitSign (x i)) ^ 2 *
      Real.cosh (∑ i : Fin n, u i * bitSign (x i))) =
    (∏ i : Fin n, Real.cosh (u i)) *
      ((∑ i : Fin n, u i ^ 2 / Real.cosh (u i) ^ 2) + (∑ i : Fin n, u i * Real.tanh (u i)) ^ 2) := by
  intro n u
  -- `E[L^2 cosh L] = E[L^2 exp L]` by symmetry `x ↦ !x`, and `P(t) = E[exp(t L)] = ∏ cosh(t u_i)`
  have hsym : expect (fun x : BoolCube n => (∑ i : Fin n, u i * bitSign (x i)) ^ 2 *
      Real.cosh (∑ i : Fin n, u i * bitSign (x i))) =
      expect (fun x : BoolCube n => (∑ i : Fin n, u i * bitSign (x i)) ^ 2 *
        Real.exp (∑ i : Fin n, u i * bitSign (x i))) := by
    let eneg : BoolCube n ≃ BoolCube n :=
      { toFun := fun x i => !x i
        invFun := fun x i => !x i
        left_inv := fun x => by ext i; simp
        right_inv := fun x => by ext i; simp }
    have hneg_sum : ∀ x : BoolCube n, ∑ i : Fin n, u i * bitSign (!x i) = -(∑ i : Fin n, u i * bitSign (x i)) := fun x => by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> simp [bitSign]
    have hneg_eq : expect (fun x : BoolCube n => (∑ i : Fin n, u i * bitSign (x i)) ^ 2 *
        Real.exp (-(∑ i : Fin n, u i * bitSign (x i)))) =
        expect (fun x : BoolCube n => (∑ i : Fin n, u i * bitSign (x i)) ^ 2 *
          Real.exp (∑ i : Fin n, u i * bitSign (x i))) := by
      unfold expect; congr 1
      rw [← Equiv.sum_comp eneg]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [eneg]; rw [hneg_sum x, neg_sq, neg_neg]
    have hcosh : (fun x : BoolCube n => (∑ i : Fin n, u i * bitSign (x i)) ^ 2 *
        Real.cosh (∑ i : Fin n, u i * bitSign (x i))) =
        fun x => (1 / 2 : ℝ) * ((∑ i : Fin n, u i * bitSign (x i)) ^ 2 * Real.exp (∑ i : Fin n, u i * bitSign (x i)) +
          (∑ i : Fin n, u i * bitSign (x i)) ^ 2 * Real.exp (-(∑ i : Fin n, u i * bitSign (x i)))) := by
      ext x; rw [Real.cosh_eq]; ring
    rw [hcosh, expect_mul_left, expect_add, hneg_eq]; ring
  rw [hsym]
  -- Expand `L^2 * exp(L) = ∑ i, ∑ j, u_i u_j X_i X_j ∏_k exp(u_k X_k)` and use `expect_prod_indep`
  have hexpand : (fun x : BoolCube n => (∑ i : Fin n, u i * bitSign (x i)) ^ 2 *
      Real.exp (∑ i : Fin n, u i * bitSign (x i))) =
      fun x => ∑ i : Fin n, ∑ j : Fin n, u i * u j *
        (∏ k : Fin n, (if k = i then bitSign (x k) else 1) *
          (if k = j then bitSign (x k) else 1) * Real.exp (u k * bitSign (x k))) := by
    ext x
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.exp_sum, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ i (fun k => bitSign (x k)),
      Finset.prod_ite_eq' Finset.univ j (fun k => bitSign (x k))]
    simp only [Finset.mem_univ, ↓reduceIte]; ring
  rw [hexpand, expect_sum]
  have hpair : ∀ i j : Fin n,
      expect (fun x : BoolCube n => u i * u j *
        ∏ k : Fin n, (if k = i then bitSign (x k) else 1) *
          (if k = j then bitSign (x k) else 1) * Real.exp (u k * bitSign (x k))) =
      (∏ k : Fin n, Real.cosh (u k)) *
        (if i = j then u i ^ 2 else u i * Real.tanh (u i) * (u j * Real.tanh (u j))) := fun i j => by
    rw [expect_mul_left, expect_prod_indep (fun k b =>
      (if k = i then bitSign b else 1) * (if k = j then bitSign b else 1) * Real.exp (u k * bitSign b))]
    have hfactor : ∀ k : Fin n,
        ((if k = i then bitSign true else 1) * (if k = j then bitSign true else 1) * Real.exp (u k * bitSign true) +
         (if k = i then bitSign false else 1) * (if k = j then bitSign false else 1) * Real.exp (u k * bitSign false)) / 2 =
        Real.cosh (u k) * (if i = j then 1 else if k = i ∨ k = j then Real.tanh (u k) else 1) := fun k => by
      simp only [bitSign]
      by_cases hij : i = j
      · subst hij
        by_cases hki : k = i
        · subst hki; simp [Real.cosh_eq]
        · simp [hki, Real.cosh_eq]
      · simp only [hij, ↓reduceIte]
        by_cases hki : k = i
        · subst hki
          have hkj : k ≠ j := hij
          simp [hkj, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos _).ne', Real.sinh_eq]
          ring
        · by_cases hkj : k = j
          · subst hkj
            simp [hki, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos _).ne', Real.sinh_eq]
            ring
          · simp [hki, hkj, Real.cosh_eq]
    simp_rw [hfactor, Finset.prod_mul_distrib]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Finset.prod_const_one, mul_one]; ring
    · simp only [hij, ↓reduceIte]
      have hprod_ij : (∏ k : Fin n, if k = i ∨ k = j then Real.tanh (u k) else 1) =
          Real.tanh (u i) * Real.tanh (u j) := by
        rw [← Finset.prod_filter]
        have hfilt : Finset.univ.filter (fun k : Fin n => k = i ∨ k = j) = {i, j} := by
          ext k; simp
        rw [hfilt, Finset.prod_pair hij]
      rw [hprod_ij]; ring
  simp_rw [expect_sum, hpair, ← Finset.mul_sum]
  congr 1
  -- `∑_i ∑_j (if i = j then u_i^2 else (u_i tanh u_i)(u_j tanh u_j)) = ∑ u_i^2 / cosh^2 u_i + (∑ u_i tanh u_i)^2`
  have hdiag : ∀ i : Fin n, ∑ j : Fin n,
      (if i = j then u i ^ 2 else u i * Real.tanh (u i) * (u j * Real.tanh (u j))) =
      u i ^ 2 / Real.cosh (u i) ^ 2 + (u i * Real.tanh (u i)) * (∑ j : Fin n, u j * Real.tanh (u j)) := fun i => by
    have hsplit : ∀ j : Fin n,
        (if i = j then u i ^ 2 else u i * Real.tanh (u i) * (u j * Real.tanh (u j))) =
        (if i = j then u i ^ 2 / Real.cosh (u i) ^ 2 else 0) +
        u i * Real.tanh (u i) * (u j * Real.tanh (u j)) := fun j => by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        rw [Real.tanh_eq_sinh_div_cosh]
        have hcs := Real.cosh_sq_sub_sinh_sq (u i)
        field_simp [(Real.cosh_pos (u i)).ne']; nlinarith
      · simp [hij]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hdiag, Finset.sum_add_distrib, ← Finset.sum_mul, sq]

/-- Elementary inequalities for `u ∈ ℝ`:
    `0 ≤ u^2 / 2 - log cosh u ≤ u^4 / 12`, `0 ≤ u^2 - u tanh u ≤ u^4 / 3`,
    `0 ≤ u^2 (1 - cosh(u)^{-2}) ≤ u^4`. -/
private lemma hyp_quartic_bounds (u : ℝ) :
    (0 ≤ u ^ 2 / 2 - Real.log (Real.cosh u) ∧ u ^ 2 / 2 - Real.log (Real.cosh u) ≤ u ^ 4 / 12) ∧
    (0 ≤ u ^ 2 - u * Real.tanh u ∧ u ^ 2 - u * Real.tanh u ≤ u ^ 4 / 3) ∧
    (0 ≤ u ^ 2 * (1 - 1 / Real.cosh u ^ 2) ∧ u ^ 2 * (1 - 1 / Real.cosh u ^ 2) ≤ u ^ 4) := by
  -- First prove `|tanh u| ≤ |u|` and `0 ≤ u^2 (1 - sech^2 u) ≤ u^4`
  have hcosh_ge1 : 1 ≤ Real.cosh u := by
    have := Real.cosh_sq_sub_sinh_sq u; nlinarith [sq_nonneg (Real.sinh u), Real.cosh_pos u]
  have htanh_le_abs : ∀ t : ℝ, 0 ≤ t → Real.tanh t ≤ t := fun t ht => by
    have hd : ∀ s : ℝ, HasDerivAt (fun x => x - Real.tanh x) (1 - 1 / Real.cosh s ^ 2) s := fun s => by
      have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
      have heq : Real.sinh / Real.cosh = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
      rw [heq] at h
      have hth : HasDerivAt Real.tanh (1 / Real.cosh s ^ 2) s := by
        convert h using 1; field_simp [(Real.cosh_pos s).ne']; nlinarith [Real.cosh_sq_sub_sinh_sq s]
      exact (hasDerivAt_id' s).fun_sub hth
    have hmono : MonotoneOn (fun x => x - Real.tanh x) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s _ => by
          rw [(hd s).deriv, sub_nonneg, div_le_one (sq_pos_of_pos (Real.cosh_pos s))]
          have : 1 ≤ Real.cosh s := by nlinarith [Real.cosh_sq_sub_sinh_sq s, sq_nonneg (Real.sinh s), Real.cosh_pos s]
          nlinarith)
    have h0 : 0 - Real.tanh 0 ≤ t - Real.tanh t :=
      hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    rw [Real.tanh_zero, sub_zero] at h0; linarith
  have h1_sub_sech : 0 ≤ 1 - 1 / Real.cosh u ^ 2 ∧ 1 - 1 / Real.cosh u ^ 2 ≤ u ^ 2 := by
    have h1 : 1 - 1 / Real.cosh u ^ 2 = Real.tanh u ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos u).ne']; linarith [Real.cosh_sq_sub_sinh_sq u]
    rw [h1]
    refine ⟨sq_nonneg _, ?_⟩
    have habs : |Real.tanh u| ≤ |u| := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr h) (Real.cosh_pos _).le),
          abs_of_nonneg h]; exact htanh_le_abs u h
      · rw [abs_of_neg h]
        have hneg : Real.tanh u = -Real.tanh (-u) := by rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]; ring
        rw [hneg, abs_neg, abs_of_nonneg (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le)]
        exact htanh_le_abs (-u) (by linarith)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs, sq_abs] at hsq
  have hpart3 : 0 ≤ u ^ 2 * (1 - 1 / Real.cosh u ^ 2) ∧ u ^ 2 * (1 - 1 / Real.cosh u ^ 2) ≤ u ^ 4 :=
    ⟨mul_nonneg (sq_nonneg u) h1_sub_sech.1, by nlinarith [sq_nonneg u, h1_sub_sech.2]⟩
  -- Part 2: `0 ≤ t - tanh t ≤ t^3 / 3` for `t ≥ 0` (derivative is `1 - sech^2 t = tanh^2 t ∈ [0, t^2]`)
  have ht_sub_tanh : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.tanh t ∧ t - Real.tanh t ≤ t ^ 3 / 3 := fun t ht => by
    have hd : ∀ s : ℝ, HasDerivAt (fun x => x - Real.tanh x) (Real.tanh s ^ 2) s := fun s => by
      have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
      have heq : Real.sinh / Real.cosh = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
      rw [heq] at h
      convert (hasDerivAt_id' s).fun_sub h using 1
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos s).ne']; linarith [Real.cosh_sq_sub_sinh_sq s]
    have h2 : MonotoneOn (fun x => x ^ 3 / 3 - (x - Real.tanh x)) (Set.Icc 0 t) := by
      have hd2 : ∀ s : ℝ, HasDerivAt (fun x => x ^ 3 / 3 - (x - Real.tanh x)) (s ^ 2 - Real.tanh s ^ 2) s := fun s => by
        have hp : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
          convert (hasDerivAt_pow 3 s).div_const 3 using 1; ring
        exact hp.fun_sub (hd s)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s _ => (hd2 s).continuousAt.continuousWithinAt)
        (fun s _ => (hd2 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hd2 s).deriv]
          have hs0 : 0 ≤ s := (interior_subset hs).1
          have hth_nn : 0 ≤ Real.tanh s := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr hs0) (Real.cosh_pos _).le
          have hle := htanh_le_abs s hs0
          nlinarith)
    have h0 := h2 (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simp at h0
    exact ⟨by linarith [htanh_le_abs t ht], by linarith⟩
  have hpart2 : 0 ≤ u ^ 2 - u * Real.tanh u ∧ u ^ 2 - u * Real.tanh u ≤ u ^ 4 / 3 := by
    rcases le_or_gt 0 u with h | h
    · have ht := ht_sub_tanh u h
      exact ⟨by nlinarith, by nlinarith⟩
    · have ht := ht_sub_tanh (-u) (by linarith)
      have hneg : Real.tanh (-u) = -Real.tanh u := by rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]; ring
      rw [hneg] at ht
      exact ⟨by nlinarith, by nlinarith⟩
  -- Part 1: `0 ≤ t^2 / 2 - log cosh t ≤ t^4 / 12` (derivative is `t - tanh t ∈ [0, t^3 / 3]`)
  have hpart1 : 0 ≤ u ^ 2 / 2 - Real.log (Real.cosh u) ∧ u ^ 2 / 2 - Real.log (Real.cosh u) ≤ u ^ 4 / 12 := by
    suffices hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 2 / 2 - Real.log (Real.cosh t) ∧ t ^ 2 / 2 - Real.log (Real.cosh t) ≤ t ^ 4 / 12 by
      rcases le_or_gt 0 u with h | h
      · exact hpos u h
      · have := hpos (-u) (by linarith); rw [Real.cosh_neg] at this; convert this using 2 <;> ring
    intro t ht
    have hd : ∀ s : ℝ, HasDerivAt (fun x => x ^ 2 / 2 - Real.log (Real.cosh x)) (s - Real.tanh s) s := fun s => by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
      have hlc : HasDerivAt (fun x : ℝ => Real.log (Real.cosh x)) (Real.tanh s) s := by
        convert (Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne' using 1
        rw [Real.tanh_eq_sinh_div_cosh]
      exact hp.fun_sub hlc
    have hm1 : MonotoneOn (fun x => x ^ 2 / 2 - Real.log (Real.cosh x)) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hd s).deriv]; exact (ht_sub_tanh s (interior_subset hs).1).1)
    have hm2 : MonotoneOn (fun x => x ^ 4 / 12 - (x ^ 2 / 2 - Real.log (Real.cosh x))) (Set.Icc 0 t) := by
      have hd2 : ∀ s : ℝ, HasDerivAt (fun x => x ^ 4 / 12 - (x ^ 2 / 2 - Real.log (Real.cosh x)))
          (s ^ 3 / 3 - (s - Real.tanh s)) s := fun s => by
        have hp : HasDerivAt (fun x : ℝ => x ^ 4 / 12) (s ^ 3 / 3) s := by
          convert (hasDerivAt_pow 4 s).div_const 12 using 1; ring
        exact hp.fun_sub (hd s)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s _ => (hd2 s).continuousAt.continuousWithinAt)
        (fun s _ => (hd2 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hd2 s).deriv]; linarith [(ht_sub_tanh s (interior_subset hs).1).2])
    have h01 := hm1 (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    have h02 := hm2 (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simp at h01 h02
    exact ⟨by linarith, by linarith⟩
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Bound `|u| ≤ (c / tanh c) * |tanh u|` whenever `|u| ≤ c` and `c > 0`. -/
private lemma abs_le_ratio_mul_abs_tanh {c u : ℝ} (hc : 0 < c) (hu : |u| ≤ c) :
    |u| ≤ (c / Real.tanh c) * |Real.tanh u| := by
  -- `t ↦ tanh t / t` is decreasing on `(0, ∞)` since `(tanh t / t)' = (t sech^2 t - tanh t) / t^2 ≤ 0`
  -- equivalently `sinh(2 t) ≥ 2 t` for `t ≥ 0`!
  have hsinh_ge : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht => by
    have hd : ∀ s : ℝ, HasDerivAt (fun x => Real.sinh x - x) (Real.cosh s - 1) s := fun s =>
      (Real.hasDerivAt_sinh s).fun_sub (hasDerivAt_id' s)
    have hmono : MonotoneOn (fun x => Real.sinh x - x) (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s _ => by
          rw [(hd s).deriv]
          nlinarith [Real.cosh_sq_sub_sinh_sq s, sq_nonneg (Real.sinh s), Real.cosh_pos s])
    have h0 : Real.sinh 0 - 0 ≤ Real.sinh t - t :=
      hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    rw [Real.sinh_zero, sub_zero] at h0; linarith
  have hth_c_pos : 0 < Real.tanh c := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hc) (Real.cosh_pos c)
  by_cases hu0 : |u| = 0
  · rw [hu0]; positivity
  · have hu_pos : 0 < |u| := lt_of_le_of_ne (abs_nonneg u) (Ne.symm hu0)
    have hanti : AntitoneOn (fun t : ℝ => Real.tanh t / t) (Set.Ioi 0) := by
      have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x => Real.tanh x / x)
          ((t / Real.cosh t ^ 2 - Real.tanh t) / t ^ 2) t := fun t ht => by
        have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
        have heq : Real.sinh / Real.cosh = Real.tanh := funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
        rw [heq] at h
        have hth : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
          convert h using 1; field_simp [(Real.cosh_pos t).ne']; nlinarith [Real.cosh_sq_sub_sinh_sq t]
        convert hth.fun_div (hasDerivAt_id' t) (Set.mem_Ioi.mp ht).ne' using 1; ring
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ioi] at ht; rw [(hd t ht).deriv]
          refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg t)
          have h2t := hsinh_ge (2 * t) (by linarith [Set.mem_Ioi.mp ht])
          have hdbl : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := by
            rw [two_mul, Real.sinh_add]; ring
          rw [Real.tanh_eq_sinh_div_cosh, sub_nonpos, div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos t)) (Real.cosh_pos t)]
          nlinarith [Real.cosh_pos t, hdbl])
    have hle := hanti (Set.mem_Ioi.mpr hu_pos) (Set.mem_Ioi.mpr hc) hu
    have habs_th : |Real.tanh u| = Real.tanh |u| := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr h) (Real.cosh_pos _).le)]
      · rw [abs_of_neg h]
        have hneg : Real.tanh u = -Real.tanh (-u) := by rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg]; ring
        rw [hneg, abs_neg, abs_of_nonneg (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le)]
    rw [habs_th]
    have h1 : Real.tanh c / c ≤ Real.tanh |u| / |u| := hle
    rw [div_le_div_iff₀ hc hu_pos] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hth_c_pos]; linarith

set_option maxHeartbeats 800000 in
/-- Uniform bound and Lipschitz perturbation bound for `J(f) = E[L^2 cosh L]` around `J0 = exp(H0) v (1 + v)`. -/
private lemma J_perturbation_bound {c : ℝ} (hc_pos : 0 < c) :
    let v : ℝ := 2 * c ^ 2 / Real.pi
    let H0 : ℝ := c ^ 2 / Real.pi
    let J0 : ℝ := Real.exp H0 * (v * (1 + v))
    ∃ C_J : ℝ, 0 < C_J ∧
      (∀ (n : ℕ) (f : BoolCube n → ℝ), IsBalancedSign f →
        expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x)) ≤ C_J) ∧
      (∀ (n : ℕ) (f : BoolCube n → ℝ), IsBalancedSign f →
        let s : Fin n → ℝ := fun i => Real.tanh (c * deg1Coeff f i)
        let r : ℝ := Real.sqrt (∑ i : Fin n, s i ^ 2)
        let Q : ℝ := ∑ i : Fin n, s i ^ 4
        |expect (fun x => (linPart f c x) ^ 2 * Real.cosh (linPart f c x)) - J0| ≤
          C_J * (|r - mu * c| + Q)) := by
  intro v H0 J0
  have hv_half : v / 2 = H0 := by dsimp [v, H0]; ring
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have hth_c_pos : 0 < Real.tanh c := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hc_pos) (Real.cosh_pos c)
  set K_th : ℝ := c / Real.tanh c
  have hK_th_pos : 0 < K_th := div_pos hc_pos hth_c_pos
  let A4 : ℝ := K_th ^ 4
  let Emax : ℝ := Real.exp (c ^ 2 / 2)
  let C_J : ℝ := max (Emax * (c ^ 2 + c ^ 4) + 1)
    (Emax * ((c ^ 2 + c ^ 4) * c + (1 + 2 * c ^ 2) * (2 * c) +
      (c ^ 2 + c ^ 4) * ((1 / 12 + 1 / 3) * A4) +
      (1 + 2 * c ^ 2 / 3) * A4 + (1 + 2 * c ^ 2) * ((2 / 3) * A4)) + 1)
  have hCJ_pos : 0 < C_J := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hL_eq_gen : ∀ (n : ℕ) (f : BoolCube n → ℝ),
      (fun x : BoolCube n => linPart f c x ^ 2 * Real.cosh (linPart f c x)) =
        fun x => (∑ i : Fin n, (c * deg1Coeff f i) * bitSign (x i)) ^ 2 *
          Real.cosh (∑ i : Fin n, (c * deg1Coeff f i) * bitSign (x i)) := fun n f => by
    ext x
    have hlin : linPart f c x = ∑ i : Fin n, (c * deg1Coeff f i) * bitSign (x i) := by
      unfold linPart; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin]
  refine ⟨C_J, hCJ_pos, ?_, ?_⟩
  · intro n f hf
    rw [hL_eq_gen n f, expect_sq_cosh_linear n (fun i => c * deg1Coeff f i)]
    have hW1 : ∑ i : Fin n, deg1Coeff f i ^ 2 ≤ 1 := W1_le_one hf
    have hvf : ∑ i : Fin n, (c * deg1Coeff f i) ^ 2 ≤ c ^ 2 := by
      calc ∑ i : Fin n, (c * deg1Coeff f i) ^ 2
          = c ^ 2 * ∑ i : Fin n, deg1Coeff f i ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hW1 (sq_nonneg c)
        _ = c ^ 2 := mul_one _
    have hprod_le : ∏ i : Fin n, Real.cosh (c * deg1Coeff f i) ≤ Emax := by
      have hlog_le : ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) ≤ c ^ 2 / 2 :=
        sum_log_cosh_le_half_sq hf c
      have hpe : ∏ i : Fin n, Real.cosh (c * deg1Coeff f i) =
          Real.exp (∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))) := by
        rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos _)).symm
      rw [hpe]; exact Real.exp_le_exp.mpr hlog_le
    have ht1_le : ∑ i : Fin n, (c * deg1Coeff f i) ^ 2 / Real.cosh (c * deg1Coeff f i) ^ 2 ≤ c ^ 2 :=
      le_trans (Finset.sum_le_sum fun i _ => by
        have hb := (hyp_quartic_bounds (c * deg1Coeff f i)).2.2.1
        have hEq : (c * deg1Coeff f i) ^ 2 * (1 - 1 / Real.cosh (c * deg1Coeff f i) ^ 2) =
            (c * deg1Coeff f i) ^ 2 - (c * deg1Coeff f i) ^ 2 / Real.cosh (c * deg1Coeff f i) ^ 2 := by ring
        linarith) hvf
    have ht2_le : ∑ i : Fin n, (c * deg1Coeff f i) * Real.tanh (c * deg1Coeff f i) ≤ c ^ 2 :=
      le_trans (Finset.sum_le_sum fun i _ => by linarith [(hyp_quartic_bounds (c * deg1Coeff f i)).2.1.1]) hvf
    have ht2_nn : 0 ≤ ∑ i : Fin n, (c * deg1Coeff f i) * Real.tanh (c * deg1Coeff f i) :=
      Finset.sum_nonneg fun i _ => by
        rcases le_or_gt 0 (c * deg1Coeff f i) with h | h
        · exact mul_nonneg h (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr h) (Real.cosh_pos _).le)
        · have hneg : Real.tanh (c * deg1Coeff f i) ≤ 0 := by
            rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr h.le) (Real.cosh_pos _).le
          exact mul_nonneg_of_nonpos_of_nonpos h.le hneg
    have hsq_le : (∑ i : Fin n, (c * deg1Coeff f i) * Real.tanh (c * deg1Coeff f i)) ^ 2 ≤ c ^ 4 := by
      have := pow_le_pow_left₀ ht2_nn ht2_le 2; nlinarith
    have h1 : (∏ i : Fin n, Real.cosh (c * deg1Coeff f i)) *
        ((∑ i : Fin n, (c * deg1Coeff f i) ^ 2 / Real.cosh (c * deg1Coeff f i) ^ 2) +
          (∑ i : Fin n, (c * deg1Coeff f i) * Real.tanh (c * deg1Coeff f i)) ^ 2) ≤
        Emax * (c ^ 2 + c ^ 4) :=
      mul_le_mul hprod_le (by linarith) (by positivity) (Real.exp_pos _).le
    exact le_trans h1 (le_trans (by linarith) (le_max_left _ _))
  · intro n f hf s r Q
    rw [hL_eq_gen n f, expect_sq_cosh_linear n (fun i => c * deg1Coeff f i)]
    set u : Fin n → ℝ := fun i => c * deg1Coeff f i
    set vf : ℝ := ∑ i : Fin n, u i ^ 2
    set U4 : ℝ := ∑ i : Fin n, u i ^ 4
    set H : ℝ := ∑ i : Fin n, Real.log (Real.cosh (u i))
    set g1 : ℝ := ∑ i : Fin n, u i * Real.tanh (u i)
    set g2 : ℝ := ∑ i : Fin n, u i ^ 2 / Real.cosh (u i) ^ 2
    have hW1 : ∑ i : Fin n, deg1Coeff f i ^ 2 ≤ 1 := W1_le_one hf
    have hvf_le : vf ≤ c ^ 2 := by
      calc vf = c ^ 2 * ∑ i : Fin n, deg1Coeff f i ^ 2 := by
            dsimp [vf, u]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hW1 (sq_nonneg c)
        _ = c ^ 2 := mul_one _
    have hu_le_c : ∀ i : Fin n, |u i| ≤ c := fun i => by
      dsimp [u]; rw [abs_mul, abs_of_pos hc_pos]
      have hai : |deg1Coeff f i| ≤ 1 := by
        have hsq : deg1Coeff f i ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (f := fun j => deg1Coeff f j ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hW1
        nlinarith [sq_abs (deg1Coeff f i), abs_nonneg (deg1Coeff f i)]
      nlinarith
    have hU4_le : U4 ≤ A4 * Q := by
      dsimp [U4, A4, Q]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      have h1 := abs_le_ratio_mul_abs_tanh hc_pos (hu_le_c i)
      have h4 := pow_le_pow_left₀ (abs_nonneg (u i)) h1 4
      have hu4 : |u i| ^ 4 = u i ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      have hs4 : |Real.tanh (u i)| ^ 4 = s i ^ 4 := by
        dsimp [s, u]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [mul_pow, hu4, hs4] at h4; exact h4
    have hvf_sub_r2 : 0 ≤ vf - r ^ 2 ∧ vf - r ^ 2 ≤ (2 / 3 : ℝ) * U4 := by
      have hr2 : r ^ 2 = ∑ i : Fin n, s i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hr2]; dsimp [vf, U4]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      constructor
      · refine Finset.sum_nonneg fun i _ => ?_
        have h3 := (hyp_quartic_bounds (u i)).2.2.2
        have h4 : 1 - 1 / Real.cosh (u i) ^ 2 = s i ^ 2 := by
          dsimp [s, u]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos _).ne']; linarith [Real.cosh_sq_sub_sinh_sq (u i)]
        rw [h4] at h3
        by_cases hu0 : u i = 0
        · simp [s, u, hu0]
        · have hpos : 0 < u i ^ 2 := sq_pos_of_ne_zero hu0
          nlinarith [show u i ^ 4 = u i ^ 2 * u i ^ 2 by ring]
      · refine Finset.sum_le_sum fun i _ => ?_
        have h1 := (hyp_quartic_bounds (u i)).2.1.2
        have hsq := sq_nonneg (u i - s i)
        dsimp [s, u] at h1 hsq ⊢; linarith
    have hr_le_c : r ≤ c := by
      have hr2 : r ^ 2 ≤ c ^ 2 := by linarith [hvf_sub_r2.1, hvf_le]
      nlinarith [Real.sqrt_nonneg (∑ i : Fin n, s i ^ 2)]
    have hv_le_c2 : v ≤ c ^ 2 := by
      dsimp [v]; have hpi := pi_gt_lo
      rw [div_le_iff₀ Real.pi_pos]; nlinarith
    have hmu_c_le : mu * c ≤ c := by have := mu_lt_hi; nlinarith
    have hvf_sub_v : |vf - v| ≤ 2 * c * |r - mu * c| + (2 / 3 : ℝ) * A4 * Q := by
      have hv_eq : v = (mu * c) ^ 2 := by dsimp [v]; rw [mul_pow]; unfold mu; rw [Real.sq_sqrt (by positivity)]; ring
      have hsplit : vf - v = (vf - r ^ 2) + (r ^ 2 - (mu * c) ^ 2) := by rw [hv_eq]; ring
      rw [hsplit]
      have h1 : |vf - r ^ 2| ≤ (2 / 3 : ℝ) * A4 * Q := by
        rw [abs_of_nonneg hvf_sub_r2.1]; nlinarith [hU4_le]
      have h2 : |r ^ 2 - (mu * c) ^ 2| ≤ 2 * c * |r - mu * c| := by
        rw [show r ^ 2 - (mu * c) ^ 2 = (r + mu * c) * (r - mu * c) by ring, abs_mul,
          abs_of_nonneg (by nlinarith [Real.sqrt_nonneg (∑ i : Fin n, s i ^ 2), mu_gt_lo])]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith [abs_add_le (vf - r ^ 2) (r ^ 2 - (mu * c) ^ 2)]
    have hH_sub_vf2 : 0 ≤ vf / 2 - H ∧ vf / 2 - H ≤ U4 / 12 := by
      dsimp [vf, H, U4]; rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact ⟨Finset.sum_nonneg fun i _ => (hyp_quartic_bounds (u i)).1.1,
        Finset.sum_le_sum fun i _ => (hyp_quartic_bounds (u i)).1.2⟩
    have hH_sub_H0 : |H - H0| ≤ (1 / 12 : ℝ) * A4 * Q + (1 / 2 : ℝ) * |vf - v| := by
      have hsplit : H - H0 = (H - vf / 2) + (vf - v) / 2 := by rw [← hv_half]; ring
      rw [hsplit]
      have h1 : |H - vf / 2| ≤ (1 / 12 : ℝ) * A4 * Q := by
        rw [abs_sub_comm, abs_of_nonneg hH_sub_vf2.1]; nlinarith [hU4_le]
      have h2 : |(vf - v) / 2| = (1 / 2 : ℝ) * |vf - v| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      linarith [abs_add_le (H - vf / 2) ((vf - v) / 2)]
    have hg1_sub : |g1 - vf| ≤ (1 / 3 : ℝ) * A4 * Q := by
      have h0 : 0 ≤ vf - g1 ∧ vf - g1 ≤ U4 / 3 := by
        dsimp [vf, g1, U4]; rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        exact ⟨Finset.sum_nonneg fun i _ => (hyp_quartic_bounds (u i)).2.1.1,
          Finset.sum_le_sum fun i _ => (hyp_quartic_bounds (u i)).2.1.2⟩
      rw [abs_sub_comm, abs_of_nonneg h0.1]; nlinarith [hU4_le]
    have hg2_sub : |g2 - vf| ≤ A4 * Q := by
      have h0 : 0 ≤ vf - g2 ∧ vf - g2 ≤ U4 := by
        dsimp [vf, g2, U4]; rw [← Finset.sum_sub_distrib]
        constructor
        · refine Finset.sum_nonneg fun i _ => ?_
          have h1 := (hyp_quartic_bounds (u i)).2.2.1
          have : u i ^ 2 - u i ^ 2 / Real.cosh (u i) ^ 2 = u i ^ 2 * (1 - 1 / Real.cosh (u i) ^ 2) := by ring
          linarith
        · refine Finset.sum_le_sum fun i _ => ?_
          have h1 := (hyp_quartic_bounds (u i)).2.2.2
          have : u i ^ 2 - u i ^ 2 / Real.cosh (u i) ^ 2 = u i ^ 2 * (1 - 1 / Real.cosh (u i) ^ 2) := by ring
          linarith
      rw [abs_sub_comm, abs_of_nonneg h0.1]; linarith
    have hg1_le : |g1| ≤ c ^ 2 := by
      have hnn : 0 ≤ g1 := Finset.sum_nonneg fun i _ => by
        rcases le_or_gt 0 (u i) with h | h
        · exact mul_nonneg h (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr h) (Real.cosh_pos _).le)
        · exact mul_nonneg_of_nonpos_of_nonpos h.le (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr h.le) (Real.cosh_pos _).le)
      rw [abs_of_nonneg hnn]
      have hle : g1 ≤ vf := Finset.sum_le_sum fun i _ => by linarith [(hyp_quartic_bounds (u i)).2.1.1]
      linarith
    have hprod_eq : ∏ i : Fin n, Real.cosh (u i) = Real.exp H := by
      dsimp [H]; rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos _)).symm
    have hH_le_half : H ≤ c ^ 2 / 2 := sum_log_cosh_le_half_sq hf c
    have hH0_le_half : H0 ≤ c ^ 2 / 2 := by rw [← hv_half]; linarith
    have hexp_lip : |Real.exp H - Real.exp H0| ≤ Emax * |H - H0| := by
      have hmv : ∀ a b : ℝ, a ≤ b → b ≤ c ^ 2 / 2 → Real.exp b - Real.exp a ≤ Emax * (b - a) := fun a b hab hb => by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
            (fun x _ => Real.continuous_exp.continuousAt.continuousWithinAt) (fun x _ => Real.hasDerivAt_exp x)
          rw [eq_div_iff (by linarith)] at hslope
          have hle_E : Real.exp ξ ≤ Emax := Real.exp_le_exp.mpr (le_trans hξ.2.le hb)
          nlinarith
      rcases le_or_gt H H0 with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)), abs_of_nonpos (sub_nonpos.mpr h)]
        linarith [hmv H H0 h hH0_le_half]
      · rw [abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr h)), abs_of_pos (sub_pos.mpr h)]
        exact hmv H0 H h.le hH_le_half
    have hg2_le : |g2| ≤ c ^ 2 := by
      have hnn : 0 ≤ g2 := Finset.sum_nonneg fun i _ => by positivity
      rw [abs_of_nonneg hnn]
      have hle : g2 ≤ vf := Finset.sum_le_sum fun i _ => by
        have h1 := (hyp_quartic_bounds (u i)).2.2.1
        have : u i ^ 2 - u i ^ 2 / Real.cosh (u i) ^ 2 = u i ^ 2 * (1 - 1 / Real.cosh (u i) ^ 2) := by ring
        linarith
      linarith
    rw [hprod_eq]; dsimp [J0]
    have hsplit : Real.exp H * (g2 + g1 ^ 2) - Real.exp H0 * (v * (1 + v)) =
        (Real.exp H - Real.exp H0) * (g2 + g1 ^ 2) + Real.exp H0 * ((g2 - v) + (g1 - v) * (g1 + v)) := by ring
    rw [hsplit]
    have htri1 := abs_add_le ((Real.exp H - Real.exp H0) * (g2 + g1 ^ 2))
      (Real.exp H0 * ((g2 - v) + (g1 - v) * (g1 + v)))
    have hterm_a : |(Real.exp H - Real.exp H0) * (g2 + g1 ^ 2)| ≤ Emax * (c ^ 2 + c ^ 4) * |H - H0| := by
      rw [abs_mul]
      have hbd : |g2 + g1 ^ 2| ≤ c ^ 2 + c ^ 4 := by
        have hsq : |g1 ^ 2| ≤ c ^ 4 := by rw [abs_pow]; exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hg1_le 2) (by nlinarith)
        linarith [abs_add_le g2 (g1 ^ 2)]
      have := mul_le_mul hexp_lip hbd (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      linarith only [this]
    have hterm_b : |Real.exp H0 * ((g2 - v) + (g1 - v) * (g1 + v))| ≤
        Emax * (|g2 - v| + 2 * c ^ 2 * |g1 - v|) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos H0)]
      have hE0 : Real.exp H0 ≤ Emax := Real.exp_le_exp.mpr hH0_le_half
      have hsum : |g1 + v| ≤ 2 * c ^ 2 := by
        have hv_abs : |v| ≤ c ^ 2 := by rw [abs_of_pos hv_pos]; exact hv_le_c2
        linarith [abs_add_le g1 v]
      have hbd : |(g2 - v) + (g1 - v) * (g1 + v)| ≤ |g2 - v| + 2 * c ^ 2 * |g1 - v| := by
        have h1 := abs_add_le (g2 - v) ((g1 - v) * (g1 + v))
        rw [abs_mul] at h1
        nlinarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg (g1 - v))]
      exact mul_le_mul hE0 hbd (abs_nonneg _) (Real.exp_pos _).le
    have hg2_v : |g2 - v| ≤ A4 * Q + |vf - v| := by
      have := abs_add_le (g2 - vf) (vf - v); rw [show g2 - vf + (vf - v) = g2 - v by ring] at this; linarith
    have hg1_v : |g1 - v| ≤ (1 / 3 : ℝ) * A4 * Q + |vf - v| := by
      have := abs_add_le (g1 - vf) (vf - v); rw [show g1 - vf + (vf - v) = g1 - v by ring] at this; linarith
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
    have hEmax_pos : 0 < Emax := Real.exp_pos _
    have hC_ge : Emax * ((c ^ 2 + c ^ 4) * c + (1 + 2 * c ^ 2) * (2 * c) +
        (c ^ 2 + c ^ 4) * ((1 / 12 + 1 / 3) * A4) +
        (1 + 2 * c ^ 2 / 3) * A4 + (1 + 2 * c ^ 2) * ((2 / 3) * A4)) + 1 ≤ C_J := le_max_right _ _
    have hA4_nn : 0 ≤ A4 := pow_nonneg hK_th_pos.le 4
    have hQr_nn : 0 ≤ (c ^ 2 + c ^ 4) * ((1 / 12 + 1 / 3) * A4) +
        (1 + 2 * c ^ 2 / 3) * A4 + (1 + 2 * c ^ 2) * ((2 / 3) * A4) := by positivity
    have hRr_nn : 0 ≤ (c ^ 2 + c ^ 4) * c + (1 + 2 * c ^ 2) * (2 * c) := by positivity
    have hcoeff_r : Emax * ((c ^ 2 + c ^ 4) * c + (1 + 2 * c ^ 2) * (2 * c)) ≤ C_J := by
      have := mul_le_mul_of_nonneg_left (show (c ^ 2 + c ^ 4) * c + (1 + 2 * c ^ 2) * (2 * c) ≤
        (c ^ 2 + c ^ 4) * c + (1 + 2 * c ^ 2) * (2 * c) +
        (c ^ 2 + c ^ 4) * ((1 / 12 + 1 / 3) * A4) +
        (1 + 2 * c ^ 2 / 3) * A4 + (1 + 2 * c ^ 2) * ((2 / 3) * A4) by linarith only [hQr_nn]) hEmax_pos.le
      linarith only [this, hC_ge]
    have hcoeff_Q : Emax * ((c ^ 2 + c ^ 4) * ((1 / 12 + 1 / 3) * A4) +
        (1 + 2 * c ^ 2 / 3) * A4 + (1 + 2 * c ^ 2) * ((2 / 3) * A4)) ≤ C_J := by
      have := mul_le_mul_of_nonneg_left (show (c ^ 2 + c ^ 4) * ((1 / 12 + 1 / 3) * A4) +
        (1 + 2 * c ^ 2 / 3) * A4 + (1 + 2 * c ^ 2) * ((2 / 3) * A4) ≤
        (c ^ 2 + c ^ 4) * c + (1 + 2 * c ^ 2) * (2 * c) +
        (c ^ 2 + c ^ 4) * ((1 / 12 + 1 / 3) * A4) +
        (1 + 2 * c ^ 2 / 3) * A4 + (1 + 2 * c ^ 2) * ((2 / 3) * A4) by linarith only [hRr_nn]) hEmax_pos.le
      linarith only [this, hC_ge]
    have hcomb : Emax * (c ^ 2 + c ^ 4) * |H - H0| + Emax * (|g2 - v| + 2 * c ^ 2 * |g1 - v|) ≤
        Emax * ((c ^ 2 + c ^ 4) * c + (1 + 2 * c ^ 2) * (2 * c)) * |r - mu * c| +
        Emax * ((c ^ 2 + c ^ 4) * ((1 / 12 + 1 / 3) * A4) +
          (1 + 2 * c ^ 2 / 3) * A4 + (1 + 2 * c ^ 2) * ((2 / 3) * A4)) * Q := by
      have hH_bd : |H - H0| ≤ c * |r - mu * c| + (1 / 12 + 1 / 3) * A4 * Q := by linarith
      have h1 : Emax * (c ^ 2 + c ^ 4) * |H - H0| ≤
          Emax * (c ^ 2 + c ^ 4) * (c * |r - mu * c| + (1 / 12 + 1 / 3) * A4 * Q) :=
        mul_le_mul_of_nonneg_left hH_bd (by positivity)
      have h2 : |g2 - v| + 2 * c ^ 2 * |g1 - v| ≤
          (1 + 2 * c ^ 2) * (2 * c) * |r - mu * c| +
          ((1 + 2 * c ^ 2 / 3) * A4 + (1 + 2 * c ^ 2) * ((2 / 3) * A4)) * Q := by
        nlinarith [sq_nonneg c]
      have h3 := mul_le_mul_of_nonneg_left h2 hEmax_pos.le
      linarith
    have hfinal : Emax * ((c ^ 2 + c ^ 4) * c + (1 + 2 * c ^ 2) * (2 * c)) * |r - mu * c| +
        Emax * ((c ^ 2 + c ^ 4) * ((1 / 12 + 1 / 3) * A4) +
          (1 + 2 * c ^ 2 / 3) * A4 + (1 + 2 * c ^ 2) * ((2 / 3) * A4)) * Q ≤
        C_J * (|r - mu * c| + Q) := by
      nlinarith [abs_nonneg (r - mu * c), hQ_nn]
    linarith

/-! ### 5. Theorem 4 (`thm:gaussian-phase`): Main Result -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 4 (`thm:gaussian-phase`)**: Gaussian-phase optimality, second-order asymptotics,
    and `Ω(q^2)` Fourier-support rigidity for all `c ≥ 17 / 5`. -/
theorem thm_gaussian_phase {c : ℝ} (hc : 17 / 5 ≤ c) :
    let v : ℝ := 2 * c ^ 2 / Real.pi
    let H0 : ℝ := c ^ 2 / Real.pi
    -- Part 1: Leading order
    (V c = H0 ∧
      (∀ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
        ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) < H0) ∧
      Filter.Tendsto (fun k : ℕ => hm (2 * k + 1) c) Filter.atTop (nhds H0)) ∧
    -- Part 2: Second-order asymptotics
    (∃ (C : ℝ) (q1 : ℝ), 0 < C ∧ 4 ≤ q1 ∧ ∀ q : ℝ, q1 ≤ q →
      |Uq c q - Real.exp (v / 2) * (1 - v * (1 + v) / (2 * q))| ≤ C / q ^ 2 ∧
      0 ≤ Uq c q - Bq c q ∧ Uq c q - Bq c q ≤ C / q ^ 2) ∧
    -- Part 3: Fourier-support rigidity
    (∀ (A : ℝ), 0 ≤ A →
      ∃ (C1 C2 C3 C4 q2 : ℝ), 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧ 4 ≤ q2 ∧
        ∀ (q : ℝ), q2 ≤ q → ∀ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
          Uq c q - Zq f c q ≤ A / q ^ 2 →
            |W1 f - 2 / Real.pi| ≤ C1 / q ∧
            (∑ i : Fin n, deg1Coeff f i ^ 4) ≤ C2 / q ^ 2 ∧
            (∀ i : Fin n, |deg1Coeff f i| ≤ C3 / Real.sqrt q) ∧
            C4 * q ^ 2 ≤ ((Finset.univ.filter (fun i : Fin n => deg1Coeff f i ≠ 0)).card : ℝ)) := by
  intro v H0
  have hc_pos : 0 < c := by linarith
  have hv_half : v / 2 = H0 := by dsimp [v, H0]; ring
  have hv_pos : 0 < v := by dsimp [v]; positivity
  -- **Part 1**: Strict inequality for every finite-dimensional balanced `f`, plus `V c = H0`
  have hstrict : ∀ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
      ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i)) < H0 := by
    intro n hn f hf
    have hdef := gaussian_phase_deficit hc f hf
    set s : Fin n → ℝ := fun i => Real.tanh (c * deg1Coeff f i)
    set r : ℝ := Real.sqrt (∑ i : Fin n, s i ^ 2)
    set Q : ℝ := ∑ i : Fin n, s i ^ 4
    rcases lt_or_ge r ((76 / 100 : ℝ) * c) with hr_lt | hr_ge
    · have h1 := hdef.1 hr_lt
      have hpos : (0 : ℝ) < (717 / 1000000 : ℝ) * c ^ 2 := by positivity
      linarith
    · have h2 := hdef.2 hr_ge
      have hr_pos : 0 < r := by linarith
      have hQ_pos : 0 < Q := by
        by_contra hle; push Not at hle
        have hall : ∀ i : Fin n, s i = 0 := fun i => by
          have h4 : s i ^ 4 ≤ 0 := le_trans (Finset.single_le_sum (f := fun j : Fin n => s j ^ 4)
            (fun _ _ => by positivity) (Finset.mem_univ i)) hle
          exact eq_zero_of_pow_eq_zero (le_antisymm h4 (by positivity))
        have hr0 : r = 0 := by dsimp [r]; simp [hall]
        linarith
      nlinarith [sq_nonneg (r - mu * c)]
  have hm_tend : Filter.Tendsto (fun k : ℕ => hm (2 * k + 1) c) Filter.atTop (nhds H0) :=
    tendsto_hm_hInf c
  have hV_eq : V c = H0 := by
    have hle : V c ≤ H0 := by
      unfold V
      refine csSup_le ⟨∑ i : Fin 1, Real.log (Real.cosh (c * deg1Coeff (dictatorSign (0 : Fin 1) true) i)),
        1, Nat.zero_lt_one, dictatorSign (0 : Fin 1) true, isBalancedSign_dictatorSign 0 true, rfl⟩ ?_
      rintro w ⟨n, hn, f, hf, rfl⟩
      exact (hstrict n hn f hf).le
    have hge : H0 ≤ V c := by
      have hbdd : BddAbove {w : ℝ | ∃ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ),
          IsBalancedSign f ∧ w = ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))} :=
        ⟨H0, by rintro _ ⟨n, hn, f, hf, rfl⟩; exact (hstrict n hn f hf).le⟩
      have hmem : ∀ k : ℕ, hm (2 * k + 1) c ≤ V c := fun k => by
        unfold V
        refine le_csSup hbdd ⟨2 * k + 1, by omega, majSign (2 * k + 1), isBalancedSign_majSign ⟨k, rfl⟩, ?_⟩
        unfold hm
        have hdeg : ∀ i : Fin (2 * k + 1), deg1Coeff (majSign (2 * k + 1)) i = majCoeff (2 * k + 1) :=
          deg1Coeff_majSign ⟨k, rfl⟩
        simp_rw [hdeg, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact le_of_tendsto hm_tend (Filter.Eventually.of_forall hmem)
    exact le_antisymm hle hge
  -- **Parts 2 & 3**: Master inequality `Z_q(f, c) ≤ exp(H0) - J0/(2q) - (r - μ c)^2/4 - κ/2 * Q + C/q^2`
  obtain ⟨C_exp, hC_exp_pos, hExp⟩ := thm_expansion c hc_pos
  set J0 : ℝ := Real.exp H0 * (v * (1 + v))
  -- Perturbation bound `|J(f) - J0| ≤ C_J * (|r - μ c| + Q)` for all balanced `f`
  have hth_c_pos : 0 < Real.tanh c := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hc_pos) (Real.cosh_pos c)
  set K_th : ℝ := c / Real.tanh c
  have hK_th_pos : 0 < K_th := div_pos hc_pos hth_c_pos
  -- Uniform bound on `|J(f) - J0|` in terms of `|r - μ c|` and `Q`
  obtain ⟨C_J, hCJ_pos, hJ_unif, hJ_lip⟩ := J_perturbation_bound hc_pos
  -- Master upper bound for ALL balanced `f` and `q ≥ q_master`
  set δ0 : ℝ := (717 / 1000000 : ℝ) * c ^ 2
  set κ : ℝ := 0.01145
  set q_master : ℝ := max (max 4 (2 * c)) (max (C_J / κ + 1) ((J0 + C_J) / δ0 + 1))
  have hqm_ge4 : 4 ≤ q_master := le_trans (le_max_left 4 (2 * c)) (le_max_left _ _)
  have hqm_ge2c : 2 * c ≤ q_master := le_trans (le_max_right 4 (2 * c)) (le_max_left _ _)
  set C_mas : ℝ := C_exp + C_J ^ 2 / 4 + 1
  have hC_mas_pos : 0 < C_mas := by positivity
  -- Lower bound on `B_q(c)` (and hence `U_q(c)`) from `Maj_m` as `m → ∞`
  have hBq_ge : ∀ q : ℝ, q_master ≤ q →
      Real.exp H0 - J0 / (2 * q) - C_exp / q ^ 2 ≤ Bq c q := by
    intro q hq
    have hq_pos : 0 < q := by linarith
    have hq_exp : max 2 (2 * c) ≤ q := max_le (by linarith) (by linarith)
    -- For each `k : ℕ`, `Zq (majSign (2*k+1)) c q ≤ Bq c q`
    have hBq_bdd : BddAbove {w : ℝ | ∃ m : ℕ, Odd m ∧ w = Zq (majSign m) c q} := by
      refine ⟨Real.exp (c ^ 2 / 2) + C_J / (2 * q) + C_exp / q ^ 2, ?_⟩
      rintro _ ⟨m, hm_odd, rfl⟩
      have hm_pos : 0 < m := by rcases hm_odd with ⟨k, rfl⟩; omega
      have hbf := isBalancedSign_majSign hm_odd
      have h1 := hExp m hm_pos (majSign m) hbf c q hc_pos le_rfl hq_exp
      have hprod_le : expect (fun x => Real.cosh (linPart (majSign m) c x)) ≤ Real.exp (c ^ 2 / 2) := by
        rw [h1.2]
        have hpe : ∏ i : Fin m, Real.cosh (c * deg1Coeff (majSign m) i) =
            Real.exp (∑ i : Fin m, Real.log (Real.cosh (c * deg1Coeff (majSign m) i))) := by
          rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos _)).symm
        rw [hpe]; exact Real.exp_le_exp.mpr (sum_log_cosh_le_half_sq hbf c)
      have hJ_nn : 0 ≤ expect (fun x => linPart (majSign m) c x ^ 2 * Real.cosh (linPart (majSign m) c x)) :=
        expect_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le
      have hJ_div : 0 ≤ (1 / (2 * q)) * expect (fun x => linPart (majSign m) c x ^ 2 * Real.cosh (linPart (majSign m) c x)) :=
        mul_nonneg (by positivity) hJ_nn
      have hCJ_div : 0 ≤ C_J / (2 * q) := by positivity
      linarith [(abs_le.mp h1.1).2]
    -- Sequence `majSign (2*k+1)` has `exp(hm (2*k+1) c) → exp H0` and `J(majSign (2*k+1)) → J0`!
    have hmaj_tend : Filter.Tendsto (fun k : ℕ =>
        Real.exp (hm (2 * k + 1) c) -
        (1 / (2 * q)) * expect (fun x => (linPart (majSign (2 * k + 1)) c x) ^ 2 *
          Real.cosh (linPart (majSign (2 * k + 1)) c x)) - C_exp / q ^ 2)
        Filter.atTop (nhds (Real.exp H0 - J0 / (2 * q) - C_exp / q ^ 2)) := by
      have h1 : Filter.Tendsto (fun k : ℕ => Real.exp (hm (2 * k + 1) c)) Filter.atTop (nhds (Real.exp H0)) :=
        (Real.continuous_exp.tendsto H0).comp hm_tend
      have hJ_tend : Filter.Tendsto (fun k : ℕ =>
          expect (fun x => (linPart (majSign (2 * k + 1)) c x) ^ 2 *
            Real.cosh (linPart (majSign (2 * k + 1)) c x))) Filter.atTop (nhds J0) := by
        -- Use `hJ_lip` with `r_k → μ c` and `Q_k → 0`
        have hm_am2_le : ∀ k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2 ≤ 4 / Real.pi := fun k => by
          have hw := (wallisW_bounds (m := 2 * k + 1) ⟨k, rfl⟩).2
          unfold wallisW at hw
          have hm1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
          have h1 : 1 / (2 * ((2 * k + 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          have h2 : 1 / (8 * ((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 8 :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
          have hle2 : Real.pi / 2 * ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2 ≤ 2 := by linarith
          rw [le_div_iff₀ Real.pi_pos]; nlinarith
        have ha_tend : Filter.Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2)
            Filter.atTop (nhds (2 / Real.pi)) := by
          have hlo : ∀ k : ℕ, 2 / Real.pi ≤ ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2 := fun k => by
            have hw := (wallisW_bounds (m := 2 * k + 1) ⟨k, rfl⟩).1
            unfold wallisW at hw
            rw [div_le_iff₀ Real.pi_pos]
            have hpos : (0 : ℝ) ≤ 1 / (2 * ((2 * k + 1 : ℕ) : ℝ)) := by positivity
            have hEq : 2 * (Real.pi / 2 * ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2) =
                ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2 * Real.pi := by ring
            linarith only [hw, hEq, hpos]
          have hhi : ∀ k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2 ≤
              2 / Real.pi * (1 + 1 / ((2 * k + 1 : ℕ) : ℝ)) := fun k => by
            have hw := (wallisW_bounds (m := 2 * k + 1) ⟨k, rfl⟩).2
            unfold wallisW at hw
            have hm1 : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
            have h1 : 1 / (2 * ((2 * k + 1 : ℕ) : ℝ)) + 1 / (8 * ((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤
                1 / ((2 * k + 1 : ℕ) : ℝ) := by
              have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            have hle : Real.pi / 2 * ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2 ≤
                1 + 1 / ((2 * k + 1 : ℕ) : ℝ) := by linarith
            have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
            have heq : 2 / Real.pi * (Real.pi / 2 * ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2) =
                ((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2 := by field_simp [Real.pi_pos.ne']
            linarith
          have hthi : Filter.Tendsto (fun k : ℕ => 2 / Real.pi * (1 + 1 / ((2 * k + 1 : ℕ) : ℝ)))
              Filter.atTop (nhds (2 / Real.pi)) := by
            have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop
                (Filter.tendsto_atTop_mono (fun k : ℕ => show (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) by push_cast; linarith)
                  tendsto_natCast_atTop_atTop)
            simpa only [add_zero, mul_one] using (hinv.const_add 1).const_mul (2 / Real.pi)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hthi hlo hhi
        -- `Q_k ≤ m * (c * a_m)^4 ≤ c^4 * (m a_m^2)^2 / m → 0`
        have hQ_tend : Filter.Tendsto (fun k : ℕ =>
            ∑ i : Fin (2 * k + 1), Real.tanh (c * deg1Coeff (majSign (2 * k + 1)) i) ^ 4)
            Filter.atTop (nhds 0) := by
          refine squeeze_zero (g := fun k : ℕ => c ^ 4 * (4 / Real.pi) ^ 2 / ((2 * k + 1 : ℕ) : ℝ))
            (fun k => Finset.sum_nonneg fun _ _ => by positivity) (fun k => ?_) ?_
          · have hdeg := deg1Coeff_majSign (m := 2 * k + 1) ⟨k, rfl⟩
            have hle : ∑ i : Fin (2 * k + 1), Real.tanh (c * deg1Coeff (majSign (2 * k + 1)) i) ^ 4 ≤
                c ^ 4 * (4 / Real.pi) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) := by
              have hterm : ∀ i : Fin (2 * k + 1), Real.tanh (c * deg1Coeff (majSign (2 * k + 1)) i) ^ 4 ≤
                  (c * majCoeff (2 * k + 1)) ^ 4 := fun i => by
                rw [hdeg i]
                have ha_nn : 0 ≤ c * majCoeff (2 * k + 1) := mul_nonneg hc_pos.le (majCoeff_pos ⟨k, rfl⟩).le
                have hth_nn : 0 ≤ Real.tanh (c * majCoeff (2 * k + 1)) := by
                  rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr ha_nn) (Real.cosh_pos _).le
                have hth_le : Real.tanh (c * majCoeff (2 * k + 1)) ≤ c * majCoeff (2 * k + 1) := by
                  have := (hyp_quartic_bounds (c * majCoeff (2 * k + 1))).2.1.1
                  rcases eq_or_lt_of_le ha_nn with h0 | hpos
                  · rw [← h0]; simp
                  · nlinarith
                exact pow_le_pow_left₀ hth_nn hth_le 4
              calc ∑ i : Fin (2 * k + 1), Real.tanh (c * deg1Coeff (majSign (2 * k + 1)) i) ^ 4
                  ≤ ∑ _i : Fin (2 * k + 1), (c * majCoeff (2 * k + 1)) ^ 4 := Finset.sum_le_sum fun i _ => hterm i
                _ = ((2 * k + 1 : ℕ) : ℝ) * (c * majCoeff (2 * k + 1)) ^ 4 := by
                    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                _ = c ^ 4 * (((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) := by
                    have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                    field_simp [hne]
                _ ≤ c ^ 4 * (4 / Real.pi) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) := by
                    have hsq := pow_le_pow_left₀ (by positivity) (hm_am2_le k) 2
                    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
            exact hle
          · exact tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_mono (fun k : ℕ => show (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) by push_cast; linarith)
                tendsto_natCast_atTop_atTop)
        -- `r_k^2 = m * tanh(c a_m)^2 → 2 c^2 / π = (μ c)^2`, so `r_k → μ c`
        have hr_tend : Filter.Tendsto (fun k : ℕ =>
            Real.sqrt (∑ i : Fin (2 * k + 1), Real.tanh (c * deg1Coeff (majSign (2 * k + 1)) i) ^ 2))
            Filter.atTop (nhds (mu * c)) := by
          have hr2_tend : Filter.Tendsto (fun k : ℕ =>
              ∑ i : Fin (2 * k + 1), Real.tanh (c * deg1Coeff (majSign (2 * k + 1)) i) ^ 2)
              Filter.atTop (nhds ((mu * c) ^ 2)) := by
            have hdiff0 : Filter.Tendsto (fun k : ℕ =>
                ((2 * k + 1 : ℕ) : ℝ) * (c * majCoeff (2 * k + 1)) ^ 2 -
                ∑ i : Fin (2 * k + 1), Real.tanh (c * deg1Coeff (majSign (2 * k + 1)) i) ^ 2)
                Filter.atTop (nhds 0) := by
              refine squeeze_zero (fun k => ?_) (fun k => ?_) (by
                exact (tendsto_const_nhds (x := (2 / 3 : ℝ) * c ^ 4 * (4 / Real.pi) ^ 2)).div_atTop
                  (Filter.tendsto_atTop_mono (fun k : ℕ => show (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) by push_cast; linarith)
                    tendsto_natCast_atTop_atTop))
              · have hdeg := deg1Coeff_majSign (m := 2 * k + 1) ⟨k, rfl⟩
                simp_rw [hdeg, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                have h1 := (hyp_quartic_bounds (c * majCoeff (2 * k + 1))).2.2.2
                have hth_le : Real.tanh (c * majCoeff (2 * k + 1)) ^ 2 ≤ (c * majCoeff (2 * k + 1)) ^ 2 := by
                  have h4 : 1 - 1 / Real.cosh (c * majCoeff (2 * k + 1)) ^ 2 = Real.tanh (c * majCoeff (2 * k + 1)) ^ 2 := by
                    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos _).ne']
                    linarith [Real.cosh_sq_sub_sinh_sq (c * majCoeff (2 * k + 1))]
                  rw [h4] at h1
                  have hpos : 0 < (c * majCoeff (2 * k + 1)) ^ 2 := sq_pos_of_pos (mul_pos hc_pos (majCoeff_pos ⟨k, rfl⟩))
                  nlinarith [show (c * majCoeff (2 * k + 1)) ^ 4 = (c * majCoeff (2 * k + 1)) ^ 2 * (c * majCoeff (2 * k + 1)) ^ 2 by ring]
                nlinarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]
              · have hdeg := deg1Coeff_majSign (m := 2 * k + 1) ⟨k, rfl⟩
                simp_rw [hdeg, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                have h1 := (hyp_quartic_bounds (c * majCoeff (2 * k + 1))).2.1.2
                have hsub : (c * majCoeff (2 * k + 1)) ^ 2 - Real.tanh (c * majCoeff (2 * k + 1)) ^ 2 ≤
                    (2 / 3 : ℝ) * (c * majCoeff (2 * k + 1)) ^ 4 := by
                  have hsq := sq_nonneg (c * majCoeff (2 * k + 1) - Real.tanh (c * majCoeff (2 * k + 1)))
                  linarith
                have h2 : ((2 * k + 1 : ℕ) : ℝ) * ((c * majCoeff (2 * k + 1)) ^ 2 - Real.tanh (c * majCoeff (2 * k + 1)) ^ 2) ≤
                    (2 / 3 : ℝ) * c ^ 4 * (((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) := by
                  have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                  have := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ (2 * k + 1 : ℕ))
                  have heq : ((2 * k + 1 : ℕ) : ℝ) * ((2 / 3 : ℝ) * (c * majCoeff (2 * k + 1)) ^ 4) =
                      (2 / 3 : ℝ) * c ^ 4 * (((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) := by
                    field_simp [hne]
                  linarith
                have h3 : (2 / 3 : ℝ) * c ^ 4 * (((2 * k + 1 : ℕ) : ℝ) * majCoeff (2 * k + 1) ^ 2) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) ≤
                    (2 / 3 : ℝ) * c ^ 4 * (4 / Real.pi) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hm_am2_le k) 2) (by positivity)) (by positivity)
                linarith
            have hvf_tend : Filter.Tendsto (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) * (c * majCoeff (2 * k + 1)) ^ 2)
                Filter.atTop (nhds ((mu * c) ^ 2)) := by
              have h := ha_tend.const_mul (c ^ 2)
              have hval : c ^ 2 * (2 / Real.pi) = (mu * c) ^ 2 := by
                rw [mul_pow]; unfold mu; rw [Real.sq_sqrt (by positivity)]; ring
              rw [hval] at h
              exact h.congr fun k => by ring
            have := hvf_tend.sub hdiff0
            simpa only [sub_zero, sub_sub_cancel] using this
          have hsq := (Real.continuous_sqrt.tendsto ((mu * c) ^ 2)).comp hr2_tend
          rwa [Real.sqrt_sq (by have := mu_gt_lo; positivity)] at hsq
        -- Now apply `hJ_lip` + `squeeze_zero_norm`
        rw [← tendsto_sub_nhds_zero_iff]
        refine squeeze_zero_norm (a := fun k : ℕ => C_J *
          (|Real.sqrt (∑ i : Fin (2 * k + 1), Real.tanh (c * deg1Coeff (majSign (2 * k + 1)) i) ^ 2) - mu * c| +
            ∑ i : Fin (2 * k + 1), Real.tanh (c * deg1Coeff (majSign (2 * k + 1)) i) ^ 4))
          (fun k => hJ_lip (2 * k + 1) (majSign (2 * k + 1)) (isBalancedSign_majSign ⟨k, rfl⟩)) ?_
        have h1 : Filter.Tendsto (fun k : ℕ =>
            |Real.sqrt (∑ i : Fin (2 * k + 1), Real.tanh (c * deg1Coeff (majSign (2 * k + 1)) i) ^ 2) - mu * c|)
            Filter.atTop (nhds 0) := by
          have h0 := hr_tend.sub_const (mu * c)
          rw [sub_self] at h0
          simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp h0
        simpa only [add_zero, mul_zero] using (h1.add hQ_tend).const_mul C_J
      have h2 := hJ_tend.const_mul (1 / (2 * q))
      have h3 := (h1.sub h2).sub_const (C_exp / q ^ 2)
      convert h3 using 1; ring
    refine le_of_tendsto hmaj_tend (Filter.Eventually.of_forall fun k => ?_)
    have hbf := isBalancedSign_majSign (m := 2 * k + 1) ⟨k, rfl⟩
    have hex := hExp (2 * k + 1) (by omega) (majSign (2 * k + 1)) hbf c q hc_pos le_rfl hq_exp
    have hprod : expect (fun x => Real.cosh (linPart (majSign (2 * k + 1)) c x)) = Real.exp (hm (2 * k + 1) c) := by
      rw [hex.2]; unfold hm
      have hdeg := deg1Coeff_majSign (m := 2 * k + 1) ⟨k, rfl⟩
      simp_rw [hdeg, Finset.prod_const, Finset.card_fin]
      rw [Real.exp_nat_mul, Real.exp_log (Real.cosh_pos _)]
    have hle_Bq : Zq (majSign (2 * k + 1)) c q ≤ Bq c q :=
      le_csSup hBq_bdd ⟨2 * k + 1, ⟨k, rfl⟩, rfl⟩
    linarith [(abs_le.mp hex.1).1]
  -- Master upper bound on `Zq f c q` for any balanced `f` and `q ≥ q_master`
  have hZ_master : ∀ (q : ℝ), q_master ≤ q → ∀ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
      let s : Fin n → ℝ := fun i => Real.tanh (c * deg1Coeff f i)
      let r : ℝ := Real.sqrt (∑ i : Fin n, s i ^ 2)
      let Q : ℝ := ∑ i : Fin n, s i ^ 4
      Zq f c q ≤ Real.exp H0 - J0 / (2 * q) + C_mas / q ^ 2 ∧
      (r < (76 / 100 : ℝ) * c → Zq f c q ≤ Real.exp H0 - δ0 / 2 + C_exp / q ^ 2) ∧
      ((76 / 100 : ℝ) * c ≤ r →
        Zq f c q ≤ Real.exp H0 - J0 / (2 * q) - (r - mu * c) ^ 2 / 4 - (κ / 2) * Q + C_mas / q ^ 2) := by
    intro q hq n hn f hf s r Q
    have hq_pos : 0 < q := by linarith
    have hq_exp : max 2 (2 * c) ≤ q := max_le (by linarith) (by linarith)
    have hex := hExp n hn f hf c q hc_pos le_rfl hq_exp
    set H : ℝ := ∑ i : Fin n, Real.log (Real.cosh (c * deg1Coeff f i))
    have hprod : expect (fun x => Real.cosh (linPart f c x)) = Real.exp H := by
      rw [hex.2]; dsimp [H]; rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos _)).symm
    have hH_nn : 0 ≤ H := sum_log_cosh_nonneg f c
    have hexp_gap : H0 - H ≤ Real.exp H0 - Real.exp H := by
      -- Since `H ≥ 0`, `exp H ≥ 1`, and `exp(H0 - H) ≥ 1 + (H0 - H)` gives `exp H0 - exp H = exp H * (exp(H0 - H) - 1) ≥ H0 - H`!
      have h1 : 1 + (H0 - H) ≤ Real.exp (H0 - H) := by linarith [Real.add_one_le_exp (H0 - H)]
      have h2 : 1 ≤ Real.exp H := Real.one_le_exp hH_nn
      have h3 : Real.exp H0 = Real.exp H * Real.exp (H0 - H) := by rw [← Real.exp_add]; congr 1; ring
      have h4 : 0 ≤ H0 - H := by linarith [(hstrict n hn f hf).le]
      nlinarith
    have hdef := gaussian_phase_deficit hc f hf
    have hcase1 : r < (76 / 100 : ℝ) * c → Zq f c q ≤ Real.exp H0 - δ0 / 2 + C_exp / q ^ 2 := fun hr_lt => by
      have hd1 := hdef.1 hr_lt
      have hδ0_nn : 0 ≤ δ0 := by positivity
      have hJ_nn : 0 ≤ expect (fun x => linPart f c x ^ 2 * Real.cosh (linPart f c x)) :=
        expect_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le
      have hJ_div : 0 ≤ (1 / (2 * q)) * expect (fun x => linPart f c x ^ 2 * Real.cosh (linPart f c x)) := by positivity
      dsimp only [δ0] at hδ0_nn ⊢
      linarith only [(abs_le.mp hex.1).2, hprod, hexp_gap, hd1, hδ0_nn, hJ_div]
    have hcase2 : (76 / 100 : ℝ) * c ≤ r →
        Zq f c q ≤ Real.exp H0 - J0 / (2 * q) - (r - mu * c) ^ 2 / 4 - (κ / 2) * Q + C_mas / q ^ 2 := fun hr_ge => by
      have hd2 := hdef.2 hr_ge
      have hJl := (abs_le.mp (hJ_lip n f hf)).1
      -- Complete the square: `(C_J / (2 q)) * |r - μ c| ≤ (r - μ c)^2 / 4 + C_J^2 / (4 q^2)`
      have hcs_r : C_J / (2 * q) * |r - mu * c| ≤ (r - mu * c) ^ 2 / 4 + C_J ^ 2 / (4 * q ^ 2) := by
        have hsq : 0 ≤ (|r - mu * c| / 2 - C_J / (2 * q)) ^ 2 := sq_nonneg _
        have h1 : |r - mu * c| ^ 2 = (r - mu * c) ^ 2 := sq_abs _
        have h2 : (|r - mu * c| / 2 - C_J / (2 * q)) ^ 2 =
            (r - mu * c) ^ 2 / 4 - C_J / (2 * q) * |r - mu * c| + C_J ^ 2 / (4 * q ^ 2) := by
          rw [sub_sq, div_pow, h1]; ring
        linarith
      -- Absorb `(C_J / (2 q)) * Q ≤ (κ / 2) * Q` since `q ≥ C_J / κ`
      have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
      have hq_ge_CJ : C_J / κ ≤ q := by
        have h1 : C_J / κ + 1 ≤ q_master := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      have hq_abs_Q : C_J / (2 * q) * Q ≤ (κ / 2) * Q := by
        have h1 : C_J / (2 * q) ≤ κ / 2 := by
          rw [div_le_div_iff₀ (by positivity) two_pos]
          have : C_J ≤ q * κ := (div_le_iff₀ (by positivity : (0 : ℝ) < κ)).mp hq_ge_CJ
          linarith
        exact mul_le_mul_of_nonneg_right h1 hQ_nn
      have hJ_term : J0 / (2 * q) - (1 / (2 * q)) * expect (fun x => linPart f c x ^ 2 * Real.cosh (linPart f c x)) ≤
          C_J / (2 * q) * |r - mu * c| + C_J / (2 * q) * Q := by
        have hmul := mul_le_mul_of_nonneg_left hJl (by positivity : (0 : ℝ) ≤ 1 / (2 * q))
        have heq1 : (1 / (2 * q)) * -(C_J * (|r - mu * c| + Q)) = -(C_J / (2 * q) * |r - mu * c| + C_J / (2 * q) * Q) := by ring
        have heq2 : (1 / (2 * q)) * (expect (fun x => linPart f c x ^ 2 * Real.cosh (linPart f c x)) - J0) =
            (1 / (2 * q)) * expect (fun x => linPart f c x ^ 2 * Real.cosh (linPart f c x)) - J0 / (2 * q) := by ring
        linarith
      have hC_ge : C_exp / q ^ 2 + C_J ^ 2 / (4 * q ^ 2) ≤ C_mas / q ^ 2 := by
        dsimp [C_mas]; rw [add_div, add_div]; have : 0 ≤ 1 / q ^ 2 := by positivity
        linarith [show C_J ^ 2 / 4 / q ^ 2 = C_J ^ 2 / (4 * q ^ 2) by ring]
      linarith [(abs_le.mp hex.1).2]
    refine ⟨?_, hcase1, hcase2⟩
    rcases lt_or_ge r ((76 / 100 : ℝ) * c) with hr_lt | hr_ge
    · have h1 := hcase1 hr_lt
      have hq_ge_J : (J0 + C_J) / δ0 ≤ q := by
        have h1 : (J0 + C_J) / δ0 + 1 ≤ q_master := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      have hJ_le_δ : J0 / (2 * q) ≤ δ0 / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        have : J0 + C_J ≤ q * δ0 := (div_le_iff₀ (by positivity : (0 : ℝ) < δ0)).mp hq_ge_J
        linarith
      have hC_le : C_exp / q ^ 2 ≤ C_mas / q ^ 2 :=
        div_le_div_of_nonneg_right (by dsimp [C_mas]; nlinarith [sq_nonneg C_J]) (sq_nonneg q)
      linarith
    · have h2 := hcase2 hr_ge
      have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
      nlinarith [sq_nonneg (r - mu * c)]
  -- **Part 2**: Assemble `|U_q(c) - (exp(v/2) - J0/(2q))| ≤ C / q^2` and `0 ≤ U_q(c) - B_q(c) ≤ C / q^2`
  have hPart2 : ∃ (C : ℝ) (q1 : ℝ), 0 < C ∧ 4 ≤ q1 ∧ ∀ q : ℝ, q1 ≤ q →
      |Uq c q - Real.exp (v / 2) * (1 - v * (1 + v) / (2 * q))| ≤ C / q ^ 2 ∧
      0 ≤ Uq c q - Bq c q ∧ Uq c q - Bq c q ≤ C / q ^ 2 := by
    refine ⟨C_mas + C_exp, q_master, by positivity, hqm_ge4, fun q hq => ?_⟩
    have hBq := hBq_ge q hq
    have hUq_le : Uq c q ≤ Real.exp H0 - J0 / (2 * q) + C_mas / q ^ 2 := by
      unfold Uq
      refine csSup_le ⟨Zq (dictatorSign (0 : Fin 1) true) c q, 1, Nat.zero_lt_one,
        dictatorSign (0 : Fin 1) true, isBalancedSign_dictatorSign 0 true, rfl⟩ ?_
      rintro _ ⟨n, hn, f, hf, rfl⟩
      exact (hZ_master q hq n hn f hf).1
    have hUq_bdd : BddAbove {w : ℝ | ∃ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ),
        IsBalancedSign f ∧ w = Zq f c q} :=
      ⟨Real.exp H0 - J0 / (2 * q) + C_mas / q ^ 2, by
        rintro _ ⟨n, hn, f, hf, rfl⟩; exact (hZ_master q hq n hn f hf).1⟩
    have hBq_le_Uq : Bq c q ≤ Uq c q := by
      unfold Bq
      refine csSup_le ⟨Zq (majSign 1) c q, 1, ⟨0, rfl⟩, rfl⟩ ?_
      rintro _ ⟨m, hm_odd, rfl⟩
      have hm_pos : 0 < m := by rcases hm_odd with ⟨k, rfl⟩; omega
      exact le_csSup hUq_bdd ⟨m, hm_pos, majSign m, isBalancedSign_majSign hm_odd, rfl⟩
    have htarget : Real.exp (v / 2) * (1 - v * (1 + v) / (2 * q)) = Real.exp H0 - J0 / (2 * q) := by
      rw [hv_half]; dsimp [J0]; ring
    rw [htarget]
    have hC1 : C_mas / q ^ 2 ≤ (C_mas + C_exp) / q ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg q)
    have hC2 : C_exp / q ^ 2 ≤ (C_mas + C_exp) / q ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg q)
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith [add_div C_mas C_exp (q ^ 2)]⟩
  -- **Part 3**: Fourier-support rigidity
  have hPart3 : ∀ (A : ℝ), 0 ≤ A →
      ∃ (C1 C2 C3 C4 q2 : ℝ), 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧ 4 ≤ q2 ∧
        ∀ (q : ℝ), q2 ≤ q → ∀ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ), IsBalancedSign f →
          Uq c q - Zq f c q ≤ A / q ^ 2 →
            |W1 f - 2 / Real.pi| ≤ C1 / q ∧
            (∑ i : Fin n, deg1Coeff f i ^ 4) ≤ C2 / q ^ 2 ∧
            (∀ i : Fin n, |deg1Coeff f i| ≤ C3 / Real.sqrt q) ∧
            C4 * q ^ 2 ≤ ((Finset.univ.filter (fun i : Fin n => deg1Coeff f i ≠ 0)).card : ℝ) := by
    intro A hA
    set B := A + C_mas + C_exp
    have hB_pos : 0 < B := by positivity
    set K_r : ℝ := 2 * Real.sqrt B
    set K_Q : ℝ := 2 * B / κ
    set C2 : ℝ := (Real.tanh c)⁻¹ ^ 4 * K_Q
    set C1 : ℝ := (2 * c * K_r + (2 / 3 : ℝ) * c ^ 4 * C2) / c ^ 2
    set C3 : ℝ := C2 ^ ((1 : ℝ) / 4)
    set q2 : ℝ := max (max q_master (2 * J0 / δ0 + 1)) (max (Real.sqrt (4 * (A + 2 * C_exp) / δ0) + 1) (Real.pi * C1 + 1))
    set C4 : ℝ := (1 / Real.pi) ^ 2 / C2
    have hC2_pos : 0 < C2 := by positivity
    have hC1_pos : 0 < C1 := by positivity
    have hC3_pos : 0 < C3 := Real.rpow_pos_of_pos hC2_pos _
    have hC4_pos : 0 < C4 := by positivity
    have hq2_ge4 : 4 ≤ q2 := le_trans hqm_ge4 (le_trans (le_max_left _ _) (le_max_left _ _))
    refine ⟨C1, C2, C3, C4, q2, hC1_pos, hC2_pos, hC3_pos, hC4_pos, hq2_ge4, fun q hq n hn f hf hnear => ?_⟩
    have hq_m : q_master ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
    have hq_pos : 0 < q := by linarith
    have hBq := hBq_ge q hq_m
    have hUq_bdd : BddAbove {w : ℝ | ∃ (n : ℕ) (_ : 0 < n) (f : BoolCube n → ℝ),
        IsBalancedSign f ∧ w = Zq f c q} :=
      ⟨Real.exp H0 - J0 / (2 * q) + C_mas / q ^ 2, by
        rintro _ ⟨n', hn', f', hf', rfl⟩; exact (hZ_master q hq_m n' hn' f' hf').1⟩
    have hBq_le_Uq : Bq c q ≤ Uq c q := by
      unfold Bq
      refine csSup_le ⟨Zq (majSign 1) c q, 1, ⟨0, rfl⟩, rfl⟩ ?_
      rintro _ ⟨m, hm_odd, rfl⟩
      have hm_pos : 0 < m := by rcases hm_odd with ⟨k, rfl⟩; omega
      exact le_csSup hUq_bdd ⟨m, hm_pos, majSign m, isBalancedSign_majSign hm_odd, rfl⟩
    have hZ_lo : Real.exp H0 - J0 / (2 * q) - (A + C_exp) / q ^ 2 ≤ Zq f c q := by
      rw [add_div]; linarith
    set s : Fin n → ℝ := fun i => Real.tanh (c * deg1Coeff f i)
    set r : ℝ := Real.sqrt (∑ i : Fin n, s i ^ 2)
    set Q : ℝ := ∑ i : Fin n, s i ^ 4
    have hm := hZ_master q hq_m n hn f hf
    -- First rule out `r < (76 / 100) * c`
    have hr_ge : (76 / 100 : ℝ) * c ≤ r := by
      by_contra hr_lt; push Not at hr_lt
      have h1 := hm.2.1 hr_lt
      have hq_ge_2J : 2 * J0 / δ0 ≤ q := by
        have h2J : 2 * J0 / δ0 + 1 ≤ q2 := le_trans (le_max_right _ _) (le_max_left _ _)
        linarith
      have hJ_le : J0 / (2 * q) ≤ δ0 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 2 * J0 ≤ q * δ0 := (div_le_iff₀ (by positivity : (0 : ℝ) < δ0)).mp hq_ge_2J
        linarith
      have hq_big : Real.sqrt (4 * (A + 2 * C_exp) / δ0) < q := by
        have hsqq : Real.sqrt (4 * (A + 2 * C_exp) / δ0) + 1 ≤ q2 := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      have hq2_gt : 4 * (A + 2 * C_exp) / δ0 < q ^ 2 := by
        have := pow_lt_pow_left₀ hq_big (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at this
      have hA_small : (A + 2 * C_exp) / q ^ 2 < δ0 / 4 := by
        rw [div_lt_iff₀ (sq_pos_of_pos hq_pos)]
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ0)).mp hq2_gt
        linarith
      have hA_eq : (A + C_exp) / q ^ 2 + C_exp / q ^ 2 = (A + 2 * C_exp) / q ^ 2 := by ring
      linarith
    have h2 := hm.2.2 hr_ge
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
    have hdef_le : (r - mu * c) ^ 2 / 4 + (κ / 2) * Q ≤ B / q ^ 2 := by
      dsimp [B]; rw [add_div, add_div]; linarith
    have hr_bd : |r - mu * c| ≤ K_r / q := by
      have hQ_term : 0 ≤ (κ / 2) * Q := mul_nonneg (by positivity) hQ_nn
      have hsq : (r - mu * c) ^ 2 ≤ 4 * B / q ^ 2 := by
        linarith only [hdef_le, hQ_term, show 4 * (B / q ^ 2) = 4 * B / q ^ 2 by ring]
      have : |r - mu * c| ^ 2 ≤ (K_r / q) ^ 2 := by
        rw [sq_abs, div_pow]; dsimp [K_r]; rw [mul_pow, Real.sq_sqrt hB_pos.le]; linarith only [hsq]
      nlinarith [abs_nonneg (r - mu * c), div_nonneg (show 0 ≤ K_r by positivity) hq_pos.le]
    have hQ_bd : Q ≤ K_Q / q ^ 2 := by
      have h1 : (κ / 2) * Q ≤ B / q ^ 2 := by linarith only [hdef_le, sq_nonneg (r - mu * c)]
      dsimp [K_Q]; rw [div_div, le_div_iff₀ (by positivity)]
      have h2 := (le_div_iff₀ (sq_pos_of_pos hq_pos)).mp h1
      have h3 : Q * (κ * q ^ 2) = 2 * (κ / 2 * Q * q ^ 2) := by ring
      rw [h3]; linarith only [h2]
    -- Transfer `Q` to `∑ a_i^4 ≤ C2 / q^2`
    have hW1 : ∑ i : Fin n, deg1Coeff f i ^ 2 ≤ 1 := W1_le_one hf
    have ha4_le : ∑ i : Fin n, deg1Coeff f i ^ 4 ≤ C2 / q ^ 2 := by
      have hle_Q : ∑ i : Fin n, deg1Coeff f i ^ 4 ≤ (Real.tanh c)⁻¹ ^ 4 * Q := by
        dsimp [Q]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        have hai : |deg1Coeff f i| ≤ 1 := by
          have hsq : deg1Coeff f i ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (f := fun j => deg1Coeff f j ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hW1
          nlinarith [sq_abs (deg1Coeff f i), abs_nonneg (deg1Coeff f i)]
        have h1 := abs_le_ratio_mul_abs_tanh hc_pos (u := c * deg1Coeff f i) (by rw [abs_mul, abs_of_pos hc_pos]; nlinarith)
        rw [abs_mul, abs_of_pos hc_pos] at h1
        have h2 : |deg1Coeff f i| ≤ (Real.tanh c)⁻¹ * |s i| := by
          dsimp [s]; rw [div_mul_eq_mul_div, le_div_iff₀ hth_c_pos] at h1
          rw [inv_mul_eq_div, le_div_iff₀ hth_c_pos]; nlinarith
        have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 4
        have ha4 : |deg1Coeff f i| ^ 4 = deg1Coeff f i ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        have hs4 : |s i| ^ 4 = s i ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        rw [ha4, mul_pow, hs4] at h4; exact h4
      calc ∑ i : Fin n, deg1Coeff f i ^ 4
          ≤ (Real.tanh c)⁻¹ ^ 4 * Q := hle_Q
        _ ≤ (Real.tanh c)⁻¹ ^ 4 * (K_Q / q ^ 2) := mul_le_mul_of_nonneg_left hQ_bd (by positivity)
        _ = C2 / q ^ 2 := by dsimp [C2]; ring
    -- Transfer `|r - μ c|` and `∑ a_i^4` to `|W1 f - 2 / π| ≤ C1 / q`
    have hW1_bd : |W1 f - 2 / Real.pi| ≤ C1 / q := by
      have hvf_eq : ∑ i : Fin n, (c * deg1Coeff f i) ^ 2 = c ^ 2 * W1 f := by
        unfold W1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hr2 : r ^ 2 = ∑ i : Fin n, s i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hvf_sub_r2 : 0 ≤ c ^ 2 * W1 f - r ^ 2 ∧ c ^ 2 * W1 f - r ^ 2 ≤ (2 / 3 : ℝ) * c ^ 4 * ∑ i : Fin n, deg1Coeff f i ^ 4 := by
        rw [← hvf_eq, hr2, ← Finset.sum_sub_distrib, Finset.mul_sum]
        constructor
        · refine Finset.sum_nonneg fun i _ => ?_
          have h1 := (hyp_quartic_bounds (c * deg1Coeff f i)).2.2.2
          have h4 : 1 - 1 / Real.cosh (c * deg1Coeff f i) ^ 2 = s i ^ 2 := by
            dsimp [s]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos _).ne']; linarith [Real.cosh_sq_sub_sinh_sq (c * deg1Coeff f i)]
          rw [h4] at h1
          by_cases hu0 : c * deg1Coeff f i = 0
          · simp [s, hu0]
          · have hpos : 0 < (c * deg1Coeff f i) ^ 2 := sq_pos_of_ne_zero hu0
            nlinarith [show (c * deg1Coeff f i) ^ 4 = (c * deg1Coeff f i) ^ 2 * (c * deg1Coeff f i) ^ 2 by ring]
        · refine Finset.sum_le_sum fun i _ => ?_
          have h1 := (hyp_quartic_bounds (c * deg1Coeff f i)).2.1.2
          have hsq := sq_nonneg (c * deg1Coeff f i - s i)
          dsimp [s] at hsq ⊢; linarith [show (c * deg1Coeff f i) ^ 4 = c ^ 4 * deg1Coeff f i ^ 4 by ring]
      have hr_le_c : r ≤ c := by
        have : r ^ 2 ≤ c ^ 2 := by
          have : c ^ 2 * W1 f ≤ c ^ 2 := by nlinarith [show W1 f ≤ 1 from hW1]
          linarith [hvf_sub_r2.1]
        nlinarith [Real.sqrt_nonneg (∑ i : Fin n, s i ^ 2)]
      have hmu_c_le : mu * c ≤ c := by have := mu_lt_hi; nlinarith
      have hdiff_c2 : |c ^ 2 * (W1 f - 2 / Real.pi)| ≤ (2 * c * K_r + (2 / 3 : ℝ) * c ^ 4 * C2) / q := by
        have hv_eq : c ^ 2 * (2 / Real.pi) = (mu * c) ^ 2 := by
          rw [mul_pow]; unfold mu; rw [Real.sq_sqrt (by positivity)]; ring
        have hsplit : c ^ 2 * (W1 f - 2 / Real.pi) = (c ^ 2 * W1 f - r ^ 2) + (r ^ 2 - (mu * c) ^ 2) := by
          rw [mul_sub, hv_eq]; ring
        rw [hsplit]
        have h1 : |c ^ 2 * W1 f - r ^ 2| ≤ (2 / 3 : ℝ) * c ^ 4 * C2 / q := by
          rw [abs_of_nonneg hvf_sub_r2.1]
          have hq1 : 1 / q ^ 2 ≤ 1 / q := div_le_div_of_nonneg_left zero_le_one hq_pos (by nlinarith)
          calc c ^ 2 * W1 f - r ^ 2
              ≤ (2 / 3 : ℝ) * c ^ 4 * (C2 / q ^ 2) :=
                le_trans hvf_sub_r2.2 (mul_le_mul_of_nonneg_left ha4_le (by positivity))
            _ = (2 / 3 : ℝ) * c ^ 4 * C2 * (1 / q ^ 2) := by ring
            _ ≤ (2 / 3 : ℝ) * c ^ 4 * C2 * (1 / q) := mul_le_mul_of_nonneg_left hq1 (by positivity)
            _ = (2 / 3 : ℝ) * c ^ 4 * C2 / q := by ring
        have h2 : |r ^ 2 - (mu * c) ^ 2| ≤ 2 * c * K_r / q := by
          rw [show r ^ 2 - (mu * c) ^ 2 = (r + mu * c) * (r - mu * c) by ring, abs_mul,
            abs_of_nonneg (by have := mu_gt_lo; nlinarith [Real.sqrt_nonneg (∑ i : Fin n, s i ^ 2)])]
          calc (r + mu * c) * |r - mu * c|
              ≤ (2 * c) * (K_r / q) := mul_le_mul (by linarith) hr_bd (abs_nonneg _) (by positivity)
            _ = 2 * c * K_r / q := by ring
        linarith [abs_add_le (c ^ 2 * W1 f - r ^ 2) (r ^ 2 - (mu * c) ^ 2),
          add_div (2 * c * K_r) ((2 / 3 : ℝ) * c ^ 4 * C2) q]
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hc_pos)] at hdiff_c2
      have hdiv := div_le_div_of_nonneg_right hdiff_c2 (sq_pos_of_pos hc_pos).le
      rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hc_pos).ne'] at hdiv
      dsimp [C1]; linarith [show (2 * c * K_r + (2 / 3 : ℝ) * c ^ 4 * C2) / q / c ^ 2 =
        (2 * c * K_r + (2 / 3 : ℝ) * c ^ 4 * C2) / c ^ 2 / q by ring]
    -- `max_i |a_i| ≤ C3 / √q`
    have hmax_bd : ∀ i : Fin n, |deg1Coeff f i| ≤ C3 / Real.sqrt q := fun i => by
      have h4 : |deg1Coeff f i| ^ 4 ≤ C2 / q ^ 2 := by
        have h1 : |deg1Coeff f i| ^ 4 = deg1Coeff f i ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        rw [h1]
        exact le_trans (Finset.single_le_sum (f := fun j => deg1Coeff f j ^ 4) (fun _ _ => by positivity)
          (Finset.mem_univ i)) ha4_le
      have hpow4 : (C3 / Real.sqrt q) ^ 4 = C2 / q ^ 2 := by
        rw [div_pow]
        have h1 : C3 ^ 4 = C2 := by
          dsimp [C3]; rw [← Real.rpow_natCast, ← Real.rpow_mul hC2_pos.le]; norm_num
        have h2 : (Real.sqrt q) ^ 4 = q ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hq_pos.le]
        rw [h1, h2]
      rw [← hpow4] at h4
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)
      linarith
    -- Support size `|{i | a_i ≠ 0}| ≥ C4 * q^2` via Cauchy-Schwarz `(∑ a_i^2)^2 ≤ N * ∑ a_i^4`
    have hsupp_bd : C4 * q ^ 2 ≤ ((Finset.univ.filter (fun i : Fin n => deg1Coeff f i ≠ 0)).card : ℝ) := by
      let S := Finset.univ.filter (fun i : Fin n => deg1Coeff f i ≠ 0)
      have hW1_ge : 1 / Real.pi ≤ W1 f := by
        have hq_ge_pi : Real.pi * C1 < q := by
          have hpiC : Real.pi * C1 + 1 ≤ q2 := le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        have hC1_small : C1 / q < 1 / Real.pi := by
          rw [div_lt_div_iff₀ hq_pos Real.pi_pos]; linarith
        linarith only [(abs_le.mp hW1_bd).1, hC1_small, show 2 / Real.pi - 1 / Real.pi = 1 / Real.pi by ring]
      have hcs : W1 f ^ 2 ≤ (S.card : ℝ) * ∑ i : Fin n, deg1Coeff f i ^ 4 := by
        have hsum_S : W1 f = ∑ i ∈ S, (1 : ℝ) * deg1Coeff f i ^ 2 := by
          unfold W1; simp_rw [one_mul]
          rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n => deg1Coeff f i ≠ 0) Finset.univ)]
          intro i _ hi; simp at hi; simp [hi]
        rw [hsum_S]
        have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ : Fin n => (1 : ℝ)) (fun i => deg1Coeff f i ^ 2)
        have h1 : ∑ _i ∈ S, (1 : ℝ) ^ 2 = (S.card : ℝ) := by simp
        have h2 : ∑ i ∈ S, (deg1Coeff f i ^ 2) ^ 2 = ∑ i : Fin n, deg1Coeff f i ^ 4 := by
          have heq : ∀ i : Fin n, (deg1Coeff f i ^ 2) ^ 2 = deg1Coeff f i ^ 4 := fun i => by ring
          simp_rw [heq]
          rw [Finset.sum_subset (Finset.filter_subset (fun i : Fin n => deg1Coeff f i ≠ 0) Finset.univ)]
          intro i _ hi; simp at hi; simp [hi]
        rw [h1, h2] at h; exact h
      have hW1_sq : (1 / Real.pi) ^ 2 ≤ W1 f ^ 2 := pow_le_pow_left₀ (by positivity) hW1_ge 2
      have h1 : (1 / Real.pi) ^ 2 ≤ (S.card : ℝ) * (C2 / q ^ 2) :=
        le_trans hW1_sq (le_trans hcs (mul_le_mul_of_nonneg_left ha4_le (Nat.cast_nonneg _)))
      dsimp [C4]
      rw [div_mul_eq_mul_div, div_le_iff₀ hC2_pos]
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg q)
      have heq : (S.card : ℝ) * (C2 / q ^ 2) * q ^ 2 = (S.card : ℝ) * C2 := by field_simp [hq_pos.ne']
      linarith
    exact ⟨hW1_bd, ha4_le, hmax_bd, hsupp_bd⟩
  exact ⟨⟨hV_eq, hstrict, hm_tend⟩, hPart2, hPart3⟩

end InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes
