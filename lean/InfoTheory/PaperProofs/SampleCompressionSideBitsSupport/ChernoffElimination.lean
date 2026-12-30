import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.RunPairingCodec
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.CitedInputs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-! Theorem 1 (Sharpened Zero-Side-Bits Conversion and Asymptotic Side-Bit Optimality)
and Corollary 1 (Linear Equivalence and Zero-Side-Bits Transfer). -/

namespace InfoTheory.PaperProofs.SampleCompressionSideBits

open Finset
open scoped BigOperators

/-- Monotonicity of `AdmitsCompression` in the sample size `k`. -/
theorem admitsCompression_mono_k {X : Type*} {C : Set (X → Bool)} {k₁ k₂ b : ℕ}
    (hk : k₁ ≤ k₂) (h : AdmitsCompression C k₁ b) : AdmitsCompression C k₂ b := by
  obtain ⟨decode, hd⟩ := h
  refine ⟨fun T j => if hT : T.1.points.card ≤ k₁ then decode ⟨T.1, hT⟩ j else fun _ => false, ?_⟩
  intro S hS
  obtain ⟨⟨T, hTk⟩, j, hsub, hcons⟩ := hd S hS
  refine ⟨⟨T, hTk.trans hk⟩, j, hsub, ?_⟩
  simpa [hTk] using hcons

/-- Monotonicity of `AdmitsCompression` in the side-information budget `b`. -/
theorem admitsCompression_mono_b {X : Type*} {C : Set (X → Bool)} {k b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) (h : AdmitsCompression C k b₁) : AdmitsCompression C k b₂ := by
  obtain ⟨decode, hd⟩ := h
  refine ⟨fun T j => if hj : j.val < 2 ^ b₁ then decode T ⟨j.val, hj⟩ else fun _ => false, ?_⟩
  intro S hS
  obtain ⟨T, j, hsub, hcons⟩ := hd S hS
  have hpow : 2 ^ b₁ ≤ 2 ^ b₂ := Nat.pow_le_pow_right (by decide) hb
  refine ⟨T, ⟨j.val, lt_of_lt_of_le j.2 hpow⟩, hsub, ?_⟩
  simpa [j.2] using hcons

/-- Chernoff-tilt parameter `ρ(x) = (1 + 2x) / 2`. -/
noncomputable def rhoTilt (x : ℝ) : ℝ := (1 + 2 * x) / 2

/-- Chernoff-tilt `k`-coefficient `α(x) = log₂(1/x) / (1 - log₂(1 + 2x))`. -/
noncomputable def alphaTilt (x : ℝ) : ℝ := log2 (1 / x) / (1 - log2 (1 + 2 * x))

/-- Chernoff-tilt `b`-coefficient `β(x) = 1 / (1 - log₂(1 + 2x))`. -/
noncomputable def betaTilt (x : ℝ) : ℝ := 1 / (1 - log2 (1 + 2 * x))

lemma log2_pos_of_gt_one {y : ℝ} (hy : 1 < y) : 0 < log2 y :=
  div_pos (Real.log_pos hy) (Real.log_pos (by norm_num))

lemma one_sub_log2_eq_neg_log2_rho {x : ℝ} (hx : 0 < x) :
    1 - log2 (1 + 2 * x) = log2 (1 / rhoTilt x) := by
  have h1 : 0 < 1 + 2 * x := by linarith
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold log2 rhoTilt
  rw [one_div, inv_div, Real.log_div (by norm_num) (ne_of_gt h1)]
  field_simp

lemma one_sub_log2_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    0 < 1 - log2 (1 + 2 * x) := by
  rw [one_sub_log2_eq_neg_log2_rho hx0]
  apply log2_pos_of_gt_one
  unfold rhoTilt
  rw [one_div, inv_div]
  have h1 : 0 < 1 + 2 * x := by linarith
  rw [one_lt_div h1]
  linarith

lemma rhoTilt_pos {x : ℝ} (hx : 0 < x) : 0 < rhoTilt x := by
  unfold rhoTilt; linarith

lemma rhoTilt_lt_one {x : ℝ} (hx : x < 1 / 2) : rhoTilt x < 1 := by
  unfold rhoTilt; linarith

lemma alphaTilt_gt_four {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    4 < alphaTilt x := by
  have hden : 0 < 1 - log2 (1 + 2 * x) := one_sub_log2_pos hx0 hx1
  unfold alphaTilt
  rw [lt_div_iff₀ hden]
  have hpoly : 16 * x < (1 + 2 * x) ^ 4 := by
    have hsq1 : 0 ≤ (4 * x ^ 2 + 4 * x - 1) ^ 2 := sq_nonneg _
    have hsq2 : 0 < 16 * x ^ 2 := by positivity
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (16 * x) < Real.log ((1 + 2 * x) ^ 4) :=
    Real.log_lt_log (by positivity) hpoly
  rw [Real.log_mul (by norm_num) (ne_of_gt hx0), Real.log_pow,
    show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow] at hlog
  push_cast at hlog
  unfold log2
  rw [one_div, Real.log_inv]
  have hdiv : (4 * Real.log 2 + Real.log x) / Real.log 2 <
      (4 * Real.log (1 + 2 * x)) / Real.log 2 :=
    div_lt_div_of_pos_right hlog hlog2
  have hsimp : (4 * Real.log 2 + Real.log x) / Real.log 2 = 4 + Real.log x / Real.log 2 := by
    field_simp
  have hsimp2 : (4 * Real.log (1 + 2 * x)) / Real.log 2 = 4 * (Real.log (1 + 2 * x) / Real.log 2) := by
    ring
  rw [hsimp, hsimp2] at hdiv
  rw [neg_div]
  linarith

lemma betaTilt_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) : 0 < betaTilt x := by
  unfold betaTilt
  exact div_pos one_pos (one_sub_log2_pos hx0 hx1)

/-- Chernoff tilt bound on the binomial sum `∑_{i=0}^k C(n, i) 2^i`. -/
theorem chernoff_binom_sum_le {n k : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hkn : k ≤ n) :
    (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * 2 ^ i) ≤
      x ^ (-(k : ℤ)) * (1 + 2 * x) ^ n := by
  have hsum_le :
      (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * 2 ^ i) ≤
      x ^ (-(k : ℤ)) * ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * (2 * x) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : (1 : ℝ) ≤ x ^ i * x ^ (-(k : ℤ)) := by
      rw [← zpow_natCast x i, ← zpow_add₀ (ne_of_gt hx0)]
      have hexp : (i : ℤ) + -(k : ℤ) = -((k - i : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast]
      exact (one_le_inv₀ (pow_pos hx0 _)).mpr (pow_le_one₀ hx0.le hx1)
    have hnonneg : 0 ≤ (n.choose i : ℝ) * 2 ^ i := by positivity
    calc (n.choose i : ℝ) * 2 ^ i
      _ = ((n.choose i : ℝ) * 2 ^ i) * 1 := (mul_one _).symm
      _ ≤ ((n.choose i : ℝ) * 2 ^ i) * (x ^ i * x ^ (-(k : ℤ))) :=
          mul_le_mul_of_nonneg_left h1 hnonneg
      _ = x ^ (-(k : ℤ)) * ((n.choose i : ℝ) * (2 * x) ^ i) := by rw [mul_pow]; ring
  have hpart :
      (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * (2 * x) ^ i) ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * x) ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
  have hbinom :
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * x) ^ i) = (1 + 2 * x) ^ n := by
    rw [add_comm 1 (2 * x), add_pow]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm]
  calc (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * 2 ^ i)
    _ ≤ x ^ (-(k : ℤ)) * ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * (2 * x) ^ i := hsum_le
    _ ≤ x ^ (-(k : ℤ)) * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * x) ^ i :=
        mul_le_mul_of_nonneg_left hpart (by positivity)
    _ = x ^ (-(k : ℤ)) * (1 + 2 * x) ^ n := by rw [hbinom]

/-- Appendix A.1: exact verification that `α(1/10) < 4.51`. -/
theorem alphaTilt_one_tenth_lt : alphaTilt (1 / 10) < 451 / 100 := by
  have hden : 0 < 1 - log2 (1 + 2 * (1 / 10 : ℝ)) := one_sub_log2_pos (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold alphaTilt
  rw [div_lt_iff₀ hden, one_sub_log2_eq_neg_log2_rho (by norm_num)]
  have hrho : 1 / rhoTilt (1 / 10) = 5 / 3 := by unfold rhoTilt; norm_num
  rw [hrho, show (1 : ℝ) / (1 / 10) = 10 by norm_num]
  unfold log2
  rw [mul_div_assoc', div_lt_div_iff_of_pos_right hlog2]
  -- Take logs of two small-exponent inequalities (max exponent 10):
  --   (1) 10^10 < (5/3)^45 * (104/100)   (from 4 * 3^9 < 1.0078 * 5^7 and 1.0078^5 < 1.04)
  --   (2) (104/100)^10 < 5/3
  have hc1 : (4 : ℝ) * 3 ^ 9 < (10078 / 10000 : ℝ) * 5 ^ 7 := by norm_num
  have hc3 : (10078 / 10000 : ℝ) ^ 5 < 104 / 100 := by norm_num
  have h104 : (104 / 100 : ℝ) ^ 10 < 5 / 3 := by norm_num
  have hl1 : Real.log ((4 : ℝ) * 3 ^ 9) < Real.log ((10078 / 10000 : ℝ) * 5 ^ 7) :=
    Real.log_lt_log (by positivity) hc1
  have hl3 : Real.log ((10078 / 10000 : ℝ) ^ 5) < Real.log (104 / 100) :=
    Real.log_lt_log (by positivity) hc3
  have hl104 : Real.log ((104 / 100 : ℝ) ^ 10) < Real.log (5 / 3) :=
    Real.log_lt_log (by positivity) h104
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow, Real.log_pow] at hl1
  rw [Real.log_pow] at hl3 hl104
  push_cast at hl1 hl3 hl104
  have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog53 : Real.log (5 / 3) = Real.log 5 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [hlog53] at hl104 ⊢
  rw [hlog10]
  linarith

/-- Appendix A.1: exact integer verification that `β(1/10) < 1.36`. -/
theorem betaTilt_one_tenth_lt : betaTilt (1 / 10) < 136 / 100 := by
  have hden : 0 < 1 - log2 (1 + 2 * (1 / 10 : ℝ)) := one_sub_log2_pos (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold betaTilt
  rw [div_lt_iff₀ hden]
  rw [one_sub_log2_eq_neg_log2_rho (by norm_num)]
  have hrho : 1 / rhoTilt (1 / 10) = 5 / 3 := by unfold rhoTilt; norm_num
  rw [hrho]
  unfold log2
  rw [mul_div_assoc', lt_div_iff₀ hlog2]
  have hint : (2 : ℝ) ^ 25 * 3 ^ 34 < 5 ^ 34 := by norm_num
  have hpow : (2 : ℝ) ^ 25 < (5 / 3 : ℝ) ^ 34 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact hint
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- For any `ε > 0`, there exists `x ∈ (0, 7/16]` such that `β(x) ≤ 1 + ε`. -/
theorem exists_tilt_beta_le {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 7 / 16 ∧ betaTilt x ≤ 1 + ε := by
  -- Choose x = min (7/16) ((2 ^ (ε / (1 + ε)) - 1) / 2)
  let δ := ε / (1 + ε)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h2δ : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ0
  let x := min (7 / 16 : ℝ) (((2 : ℝ) ^ δ - 1) / 2)
  have hx0 : 0 < x := lt_min (by norm_num) (by linarith)
  have hx7 : x ≤ 7 / 16 := min_le_left _ _
  have hx1 : x < 1 / 2 := lt_of_le_of_lt hx7 (by norm_num)
  refine ⟨x, hx0, hx7, ?_⟩
  have hden : 0 < 1 - log2 (1 + 2 * x) := one_sub_log2_pos hx0 hx1
  unfold betaTilt
  rw [div_le_iff₀ hden]
  have h12x : 1 + 2 * x ≤ (2 : ℝ) ^ δ := by
    have : x ≤ ((2 : ℝ) ^ δ - 1) / 2 := min_le_right _ _
    linarith
  have hlog : log2 (1 + 2 * x) ≤ δ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold log2
    rw [div_le_iff₀ hlog2]
    have hl := Real.log_le_log (by linarith) h12x
    rwa [Real.log_rpow (by norm_num)] at hl
  have h1sub : 1 - δ ≤ 1 - log2 (1 + 2 * x) := by linarith
  have hprod : (1 + ε) * (1 - δ) = 1 := by
    dsimp only [δ]
    field_simp
    ring
  nlinarith

/-- Theorem 1(a): trivial and pure side-information regimes. -/
theorem zero_side_bits_conversion_part_a {X : Type*} {C : Set (X → Bool)} {b : ℕ}
    (hcomp : AdmitsCompression C 0 b) :
    (b = 0 → AdmitsCompression C 0 0) ∧ (1 ≤ b → AdmitsCompression C (2 * b) 0) := by
  refine ⟨fun hb => hb ▸ hcomp, fun hb => ?_⟩
  let n := b + 1
  have hn : 2 ≤ n := by omega
  have hk : 0 ≤ n - 2 := by omega
  have hload : hallLoad 0 b n ≤ 1 := by
    unfold hallLoad
    have hnum : (∑ i ∈ Finset.range 1, (n.choose i : ℝ) * 2 ^ i) = 1 := by simp
    rw [hnum, mul_one]
    have hpos : 0 < (2 : ℝ) ^ n - (2 : ℝ) ^ 1 :=
      sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))
    rw [div_le_one hpos]
    have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ b := by
      simp [n, pow_succ, mul_comm]
    have h2b : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
      calc (2 : ℝ) = 2 ^ (1 : ℕ) := by simp
        _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
    linarith
  have hres := run_pairing_codec_of_hallLoad hn hk hload hcomp
  have heq : 2 * n - 2 = 2 * b := by omega
  rwa [heq] at hres

/-- Theorem 1(c): Chernoff-tilt Pareto frontier for all `x ∈ (0, 7/16]`, `k ≥ 1`, `b ≥ 0`. -/
theorem zero_side_bits_conversion_frontier {X : Type*} {C : Set (X → Bool)} {k b : ℕ}
    (hk : 1 ≤ k) (hcomp : AdmitsCompression C k b)
    {x : ℝ} (hx0 : 0 < x) (hx7 : x ≤ 7 / 16) :
    AdmitsCompression C (2 * ⌈alphaTilt x * k + betaTilt x * b⌉₊) 0 := by
  have hx1 : x < 1 / 2 := lt_of_le_of_lt hx7 (by norm_num)
  have hα4 : 4 < alphaTilt x := alphaTilt_gt_four hx0 hx1
  have hβ0 : 0 < betaTilt x := betaTilt_pos hx0 hx1
  let m := ⌈alphaTilt x * k + betaTilt x * b⌉₊
  let n := m + 1
  have hmk : 4 * k < m := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have h1 : (4 * k : ℝ) < alphaTilt x * k + betaTilt x * b := by
      have : 0 ≤ betaTilt x * b := by positivity
      nlinarith
    have h2 : (4 * k : ℝ) < (m : ℝ) := lt_of_lt_of_le h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hn_ge_k5 : k + 5 ≤ n := by dsimp only [n]; omega
  have hn2 : 2 ≤ n := by omega
  have hkn : k ≤ n - 2 := by omega
  -- Bound the Hall load L_max(k, b, n) ≤ 1
  have hload : hallLoad k b n ≤ 1 := by
    have hden_pos : 0 < (2 : ℝ) ^ n - (2 : ℝ) ^ (1 + k) :=
      sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))
    unfold hallLoad
    rw [div_le_one hden_pos]
    -- Show (2^n - 2^(1+k)) ≥ (15/16) * 2^n
    have hf : (15 / 16 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n - (2 : ℝ) ^ (1 + k) := by
      have hpow : (2 : ℝ) ^ (1 + k) * 16 ≤ (2 : ℝ) ^ n := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    -- Show ρ(x) ≤ 15/16
    have hrho_le : rhoTilt x ≤ 15 / 16 := by unfold rhoTilt; linarith
    -- Show 2^b * x^(-k) * ρ(x)^m ≤ 1
    have hchernoff_exp : (2 : ℝ) ^ b * x ^ (-(k : ℤ)) * (rhoTilt x) ^ m ≤ 1 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hden_log : 0 < 1 - log2 (1 + 2 * x) := one_sub_log2_pos hx0 hx1
      have hm_ge : alphaTilt x * k + betaTilt x * b ≤ (m : ℝ) := Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_right hm_ge hden_log.le
      have hsimp : (alphaTilt x * k + betaTilt x * b) * (1 - log2 (1 + 2 * x)) =
          (k : ℝ) * log2 (1 / x) + (b : ℝ) := by
        have hne : 1 - log2 (1 + 2 * x) ≠ 0 := ne_of_gt hden_log
        unfold alphaTilt betaTilt
        rw [add_mul, mul_right_comm _ (k : ℝ), mul_right_comm _ (b : ℝ),
          div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]
        ring
      rw [hsimp, one_sub_log2_eq_neg_log2_rho hx0] at hmul
      -- Multiply by log 2 > 0
      have hmul2 := mul_le_mul_of_nonneg_right hmul hlog2.le
      unfold log2 at hmul2
      have hlog_lhs : ((k : ℝ) * (Real.log (1 / x) / Real.log 2) + (b : ℝ)) * Real.log 2 =
          (k : ℝ) * (-Real.log x) + (b : ℝ) * Real.log 2 := by
        rw [one_div, Real.log_inv]
        field_simp
      have hlog_rhs : (m : ℝ) * (Real.log (1 / rhoTilt x) / Real.log 2) * Real.log 2 =
          (m : ℝ) * (-Real.log (rhoTilt x)) := by
        rw [one_div, Real.log_inv]
        field_simp
      rw [hlog_lhs, hlog_rhs] at hmul2
      have hlog_tot : Real.log ((2 : ℝ) ^ b * x ^ (-(k : ℤ)) * (rhoTilt x) ^ m) ≤ 0 := by
        have hrho_p : 0 < rhoTilt x := rhoTilt_pos hx0
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_zpow, Real.log_pow]
        push_cast
        linarith
      have hpos_lhs : 0 < (2 : ℝ) ^ b * x ^ (-(k : ℤ)) * (rhoTilt x) ^ m := by
        have := rhoTilt_pos hx0
        positivity
      simpa using (Real.log_le_iff_le_exp hpos_lhs).mp hlog_tot
    -- Combine Chernoff bound with ρ(x) ≤ 15/16
    have hbin := chernoff_binom_sum_le (n := n) (k := k) hx0 (le_of_lt (lt_trans hx1 (by norm_num)))
      (by omega)
    have hnum : (2 : ℝ) ^ b * (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * 2 ^ i) ≤
        rhoTilt x * (2 : ℝ) ^ n := by
      calc (2 : ℝ) ^ b * (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * 2 ^ i)
        _ ≤ (2 : ℝ) ^ b * (x ^ (-(k : ℤ)) * (1 + 2 * x) ^ n) :=
            mul_le_mul_of_nonneg_left hbin (by positivity)
        _ = ((2 : ℝ) ^ b * x ^ (-(k : ℤ)) * (rhoTilt x) ^ m) * (rhoTilt x * (2 : ℝ) ^ n) := by
            have h12 : (1 + 2 * x) ^ n = (rhoTilt x) ^ n * (2 : ℝ) ^ n := by
              unfold rhoTilt
              rw [← mul_pow]
              ring_nf
            rw [h12, show n = m + 1 from rfl, pow_succ]
            ring
        _ ≤ 1 * (rhoTilt x * (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hchernoff_exp (by have := rhoTilt_pos hx0; positivity)
        _ = rhoTilt x * (2 : ℝ) ^ n := one_mul _
    calc (2 : ℝ) ^ b * (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * 2 ^ i)
      _ ≤ rhoTilt x * (2 : ℝ) ^ n := hnum
      _ ≤ (15 / 16 : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hrho_le (by positivity)
      _ ≤ (2 : ℝ) ^ n - (2 : ℝ) ^ (1 + k) := hf
  have hres := run_pairing_codec_of_hallLoad hn2 hkn hload hcomp
  have heq : 2 * n - 2 = 2 * m := by omega
  rwa [heq] at hres

/-- Theorem 1(b): explicit general bound `2 ⌈4.51 k + 1.36 b⌉ ≤ 9.02 k + 2.72 b + 2`
for all `k ≥ 1, b ≥ 0`. -/
theorem zero_side_bits_conversion_explicit {X : Type*} {C : Set (X → Bool)} {k b : ℕ}
    (hk : 1 ≤ k) (hcomp : AdmitsCompression C k b) :
    AdmitsCompression C (2 * ⌈(451 / 100 : ℝ) * k + (136 / 100 : ℝ) * b⌉₊) 0 ∧
    ((2 * ⌈(451 / 100 : ℝ) * k + (136 / 100 : ℝ) * b⌉₊ : ℕ) : ℝ) ≤
      (902 / 100 : ℝ) * k + (272 / 100 : ℝ) * b + 2 := by
  have hfront := zero_side_bits_conversion_frontier hk hcomp (x := 1 / 10) (by norm_num) (by norm_num)
  have hα := alphaTilt_one_tenth_lt
  have hβ := betaTilt_one_tenth_lt
  have hle : ⌈alphaTilt (1 / 10) * k + betaTilt (1 / 10) * b⌉₊ ≤
      ⌈(451 / 100 : ℝ) * k + (136 / 100 : ℝ) * b⌉₊ := by
    apply Nat.ceil_mono
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith
  refine ⟨admitsCompression_mono_k (Nat.mul_le_mul_left 2 hle) hfront, ?_⟩
  have hceil : (⌈(451 / 100 : ℝ) * k + (136 / 100 : ℝ) * b⌉₊ : ℝ) <
      (451 / 100 : ℝ) * k + (136 / 100 : ℝ) * b + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  push_cast
  linarith

/-- Theorem 1 (combined statement): parts (a), (b), and (c) including the asymptotic
`2(1 + ε)b + O_ε(k)` side-bit optimality bound. -/
theorem zero_side_bits_conversion {X : Type*} {C : Set (X → Bool)} {k b : ℕ}
    (hcomp : AdmitsCompression C k b) :
    (k = 0 → b = 0 → AdmitsCompression C 0 0) ∧
    (k = 0 → 1 ≤ b → AdmitsCompression C (2 * b) 0) ∧
    (1 ≤ k →
      AdmitsCompression C (2 * ⌈(451 / 100 : ℝ) * k + (136 / 100 : ℝ) * b⌉₊) 0 ∧
      ((2 * ⌈(451 / 100 : ℝ) * k + (136 / 100 : ℝ) * b⌉₊ : ℕ) : ℝ) ≤
        (902 / 100 : ℝ) * k + (272 / 100 : ℝ) * b + 2) ∧
    (∀ x : ℝ, 0 < x → x ≤ 7 / 16 → 1 ≤ k →
      AdmitsCompression C (2 * ⌈alphaTilt x * k + betaTilt x * b⌉₊) 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 ≤ Cε ∧
      (1 ≤ k → ∃ k' : ℕ, AdmitsCompression C k' 0 ∧
        (k' : ℝ) ≤ 2 * (1 + ε) * b + Cε * k + 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hk hb; subst hk; exact (zero_side_bits_conversion_part_a hcomp).1 hb
  · intro hk hb; subst hk; exact (zero_side_bits_conversion_part_a hcomp).2 hb
  · intro hk; exact zero_side_bits_conversion_explicit hk hcomp
  · intro x hx0 hx7 hk; exact zero_side_bits_conversion_frontier hk hcomp hx0 hx7
  · intro ε hε
    obtain ⟨x, hx0, hx7, hβ⟩ := exists_tilt_beta_le hε
    have hx1 : x < 1 / 2 := lt_of_le_of_lt hx7 (by norm_num)
    have hα0 : 0 ≤ 2 * alphaTilt x := by linarith [alphaTilt_gt_four hx0 hx1]
    refine ⟨2 * alphaTilt x, hα0, fun hk => ?_⟩
    let k' := 2 * ⌈alphaTilt x * k + betaTilt x * b⌉₊
    refine ⟨k', zero_side_bits_conversion_frontier hk hcomp hx0 hx7, ?_⟩
    have hβ0 : 0 < betaTilt x := betaTilt_pos hx0 hx1
    have hceil : (⌈alphaTilt x * k + betaTilt x * b⌉₊ : ℝ) <
        alphaTilt x * k + betaTilt x * b + 1 :=
      Nat.ceil_lt_add_one (by have := alphaTilt_gt_four hx0 hx1; positivity)
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hmul : betaTilt x * b ≤ (1 + ε) * b := mul_le_mul_of_nonneg_right hβ hb0
    change ((2 * ⌈alphaTilt x * k + betaTilt x * b⌉₊ : ℕ) : ℝ) ≤ _
    push_cast
    linarith

/-- Corollary 1(a): the linear sample compression conjecture with zero side bits is
equivalent to the existence of an `(O(d), O(d))` unordered labeled compression scheme. -/
theorem linear_compression_equivalence :
    (∃ c : ℕ, ∀ (X : Type) (C : Set (X → Bool)) (d : ℕ), 1 ≤ d → VCDimLe C d →
      AdmitsCompression C (c * d) 0) ↔
    (∃ c₁ c₂ : ℕ, ∀ (X : Type) (C : Set (X → Bool)) (d : ℕ), 1 ≤ d → VCDimLe C d →
      AdmitsCompression C (c₁ * d) (c₂ * d)) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, 0, fun X C d hd hvc => by simpa using hc X C d hd hvc⟩
  · rintro ⟨c₁, c₂, h⟩
    refine ⟨10 * c₁ + 3 * c₂ + 2, fun X C d hd hvc => ?_⟩
    have hcomp := h X C d hd hvc
    by_cases hc1 : c₁ = 0
    · subst hc1
      simp only [zero_mul] at hcomp ⊢
      by_cases hb : c₂ * d = 0
      · rw [hb] at hcomp
        exact admitsCompression_mono_k (Nat.zero_le _) hcomp
      · have hb1 : 1 ≤ c₂ * d := Nat.pos_of_ne_zero hb
        have h0 := (zero_side_bits_conversion_part_a hcomp).2 hb1
        exact admitsCompression_mono_k (by nlinarith) h0
    · have hk1 : 1 ≤ c₁ * d := Nat.mul_pos (Nat.pos_of_ne_zero hc1) hd
      have ⟨hadm, hbound⟩ := zero_side_bits_conversion_explicit hk1 hcomp
      have hle_nat : 2 * ⌈(451 / 100 : ℝ) * (c₁ * d : ℕ) + (136 / 100 : ℝ) * (c₂ * d : ℕ)⌉₊ ≤
          (10 * c₁ + 3 * c₂ + 2) * d := by
        have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hc1_real : (0 : ℝ) ≤ (c₁ : ℝ) := Nat.cast_nonneg c₁
        have hc2_real : (0 : ℝ) ≤ (c₂ : ℝ) := Nat.cast_nonneg c₂
        have hreal : ((2 * ⌈(451 / 100 : ℝ) * (c₁ * d : ℕ) + (136 / 100 : ℝ) * (c₂ * d : ℕ)⌉₊ : ℕ) : ℝ) ≤
            (((10 * c₁ + 3 * c₂ + 2) * d : ℕ) : ℝ) := by
          calc _ ≤ (902 / 100 : ℝ) * (c₁ * d : ℕ) + (272 / 100 : ℝ) * (c₂ * d : ℕ) + 2 := hbound
            _ ≤ (((10 * c₁ + 3 * c₂ + 2) * d : ℕ) : ℝ) := by
              push_cast
              nlinarith
        exact_mod_cast hreal
      exact admitsCompression_mono_k hle_nat hadm

/-- Corollary 1(b): conditioned on the `(O(d² log² d), O(d log² d))` scheme of
Cai et al. (2026, unrefereed preprint), Theorem 1 yields a strict zero-side-bits
scheme of size `O(d² log² d)`. -/
theorem cai_et_al_zero_side_bits_transfer {X : Type*} {C : Set (X → Bool)} {d : ℕ}
    (h : CaiEtAlScheme C d) :
    ∃ k' : ℕ, AdmitsCompression C k' 0 ∧
      (k' : ℝ) ≤ (10 * h.c₁ + 3 * h.c₂ + 12) * (d : ℝ) ^ 2 * (log2 (d : ℝ)) ^ 2 := by
  let k := ⌈h.c₁ * (d : ℝ) ^ 2 * (log2 (d : ℝ)) ^ 2⌉₊
  let b := ⌈h.c₂ * (d : ℝ) * (log2 (d : ℝ)) ^ 2⌉₊
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h.hd
  have hlog_ge : (1 : ℝ) ≤ log2 (d : ℝ) := by
    unfold log2
    rw [le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) hd2
  have hk_pos : 1 ≤ k := by
    have : 0 < h.c₁ * (d : ℝ) ^ 2 * (log2 (d : ℝ)) ^ 2 := by
      have := h.hc₁; positivity
    exact Nat.ceil_pos.mpr this
  obtain ⟨hadm, hbound⟩ := zero_side_bits_conversion_explicit hk_pos h.admits
  refine ⟨2 * ⌈(451 / 100 : ℝ) * k + (136 / 100 : ℝ) * b⌉₊, hadm, ?_⟩
  have hk_lt : (k : ℝ) < h.c₁ * (d : ℝ) ^ 2 * (log2 (d : ℝ)) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by have := h.hc₁; positivity)
  have hb_lt : (b : ℝ) < h.c₂ * (d : ℝ) * (log2 (d : ℝ)) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by have := h.hc₂; positivity)
  have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hone_le : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (log2 (d : ℝ)) ^ 2 := by nlinarith
  have hcb : h.c₂ * (d : ℝ) * (log2 (d : ℝ)) ^ 2 ≤ h.c₂ * (d : ℝ) ^ 2 * (log2 (d : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_sq h.hc₂.le) (sq_nonneg _)
  calc ((2 * ⌈(451 / 100 : ℝ) * k + (136 / 100 : ℝ) * b⌉₊ : ℕ) : ℝ)
    _ ≤ (902 / 100 : ℝ) * k + (272 / 100 : ℝ) * b + 2 := hbound
    _ ≤ (10 * h.c₁ + 3 * h.c₂ + 12) * (d : ℝ) ^ 2 * (log2 (d : ℝ)) ^ 2 := by
      nlinarith [h.hc₁, h.hc₂]

end InfoTheory.PaperProofs.SampleCompressionSideBits
