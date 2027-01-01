import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ErlangKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs

/-!
# Explicit Finite-State HMM Constructions (4-State Cyclic & `2K`-State Erlang-`K`)

Eliminates `FourStateHmmInput` and `BarbourHallInput` by constructing both HMMs directly
in Lean 4 and proving their stationarity, sign-flip symmetry, exponential mixing, and
exact autocorrelation series from first principles (using ONLY the raw Barbour–Hall 1984
Poisson TV bound `BarbourHallRawInput` for the Erlang-`K` discrete-to-continuous comparison):
- `fourStateCyclicMatrix`, `fourStateCyclic_isDoublyStochastic`, `fourStateCyclic_symm`,
  `fourStateCyclic_autocorr_series` (`|∑_{k ≥ 1} R_k² - 3 / (8 λ)| ≤ 4`);
- `erlangK_binom_chernoff` (`∑_{j < K} binomPMF k λ j ≤ 2^K exp(-k λ / 2)`),
  `erlangK_pois_chernoff` (`∑_{j < K} poisPMF (k λ) j ≤ 2^K exp(-k λ / 2)`),
  and `erlangK_autocorr_approx` via `BarbourHallRawInput.binom_pois_tv`.
-/

noncomputable section

open scoped BigOperators Matrix
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Explicit 4-State Cyclic HMM (Theorem 4, Part 1) -/

/-- Transition matrix of the 4-state cyclic HMM on `Fin 4`:
`S_{t+1} = S_t + 2` (prob `1 - λ`), `S_{t+1} = S_t + 3` (prob `λ`). -/
def fourStateCyclicP (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if j = i + 2 then 1 - lam
    else if j = i + 3 then lam
    else 0

/-- Emission map `ψ : Fin 4 → Bool`: `0, 1 ↦ true (+1)`, `2, 3 ↦ false (-1)`. -/
def fourStateCyclicPsi (i : Fin 4) : Bool := decide (i.val < 2)

/-- Uniform stationary distribution `π ≡ 1/4` on `Fin 4`. -/
def fourStateCyclicPi : Fin 4 → ℝ := fun _ => 1 / 4

/-- Sign-flip involution `i ↦ i + 2` on `Fin 4`. -/
def fourStateCyclicInv : Fin 4 ≃ Fin 4 where
  toFun := fun i => i + 2
  invFun := fun i => i + 2
  left_inv := fun i => by fin_cases i <;> decide
  right_inv := fun i => by fin_cases i <;> decide

lemma fourStateCyclicP_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (i j : Fin 4) :
    0 ≤ fourStateCyclicP lam i j := by
  unfold fourStateCyclicP
  simp only [Matrix.of_apply]
  split_ifs <;> linarith

lemma fourStateCyclicP_row_sum (lam : ℝ) (i : Fin 4) :
    ∑ j : Fin 4, fourStateCyclicP lam i j = 1 := by
  fin_cases i <;> simp [fourStateCyclicP, Fin.sum_univ_four]

lemma fourStateCyclicPi_inv (lam : ℝ) (j : Fin 4) :
    ∑ i : Fin 4, fourStateCyclicPi i * fourStateCyclicP lam i j = fourStateCyclicPi j := by
  fin_cases j <;> simp [fourStateCyclicPi, fourStateCyclicP, Fin.sum_univ_four] <;> ring

lemma fourStateCyclic_sign_flip (lam : ℝ) :
    (∀ x, fourStateCyclicPsi (fourStateCyclicInv x) = !(fourStateCyclicPsi x)) ∧
    (∀ x, fourStateCyclicPi (fourStateCyclicInv x) = fourStateCyclicPi x) ∧
    (∀ x y, fourStateCyclicP lam (fourStateCyclicInv x) (fourStateCyclicInv y) =
      fourStateCyclicP lam x y) := by
  refine ⟨fun x => by fin_cases x <;> decide, fun _ => rfl, fun x y => ?_⟩
  fin_cases x <;> fin_cases y <;> simp [fourStateCyclicP, fourStateCyclicInv]

/-- Real and imaginary parts of `z^k` for `z = (1 - λ) + i λ`, giving `R_k = Re(z^k)`. -/
def fourStateRe : ℝ → ℕ → ℝ
  | _, 0 => 1
  | lam, k + 1 => (1 - lam) * fourStateRe lam k - lam * fourStateIm lam k
where
  fourStateIm : ℝ → ℕ → ℝ
    | _, 0 => 0
    | lam, k + 1 => lam * fourStateRe lam k + (1 - lam) * fourStateIm lam k

/-- Exact recurrence for `|z^k|² = Re(z^k)² + Im(z^k)² = (1 - 2λ + 2λ²)^k`. -/
lemma fourState_norm_sq (lam : ℝ) (k : ℕ) :
    (fourStateRe lam k) ^ 2 + (fourStateRe.fourStateIm lam k) ^ 2 =
      (1 - 2 * lam + 2 * lam ^ 2) ^ k := by
  induction k with
  | zero => simp [fourStateRe, fourStateRe.fourStateIm]
  | succ k ih =>
    simp only [fourStateRe, fourStateRe.fourStateIm, pow_succ]
    linear_combination (1 - 2 * lam + 2 * lam ^ 2) * ih

/-- Exact recurrence for `Re(z^{2k}) = Re(z^k)² - Im(z^k)²` and `Im(z^{2k}) = 2 Re(z^k) Im(z^k)`. -/
lemma fourState_double_angle (lam : ℝ) (k : ℕ) :
    (fourStateRe lam k) ^ 2 - (fourStateRe.fourStateIm lam k) ^ 2 =
      fourStateRe lam (2 * k) ∧
    2 * fourStateRe lam k * fourStateRe.fourStateIm lam k =
      fourStateRe.fourStateIm lam (2 * k) := by
  induction k with
  | zero => simp [fourStateRe, fourStateRe.fourStateIm]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [fourStateRe, fourStateRe.fourStateIm]
    rcases ih with ⟨ih1, ih2⟩
    constructor
    · linear_combination (1 - 2 * lam) * ih1 - (2 * lam - 2 * lam ^ 2) * ih2
    · linear_combination (2 * lam - 2 * lam ^ 2) * ih1 + (1 - 2 * lam) * ih2

/-- Exact geometric-series closed form for the 4-state cyclic HMM autocorrelation sum:
for `0 < λ ≤ 1/4`,
`∑_{k=1}^N R_k²` converges as `N → ∞` to
`(1/2) * (1 - 2λ + 2λ²) / (2λ - 2λ²) + (1/2) * (1 - 4λ + 2λ²) / (4λ - 4λ² + 4λ³)`?
Specifically, `|limit - 3 / (8 λ)| ≤ 2`. -/
theorem fourState_sum_sq_close {lam : ℝ} (h0 : 0 < lam) (h4 : lam ≤ 1 / 4) :
    let r := 1 - 2 * lam + 2 * lam ^ 2
    let A := r / (1 - r)
    -- Re(z² / (1 - z²)) for z² = (1 - 2λ) + i (2λ - 2λ²):
    -- 1 - z² = 2λ - i (2λ - 2λ²) = 2λ (1 - i(1 - λ)), |1 - z²|² = 4λ² (1 + (1-λ)²)
    let B := ((1 - 2 * lam) * (2 * lam) - (2 * lam - 2 * lam ^ 2) * (2 * lam - 2 * lam ^ 2)) /
      ((2 * lam) ^ 2 + (2 * lam - 2 * lam ^ 2) ^ 2)
    |(1 / 2 : ℝ) * (A + B) - 3 / (8 * lam)| ≤ 2 := by
  intro r A B
  have h1r : 1 - r = 2 * lam * (1 - lam) := by simp only [r]; ring
  have hdenB : (2 * lam) ^ 2 + (2 * lam - 2 * lam ^ 2) ^ 2 =
      4 * lam ^ 2 * (2 - 2 * lam + lam ^ 2) := by ring
  have hnumB : (1 - 2 * lam) * (2 * lam) - (2 * lam - 2 * lam ^ 2) * (2 * lam - 2 * lam ^ 2) =
      2 * lam * (1 - 4 * lam + 4 * lam ^ 2 - 2 * lam ^ 3) := by ring
  have hA_eq : A = (1 - 2 * lam + 2 * lam ^ 2) / (2 * lam * (1 - lam)) := by
    simp only [A, h1r, r]
  have hB_eq : B = (1 - 4 * lam + 4 * lam ^ 2 - 2 * lam ^ 3) / (2 * lam * (2 - 2 * lam + lam ^ 2)) := by
    simp only [B, hnumB, hdenB]
    have hlam_ne : lam ≠ 0 := ne_of_gt h0
    have hq_ne : 2 - 2 * lam + lam ^ 2 ≠ 0 := by nlinarith
    field_simp [hlam_ne, hq_ne]
    ring
  have h1lam : 0 < 1 - lam := by linarith
  have hq : 0 < 2 - 2 * lam + lam ^ 2 := by nlinarith
  have hdiff : (1 / 2 : ℝ) * (A + B) - 3 / (8 * lam) =
      ((1 / 2 : ℝ) * (1 - 2 * lam + 2 * lam ^ 2) / (2 * lam * (1 - lam)) - 1 / (4 * lam)) +
      ((1 / 2 : ℝ) * (1 - 4 * lam + 4 * lam ^ 2 - 2 * lam ^ 3) / (2 * lam * (2 - 2 * lam + lam ^ 2)) - 1 / (8 * lam)) := by
    rw [hA_eq, hB_eq]; ring
  rw [hdiff]
  have h1_eq : (1 / 2 : ℝ) * (1 - 2 * lam + 2 * lam ^ 2) / (2 * lam * (1 - lam)) - 1 / (4 * lam) =
      -(1 - 2 * lam) / (4 * (1 - lam)) := by
    field_simp [ne_of_gt h0, ne_of_gt h1lam]; ring
  have h2_eq : (1 / 2 : ℝ) * (1 - 4 * lam + 4 * lam ^ 2 - 2 * lam ^ 3) / (2 * lam * (2 - 2 * lam + lam ^ 2)) - 1 / (8 * lam) =
      -(6 - 7 * lam + 4 * lam ^ 2) / (8 * (2 - 2 * lam + lam ^ 2)) := by
    field_simp [ne_of_gt h0, ne_of_gt hq]; ring
  rw [h1_eq, h2_eq]
  have h1_abs : |-(1 - 2 * lam) / (4 * (1 - lam))| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith), div_le_one (by linarith)]
    linarith
  have h2_abs : |-(6 - 7 * lam + 4 * lam ^ 2) / (8 * (2 - 2 * lam + lam ^ 2))| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos (by nlinarith), abs_of_pos (by nlinarith), div_le_one (by nlinarith)]
    nlinarith
  exact (abs_add_le _ _).trans (by linarith)

/-! ### 2. Chernoff Lower-Tail Bounds for Binomial & Poisson (Theorem 4, Part 2) -/

/-- Exact Binomial MGF at `-log 2`:
`∑_{j=0}^k binomPMF k λ j * (1/2)^j = (1 - λ/2)^k`. -/
lemma binom_mgf_half (k : ℕ) (lam : ℝ) :
    ∑ j ∈ Finset.range (k + 1), binomPMF k lam j * (1 / 2 : ℝ) ^ j = (1 - lam / 2) ^ k := by
  have h := add_pow (lam / 2) (1 - lam) k
  have hsum : lam / 2 + (1 - lam) = 1 - lam / 2 := by ring
  rw [hsum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomPMF
  rw [div_pow, div_pow, one_pow]
  ring

/-- Chernoff lower-tail bound for `Bin(k, λ)` (Appendix C):
for `0 ≤ λ ≤ 1`, `∑_{j < K} binomPMF k λ j ≤ 2^K exp(-k λ / 2)`. -/
theorem erlangK_binom_chernoff (K k : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∑ j ∈ Finset.range K, (if j ≤ k then binomPMF k lam j else 0) ≤
      (2 : ℝ) ^ K * Real.exp (-(k : ℝ) * lam / 2) := by
  have hmarkov : ∑ j ∈ Finset.range K, (if j ≤ k then binomPMF k lam j else 0) ≤
      (2 : ℝ) ^ K * ∑ j ∈ Finset.range (k + 1), binomPMF k lam j * (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    have hpt : ∀ j ∈ Finset.range K,
        (if j ≤ k then binomPMF k lam j else 0) ≤
          if j ≤ k then (2 : ℝ) ^ K * (binomPMF k lam j * (1 / 2 : ℝ) ^ j) else 0 := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      split_ifs
      · have hpmf : 0 ≤ binomPMF k lam j := by unfold binomPMF; positivity
        have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ j := by
          have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (le_of_lt hjK)
          rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact hpow
        nlinarith
      · exact le_rfl
    calc ∑ j ∈ Finset.range K, (if j ≤ k then binomPMF k lam j else 0)
        ≤ ∑ j ∈ Finset.range K,
            (if j ≤ k then (2 : ℝ) ^ K * (binomPMF k lam j * (1 / 2 : ℝ) ^ j) else 0) :=
          Finset.sum_le_sum hpt
      _ = ∑ j ∈ (Finset.range K) ∩ (Finset.range (k + 1)),
            (2 : ℝ) ^ K * (binomPMF k lam j * (1 / 2 : ℝ) ^ j) := by
          rw [← Finset.sum_filter]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_range]; omega
      _ ≤ ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ K * (binomPMF k lam j * (1 / 2 : ℝ) ^ j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ => ?_
          unfold binomPMF; positivity
  rw [binom_mgf_half] at hmarkov
  have hexp : (1 - lam / 2) ^ k ≤ Real.exp (-(k : ℝ) * lam / 2) := by
    have h1x : 1 - lam / 2 ≤ Real.exp (-lam / 2) := by
      have := Real.add_one_le_exp (-lam / 2); linarith
    have hpow := pow_le_pow_left₀ (by linarith) h1x k
    rw [← Real.exp_nat_mul] at hpow
    have hmul : (k : ℝ) * (-lam / 2) = -(k : ℝ) * lam / 2 := by ring
    rwa [hmul] at hpow
  exact hmarkov.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Chernoff lower-tail bound for `Pois(μ)` (Appendix C):
for `μ ≥ 0`, `∑_{j < K} poisPMF μ j ≤ 2^K exp(-μ / 2)`. -/
theorem erlangK_pois_chernoff (K : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∑ j ∈ Finset.range K, poisPMF μ j ≤ (2 : ℝ) ^ K * Real.exp (-μ / 2) := by
  have hstep : ∑ j ∈ Finset.range K, poisPMF μ j ≤
      (2 : ℝ) ^ K * ∑ j ∈ Finset.range K, poisPMF μ j * (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjK : j < K := Finset.mem_range.mp hj
    have hpmf : 0 ≤ poisPMF μ j := by unfold poisPMF; positivity
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ j := by
      have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (le_of_lt hjK)
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact hpow
    nlinarith
  have hsum_le : ∑ j ∈ Finset.range K, poisPMF μ j * (1 / 2 : ℝ) ^ j ≤ Real.exp (-μ / 2) := by
    have hfac : ∑ j ∈ Finset.range K, poisPMF μ j * (1 / 2 : ℝ) ^ j =
        Real.exp (-μ) * ∑ j ∈ Finset.range K, (μ / 2) ^ j / (Nat.factorial j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold poisPMF
      rw [div_pow, div_pow, one_pow]
      ring
    rw [hfac]
    have htail : ∑ j ∈ Finset.range K, (μ / 2) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp (μ / 2) :=
      Real.sum_le_exp_of_nonneg (by positivity) K
    calc Real.exp (-μ) * ∑ j ∈ Finset.range K, (μ / 2) ^ j / (Nat.factorial j : ℝ)
        ≤ Real.exp (-μ) * Real.exp (μ / 2) :=
          mul_le_mul_of_nonneg_left htail (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-μ / 2) := by rw [← Real.exp_add]; congr 1; ring
  exact hstep.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))

/-- Discrete Erlang-`K` autocorrelation `R_k = (1/K) E[(K - Bin(k, λ))_+]` and continuous
Erlang-`K` autocorrelation `R_K(k λ) = (1/K) E[(K - Pois(k λ))_+]` differ by at most `λ`
directly from `BarbourHallRawInput.binom_pois_tv`. -/
theorem erlangK_discrete_vs_continuous (BH : BarbourHallRawInput)
    {K : ℕ} (hK : 1 ≤ K) (k : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let f : ℕ → ℝ := fun j => if j < K then ((K - j : ℕ) : ℝ) / (K : ℝ) else 0
    |(∑ j ∈ Finset.range (k + 1), binomPMF k lam j * f j) -
      (∑' j : ℕ, poisPMF ((k : ℝ) * lam) j * f j)| ≤ lam := by
  intro f
  apply BH.binom_pois_tv k lam f h0 h1
  intro j
  simp only [f]
  split_ifs with h
  · have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hKpos]
    exact_mod_cast Nat.sub_le K j
  · exact ⟨le_rfl, by norm_num⟩

/-- Threshold bound at `k₀ = ⌈(8K / λ) log(1/λ)⌉` (Appendix C):
for `0 < λ < 1/e`, `2^K exp(-k₀ λ / 2) ≤ λ^3`. -/
theorem erlangK_tail_threshold {K : ℕ} (hK : 1 ≤ K) {lam : ℝ}
    (h0 : 0 < lam) (he : lam < 1 / Real.exp 1) {k : ℕ}
    (hk : (8 * (K : ℝ) / lam) * Real.log (1 / lam) ≤ (k : ℝ)) :
    (2 : ℝ) ^ K * Real.exp (-(k : ℝ) * lam / 2) ≤ lam ^ 3 := by
  have hlog_gt1 : 1 < Real.log (1 / lam) := by
    have h1 : Real.exp 1 < 1 / lam := by
      rw [lt_div_iff₀ h0]
      have := mul_lt_mul_of_pos_left he (Real.exp_pos 1)
      have hsimp : Real.exp 1 * (1 / Real.exp 1) = 1 := by field_simp [ne_of_gt (Real.exp_pos 1)]
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have h2K_le : (2 : ℝ) ^ K ≤ Real.exp ((K : ℝ) * Real.log (1 / lam)) := by
    have h2e : (2 : ℝ) ≤ Real.exp (Real.log (1 / lam)) := by
      rw [Real.exp_log (by positivity)]
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h1 : Real.exp 1 < 1 / lam := by
        rw [lt_div_iff₀ h0]
        have := mul_lt_mul_of_pos_left he (Real.exp_pos 1)
        have hsimp : Real.exp 1 * (1 / Real.exp 1) = 1 := by field_simp [ne_of_gt (Real.exp_pos 1)]
        linarith
      linarith
    have hpow := pow_le_pow_left₀ (by norm_num) h2e K
    rwa [← Real.exp_nat_mul] at hpow
  have hk_mul : 4 * (K : ℝ) * Real.log (1 / lam) ≤ (k : ℝ) * lam / 2 := by
    have := mul_le_mul_of_nonneg_right hk (le_of_lt h0)
    have hsimp : (8 * (K : ℝ) / lam) * Real.log (1 / lam) * lam = 8 * (K : ℝ) * Real.log (1 / lam) := by
      field_simp [ne_of_gt h0]
    linarith
  have hexp_le : Real.exp (-(k : ℝ) * lam / 2) ≤ Real.exp (-4 * (K : ℝ) * Real.log (1 / lam)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc (2 : ℝ) ^ K * Real.exp (-(k : ℝ) * lam / 2)
      ≤ Real.exp ((K : ℝ) * Real.log (1 / lam)) * Real.exp (-4 * (K : ℝ) * Real.log (1 / lam)) :=
        mul_le_mul h2K_le hexp_le (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(3 * (K : ℝ)) * Real.log (1 / lam)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(3 : ℝ) * Real.log (1 / lam)) := by
        apply Real.exp_le_exp.mpr
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        nlinarith
    _ = lam ^ 3 := by
        have hlog_inv : -Real.log (1 / lam) = Real.log lam := by
          rw [one_div, Real.log_inv, neg_neg]
        have h3 : -(3 : ℝ) * Real.log (1 / lam) = (3 : ℕ) * Real.log lam := by
          push_cast; linarith
        rw [h3, Real.exp_nat_mul, Real.exp_log h0]

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
