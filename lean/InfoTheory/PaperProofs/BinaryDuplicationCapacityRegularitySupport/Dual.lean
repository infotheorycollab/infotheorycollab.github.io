import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Tail
import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Entropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exactness of the dual bound

`DualData p b μ` collects what is used about the Cheraghchi--Ribeiro function
`b(s) = g_p(s) - s h(p)`: `b` is a log-moment sequence of a law on `[0,1]` starting at `b(0) = 0`,
and its row averages are the negative row entropies.  It is instantiated in `DualData.lean`.
-/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

structure DualData (p : ℝ) (b : ℕ → ℝ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  supp : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1
  mom : ∀ s : ℕ, ∫ x, x ^ s ∂μ = Real.exp (b s)
  row : ∀ r : ℕ, ∃ h : ℝ, HasSum (fun s => W p r s * Real.log (W p r s)) h ∧
    HasSum (fun s => W p r s * b (s + 1)) h
  step : p ≤ 1 / 2 → -Real.binEntropy p ≤ b 2 - b 1

variable {p : ℝ} {b : ℕ → ℝ} {μ : Measure ℝ}

namespace DualData

lemma integrable (H : DualData p b μ) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  haveI := H.prob
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (H.supp.mono fun x hx => hC x hx)

lemma b_zero (H : DualData p b μ) : b 0 = 0 := by
  haveI := H.prob
  have := H.mom 0
  simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
  exact Real.exp_eq_one_iff _ |>.1 this.symm

lemma antitone (H : DualData p b μ) (s : ℕ) : b (s + 1) ≤ b s := by
  rw [← Real.exp_le_exp, ← H.mom, ← H.mom]
  refine integral_mono_ae (H.integrable (by fun_prop)) (H.integrable (by fun_prop)) ?_
  filter_upwards [H.supp] with x hx
  exact pow_le_pow_of_le_one hx.1 hx.2 (Nat.le_succ s)

lemma antitone' (H : DualData p b μ) {s t : ℕ} (h : s ≤ t) : b t ≤ b s :=
  antitone_nat_of_succ_le H.antitone h

lemma nonpos (H : DualData p b μ) (s : ℕ) : b s ≤ 0 := by
  rw [← H.b_zero]; exact H.antitone' (Nat.zero_le s)

/-- `b(r) ≥ - H(W_r)` because every output run is at least as long as the input run. -/
lemma row_le (H : DualData p b μ) (h0 : 0 < p) (h1 : p < 1) {r : ℕ} {h : ℝ}
    (hh : HasSum (fun s => W p r s * Real.log (W p r s)) h) : h ≤ b (r + 1) := by
  obtain ⟨h', a1, a2⟩ := H.row r
  rw [hh.unique a1]
  have := hasSum_le (fun s => ?_) a2 ((W_hasSum h0 h1 r).mul_right (b (r + 1)))
  · simpa using this
  · by_cases hs : r ≤ s
    · exact mul_le_mul_of_nonneg_left (H.antitone' (Nat.succ_le_succ hs)) (W_nonneg h0 h1 r s)
    · rw [W_zero (by omega)]; simp

/-- Gaussian lower bound on `b`. -/
lemma lower (H : DualData p b μ) (h0 : 0 < p) (h1 : p < 1) (r : ℕ) :
    -(1 / 2 * Real.log (2 * Real.pi * Real.exp 1 *
      (((r + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 + 1 / 12))) ≤ b (r + 1) := by
  obtain ⟨h, a1, -⟩ := H.row r
  exact (row_entropy_bound h0 h1 r a1).trans (H.row_le h0 h1 a1)

/-- For `p ≤ 1/2`: `e^{b(r)} ≥ y` as soon as `y² · 17.08 (2 r + 1/12) ≤ 1`. -/
lemma lower_half (H : DualData p b μ) (h0 : 0 < p) (h1 : p ≤ 1 / 2) (r : ℕ) {y : ℝ} (hy : 0 < y)
    (h : y ^ 2 * (17.08 * (2 * ((r + 1 : ℕ) : ℝ) + 1 / 12)) ≤ 1) : y ≤ Real.exp (b (r + 1)) := by
  refine le_trans ?_ (Real.exp_le_exp.2 (H.lower h0 (by linarith) r))
  set X := 2 * Real.pi * Real.exp 1 * (((r + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 + 1 / 12) with hX
  have hX0 : 0 < X := by
    have : (0 : ℝ) < 1 - p := by linarith
    positivity
  have hXle : X ≤ 17.08 * (2 * ((r + 1 : ℕ) : ℝ) + 1 / 12) := by
    have e1 : 2 * Real.pi * Real.exp 1 ≤ 17.08 := by
      have h1 := Real.pi_lt_d4
      have h2 := Real.exp_one_lt_d9
      have h3 := Real.exp_pos 1
      nlinarith [Real.pi_pos]
    have e2 : ((r + 1 : ℕ) : ℝ) * p / (1 - p) ^ 2 ≤ 2 * ((r + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by nlinarith)]
      have : p ≤ 2 * (1 - p) ^ 2 := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (r + 1)]
    rw [hX]
    exact mul_le_mul e1 (by linarith) (by have : (0 : ℝ) < 1 - p := by linarith
                                          positivity) (by norm_num)
  rw [← Real.log_le_iff_le_exp hy]
  have h2 : Real.log (y ^ 2 * X) ≤ 0 := Real.log_nonpos (by positivity)
    ((mul_le_mul_of_nonneg_left hXle (by positivity)).trans h)
  rw [Real.log_mul (by positivity) hX0.ne', Real.log_pow] at h2
  push_cast at h2; linarith

/-- For `p ≤ 1/2`: `e^{b(1)} ≥ 1/4`. -/
lemma first_ge (H : DualData p b μ) (h0 : 0 < p) (h1 : p ≤ 1 / 2) : 1 / 4 ≤ Real.exp (b 1) := by
  have h1' : p < 1 := by linarith
  have hq : 0 < 1 - p := by linarith
  have hh : HasSum (fun s => W p 0 s * Real.log (W p 0 s))
      (1 * Real.log (1 - p) + (((0 + 1 : ℕ) : ℝ) / (1 - p) - 1) * Real.log p) := by
    have := ((W_hasSum h0 h1' 0).mul_right (Real.log (1 - p))).add
      (((W_mean h0 h1' 0).sub (W_hasSum h0 h1' 0)).mul_right (Real.log p))
    refine this.congr_fun fun s => ?_
    have e : W p 0 s = (1 - p) * p ^ s := by rw [W_eq (Nat.zero_le s)]; simp
    rw [e, Real.log_mul hq.ne' (by positivity), Real.log_pow]; push_cast; ring
  have h2 := H.row_le h0 h1' hh
  have l1 : -Real.log 2 ≤ Real.log (1 - p) := by
    rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
  have l2 : -(Real.log 2) ≤ (((0 + 1 : ℕ) : ℝ) / (1 - p) - 1) * Real.log p := by
    have e : ((0 + 1 : ℕ) : ℝ) / (1 - p) - 1 = p / (1 - p) := by push_cast; field_simp; ring
    rw [e, div_mul_eq_mul_div, le_div_iff₀ hq]
    have h3 : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul (by norm_num) h0.ne']
      at h3
    have h4 : p * (1 / (2 * p)) = 1 / 2 := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h3 h0.le
    have h6 := Real.log_two_gt_d9
    nlinarith
  have h7 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [show (1 : ℝ) / 4 = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; norm_num
  rw [← Real.log_le_iff_le_exp (by norm_num), h7]
  linarith

/-- Pointwise comparison behind the odd-moment bound. -/
lemma odd_pointwise {k : ℕ} (hk : Odd k) {M x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), x * (1 - 2 * x) ^ k ≤ M * (1 - x)) (hM0 : 0 ≤ M) :
    x ^ (4 * k + 1) - (0.55 : ℝ) ^ (4 * k + 1) - M * (1 - x) ≤ x * (2 * x - 1) ^ k := by
  obtain ⟨x0, x1⟩ := hx
  have hMx : 0 ≤ M * (1 - x) := mul_nonneg hM0 (by linarith)
  rcases le_or_gt 0.55 x with h | h
  · have h4 : x ^ 4 ≤ 2 * x - 1 := by
      have : 0 ≤ (1 - x) * (x ^ 3 + x ^ 2 + x - 1) := by
        apply mul_nonneg (by linarith)
        have : (0.55 : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
        have : (0.55 : ℝ) ^ 3 ≤ x ^ 3 := by gcongr
        norm_num at *; linarith
      nlinarith
    have h5 : x ^ (4 * k + 1) ≤ x * (2 * x - 1) ^ k := by
      rw [pow_succ, pow_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 k) x0
    have : (0 : ℝ) ≤ (0.55 : ℝ) ^ (4 * k + 1) := by positivity
    linarith
  · have h5 : x ^ (4 * k + 1) ≤ (0.55 : ℝ) ^ (4 * k + 1) := pow_le_pow_left₀ x0 h.le _
    rcases le_or_gt (1 / 2) x with h2 | h2
    · have : 0 ≤ x * (2 * x - 1) ^ k := mul_nonneg x0 (pow_nonneg (by linarith) k)
      linarith
    · have h6 := hM x ⟨x0, h2.le⟩
      have : (2 * x - 1) ^ k = -(1 - 2 * x) ^ k := by
        rw [show 2 * x - 1 = -(1 - 2 * x) by ring, hk.neg_pow]
      rw [this]; linarith

lemma odd_of_bounds (H : DualData p b μ) (h0 : 0 < p) (h1 : p ≤ 1 / 2) {k : ℕ} (hk : Odd k)
    {M y : ℝ} (hM : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), x * (1 - 2 * x) ^ k ≤ M * (1 - x))
    (hM0 : 0 ≤ M) (hy : 0 < y) (hy2 : y ^ 2 * (17.08 * (2 * ((4 * k + 1 : ℕ) : ℝ) + 1 / 12)) ≤ 1)
    (hfin : 0 < y - (0.55 : ℝ) ^ (4 * k + 1) - 3 / 4 * M) : 0 < ∫ x, x * (2 * x - 1) ^ k ∂μ := by
  haveI := H.prob
  have hl := H.lower_half h0 h1 (4 * k) hy hy2
  have h3 := H.first_ge h0 h1
  have e : ∫ x, (x ^ (4 * k + 1) - (0.55 : ℝ) ^ (4 * k + 1) - M * (1 - x)) ∂μ =
      Real.exp (b (4 * k + 1)) - (0.55 : ℝ) ^ (4 * k + 1) - M * (1 - Real.exp (b 1)) := by
    rw [integral_sub (H.integrable (by fun_prop)) (H.integrable (by fun_prop)),
      integral_sub (H.integrable (by fun_prop)) (H.integrable (by fun_prop)), H.mom,
      integral_const_mul, integral_sub (H.integrable (by fun_prop)) (H.integrable (by fun_prop))]
    have := H.mom 1
    simp only [pow_one] at this
    rw [this]; simp
  have hle : ∫ x, (x ^ (4 * k + 1) - (0.55 : ℝ) ^ (4 * k + 1) - M * (1 - x)) ∂μ ≤
      ∫ x, x * (2 * x - 1) ^ k ∂μ := by
    refine integral_mono_ae (H.integrable (by fun_prop)) (H.integrable (by fun_prop)) ?_
    filter_upwards [H.supp] with x hx
    exact odd_pointwise hk hx hM hM0
  rw [e] at hle
  nlinarith

/-- **Odd moments are positive**: `E[τ (2τ - 1)^k] > 0` for every odd `k` when `p < 1/2`. -/
theorem odd_pos (H : DualData p b μ) (h0 : 0 < p) (h1 : p < 1 / 2) {k : ℕ} (hk : Odd k) :
    0 < ∫ x, x * (2 * x - 1) ^ k ∂μ := by
  haveI := H.prob
  have hk1 : k = 1 ∨ k = 3 ∨ 5 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  rcases hk1 with rfl | rfl | hk5
  · have e : ∫ x, x * (2 * x - 1) ^ 1 ∂μ = 2 * Real.exp (b 2) - Real.exp (b 1) := by
      rw [← H.mom, ← H.mom, ← integral_const_mul,
        ← integral_sub (H.integrable (by fun_prop)) (H.integrable (by fun_prop))]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [e]
    have h2 := H.step h1.le
    have h3 : Real.binEntropy p < Real.log 2 := Real.binEntropy_lt_log_two.2 (by
      intro h; norm_num at h; linarith)
    have h4 : Real.exp (b 1) < 2 * Real.exp (b 2) := by
      calc Real.exp (b 1) < Real.exp (Real.log 2 + b 2) := Real.exp_lt_exp.2 (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    linarith
  · refine H.odd_of_bounds h0 h1.le hk (M := 0.0615) (y := 0.0473) (fun x hx => ?_) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨x0, x1⟩ := hx
    nlinarith [mul_nonneg x0 (sub_nonneg.2 x1), sq_nonneg (x - 0.14), sq_nonneg (x * (x - 0.14)),
      mul_nonneg x0 (sq_nonneg (x - 0.14)), mul_nonneg (sub_nonneg.2 x1) (sq_nonneg (x - 0.14)),
      mul_nonneg (mul_nonneg x0 (sub_nonneg.2 x1)) (sq_nonneg (x - 0.14))]
  · have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk5
    have hsmall : (k : ℝ) * (0.55 : ℝ) ^ (4 * k + 1) ≤ 0.001 := by
      clear hk hkR
      induction k, hk5 using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
        have : (0.55 : ℝ) ^ (4 * (n + 1) + 1) = 0.55 ^ 4 * 0.55 ^ (4 * n + 1) := by
          rw [← pow_add]; congr 1; ring
        rw [this]
        have h3 : (0 : ℝ) < 0.55 ^ (4 * n + 1) := by positivity
        push_cast
        have : ((n : ℝ) + 1) * 0.55 ^ 4 ≤ n := by norm_num; linarith
        nlinarith
    have hk0 : (0 : ℝ) < k := by linarith
    have hk4 : (0 : ℝ) < k - 1 := by linarith
    refine H.odd_of_bounds h0 h1.le hk (M := 0.184 / (k - 1)) (y := 0.175 / k) (fun x hx => ?_)
      (by positivity) (by positivity) ?_ ?_
    · obtain ⟨x0, x1⟩ := hx
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have hn : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
      rw [hn] at hk4 ⊢
      have e1 : (1 - 2 * x) ^ n ≤ Real.exp (-(2 * n * x)) := by
        have h2 := Real.add_one_le_exp (-(2 * x))
        calc (1 - 2 * x) ^ n ≤ (Real.exp (-(2 * x))) ^ n :=
              pow_le_pow_left₀ (by linarith) (by linarith) n
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
      have e2 : x * Real.exp (-(2 * n * x)) ≤ 0.184 / n := by
        have h2 := Real.add_one_le_exp (2 * n * x - 1)
        have h3 : Real.exp (2 * n * x - 1) * Real.exp (-(2 * n * x)) = Real.exp (-1) := by
          rw [← Real.exp_add]; congr 1; ring
        have h4 : Real.exp (-1) ≤ 0.368 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          have := Real.exp_one_gt_d9; norm_num at *; linarith
        have h5 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(2 * n * x))).le
        rw [le_div_iff₀ hk4]
        nlinarith
      have h6 : 0 ≤ (1 - 2 * x) ^ n := pow_nonneg (by linarith) n
      calc x * (1 - 2 * x) ^ (n + 1) = x * (1 - 2 * x) ^ n * (1 - 2 * x) := by ring
        _ ≤ x * (1 - 2 * x) ^ n * (1 - x) := by
            apply mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg x0 h6)
        _ ≤ 0.184 / n * (1 - x) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact (mul_le_mul_of_nonneg_left e1 x0).trans e2
    · rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      push_cast; nlinarith
    · have h2 : (0.55 : ℝ) ^ (4 * k + 1) ≤ 0.001 / k := by
        rw [le_div_iff₀ hk0]; linarith
      have h3 : 3 / 4 * (0.184 / ((k : ℝ) - 1)) < 0.174 / k := by
        rw [← mul_div_assoc, div_lt_div_iff₀ hk4 hk0]; nlinarith
      have h4 : 0.175 / (k : ℝ) = 0.174 / k + 0.001 / k := by rw [← add_div]; norm_num
      linarith

/-- All shifted moments are positive once `ρ ≥ 2p`. -/
theorem shifted_pos (H : DualData p b μ) (h0 : 0 < p) {ρ : ℝ} (hρ : ρ < 1) (h2 : 2 * p ≤ ρ)
    (r : ℕ) : 0 < ∫ x, x * (ρ * x - p) ^ r ∂μ := by
  haveI := H.prob
  have h1 : p < 1 / 2 := by linarith
  have hρ0 : 0 < ρ := by linarith
  rcases Nat.even_or_odd r with hr | hr
  · have hnn : 0 ≤ᵐ[μ] fun x => x * (ρ * x - p) ^ r := by
      filter_upwards [H.supp] with x hx
      exact mul_nonneg hx.1 (hr.pow_nonneg _)
    refine (integral_nonneg_of_ae hnn).lt_of_ne' fun hz => ?_
    rw [integral_eq_zero_iff_of_nonneg_ae hnn (H.integrable (by fun_prop))] at hz
    have h13 : ∫ x, x ^ 13 ∂μ ≤ ∫ _x, (1 / 2 : ℝ) ^ 13 ∂μ := by
      refine integral_mono_ae (H.integrable (by fun_prop)) (H.integrable (by fun_prop)) ?_
      filter_upwards [H.supp, hz] with x hx hx0
      have hx' : x ≤ 1 / 2 := by
        rcases mul_eq_zero.1 hx0 with h | h
        · rw [h]; norm_num
        · have hr0 : r ≠ 0 := by intro h'; rw [h', pow_zero] at h; norm_num at h
          have h3 := (pow_eq_zero_iff hr0).1 h
          nlinarith
      exact pow_le_pow_left₀ hx.1 hx' 13
    rw [H.mom] at h13
    have := H.lower_half h0 h1.le 12 (y := 0.0473) (by norm_num) (by norm_num)
    simp at h13
    norm_num at *
    linarith
  · have h3 := H.odd_pos h0 h1 hr
    have h4 : (ρ / 2) ^ r * ∫ x, x * (2 * x - 1) ^ r ∂μ ≤ ∫ x, x * (ρ * x - p) ^ r ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae (H.integrable (by fun_prop)) (H.integrable (by fun_prop)) ?_
      filter_upwards [H.supp] with x hx
      have h5 : ρ / 2 * (2 * x - 1) ≤ ρ * x - p := by linarith
      have h6 := hr.strictMono_pow.monotone h5
      simp only [mul_pow] at h6
      calc (ρ / 2) ^ r * (x * (2 * x - 1) ^ r) = x * ((ρ / 2) ^ r * (2 * x - 1) ^ r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 hx.1
    exact lt_of_lt_of_le (by positivity) h4

/-! ### The dual output law -/

/-- The dual output law `M e^{b(s)} ρ^s`. -/
noncomputable def _root_.InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity.Qd
    (b : ℕ → ℝ) (M ρ : ℝ) (s : ℕ) : ℝ := M * Real.exp (b (s + 1)) * ρ ^ (s + 1)

/-- The formal input `B_r` with output `Qd`. -/
noncomputable def _root_.InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity.Bin
    (p : ℝ) (μ : Measure ℝ) (M ρ : ℝ) (r : ℕ) : ℝ :=
  M / (1 - p) * ∫ x, ρ * x * ((ρ * x - p) / (1 - p)) ^ r ∂μ

/-- Zero divergence gap: `D(W_r‖Q) = U r - κ` with `U = -log ρ / (1 - p)`. -/
lemma row_div (H : DualData p b μ) (h0 : 0 < p) (h1 : p < 1) {κ ρ : ℝ} (hρ0 : 0 < ρ)
    (hQ : HasSum (Qd b (Real.exp κ) ρ) 1) (r : ℕ) :
    D (W p r) (Qd b (Real.exp κ) ρ) =
      ENNReal.ofReal (-Real.log ρ / (1 - p) * ((r + 1 : ℕ) : ℝ) - κ) ∧
      0 ≤ -Real.log ρ / (1 - p) * ((r + 1 : ℕ) : ℝ) - κ := by
  have hQ0 : ∀ s, 0 < Qd b (Real.exp κ) ρ s := fun s => by unfold Qd; positivity
  obtain ⟨h, a1, a2⟩ := H.row r
  have hs : HasSum (fun s => klt (W p r s) (Qd b (Real.exp κ) ρ s))
      (-Real.log ρ / (1 - p) * ((r + 1 : ℕ) : ℝ) - κ) := by
    have := ((((a1.sub a2).sub ((W_mean h0 h1 r).mul_right (Real.log ρ))).sub
      ((W_hasSum h0 h1 r).mul_right κ)).sub (W_hasSum h0 h1 r)).add hQ
    convert this using 1
    · funext s
      unfold klt
      rcases (W_nonneg h0 h1 r s).eq_or_lt with hw | hw
      · rw [← hw]; simp
      · have : Real.log (Qd b (Real.exp κ) ρ s) = κ + b (s + 1) + ((s + 1 : ℕ) : ℝ) * Real.log ρ := by
          unfold Qd
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_exp, Real.log_exp, Real.log_pow]
        rw [Real.log_div hw.ne' (hQ0 s).ne', this]; ring
    · ring
  refine ⟨?_, hs.nonneg fun s => klt_nonneg (W_nonneg h0 h1 r s) (hQ0 s)⟩
  unfold D
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun s => klt_nonneg (W_nonneg h0 h1 r s) (hQ0 s)) hs.summable]
  exact tsum_congr fun s => kt_of_pos (hQ0 s)

/-- `B W_p = Q`. -/
lemma Bin_out (H : DualData p b μ) (h1 : p < 1) (M ρ : ℝ) (s : ℕ) :
    ∑ r ∈ range (s + 1), Bin p μ M ρ r * W p r s = Qd b M ρ s := by
  have hq : 1 - p ≠ 0 := by linarith
  have e : ∀ r ∈ range (s + 1), Bin p μ M ρ r * W p r s =
      ∫ x, M * (ρ * x) * ((ρ * x - p) ^ r * p ^ (s - r) * (s.choose r : ℝ)) ∂μ := by
    intro r hr
    have hrs : r ≤ s := by simpa [Nat.lt_succ_iff] using hr
    rw [W_eq hrs, Bin, mul_assoc, mul_comm (M / (1 - p)), mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [div_pow, pow_succ (1 - p) r]
    field_simp
  rw [sum_congr rfl e, ← integral_finsetSum _ fun r _ => H.integrable (by fun_prop)]
  have e2 : ∀ x : ℝ, ∑ r ∈ range (s + 1),
      M * (ρ * x) * ((ρ * x - p) ^ r * p ^ (s - r) * (s.choose r : ℝ)) =
      M * ρ ^ (s + 1) * x ^ (s + 1) := by
    intro x
    rw [← mul_sum, ← add_pow]; ring
  simp_rw [e2]
  rw [integral_const_mul, H.mom, Qd]; ring

/-- If the formal input is nonnegative it is a law, and it attains the dual value. -/
theorem exact_of_nonneg (H : DualData p b μ) (h0 : 0 < p) (h1 : p < 1) {κ ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hQ : HasSum (Qd b (Real.exp κ) ρ) 1)
    (hB : ∀ r, 0 ≤ Bin p μ (Real.exp κ) ρ r) :
    cap κ p = -Real.log ρ / (1 - p) ∧
      ∃ P : PosIntDist, P.pmf = Bin p μ (Real.exp κ) ρ ∧ IsOpt κ p P := by
  have hq : 0 < 1 - p := by linarith
  set M := Real.exp κ
  set Q := Qd b M ρ
  have hQ0 : ∀ s, 0 < Q s := fun s => by simp only [Q, Qd]; positivity
  have hcol : ∀ s, HasSum (fun r => Bin p μ M ρ r * W p r s) (Q s) := fun s => by
    rw [show Q s = _ from (H.Bin_out h1 M ρ s).symm]
    apply hasSum_sum_of_ne_finset_zero
    intro r hr; rw [W_zero (by simpa using hr), mul_zero]
  have hB1 : HasSum (Bin p μ M ρ) 1 :=
    tonelli (G := fun s r => Bin p μ M ρ r * W p r s)
      (fun s r => mul_nonneg (hB r) (W_nonneg h0 h1 r s)) hcol
      (fun r => by simpa using (W_hasSum h0 h1 r).mul_left (Bin p μ M ρ r)) hQ
  have hQm : Summable fun s : ℕ => ((s + 1 : ℕ) : ℝ) * Q s := by
    have h2 := (summable_succ_pow_mul_geom 1 hρ0 hρ1).mul_left (M * ρ)
    refine Summable.of_nonneg_of_le (fun s => mul_nonneg (by positivity) (hQ0 s).le) (fun s => ?_) h2
    have h3 : Real.exp (b (s + 1)) ≤ 1 := Real.exp_le_one_iff.2 (H.nonpos _)
    simp only [Q, Qd]
    calc ((s + 1 : ℕ) : ℝ) * (M * Real.exp (b (s + 1)) * ρ ^ (s + 1))
        ≤ ((s + 1 : ℕ) : ℝ) * (M * 1 * ρ ^ (s + 1)) := by gcongr
      _ = _ := by push_cast; ring
  have hBm : HasSum (fun r : ℕ => Bin p μ M ρ r * (((r + 1 : ℕ) : ℝ) / (1 - p)))
      (∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * Q s) :=
    tonelli (G := fun s r => ((s + 1 : ℕ) : ℝ) * (Bin p μ M ρ r * W p r s))
      (fun s r => mul_nonneg (by positivity) (mul_nonneg (hB r) (W_nonneg h0 h1 r s)))
      (fun s => (hcol s).mul_left _)
      (fun r => by
        refine ((W_mean h0 h1 r).mul_left (Bin p μ M ρ r)).congr_fun fun s => by ring) hQm.hasSum
  let P : PosIntDist := ⟨Bin p μ M ρ, hB, hB1.summable, hB1.tsum_eq, by
    refine (hBm.summable.mul_right (1 - p)).congr fun r => by field_simp⟩
  have hout : out p P = Q := funext fun s => H.Bin_out h1 M ρ s
  have hrow := H.row_div h0 h1 hρ0 hQ
  set c := -Real.log ρ / (1 - p)
  have hle : cap κ p ≤ c := cap_le_of_dual h0 h1 (fun s => (hQ0 s).le) (fun r => (hrow r).2)
    fun r => (hrow r).1.le
  have havg : avgD p P Q = ENNReal.ofReal (c * meanRunLen P - κ) := by
    have hs : HasSum (fun r : ℕ => P.pmf r * (c * ((r + 1 : ℕ) : ℝ) - κ))
        (c * meanRunLen P - κ) := by
      have := ((mean_hasSum P).mul_left c).sub ((P_hasSum P).mul_right κ)
      simp only [one_mul] at this
      exact this.congr_fun fun r => by ring
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun r => mul_nonneg (P.nonneg r) (hrow r).2) hs.summable]
    refine tsum_congr fun r => ?_
    rw [(hrow r).1, ENNReal.ofReal_mul (P.nonneg r)]
  have hm := one_le_mean P
  have hnn : 0 ≤ c * meanRunLen P - κ := by
    have h2 := (hrow 0).2
    have hc : 0 < c := div_pos (by have := Real.log_neg hρ0 hρ1; linarith) hq
    push_cast at h2
    nlinarith
  have hinfo : (info p P).toReal = c * meanRunLen P - κ := by
    rw [← info_self h0 h1 P, hout, havg, ENNReal.toReal_ofReal hnn]
  have hrate : rate κ p P = c := by
    rw [rate, hinfo, sub_add_cancel, mul_div_assoc, div_self (mean_pos P).ne', mul_one]
  have hcap : cap κ p = c := le_antisymm hle (hrate ▸ rate_le_cap h0 h1 κ P)
  exact ⟨hcap, P, rfl, hrate.trans hcap.symm⟩

end DualData

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
