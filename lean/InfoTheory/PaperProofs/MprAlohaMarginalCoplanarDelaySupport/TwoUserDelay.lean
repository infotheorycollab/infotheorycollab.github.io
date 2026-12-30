import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.CitedInputs
import Lean.Util.CollectAxioms

/-!
# Theorems 6 & 7: Universal Two-User MPR Delay Master Identity & Exterior Drift Constancy

This module formalizes:
- **Theorem 6** (`thm:delay-master`):
  1. Moment finiteness `E[S(p)^k] < ∞` for every integer `k ≥ 1` (via the `W_{k+1}`
     Foster–Lyapunov drift bound + Meyn–Tweedie Thm. 14.3.7), and the exact identities
     `p q_1 B(p) = λ(2 - λ) - p^2 q_{12} π_{11}(p)` and
     `(μ(p) - 2λ) E[S(p)] = 2λ - 3λ^2 + (1 - 2p + 2p q_2/q_1) λ(2 - λ) + 2 p^3 (1 - q_2/q_1) q_{12} π_{11}(p)`.
  2. Capture closed form at `q_{12} = 0` (`D_capture(λ, 1) = (q_2(2-λ) - q_1 λ)/(2 q_1 (q_2 - λ))`)
     and unique `p = 1` optimality for `q_1/2 ≤ q_2 ≤ min(1/2, q_1)`.
  3. Strict reversal `D_MPR - D_capture = p^3 (q_1 - q_2) q_{12} π_{11}(p) / (q_1 λ (μ(p) - 2λ))
     ≥ p^3 (q_1 - q_2) q_{12} λ / (q_1 (μ(p) - 2λ)) > 0`.
- **Theorem 7** (`thm:delay-refute`, symbolic exterior drift constancy & exterior invariance,
  Appendix D):
  1. Exact piecewise constancy `(P V_0 - V_0)(i, j) + (i + j) ∈ {K_int(a), K_ax(a), K_0(a)}`.
  2. Exact exterior invariance `(P h - h)(i, j) = 0` for `max(i, j) ≥ M + 2` whenever `h` is
     supported on `{0, ..., M}^2`.
  3. Foster–Lyapunov upper/lower performance bound implications `E_π[S] ≤ U` and `E_π[S] ≥ L`.
-/

noncomputable section

open scoped BigOperators
open Set Finset

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 1. Exact Two-User Symmetric MPR Transition Operator -/

/-- Two-active total service rate `μ(p) = 2 p (1 - p) q_1 + 2 p^2 q_2`. -/
def muTwoUser (q1 q2 p : ℝ) : ℝ :=
  2 * p * (1 - p) * q1 + 2 * p ^ 2 * q2

/-- Valid parameter bundle for the symmetric two-user MPR model (Section VI). -/
structure TwoUserParams where
  q1 : ℝ
  q2 : ℝ
  q12 : ℝ
  p : ℝ
  lam : ℝ
  q2_pos : 0 < q2
  q2_le_q1 : q2 ≤ q1
  q1_le_one : q1 ≤ 1
  q12_nonneg : 0 ≤ q12
  q12_ge : 2 * q2 - 1 ≤ q12
  q12_le : q12 ≤ q2
  p_pos : 0 < p
  p_le_one : p ≤ 1
  lam_pos : 0 < lam
  lam_lt_half_mu : lam < muTwoUser q1 q2 p / 2

namespace TwoUserParams

variable (P : TwoUserParams)

lemma q1_pos : 0 < P.q1 := lt_of_lt_of_le P.q2_pos P.q2_le_q1

lemma half_mu_le_pq1 : muTwoUser P.q1 P.q2 P.p / 2 ≤ P.p * P.q1 := by
  unfold muTwoUser
  have hp2 : 0 ≤ P.p ^ 2 := sq_nonneg P.p
  nlinarith [P.q2_le_q1]

lemma lam_lt_pq1 : P.lam < P.p * P.q1 :=
  lt_of_lt_of_le P.lam_lt_half_mu P.half_mu_le_pq1

lemma lam_lt_one : P.lam < 1 := by
  have h1 : P.p * P.q1 ≤ 1 := by nlinarith [P.p_pos, P.p_le_one, P.q1_pos, P.q1_le_one]
  linarith [P.lam_lt_pq1]

lemma mu_sub_two_lam_pos : 0 < muTwoUser P.q1 P.q2 P.p - 2 * P.lam := by
  linarith [P.lam_lt_half_mu]

/-- Expected value of `g(a1, a2)` under independent `Bern(lam)` arrivals `(a1, a2) ∈ {0,1}^2`. -/
def arrivalExpect (lam : ℝ) (g : ℕ → ℕ → ℝ) : ℝ :=
  (1 - lam) * (1 - lam) * g 0 0 +
  lam * (1 - lam) * g 1 0 +
  (1 - lam) * lam * g 0 1 +
  lam * lam * g 1 1

/-- Exact one-step transition operator `(P f)(i, j)` of the symmetric two-user MPR chain
    on `ℕ × ℕ` with `Bern(lam)` arrivals and control `p`. -/
def twoUserP (f : ℕ × ℕ → ℝ) (x : ℕ × ℕ) : ℝ :=
  let i := x.1
  let j := x.2
  if i = 0 ∧ j = 0 then
    arrivalExpect P.lam (fun a1 a2 => f (a1, a2))
  else if 0 < i ∧ j = 0 then
    (P.p * P.q1) * arrivalExpect P.lam (fun a1 a2 => f (i - 1 + a1, a2)) +
    (1 - P.p * P.q1) * arrivalExpect P.lam (fun a1 a2 => f (i + a1, a2))
  else if i = 0 ∧ 0 < j then
    (P.p * P.q1) * arrivalExpect P.lam (fun a1 a2 => f (a1, j - 1 + a2)) +
    (1 - P.p * P.q1) * arrivalExpect P.lam (fun a1 a2 => f (a1, j + a2))
  else
    let p11 := P.p ^ 2 * P.q12
    let p10 := P.p * (1 - P.p) * P.q1 + P.p ^ 2 * (P.q2 - P.q12)
    let p00 := 1 - muTwoUser P.q1 P.q2 P.p + P.p ^ 2 * P.q12
    p11 * arrivalExpect P.lam (fun a1 a2 => f (i - 1 + a1, j - 1 + a2)) +
    p10 * arrivalExpect P.lam (fun a1 a2 => f (i - 1 + a1, j + a2)) +
    p10 * arrivalExpect P.lam (fun a1 a2 => f (i + a1, j - 1 + a2)) +
    p00 * arrivalExpect P.lam (fun a1 a2 => f (i + a1, j + a2))

lemma twoUserP_prob_nonneg_int :
    0 ≤ P.p ^ 2 * P.q12 ∧
    0 ≤ P.p * (1 - P.p) * P.q1 + P.p ^ 2 * (P.q2 - P.q12) ∧
    0 ≤ 1 - muTwoUser P.q1 P.q2 P.p + P.p ^ 2 * P.q12 := by
  refine ⟨mul_nonneg (sq_nonneg P.p) P.q12_nonneg, ?_, ?_⟩
  · have h1 : 0 ≤ P.p * (1 - P.p) * P.q1 :=
      mul_nonneg (mul_nonneg (le_of_lt P.p_pos) (sub_nonneg.mpr P.p_le_one)) (le_of_lt P.q1_pos)
    have h2 : 0 ≤ P.p ^ 2 * (P.q2 - P.q12) :=
      mul_nonneg (sq_nonneg P.p) (sub_nonneg.mpr P.q12_le)
    linarith
  · unfold muTwoUser
    have h0 : 0 ≤ 1 - 2 * P.q2 + P.q12 := by linarith [P.q12_ge]
    have h1 : 0 ≤ (1 - P.p) ^ 2 := sq_nonneg (1 - P.p)
    have h2 : 0 ≤ 2 * P.p * (1 - P.p) * (1 - P.q1) :=
      mul_nonneg (mul_nonneg (by linarith [P.p_pos]) (sub_nonneg.mpr P.p_le_one))
        (sub_nonneg.mpr P.q1_le_one)
    have h3 : 0 ≤ P.p ^ 2 * (1 - 2 * P.q2 + P.q12) := mul_nonneg (sq_nonneg P.p) h0
    linarith

/-! ### 2. Exact One-Step Drifts for `S`, `Δ^2`, `S^2`, and `1_{i≥1, j≥1}` -/

/-- Total backlog `S(i, j) = i + j`. -/
def fnS (x : ℕ × ℕ) : ℝ := (x.1 : ℝ) + (x.2 : ℝ)

/-- Queue difference `Δ(i, j) = i - j`. -/
def fnDelta (x : ℕ × ℕ) : ℝ := (x.1 : ℝ) - (x.2 : ℝ)

/-- Boundary backlog `b(i, j) = i · 1_{j = 0} + j · 1_{i = 0}`. -/
def fnB (x : ℕ × ℕ) : ℝ :=
  (if x.2 = 0 then (x.1 : ℝ) else 0) + (if x.1 = 0 then (x.2 : ℝ) else 0)

/-- Indicator `1_{i > 0, j > 0}`. -/
def fn11 (x : ℕ × ℕ) : ℝ := if 0 < x.1 ∧ 0 < x.2 then 1 else 0

/-- Indicator of coordinate axes `1_{i > 0, j = 0} + 1_{i = 0, j > 0}`. -/
def fnAxes (x : ℕ × ℕ) : ℝ :=
  if (0 < x.1 ∧ x.2 = 0) ∨ (x.1 = 0 ∧ 0 < x.2) then 1 else 0

/-- Exact one-step drift of `S`:
    `(P S - S)(i, j) = 2λ - p q_1 1_axes(i, j) - μ(p) 1_{11}(i, j)`. -/
theorem drift_S (x : ℕ × ℕ) :
    P.twoUserP fnS x - fnS x =
      2 * P.lam - P.p * P.q1 * fnAxes x - muTwoUser P.q1 P.q2 P.p * fn11 x := by
  rcases x with ⟨i, j⟩
  rcases i with _ | i <;> rcases j with _ | j
  · simp [twoUserP, arrivalExpect, fnS, fnAxes, fn11]; ring
  · simp [twoUserP, arrivalExpect, fnS, fnAxes, fn11]; ring
  · simp [twoUserP, arrivalExpect, fnS, fnAxes, fn11]; ring
  · simp [twoUserP, arrivalExpect, fnS, fnAxes, fn11, muTwoUser]; ring

/-- Exact one-step drift of `Δ^2`:
    `(P Δ^2 - Δ^2)(i, j) = 2λ(1 - λ) - 2 p q_1 b(i, j) + p q_1 1_axes(i, j)
      + (μ(p) - 2 p^2 q_{12}) 1_{11}(i, j)`. -/
theorem drift_Delta_sq (x : ℕ × ℕ) :
    P.twoUserP (fun y => (fnDelta y) ^ 2) x - (fnDelta x) ^ 2 =
      2 * P.lam * (1 - P.lam) - 2 * P.p * P.q1 * fnB x +
      P.p * P.q1 * fnAxes x + (muTwoUser P.q1 P.q2 P.p - 2 * P.p ^ 2 * P.q12) * fn11 x := by
  rcases x with ⟨i, j⟩
  rcases i with _ | i <;> rcases j with _ | j
  · simp [twoUserP, arrivalExpect, fnDelta, fnB, fnAxes, fn11]; ring
  · simp [twoUserP, arrivalExpect, fnDelta, fnB, fnAxes, fn11]; ring
  · simp [twoUserP, arrivalExpect, fnDelta, fnB, fnAxes, fn11]; ring
  · simp [twoUserP, arrivalExpect, fnDelta, fnB, fnAxes, fn11, muTwoUser]; ring

/-- Exact one-step drift of `S^2`:
    `(P S^2 - S^2)(i, j) = (4λ - 2 μ(p)) S(i, j) + 2(μ(p) - p q_1) b(i, j)
      + 2λ + 2λ^2 + (1 - 4λ)(p q_1 1_axes(i, j) + μ(p) 1_{11}(i, j)) + 2 p^2 q_{12} 1_{11}(i, j)`. -/
theorem drift_S_sq (x : ℕ × ℕ) :
    P.twoUserP (fun y => (fnS y) ^ 2) x - (fnS x) ^ 2 =
      (4 * P.lam - 2 * muTwoUser P.q1 P.q2 P.p) * fnS x +
      2 * (muTwoUser P.q1 P.q2 P.p - P.p * P.q1) * fnB x +
      (2 * P.lam + 2 * P.lam ^ 2) +
      (1 - 4 * P.lam) * (P.p * P.q1 * fnAxes x + muTwoUser P.q1 P.q2 P.p * fn11 x) +
      2 * P.p ^ 2 * P.q12 * fn11 x := by
  rcases x with ⟨i, j⟩
  rcases i with _ | i <;> rcases j with _ | j
  · simp [twoUserP, arrivalExpect, fnS, fnB, fnAxes, fn11]; ring
  · simp [twoUserP, arrivalExpect, fnS, fnB, fnAxes, fn11]; ring
  · simp [twoUserP, arrivalExpect, fnS, fnB, fnAxes, fn11]; ring
  · simp [twoUserP, arrivalExpect, fnS, fnB, fnAxes, fn11, muTwoUser]; ring

/-- Exact one-step lower bound `P(1_{11})(i, j) ≥ λ^2` for every `(i, j) ∈ ℕ × ℕ`
    (from the independent arrival event `A_1 = A_2 = 1`). -/
theorem twoUserP_fn11_ge_lam_sq (x : ℕ × ℕ) :
    P.lam ^ 2 ≤ P.twoUserP fn11 x := by
  rcases x with ⟨i, j⟩
  have h1m : 0 ≤ 1 - P.lam := by linarith [P.lam_lt_one]
  have hlam : 0 ≤ P.lam := le_of_lt P.lam_pos
  have hpq1 : 0 ≤ P.p * P.q1 := mul_nonneg (le_of_lt P.p_pos) (le_of_lt P.q1_pos)
  have hpq1_le : P.p * P.q1 ≤ 1 := by
    nlinarith [P.p_pos, P.p_le_one, P.q1_pos, P.q1_le_one]
  have hAE : ∀ u v : ℕ, P.lam ^ 2 ≤ arrivalExpect P.lam (fun a1 a2 => fn11 (u + a1, v + a2)) := by
    intro u v
    unfold arrivalExpect
    dsimp only
    have h00 : 0 ≤ fn11 (u + 0, v + 0) := by unfold fn11; split_ifs <;> norm_num
    have h10 : 0 ≤ fn11 (u + 1, v + 0) := by unfold fn11; split_ifs <;> norm_num
    have h01 : 0 ≤ fn11 (u + 0, v + 1) := by unfold fn11; split_ifs <;> norm_num
    have h11 : fn11 (u + 1, v + 1) = 1 := by unfold fn11; simp
    rw [h11]
    nlinarith [mul_nonneg h1m h1m, mul_nonneg hlam h1m, mul_nonneg h1m hlam]
  rcases i with _ | i <;> rcases j with _ | j
  · simp only [twoUserP, and_self, ↓reduceIte]
    simpa using hAE 0 0
  · simp only [twoUserP, Nat.succ_ne_zero, and_false, false_and, ↓reduceIte,
      Nat.succ_pos, and_self]
    have h1 := hAE 0 j
    have h2 := hAE 0 (j + 1)
    simp only [Nat.zero_add, Nat.add_sub_cancel] at h1 h2 ⊢
    nlinarith
  · simp only [twoUserP, Nat.succ_ne_zero, false_and, ↓reduceIte, Nat.succ_pos, and_self]
    have h1 := hAE i 0
    have h2 := hAE (i + 1) 0
    simp only [Nat.zero_add, Nat.add_sub_cancel] at h1 h2 ⊢
    nlinarith
  · simp only [twoUserP, Nat.succ_ne_zero, and_false, false_and, ↓reduceIte]
    obtain ⟨hp11, hp10, hp00⟩ := P.twoUserP_prob_nonneg_int
    have hsum : P.p ^ 2 * P.q12 +
        (P.p * (1 - P.p) * P.q1 + P.p ^ 2 * (P.q2 - P.q12)) +
        (P.p * (1 - P.p) * P.q1 + P.p ^ 2 * (P.q2 - P.q12)) +
        (1 - muTwoUser P.q1 P.q2 P.p + P.p ^ 2 * P.q12) = 1 := by
      unfold muTwoUser; ring
    have h1 := hAE i j
    have h2 := hAE i (j + 1)
    have h3 := hAE (i + 1) j
    have h4 := hAE (i + 1) (j + 1)
    simp only [Nat.add_sub_cancel] at h1 h2 h3 h4 ⊢
    nlinarith

/-! ### 3. Polynomial Drift Bound for `W_{k+1}(i, j) = i^{k+1} + j^{k+1}` (Theorem 6(1)) -/

/-- Auxiliary binomial bound: for `n : ℕ`, `d ∈ {-1, 0, 1}`, and `k ≥ 1`,
    `(n + d)^{k+1} - n^{k+1} ≤ (k + 1) n^k d + 2^{k+1} (n^{k-1} + 1)`. -/
lemma nat_step_pow_bound (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (d : ℝ) (hd : |d| ≤ 1) :
    ((n : ℝ) + d) ^ (k + 1) - (n : ℝ) ^ (k + 1) ≤
      ((k : ℝ) + 1) * (n : ℝ) ^ k * d + (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k - 1) + 1) := by
  have hbinom : ((n : ℝ) + d) ^ (k + 1) =
      ∑ r ∈ Finset.range (k + 2), (Nat.choose (k + 1) r : ℝ) * (n : ℝ) ^ r * d ^ (k + 1 - r) := by
    rw [add_pow]
    congr 1; ext r; ring
  have hsplit : ∑ r ∈ Finset.range (k + 2),
        (Nat.choose (k + 1) r : ℝ) * (n : ℝ) ^ r * d ^ (k + 1 - r) =
      (n : ℝ) ^ (k + 1) + ((k : ℝ) + 1) * (n : ℝ) ^ k * d +
      ∑ r ∈ Finset.range k, (Nat.choose (k + 1) r : ℝ) * (n : ℝ) ^ r * d ^ (k + 1 - r) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul,
      Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, Nat.cast_add]
    ring
  rw [hbinom, hsplit]
  have hrem : ∑ r ∈ Finset.range k,
      (Nat.choose (k + 1) r : ℝ) * (n : ℝ) ^ r * d ^ (k + 1 - r) ≤
      (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k - 1) + 1) := by
    have hterm : ∀ r ∈ Finset.range k,
        (Nat.choose (k + 1) r : ℝ) * (n : ℝ) ^ r * d ^ (k + 1 - r) ≤
        (Nat.choose (k + 1) r : ℝ) * ((n : ℝ) ^ (k - 1) + 1) := by
      intro r hr
      have hrk : r ≤ k - 1 := by
        simp only [Finset.mem_range] at hr
        omega
      have hdpow : d ^ (k + 1 - r) ≤ 1 := by
        have habs : |d ^ (k + 1 - r)| ≤ 1 := by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg d) hd
        exact (abs_le.mp habs).2
      have hnpow : (n : ℝ) ^ r ≤ (n : ℝ) ^ (k - 1) + 1 := by
        by_cases hn0 : n = 0
        · subst hn0
          by_cases hr0 : r = 0
          · subst hr0; simp
          · simp [zero_pow hr0]; positivity
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
          have := pow_le_pow_right₀ hn1 hrk
          linarith
      have hch : (0 : ℝ) ≤ (Nat.choose (k + 1) r : ℝ) := Nat.cast_nonneg _
      have h1 : (Nat.choose (k + 1) r : ℝ) * (n : ℝ) ^ r * d ^ (k + 1 - r) ≤
          (Nat.choose (k + 1) r : ℝ) * (n : ℝ) ^ r * 1 := by
        apply mul_le_mul_of_nonneg_left hdpow (mul_nonneg hch (pow_nonneg (Nat.cast_nonneg n) r))
      nlinarith
    calc ∑ r ∈ Finset.range k, (Nat.choose (k + 1) r : ℝ) * (n : ℝ) ^ r * d ^ (k + 1 - r)
        ≤ ∑ r ∈ Finset.range k, (Nat.choose (k + 1) r : ℝ) * ((n : ℝ) ^ (k - 1) + 1) :=
          Finset.sum_le_sum hterm
      _ = (∑ r ∈ Finset.range k, (Nat.choose (k + 1) r : ℝ)) * ((n : ℝ) ^ (k - 1) + 1) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ r ∈ Finset.range (k + 2), (Nat.choose (k + 1) r : ℝ)) * ((n : ℝ) ^ (k - 1) + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          intro _ _ _; exact Nat.cast_nonneg _
      _ = (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k - 1) + 1) := by
          have h2 : ∑ r ∈ Finset.range (k + 2), (Nat.choose (k + 1) r : ℝ) = (2 : ℝ) ^ (k + 1) := by
            have := Nat.sum_range_choose (k + 1)
            exact_mod_cast this
          rw [h2]
  linarith

/-- One-coordinate `Bern(lam)` arrival minus `Bern(s)` departure drift of `n ↦ n^{k+1}`
    for `n ≥ 1`. -/
lemma single_coord_pow_drift (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n)
    (lam s : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * ((1 - lam) * ((n - 1 : ℕ) : ℝ) ^ (k + 1) + lam * (n : ℝ) ^ (k + 1)) +
    (1 - s) * ((1 - lam) * (n : ℝ) ^ (k + 1) + lam * ((n + 1 : ℕ) : ℝ) ^ (k + 1)) -
    (n : ℝ) ^ (k + 1) ≤
      ((k : ℝ) + 1) * (n : ℝ) ^ k * (lam - s) +
      (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k - 1) + 1) := by
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) + (-1) := by
    rw [Nat.cast_sub hn]; ring
  have hadd : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hm := nat_step_pow_bound k hk n (-1) (by norm_num)
  have hp := nat_step_pow_bound k hk n 1 (by norm_num)
  rw [← hsub] at hm
  rw [← hadd] at hp
  have hw1 : 0 ≤ s * (1 - lam) := mul_nonneg hs0 (by linarith)
  have hw2 : 0 ≤ (1 - s) * lam := mul_nonneg (by linarith) hlam0
  have hcomb :
      s * (1 - lam) * (((n - 1 : ℕ) : ℝ) ^ (k + 1) - (n : ℝ) ^ (k + 1)) +
      (1 - s) * lam * (((n + 1 : ℕ) : ℝ) ^ (k + 1) - (n : ℝ) ^ (k + 1)) ≤
      s * (1 - lam) * (((k : ℝ) + 1) * (n : ℝ) ^ k * (-1) +
        (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k - 1) + 1)) +
      (1 - s) * lam * (((k : ℝ) + 1) * (n : ℝ) ^ k * 1 +
        (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k - 1) + 1)) := by
    exact add_le_add (mul_le_mul_of_nonneg_left hm hw1) (mul_le_mul_of_nonneg_left hp hw2)
  have hlhs :
      s * ((1 - lam) * ((n - 1 : ℕ) : ℝ) ^ (k + 1) + lam * (n : ℝ) ^ (k + 1)) +
      (1 - s) * ((1 - lam) * (n : ℝ) ^ (k + 1) + lam * ((n + 1 : ℕ) : ℝ) ^ (k + 1)) -
      (n : ℝ) ^ (k + 1) =
      s * (1 - lam) * (((n - 1 : ℕ) : ℝ) ^ (k + 1) - (n : ℝ) ^ (k + 1)) +
      (1 - s) * lam * (((n + 1 : ℕ) : ℝ) ^ (k + 1) - (n : ℝ) ^ (k + 1)) := by ring
  have hwsum : s * (1 - lam) + (1 - s) * lam ≤ 1 := by
    have : 1 - (s * (1 - lam) + (1 - s) * lam) = s * lam + (1 - s) * (1 - lam) := by ring
    nlinarith [mul_nonneg hs0 hlam0, mul_nonneg (show 0 ≤ 1 - s by linarith)
      (show 0 ≤ 1 - lam by linarith)]
  have hC : 0 ≤ (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k - 1) + 1) := by positivity
  rw [hlhs]
  calc s * (1 - lam) * (((n - 1 : ℕ) : ℝ) ^ (k + 1) - (n : ℝ) ^ (k + 1)) +
        (1 - s) * lam * (((n + 1 : ℕ) : ℝ) ^ (k + 1) - (n : ℝ) ^ (k + 1))
      ≤ ((k : ℝ) + 1) * (n : ℝ) ^ k * (lam - s) +
        (s * (1 - lam) + (1 - s) * lam) * ((2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k - 1) + 1)) := by
        linarith
    _ ≤ ((k : ℝ) + 1) * (n : ℝ) ^ k * (lam - s) +
        1 * ((2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k - 1) + 1)) := by
        linarith [mul_le_mul_of_nonneg_right hwsum hC]
    _ = ((k : ℝ) + 1) * (n : ℝ) ^ k * (lam - s) +
        (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k - 1) + 1) := by ring

/-- Exact polynomial Foster–Lyapunov drift bound for `W_{k+1}(i, j) = i^{k+1} + j^{k+1}`:
    outside a finite box `R`, `(P W_{k+1} - W_{k+1})(i, j) ≤ -c_k (i + j)^k`. -/
theorem drift_W_poly_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ (c : ℝ) (R : ℕ), 0 < c ∧
      ∀ i j : ℕ, R < i ∨ R < j →
        P.twoUserP (fun y => (y.1 : ℝ) ^ (k + 1) + (y.2 : ℝ) ^ (k + 1)) (i, j) -
          ((i : ℝ) ^ (k + 1) + (j : ℝ) ^ (k + 1)) ≤ -c * ((i : ℝ) + (j : ℝ)) ^ k := by
  set γ := muTwoUser P.q1 P.q2 P.p / 2 - P.lam with hγ_def
  have hγ : 0 < γ := sub_pos.mpr P.lam_lt_half_mu
  have hlam0 : 0 ≤ P.lam := le_of_lt P.lam_pos
  have hlam1 : P.lam ≤ 1 := le_of_lt P.lam_lt_one
  have hpq1_0 : 0 ≤ P.p * P.q1 := mul_nonneg (le_of_lt P.p_pos) (le_of_lt P.q1_pos)
  have hpq1_1 : P.p * P.q1 ≤ 1 := by nlinarith [P.p_pos, P.p_le_one, P.q1_pos, P.q1_le_one]
  have hmu2_0 : 0 ≤ muTwoUser P.q1 P.q2 P.p / 2 := by linarith [P.lam_pos, P.lam_lt_half_mu]
  have hmu2_1 : muTwoUser P.q1 P.q2 P.p / 2 ≤ 1 := le_trans P.half_mu_le_pq1 hpq1_1
  -- Pointwise drift bound for all (i, j) ≠ (0, 0)
  have hdrift_all : ∀ i j : ℕ, 0 < i ∨ 0 < j →
      P.twoUserP (fun y => (y.1 : ℝ) ^ (k + 1) + (y.2 : ℝ) ^ (k + 1)) (i, j) -
        ((i : ℝ) ^ (k + 1) + (j : ℝ) ^ (k + 1)) ≤
      -((k : ℝ) + 1) * γ * ((i : ℝ) ^ k + (j : ℝ) ^ k) +
      (2 : ℝ) ^ (k + 1) * ((i : ℝ) ^ (k - 1) + (j : ℝ) ^ (k - 1) + 2) := by
    intro i j hij
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsplit_twoUserP : ∀ (f1 f2 : ℕ → ℝ),
        P.twoUserP (fun y => f1 y.1 + f2 y.2) (i, j) =
        P.twoUserP (fun y => f1 y.1) (i, j) + P.twoUserP (fun y => f2 y.2) (i, j) := by
      intro f1 f2
      unfold twoUserP arrivalExpect
      dsimp only
      split_ifs <;> ring
    rw [hsplit_twoUserP (fun n => (n : ℝ) ^ (k + 1)) (fun n => (n : ℝ) ^ (k + 1))]
    rcases i with _ | i <;> rcases j with _ | j
    · omega
    · -- i = 0, j + 1 > 0
      have h1 : P.twoUserP (fun y => (y.1 : ℝ) ^ (k + 1)) (0, j + 1) - (0 : ℝ) ^ (k + 1) =
          P.lam := by
        simp [twoUserP, arrivalExpect, zero_pow (Nat.succ_ne_zero k)]; ring
      have h2 : P.twoUserP (fun y => (y.2 : ℝ) ^ (k + 1)) (0, j + 1) - ((j + 1 : ℕ) : ℝ) ^ (k + 1) =
          (P.p * P.q1) * ((1 - P.lam) * ((j : ℕ) : ℝ) ^ (k + 1) + P.lam * ((j + 1 : ℕ) : ℝ) ^ (k + 1)) +
          (1 - P.p * P.q1) * ((1 - P.lam) * ((j + 1 : ℕ) : ℝ) ^ (k + 1) +
            P.lam * ((j + 2 : ℕ) : ℝ) ^ (k + 1)) - ((j + 1 : ℕ) : ℝ) ^ (k + 1) := by
        simp [twoUserP, arrivalExpect]; ring
      have h2b := single_coord_pow_drift k hk (j + 1) (Nat.succ_pos j) P.lam (P.p * P.q1)
        hlam0 hlam1 hpq1_0 hpq1_1
      simp only [Nat.add_sub_cancel] at h2b
      have h2b' : (P.p * P.q1) * ((1 - P.lam) * ((j : ℕ) : ℝ) ^ (k + 1) +
            P.lam * ((j + 1 : ℕ) : ℝ) ^ (k + 1)) +
          (1 - P.p * P.q1) * ((1 - P.lam) * ((j + 1 : ℕ) : ℝ) ^ (k + 1) +
            P.lam * ((j + 2 : ℕ) : ℝ) ^ (k + 1)) - ((j + 1 : ℕ) : ℝ) ^ (k + 1) ≤
          ((k : ℝ) + 1) * ((j + 1 : ℕ) : ℝ) ^ k * (P.lam - P.p * P.q1) +
          (2 : ℝ) ^ (k + 1) * (((j + 1 : ℕ) : ℝ) ^ (k - 1) + 1) := h2b
      have hgam : P.lam - P.p * P.q1 ≤ -γ := by linarith [P.half_mu_le_pq1]
      have hlam_le : P.lam ≤ (2 : ℝ) ^ (k + 1) * ((0 : ℝ) ^ (k - 1) + 1) := by
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ (k - 1) := pow_nonneg le_rfl _
        nlinarith
      have h0k : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
      have hgoal : P.twoUserP (fun y => (y.1 : ℝ) ^ (k + 1)) (0, j + 1) +
          P.twoUserP (fun y => (y.2 : ℝ) ^ (k + 1)) (0, j + 1) -
          (((0 : ℕ) : ℝ) ^ (k + 1) + ((j + 1 : ℕ) : ℝ) ^ (k + 1)) =
          (P.twoUserP (fun y => (y.1 : ℝ) ^ (k + 1)) (0, j + 1) - (0 : ℝ) ^ (k + 1)) +
          (P.twoUserP (fun y => (y.2 : ℝ) ^ (k + 1)) (0, j + 1) - ((j + 1 : ℕ) : ℝ) ^ (k + 1)) := by
        simp; ring
      rw [hgoal, h1, h2]
      simp only [Nat.cast_zero, h0k, zero_add]
      have hmul : ((k : ℝ) + 1) * ((j + 1 : ℕ) : ℝ) ^ k * (P.lam - P.p * P.q1) ≤
          -((k : ℝ) + 1) * γ * ((j + 1 : ℕ) : ℝ) ^ k := by
        have hnn : 0 ≤ ((k : ℝ) + 1) * ((j + 1 : ℕ) : ℝ) ^ k := by positivity
        nlinarith
      linarith
    · -- i + 1 > 0, j = 0
      have h2 : P.twoUserP (fun y => (y.2 : ℝ) ^ (k + 1)) (i + 1, 0) - (0 : ℝ) ^ (k + 1) =
          P.lam := by
        simp [twoUserP, arrivalExpect, zero_pow (Nat.succ_ne_zero k)]; ring
      have h1 : P.twoUserP (fun y => (y.1 : ℝ) ^ (k + 1)) (i + 1, 0) - ((i + 1 : ℕ) : ℝ) ^ (k + 1) =
          (P.p * P.q1) * ((1 - P.lam) * ((i : ℕ) : ℝ) ^ (k + 1) + P.lam * ((i + 1 : ℕ) : ℝ) ^ (k + 1)) +
          (1 - P.p * P.q1) * ((1 - P.lam) * ((i + 1 : ℕ) : ℝ) ^ (k + 1) +
            P.lam * ((i + 2 : ℕ) : ℝ) ^ (k + 1)) - ((i + 1 : ℕ) : ℝ) ^ (k + 1) := by
        simp [twoUserP, arrivalExpect]; ring
      have h1b := single_coord_pow_drift k hk (i + 1) (Nat.succ_pos i) P.lam (P.p * P.q1)
        hlam0 hlam1 hpq1_0 hpq1_1
      simp only [Nat.add_sub_cancel] at h1b
      have h1b' : (P.p * P.q1) * ((1 - P.lam) * ((i : ℕ) : ℝ) ^ (k + 1) +
            P.lam * ((i + 1 : ℕ) : ℝ) ^ (k + 1)) +
          (1 - P.p * P.q1) * ((1 - P.lam) * ((i + 1 : ℕ) : ℝ) ^ (k + 1) +
            P.lam * ((i + 2 : ℕ) : ℝ) ^ (k + 1)) - ((i + 1 : ℕ) : ℝ) ^ (k + 1) ≤
          ((k : ℝ) + 1) * ((i + 1 : ℕ) : ℝ) ^ k * (P.lam - P.p * P.q1) +
          (2 : ℝ) ^ (k + 1) * (((i + 1 : ℕ) : ℝ) ^ (k - 1) + 1) := h1b
      have hgam : P.lam - P.p * P.q1 ≤ -γ := by linarith [P.half_mu_le_pq1]
      have hlam_le : P.lam ≤ (2 : ℝ) ^ (k + 1) * ((0 : ℝ) ^ (k - 1) + 1) := by
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ (k - 1) := pow_nonneg le_rfl _
        nlinarith
      have h0k : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
      have hgoal : P.twoUserP (fun y => (y.1 : ℝ) ^ (k + 1)) (i + 1, 0) +
          P.twoUserP (fun y => (y.2 : ℝ) ^ (k + 1)) (i + 1, 0) -
          (((i + 1 : ℕ) : ℝ) ^ (k + 1) + ((0 : ℕ) : ℝ) ^ (k + 1)) =
          (P.twoUserP (fun y => (y.1 : ℝ) ^ (k + 1)) (i + 1, 0) - ((i + 1 : ℕ) : ℝ) ^ (k + 1)) +
          (P.twoUserP (fun y => (y.2 : ℝ) ^ (k + 1)) (i + 1, 0) - (0 : ℝ) ^ (k + 1)) := by
        simp; ring
      rw [hgoal, h1, h2]
      simp only [Nat.cast_zero, h0k, add_zero]
      have hmul : ((k : ℝ) + 1) * ((i + 1 : ℕ) : ℝ) ^ k * (P.lam - P.p * P.q1) ≤
          -((k : ℝ) + 1) * γ * ((i + 1 : ℕ) : ℝ) ^ k := by
        have hnn : 0 ≤ ((k : ℝ) + 1) * ((i + 1 : ℕ) : ℝ) ^ k := by positivity
        nlinarith
      linarith
    · -- i + 1 > 0, j + 1 > 0
      have h1 : P.twoUserP (fun y => (y.1 : ℝ) ^ (k + 1)) (i + 1, j + 1) -
          ((i + 1 : ℕ) : ℝ) ^ (k + 1) =
          (muTwoUser P.q1 P.q2 P.p / 2) *
            ((1 - P.lam) * ((i : ℕ) : ℝ) ^ (k + 1) + P.lam * ((i + 1 : ℕ) : ℝ) ^ (k + 1)) +
          (1 - muTwoUser P.q1 P.q2 P.p / 2) *
            ((1 - P.lam) * ((i + 1 : ℕ) : ℝ) ^ (k + 1) + P.lam * ((i + 2 : ℕ) : ℝ) ^ (k + 1)) -
          ((i + 1 : ℕ) : ℝ) ^ (k + 1) := by
        simp [twoUserP, arrivalExpect, muTwoUser]; ring
      have h2 : P.twoUserP (fun y => (y.2 : ℝ) ^ (k + 1)) (i + 1, j + 1) -
          ((j + 1 : ℕ) : ℝ) ^ (k + 1) =
          (muTwoUser P.q1 P.q2 P.p / 2) *
            ((1 - P.lam) * ((j : ℕ) : ℝ) ^ (k + 1) + P.lam * ((j + 1 : ℕ) : ℝ) ^ (k + 1)) +
          (1 - muTwoUser P.q1 P.q2 P.p / 2) *
            ((1 - P.lam) * ((j + 1 : ℕ) : ℝ) ^ (k + 1) + P.lam * ((j + 2 : ℕ) : ℝ) ^ (k + 1)) -
          ((j + 1 : ℕ) : ℝ) ^ (k + 1) := by
        simp [twoUserP, arrivalExpect, muTwoUser]; ring
      have h1b := single_coord_pow_drift k hk (i + 1) (Nat.succ_pos i) P.lam
        (muTwoUser P.q1 P.q2 P.p / 2) hlam0 hlam1 hmu2_0 hmu2_1
      have h2b := single_coord_pow_drift k hk (j + 1) (Nat.succ_pos j) P.lam
        (muTwoUser P.q1 P.q2 P.p / 2) hlam0 hlam1 hmu2_0 hmu2_1
      simp only [Nat.add_sub_cancel] at h1b h2b
      have hgam_eq : P.lam - muTwoUser P.q1 P.q2 P.p / 2 = -γ := by dsimp [γ]; ring
      rw [hgam_eq] at h1b h2b
      linarith
  -- Choose c and R so that -(k+1)γ(i^k + j^k) + 2^{k+1}(i^{k-1} + j^{k-1} + 2) ≤ -c(i+j)^k
  let c : ℝ := ((k : ℝ) + 1) * γ / (2 * (2 : ℝ) ^ k)
  have hc : 0 < c := by positivity
  let R : ℕ := Nat.ceil (8 * (2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * γ)) + 1
  refine ⟨c, R, hc, ?_⟩
  intro i j hR
  have hij : 0 < i ∨ 0 < j := by omega
  have h1 := hdrift_all i j hij
  have hpow_sum : ((i : ℝ) + (j : ℝ)) ^ k ≤ (2 : ℝ) ^ k * ((i : ℝ) ^ k + (j : ℝ) ^ k) := by
    have hmax : (i : ℝ) + (j : ℝ) ≤ 2 * max (i : ℝ) (j : ℝ) := by
      linarith [le_max_left (i : ℝ) (j : ℝ), le_max_right (i : ℝ) (j : ℝ)]
    have hle : ((i : ℝ) + (j : ℝ)) ^ k ≤ (2 * max (i : ℝ) (j : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) hmax k
    rw [mul_pow] at hle
    have hmk : (max (i : ℝ) (j : ℝ)) ^ k ≤ (i : ℝ) ^ k + (j : ℝ) ^ k := by
      rcases le_total (i : ℝ) (j : ℝ) with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) i) k]
      · rw [max_eq_left h]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) j) k]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
  -- Show 2^{k+1} (i^{k-1} + j^{k-1} + 2) ≤ ((k+1) γ / 2) (i^k + j^k) when R < i ∨ R < j
  set M := max (i : ℝ) (j : ℝ)
  have hMR : (R : ℝ) < M := by
    rcases hR with hi | hj
    · exact lt_of_lt_of_le (Nat.cast_lt.mpr hi) (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.cast_lt.mpr hj) (le_max_right _ _)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.succ_pos _
    linarith
  have hM_bound : 8 * (2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * γ) ≤ M := by
    have hceil : 8 * (2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * γ) ≤
        (Nat.ceil (8 * (2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * γ)) : ℝ) := Nat.le_ceil _
    have hRcast : (Nat.ceil (8 * (2 : ℝ) ^ (k + 1) / (((k : ℝ) + 1) * γ)) : ℝ) ≤ (R : ℝ) := by
      dsimp [R]; push_cast; linarith
    linarith
  have hM_mul : 8 * (2 : ℝ) ^ (k + 1) ≤ ((k : ℝ) + 1) * γ * M := by
    have hden : 0 < ((k : ℝ) + 1) * γ := by positivity
    have h1' := (div_le_iff₀ hden).mp hM_bound
    linarith
  have hlow : (i : ℝ) ^ (k - 1) + (j : ℝ) ^ (k - 1) + 2 ≤ 4 * M ^ (k - 1) := by
    have hiM : (i : ℝ) ^ (k - 1) ≤ M ^ (k - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg i) (le_max_left _ _) _
    have hjM : (j : ℝ) ^ (k - 1) ≤ M ^ (k - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg j) (le_max_right _ _) _
    have h1M : 1 ≤ M ^ (k - 1) := one_le_pow₀ hM1
    linarith
  have hMk : M ^ k = M * M ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hMk_le : M ^ k ≤ (i : ℝ) ^ k + (j : ℝ) ^ k := by
    rcases le_total (i : ℝ) (j : ℝ) with h | h
    · rw [show M = (j : ℝ) from max_eq_right h]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) i) k]
    · rw [show M = (i : ℝ) from max_eq_left h]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) j) k]
  have hdom : (2 : ℝ) ^ (k + 1) * ((i : ℝ) ^ (k - 1) + (j : ℝ) ^ (k - 1) + 2) ≤
      (((k : ℝ) + 1) * γ / 2) * ((i : ℝ) ^ k + (j : ℝ) ^ k) := by
    have hMp : 0 ≤ M ^ (k - 1) := pow_nonneg (by linarith) _
    have h2p : 0 ≤ (2 : ℝ) ^ (k + 1) := by positivity
    have hstep1 : 2 * ((2 : ℝ) ^ (k + 1) * ((i : ℝ) ^ (k - 1) + (j : ℝ) ^ (k - 1) + 2)) ≤
        (8 * (2 : ℝ) ^ (k + 1)) * M ^ (k - 1) := by nlinarith
    have hstep2 : (8 * (2 : ℝ) ^ (k + 1)) * M ^ (k - 1) ≤
        (((k : ℝ) + 1) * γ * M) * M ^ (k - 1) := mul_le_mul_of_nonneg_right hM_mul hMp
    have hstep3 : (((k : ℝ) + 1) * γ * M) * M ^ (k - 1) = ((k : ℝ) + 1) * γ * M ^ k := by
      rw [hMk]; ring
    have hstep4 : ((k : ℝ) + 1) * γ * M ^ k ≤ ((k : ℝ) + 1) * γ * ((i : ℝ) ^ k + (j : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hMk_le (by positivity)
    linarith
  have hc_bound : c * ((i : ℝ) + (j : ℝ)) ^ k ≤
      (((k : ℝ) + 1) * γ / 2) * ((i : ℝ) ^ k + (j : ℝ) ^ k) := by
    dsimp [c]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1' : ((k : ℝ) + 1) * γ / (2 * (2 : ℝ) ^ k) * ((i : ℝ) + (j : ℝ)) ^ k ≤
        ((k : ℝ) + 1) * γ / (2 * (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * ((i : ℝ) ^ k + (j : ℝ) ^ k)) :=
      mul_le_mul_of_nonneg_left hpow_sum (by positivity)
    have h2' : ((k : ℝ) + 1) * γ / (2 * (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * ((i : ℝ) ^ k + (j : ℝ) ^ k)) =
        (((k : ℝ) + 1) * γ / 2) * ((i : ℝ) ^ k + (j : ℝ) ^ k) := by field_simp
    linarith
  linarith

/-! ### 4. Theorem 6 (Master Identity, Capture Optimality, and Strict Reversal) -/

/-- Exact capture delay formula `D_capture(λ, p)` from Theorem 6(2). -/
def delayCapture (q1 q2 p lam : ℝ) : ℝ :=
  (2 * lam - 3 * lam ^ 2 + (1 - 2 * p + 2 * p * (q2 / q1)) * lam * (2 - lam)) /
    (2 * lam * (muTwoUser q1 q2 p - 2 * lam))

/-- The persistent-access capture formula on its full stable domain. -/
theorem delayCapture_one {q1 q2 lam : ℝ}
    (hq1 : 0 < q1) (hlam : 0 < lam) (hstab : lam < q2) :
    delayCapture q1 q2 1 lam = (q2 * (2 - lam) - q1 * lam) / (2 * q1 * (q2 - lam)) := by
  have hmu : muTwoUser q1 q2 1 = 2 * q2 := by unfold muTwoUser; ring
  have hq : q2 - lam ≠ 0 := sub_ne_zero.mpr (ne_of_gt hstab)
  have hden : 2 * q2 - 2 * lam ≠ 0 := by linarith only [hstab]
  rw [delayCapture, hmu]
  field_simp [hq1.ne', hlam.ne', hq, hden]
  <;> ring

/-- **Theorem 6, Part 1:** Under the stationary chain matching `P.twoUserP`,
    `E[S^k] < ∞` for all `k ≥ 1`, and `B(p)` and `E[S(p)]` satisfy the exact
    identities (eq:B-identity) and (eq:master-identity). -/
theorem theorem6_part1 (M : TwoUserChainData) (hP : M.P = P.twoUserP)
    (hFL : FosterLyapunovInput M) :
    (∀ k : ℕ, 1 ≤ k → M.Integrable (fun x => (fnS x) ^ k)) ∧
    P.p * P.q1 * M.E fnB = P.lam * (2 - P.lam) - P.p ^ 2 * P.q12 * M.E fn11 ∧
    (muTwoUser P.q1 P.q2 P.p - 2 * P.lam) * M.E fnS =
      2 * P.lam - 3 * P.lam ^ 2 +
      (1 - 2 * P.p + 2 * P.p * (P.q2 / P.q1)) * P.lam * (2 - P.lam) +
      2 * P.p ^ 3 * (1 - P.q2 / P.q1) * P.q12 * M.E fn11 := by
  have hint_Sk : ∀ k : ℕ, 1 ≤ k → M.Integrable (fun x => (fnS x) ^ k) := by
    intro k hk
    obtain ⟨c, R, hc, hbound⟩ := P.drift_W_poly_bound k hk
    apply hFL.foster_integrable (fun y => (y.1 : ℝ) ^ (k + 1) + (y.2 : ℝ) ^ (k + 1))
      (fun y => (fnS y) ^ k) c R hc
    · intro y; positivity
    · intro y; exact pow_nonneg (by unfold fnS; positivity) k
    · intro i j hR
      rw [hP]
      exact hbound i j hR
  have hint_S : M.Integrable fnS := by
    simpa [pow_one] using hint_Sk 1 le_rfl
  have hint_S2 : M.Integrable (fun x => (fnS x) ^ 2) := hint_Sk 2 (by norm_num)
  have hint_Delta2 : M.Integrable (fun x => (fnDelta x) ^ 2) := by
    apply M.Integrable_of_bound _ _ hint_S2
    intro x
    rw [abs_of_nonneg (sq_nonneg _)]
    unfold fnDelta fnS
    have h1 : (0 : ℝ) ≤ (x.1 : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (x.2 : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hint_B : M.Integrable fnB := by
    apply M.Integrable_of_bound _ _ hint_S
    intro x
    unfold fnB fnS
    split_ifs <;> rw [abs_of_nonneg (by positivity)] <;>
      linarith [Nat.cast_nonneg (α := ℝ) x.1, Nat.cast_nonneg (α := ℝ) x.2]
  have hint_11 : M.Integrable fn11 := by
    apply M.Integrable_of_bound _ _ (M.Integrable_const 1)
    intro x; unfold fn11; split_ifs <;> norm_num
  have hint_axes : M.Integrable fnAxes := by
    apply M.Integrable_of_bound _ _ (M.Integrable_const 1)
    intro x; unfold fnAxes; split_ifs <;> norm_num
  -- 1. Flow balance from E[P S - S] = 0
  have hflow : P.p * P.q1 * M.E fnAxes + muTwoUser P.q1 P.q2 P.p * M.E fn11 = 2 * P.lam := by
    have h0 := (hFL.stationary_drift_zero fnS hint_S).2
    have heq : (fun x => M.P fnS x - fnS x) =
        (fun x => 1 * (2 * P.lam) + (-1) * (P.p * P.q1 * fnAxes x +
          muTwoUser P.q1 P.q2 P.p * fn11 x)) := by
      ext x; rw [hP, P.drift_S x]; ring
    rw [heq, M.E_linear 1 (-1) _ _ (M.Integrable_const _)
      (M.Integrable_add _ _ (M.Integrable_smul _ _ hint_axes) (M.Integrable_smul _ _ hint_11)),
      M.E_const, M.E_linear (P.p * P.q1) (muTwoUser P.q1 P.q2 P.p) _ _ hint_axes hint_11] at h0
    linarith
  -- 2. Identity (eq:B-identity) from E[P Δ^2 - Δ^2] = 0
  have hB : P.p * P.q1 * M.E fnB = P.lam * (2 - P.lam) - P.p ^ 2 * P.q12 * M.E fn11 := by
    have h0 := (hFL.stationary_drift_zero _ hint_Delta2).2
    have heq : (fun x => M.P (fun y => (fnDelta y) ^ 2) x - (fnDelta x) ^ 2) =
        (fun x => 1 * (1 * (2 * P.lam * (1 - P.lam)) + (-2 * P.p * P.q1) * fnB x) +
          1 * (P.p * P.q1 * fnAxes x +
            (muTwoUser P.q1 P.q2 P.p - 2 * P.p ^ 2 * P.q12) * fn11 x)) := by
      ext x; rw [hP, P.drift_Delta_sq x]; ring
    have hi1 := M.Integrable_add _ _ (M.Integrable_smul 1 _ (M.Integrable_const (2 * P.lam * (1 - P.lam))))
      (M.Integrable_smul (-2 * P.p * P.q1) _ hint_B)
    have hi2 := M.Integrable_add _ _ (M.Integrable_smul (P.p * P.q1) _ hint_axes)
      (M.Integrable_smul (muTwoUser P.q1 P.q2 P.p - 2 * P.p ^ 2 * P.q12) _ hint_11)
    rw [heq, M.E_linear 1 1 _ _ hi1 hi2,
      M.E_linear 1 (-2 * P.p * P.q1) _ _ (M.Integrable_const _) hint_B,
      M.E_const,
      M.E_linear (P.p * P.q1) (muTwoUser P.q1 P.q2 P.p - 2 * P.p ^ 2 * P.q12) _ _
        hint_axes hint_11] at h0
    linarith
  -- 3. Identity (eq:master-identity) from E[P S^2 - S^2] = 0
  have hS : (muTwoUser P.q1 P.q2 P.p - 2 * P.lam) * M.E fnS =
      2 * P.lam - 3 * P.lam ^ 2 +
      (1 - 2 * P.p + 2 * P.p * (P.q2 / P.q1)) * P.lam * (2 - P.lam) +
      2 * P.p ^ 3 * (1 - P.q2 / P.q1) * P.q12 * M.E fn11 := by
    have h0 := (hFL.stationary_drift_zero _ hint_S2).2
    have heq : (fun x => M.P (fun y => (fnS y) ^ 2) x - (fnS x) ^ 2) =
        (fun x => 1 * ((4 * P.lam - 2 * muTwoUser P.q1 P.q2 P.p) * fnS x +
          2 * (muTwoUser P.q1 P.q2 P.p - P.p * P.q1) * fnB x) +
          1 * (1 * (2 * P.lam + 2 * P.lam ^ 2) +
            1 * ((1 - 4 * P.lam) * (P.p * P.q1) * fnAxes x +
              ((1 - 4 * P.lam) * muTwoUser P.q1 P.q2 P.p + 2 * P.p ^ 2 * P.q12) * fn11 x))) := by
      ext x; rw [hP, P.drift_S_sq x]; ring
    have hi1 := M.Integrable_add _ _
      (M.Integrable_smul (4 * P.lam - 2 * muTwoUser P.q1 P.q2 P.p) _ hint_S)
      (M.Integrable_smul (2 * (muTwoUser P.q1 P.q2 P.p - P.p * P.q1)) _ hint_B)
    have hi2a := M.Integrable_add _ _
      (M.Integrable_smul ((1 - 4 * P.lam) * (P.p * P.q1)) _ hint_axes)
      (M.Integrable_smul ((1 - 4 * P.lam) * muTwoUser P.q1 P.q2 P.p + 2 * P.p ^ 2 * P.q12) _
        hint_11)
    have hi2 := M.Integrable_add _ _ (M.Integrable_smul 1 _ (M.Integrable_const (2 * P.lam + 2 * P.lam ^ 2)))
      (M.Integrable_smul 1 _ hi2a)
    rw [heq, M.E_linear 1 1 _ _ hi1 hi2,
      M.E_linear (4 * P.lam - 2 * muTwoUser P.q1 P.q2 P.p)
        (2 * (muTwoUser P.q1 P.q2 P.p - P.p * P.q1)) _ _ hint_S hint_B,
      M.E_linear 1 1 _ _ (M.Integrable_const _) hi2a, M.E_const,
      M.E_linear ((1 - 4 * P.lam) * (P.p * P.q1))
        ((1 - 4 * P.lam) * muTwoUser P.q1 P.q2 P.p + 2 * P.p ^ 2 * P.q12) _ _
        hint_axes hint_11] at h0
    have hpq1_ne : P.p * P.q1 ≠ 0 := ne_of_gt (mul_pos P.p_pos P.q1_pos)
    have hq1_ne : P.q1 ≠ 0 := ne_of_gt P.q1_pos
    have hflow_scaled : (1 - 4 * P.lam) * (P.p * P.q1) * M.E fnAxes +
        (1 - 4 * P.lam) * muTwoUser P.q1 P.q2 P.p * M.E fn11 = (1 - 4 * P.lam) * (2 * P.lam) := by
      have : (1 - 4 * P.lam) * (P.p * P.q1) * M.E fnAxes +
          (1 - 4 * P.lam) * muTwoUser P.q1 P.q2 P.p * M.E fn11 =
          (1 - 4 * P.lam) * (P.p * P.q1 * M.E fnAxes + muTwoUser P.q1 P.q2 P.p * M.E fn11) := by ring
      rw [this, hflow]
    have hstep1 : (muTwoUser P.q1 P.q2 P.p - 2 * P.lam) * M.E fnS =
        2 * P.lam - 3 * P.lam ^ 2 + P.p ^ 2 * P.q12 * M.E fn11 +
        (muTwoUser P.q1 P.q2 P.p - P.p * P.q1) * M.E fnB := by
      linarith
    have hratio : muTwoUser P.q1 P.q2 P.p - P.p * P.q1 =
        (1 - 2 * P.p + 2 * P.p * (P.q2 / P.q1)) * (P.p * P.q1) := by
      unfold muTwoUser; field_simp; ring
    have hB_assoc : (1 - 2 * P.p + 2 * P.p * (P.q2 / P.q1)) * (P.p * P.q1) * M.E fnB =
        (1 - 2 * P.p + 2 * P.p * (P.q2 / P.q1)) * (P.p * P.q1 * M.E fnB) := by ring
    rw [hstep1, hratio, hB_assoc, hB]
    field_simp
    ring
  exact ⟨hint_Sk, hB, hS⟩

/-- **Theorem 6, Part 2:** Exact capture delay at `p = 1` and strict optimality of `p = 1`
    whenever `q_1 / 2 ≤ q_2 ≤ min(1/2, q_1)`. -/
theorem theorem6_part2_capture_optimal {q1 q2 p lam : ℝ}
    (hq2 : 0 < q2) (hq2_le_q1 : q2 ≤ q1) (hq1_le_one : q1 ≤ 1)
    (hq2_ge_half : q1 / 2 ≤ q2) (hq2_le_half : q2 ≤ 1 / 2)
    (hp0 : 0 < p) (hp1 : p < 1) (hlam0 : 0 < lam)
    (hstab : lam < muTwoUser q1 q2 p / 2) :
    delayCapture q1 q2 1 lam = (q2 * (2 - lam) - q1 * lam) / (2 * q1 * (q2 - lam)) ∧
    delayCapture q1 q2 1 lam < delayCapture q1 q2 p lam := by
  have hq1 : 0 < q1 := lt_of_lt_of_le hq2 hq2_le_q1
  have hmu_lt : muTwoUser q1 q2 p < muTwoUser q1 q2 1 := by
    unfold muTwoUser
    have h1 : 0 < 1 - p := by linarith
    have h2 : 0 ≤ 2 * q2 - q1 := by linarith
    have h3 : 2 * 1 * (1 - 1) * q1 + 2 * 1 ^ 2 * q2 - (2 * p * (1 - p) * q1 + 2 * p ^ 2 * q2) =
        2 * (1 - p) * ((1 - p) * q2 + p * (2 * q2 - q1)) := by ring
    have hpos_rhs : 0 < 2 * (1 - p) * ((1 - p) * q2 + p * (2 * q2 - q1)) :=
      mul_pos (by linarith) (by nlinarith)
    linarith
  have hmu1 : muTwoUser q1 q2 1 = 2 * q2 := by unfold muTwoUser; ring
  have hden_p : 0 < muTwoUser q1 q2 p - 2 * lam := by linarith
  have hden_1 : 0 < muTwoUser q1 q2 1 - 2 * lam := by linarith
  refine ⟨delayCapture_one hq1 hlam0 (by linarith), ?_⟩
  unfold delayCapture
  have hnum_le : 2 * lam - 3 * lam ^ 2 + (1 - 2 * 1 + 2 * 1 * (q2 / q1)) * lam * (2 - lam) ≤
      2 * lam - 3 * lam ^ 2 + (1 - 2 * p + 2 * p * (q2 / q1)) * lam * (2 - lam) := by
    have hq1_ne : q1 ≠ 0 := ne_of_gt hq1
    have hlam2 : 0 < lam * (2 - lam) := by
      have : lam < q1 := by
        have : muTwoUser q1 q2 p / 2 ≤ p * q1 := by
          unfold muTwoUser; nlinarith [sq_nonneg p]
        nlinarith
      nlinarith
    have hdiff : (1 - 2 * p + 2 * p * (q2 / q1)) - (1 - 2 * 1 + 2 * 1 * (q2 / q1)) =
        2 * (1 - p) * (q1 - q2) / q1 := by field_simp; ring
    have hdiff_nn : 0 ≤ 2 * (1 - p) * (q1 - q2) / q1 := by
      apply div_nonneg (by nlinarith) (le_of_lt hq1)
    nlinarith
  have hnum1_pos : 0 < 2 * lam - 3 * lam ^ 2 + (1 - 2 * 1 + 2 * 1 * (q2 / q1)) * lam * (2 - lam) := by
    have hq1_ne : q1 ≠ 0 := ne_of_gt hq1
    have hrewrite : 2 * lam - 3 * lam ^ 2 + (1 - 2 * 1 + 2 * 1 * (q2 / q1)) * lam * (2 - lam) =
        2 * lam * (q2 * (2 - lam) - q1 * lam) / q1 := by field_simp; ring
    rw [hrewrite]
    apply div_pos _ hq1
    have hlam_lt_q2 : lam < q2 := by linarith
    have hpos_inner : 0 < q2 * (2 - lam) - q1 * lam := by nlinarith
    exact mul_pos (by linarith) hpos_inner
  have h1 : 0 < 2 * lam * (muTwoUser q1 q2 1 - 2 * lam) := mul_pos (by linarith) hden_1
  have h2 : 0 < 2 * lam * (muTwoUser q1 q2 p - 2 * lam) := mul_pos (by linarith) hden_p
  rw [div_lt_div_iff₀ h1 h2]
  have hden_lt : 2 * lam * (muTwoUser q1 q2 p - 2 * lam) < 2 * lam * (muTwoUser q1 q2 1 - 2 * lam) := by
    nlinarith
  calc (2 * lam - 3 * lam ^ 2 + (1 - 2 * 1 + 2 * 1 * (q2 / q1)) * lam * (2 - lam)) *
        (2 * lam * (muTwoUser q1 q2 p - 2 * lam))
      < (2 * lam - 3 * lam ^ 2 + (1 - 2 * 1 + 2 * 1 * (q2 / q1)) * lam * (2 - lam)) *
        (2 * lam * (muTwoUser q1 q2 1 - 2 * lam)) := mul_lt_mul_of_pos_left hden_lt hnum1_pos
    _ ≤ (2 * lam - 3 * lam ^ 2 + (1 - 2 * p + 2 * p * (q2 / q1)) * lam * (2 - lam)) *
        (2 * lam * (muTwoUser q1 q2 1 - 2 * lam)) := mul_le_mul_of_nonneg_right hnum_le (le_of_lt h1)

/-- **Theorem 6, Part 3:** Across `0 < q_2 ≤ 1/2`, `q_2 < q_1`, and `q_{12} ∈ (0, q_2]`,
    genuine MPR delay strictly exceeds capture delay with identical marginals. -/
theorem theorem6_part3_mpr_exceeds_capture (M : TwoUserChainData) (hP : M.P = P.twoUserP)
    (hFL : FosterLyapunovInput M)
    (hq2_lt_q1 : P.q2 < P.q1) (hq12_pos : 0 < P.q12) :
    M.E fnS / (2 * P.lam) - delayCapture P.q1 P.q2 P.p P.lam =
      P.p ^ 3 * (P.q1 - P.q2) * P.q12 * M.E fn11 /
        (P.q1 * P.lam * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) ∧
    P.p ^ 3 * (P.q1 - P.q2) * P.q12 * P.lam /
        (P.q1 * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) ≤
      M.E fnS / (2 * P.lam) - delayCapture P.q1 P.q2 P.p P.lam ∧
    0 < P.p ^ 3 * (P.q1 - P.q2) * P.q12 * P.lam /
        (P.q1 * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) := by
  obtain ⟨_, _, hS⟩ := P.theorem6_part1 M hP hFL
  have hden : 0 < muTwoUser P.q1 P.q2 P.p - 2 * P.lam := P.mu_sub_two_lam_pos
  have hden_ne : muTwoUser P.q1 P.q2 P.p - 2 * P.lam ≠ 0 := ne_of_gt hden
  have hlam_ne : P.lam ≠ 0 := ne_of_gt P.lam_pos
  have hq1_ne : P.q1 ≠ 0 := ne_of_gt P.q1_pos
  have hgap : M.E fnS / (2 * P.lam) - delayCapture P.q1 P.q2 P.p P.lam =
      P.p ^ 3 * (P.q1 - P.q2) * P.q12 * M.E fn11 /
        (P.q1 * P.lam * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) := by
    unfold delayCapture
    have hES : M.E fnS =
        (2 * P.lam - 3 * P.lam ^ 2 +
          (1 - 2 * P.p + 2 * P.p * (P.q2 / P.q1)) * P.lam * (2 - P.lam) +
          2 * P.p ^ 3 * (1 - P.q2 / P.q1) * P.q12 * M.E fn11) /
        (muTwoUser P.q1 P.q2 P.p - 2 * P.lam) :=
      (eq_div_iff hden_ne).mpr (by linarith)
    rw [hES]
    field_simp
    ring
  -- Prove π_{11} ≥ λ^2 from E[P(fn11) - fn11] = 0 and P(fn11) ≥ λ^2
  have hpi11_ge : P.lam ^ 2 ≤ M.E fn11 := by
    have hint_11 : M.Integrable fn11 :=
      M.Integrable_of_bound _ _ (M.Integrable_const 1) (fun x => by unfold fn11; split_ifs <;> norm_num)
    have hdrift0 := hFL.stationary_drift_zero fn11 hint_11
    have hint_P11 : M.Integrable (fun x => M.P fn11 x) := by
      have h1 := M.Integrable_add _ _ hdrift0.1 hint_11
      simpa using h1
    have hE_eq : M.E (fun x => M.P fn11 x) = M.E fn11 := by
      have hlin := M.E_linear 1 (-1) (fun x => M.P fn11 x) fn11 hint_P11 hint_11
      have hfun : (fun x => 1 * M.P fn11 x + -1 * fn11 x) = (fun x => M.P fn11 x - fn11 x) := by
        ext x; ring
      rw [hfun, hdrift0.2] at hlin
      linarith
    calc P.lam ^ 2 = M.E (fun _ => P.lam ^ 2) := (M.E_const _).symm
      _ ≤ M.E (fun x => M.P fn11 x) :=
          M.E_mono _ _ (M.Integrable_const _) hint_P11 (fun x => by rw [hP]; exact P.twoUserP_fn11_ge_lam_sq x)
      _ = M.E fn11 := hE_eq
  have hpos : 0 < P.p ^ 3 * (P.q1 - P.q2) * P.q12 * P.lam /
      (P.q1 * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) := by
    apply div_pos
    · exact mul_pos (mul_pos (mul_pos (pow_pos P.p_pos 3) (sub_pos.mpr hq2_lt_q1)) hq12_pos) P.lam_pos
    · exact mul_pos P.q1_pos hden
  refine ⟨hgap, ?_, hpos⟩
  rw [hgap]
  have hcoef : 0 < P.p ^ 3 * (P.q1 - P.q2) * P.q12 /
      (P.q1 * P.lam * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) := by
    apply div_pos
    · exact mul_pos (mul_pos (pow_pos P.p_pos 3) (sub_pos.mpr hq2_lt_q1)) hq12_pos
    · exact mul_pos (mul_pos P.q1_pos P.lam_pos) hden
  have hrw : P.p ^ 3 * (P.q1 - P.q2) * P.q12 * P.lam /
      (P.q1 * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) =
      (P.p ^ 3 * (P.q1 - P.q2) * P.q12 /
        (P.q1 * P.lam * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam))) * P.lam ^ 2 := by
    field_simp
  have hrw2 : P.p ^ 3 * (P.q1 - P.q2) * P.q12 * M.E fn11 /
      (P.q1 * P.lam * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam)) =
      (P.p ^ 3 * (P.q1 - P.q2) * P.q12 /
        (P.q1 * P.lam * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam))) * M.E fn11 := by
    ring
  rw [hrw, hrw2]
  exact mul_le_mul_of_nonneg_left hpi11_ge (le_of_lt hcoef)

/-! ### 5. Theorem 7 (Symbolic Exterior Drift Constancy & Exterior Invariance, Appendix D) -/

/-- Coefficient `c_S = 1 / (2 (μ(p) - 2λ))` in eq. (eq:V0-def). -/
def cS : ℝ := 1 / (2 * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam))

/-- Coefficient `c_Δ = (μ(p) - p q_1) / (2 p q_1 (μ(p) - 2λ))` in eq. (eq:V0-def). -/
def cDelta : ℝ :=
  (muTwoUser P.q1 P.q2 P.p - P.p * P.q1) /
    (2 * P.p * P.q1 * (muTwoUser P.q1 P.q2 P.p - 2 * P.lam))

/-- Quadratic-plus-linear asymptotic potential `V_0(i, j)` in eq. (eq:V0-def). -/
def V0 (a : ℝ) (x : ℕ × ℕ) : ℝ :=
  P.cS * (fnS x) ^ 2 + P.cDelta * (fnDelta x) ^ 2 + a * fnS x

/-- Exact interior constant `K_int(a)` (Appendix D). -/
def K_int (a : ℝ) : ℝ :=
  P.cS * (2 * P.lam + 2 * P.lam ^ 2 - 4 * P.lam * muTwoUser P.q1 P.q2 P.p +
    muTwoUser P.q1 P.q2 P.p + 2 * P.p ^ 2 * P.q12) +
  P.cDelta * (2 * P.lam * (1 - P.lam) + muTwoUser P.q1 P.q2 P.p - 2 * P.p ^ 2 * P.q12) +
  a * (2 * P.lam - muTwoUser P.q1 P.q2 P.p)

/-- Exact axis constant `K_ax(a)` (Appendix D). -/
def K_ax (a : ℝ) : ℝ :=
  P.cS * (2 * P.lam + 2 * P.lam ^ 2 - 4 * P.lam * P.p * P.q1 + P.p * P.q1) +
  P.cDelta * (2 * P.lam * (1 - P.lam) + P.p * P.q1) +
  a * (2 * P.lam - P.p * P.q1)

/-- Exact origin constant `K_0(a)` (Appendix D). -/
def K_0 (a : ℝ) : ℝ :=
  P.cS * (2 * P.lam + 2 * P.lam ^ 2) +
  P.cDelta * (2 * P.lam * (1 - P.lam)) +
  2 * P.lam * a

/-- Linearity of `twoUserP`. -/
lemma twoUserP_linear (α β : ℝ) (f g : ℕ × ℕ → ℝ) (x : ℕ × ℕ) :
    P.twoUserP (fun y => α * f y + β * g y) x =
      α * P.twoUserP f x + β * P.twoUserP g x := by
  unfold twoUserP arrivalExpect
  dsimp only
  split_ifs <;> ring

/-- **Theorem 7 (Exact Piecewise Constancy of `(P V_0 - V_0)(i, j) + (i + j)`):**
    For every `a ∈ ℝ`, `(P V_0 - V_0)(i, j) + (i + j)` equals `K_int(a)` on `{i ≥ 1, j ≥ 1}`,
    `K_ax(a)` on `{i ≥ 1, j = 0} ∪ {i = 0, j ≥ 1}`, and `K_0(a)` at `(0, 0)`. -/
theorem theorem7_V0_drift_piecewise_const (a : ℝ) :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      P.twoUserP (P.V0 a) (i, j) - P.V0 a (i, j) + ((i : ℝ) + (j : ℝ)) = P.K_int a) ∧
    (∀ i : ℕ, 1 ≤ i →
      P.twoUserP (P.V0 a) (i, 0) - P.V0 a (i, 0) + (i : ℝ) = P.K_ax a) ∧
    (∀ j : ℕ, 1 ≤ j →
      P.twoUserP (P.V0 a) (0, j) - P.V0 a (0, j) + (j : ℝ) = P.K_ax a) ∧
    (P.twoUserP (P.V0 a) (0, 0) - P.V0 a (0, 0) = P.K_0 a) := by
  have hden_ne : muTwoUser P.q1 P.q2 P.p - 2 * P.lam ≠ 0 := ne_of_gt P.mu_sub_two_lam_pos
  have hpq1_ne : P.p * P.q1 ≠ 0 := ne_of_gt (mul_pos P.p_pos P.q1_pos)
  have hV0_drift : ∀ x : ℕ × ℕ,
      P.twoUserP (P.V0 a) x - P.V0 a x =
        P.cS * (P.twoUserP (fun y => (fnS y) ^ 2) x - (fnS x) ^ 2) +
        P.cDelta * (P.twoUserP (fun y => (fnDelta y) ^ 2) x - (fnDelta x) ^ 2) +
        a * (P.twoUserP fnS x - fnS x) := by
    intro x
    have h1 : P.V0 a = fun y => 1 * (P.cS * (fnS y) ^ 2 + P.cDelta * (fnDelta y) ^ 2) +
        a * fnS y := by ext y; unfold V0; ring
    rw [h1, P.twoUserP_linear 1 a, P.twoUserP_linear P.cS P.cDelta]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hi hj
    rw [hV0_drift, P.drift_S_sq, P.drift_Delta_sq, P.drift_S]
    have hi0 : 0 < i := by omega
    have hj0 : 0 < j := by omega
    have h11 : fn11 (i, j) = 1 := by unfold fn11; simp [hi0, hj0]
    have hax : fnAxes (i, j) = 0 := by unfold fnAxes; simp; omega
    have hB : fnB (i, j) = 0 := by unfold fnB; simp [Nat.ne_of_gt hi0, Nat.ne_of_gt hj0]
    rw [h11, hax, hB]
    unfold K_int cS cDelta fnS
    field_simp
    ring
  · intro i hi
    rw [hV0_drift, P.drift_S_sq, P.drift_Delta_sq, P.drift_S]
    have hi0 : 0 < i := by omega
    have h11 : fn11 (i, 0) = 0 := by unfold fn11; simp
    have hax : fnAxes (i, 0) = 1 := by unfold fnAxes; simp [hi0]
    have hB : fnB (i, 0) = (i : ℝ) := by unfold fnB; simp
    rw [h11, hax, hB]
    unfold K_ax cS cDelta fnS
    dsimp only
    field_simp [ne_of_gt P.p_pos, ne_of_gt P.q1_pos, hden_ne]
    ring
  · intro j hj
    rw [hV0_drift, P.drift_S_sq, P.drift_Delta_sq, P.drift_S]
    have hj0 : 0 < j := by omega
    have h11 : fn11 (0, j) = 0 := by unfold fn11; simp
    have hax : fnAxes (0, j) = 1 := by unfold fnAxes; simp [hj0]
    have hB : fnB (0, j) = (j : ℝ) := by unfold fnB; simp
    rw [h11, hax, hB]
    unfold K_ax cS cDelta fnS
    dsimp only
    field_simp [ne_of_gt P.p_pos, ne_of_gt P.q1_pos, hden_ne]
    ring
  · rw [hV0_drift, P.drift_S_sq, P.drift_Delta_sq, P.drift_S]
    have h11 : fn11 (0, 0) = 0 := by unfold fn11; simp
    have hax : fnAxes (0, 0) = 0 := by unfold fnAxes; simp
    have hB : fnB (0, 0) = 0 := by unfold fnB; simp
    rw [h11, hax, hB]
    unfold K_0 cS cDelta fnS
    field_simp
    ring

/-- **Theorem 7 (Exact Infinite-State Exterior Invariance):**
    If `h : ℕ × ℕ → ℝ` vanishes whenever `max i j > M`, then for every state `(i, j)`
    with `max i j ≥ M + 2`:
    1. `(P h - h)(i, j) = 0`, and
    2. `(P (V_0 + h) - (V_0 + h))(i, j) + (i + j) ∈ {K_int(a), K_ax(a)}`. -/
theorem theorem7_exterior_invariance (a : ℝ) (M : ℕ) (h : ℕ × ℕ → ℝ)
    (hsupp : ∀ i j : ℕ, M < max i j → h (i, j) = 0)
    (i j : ℕ) (hext : M + 2 ≤ max i j) :
    P.twoUserP h (i, j) - h (i, j) = 0 ∧
    (P.twoUserP (fun x => P.V0 a x + h x) (i, j) - (P.V0 a (i, j) + h (i, j)) +
        ((i : ℝ) + (j : ℝ)) = P.K_int a ∨
     P.twoUserP (fun x => P.V0 a x + h x) (i, j) - (P.V0 a (i, j) + h (i, j)) +
        ((i : ℝ) + (j : ℝ)) = P.K_ax a) := by
  have hzero_self : h (i, j) = 0 := hsupp i j (by omega)
  have hzero_nbhd : ∀ u v : ℕ, i - 1 ≤ u → j - 1 ≤ v →
      arrivalExpect P.lam (fun a1 a2 => h (u + a1, v + a2)) = 0 := by
    intro u v hu hv
    unfold arrivalExpect
    have hz : ∀ a1 a2 : ℕ, h (u + a1, v + a2) = 0 := fun a1 a2 =>
      hsupp (u + a1) (v + a2) (by omega)
    simp only [hz 0 0, hz 1 0, hz 0 1, hz 1 1]
    ring
  have hPh : P.twoUserP h (i, j) = 0 := by
    unfold twoUserP
    dsimp only
    split_ifs with h1 h2 h3
    · omega
    · unfold arrivalExpect
      have hz1 : ∀ a1 a2, h (i - 1 + a1, a2) = 0 := fun a1 a2 => hsupp _ _ (by omega)
      have hz2 : ∀ a1 a2, h (i + a1, a2) = 0 := fun a1 a2 => hsupp _ _ (by omega)
      simp only [hz1 0 0, hz1 1 0, hz1 0 1, hz1 1 1, hz2 0 0, hz2 1 0, hz2 0 1, hz2 1 1]
      ring
    · unfold arrivalExpect
      have hz1 : ∀ a1 a2, h (a1, j - 1 + a2) = 0 := fun a1 a2 => hsupp _ _ (by omega)
      have hz2 : ∀ a1 a2, h (a1, j + a2) = 0 := fun a1 a2 => hsupp _ _ (by omega)
      simp only [hz1 0 0, hz1 1 0, hz1 0 1, hz1 1 1, hz2 0 0, hz2 1 0, hz2 0 1, hz2 1 1]
      ring
    · simp only [hzero_nbhd (i - 1) (j - 1) le_rfl le_rfl,
        hzero_nbhd (i - 1) j le_rfl (by omega),
        hzero_nbhd i (j - 1) (by omega) le_rfl,
        hzero_nbhd i j (by omega) (by omega), mul_zero, add_zero]
  have hPh_sub : P.twoUserP h (i, j) - h (i, j) = 0 := by rw [hPh, hzero_self, sub_self]
  refine ⟨hPh_sub, ?_⟩
  have hlin : P.twoUserP (fun x => P.V0 a x + h x) (i, j) =
      P.twoUserP (P.V0 a) (i, j) + P.twoUserP h (i, j) := by
    simpa using P.twoUserP_linear 1 1 (P.V0 a) h (i, j)
  rw [hlin, hPh, hzero_self, add_zero, add_zero]
  obtain ⟨hint, hax1, hax2, _⟩ := P.theorem7_V0_drift_piecewise_const a
  by_cases hi : 1 ≤ i
  · by_cases hj : 1 ≤ j
    · exact Or.inl (hint i j hi hj)
    · have hj0 : j = 0 := by omega
      subst hj0
      right
      simpa using hax1 i hi
  · have hi0 : i = 0 := by omega
    subst hi0
    have hj : 1 ≤ j := by omega
    right
    simpa using hax2 j hj

/-- **Theorem 7 (Foster–Lyapunov Upper and Lower Performance Bounds):**
    If `(P V - V)(i, j) + (i + j) ≤ U` for all `(i, j)` and `V` is integrable, then
    `E_π[S] ≤ U`; symmetrically, if `≥ L` everywhere then `E_π[S] ≥ L`. -/
theorem theorem7_foster_lyapunov_bounds (M : TwoUserChainData) (hP : M.P = P.twoUserP)
    (hFL : FosterLyapunovInput M) :
    (∀ (V : ℕ × ℕ → ℝ) (U : ℝ), M.Integrable V →
      (∀ x, P.twoUserP V x - V x + fnS x ≤ U) → M.E fnS ≤ U) ∧
    (∀ (W : ℕ × ℕ → ℝ) (L : ℝ), M.Integrable W →
      (∀ x, L ≤ P.twoUserP W x - W x + fnS x) → L ≤ M.E fnS) := by
  have hint_S : M.Integrable fnS := by
    obtain ⟨hSk, _, _⟩ := P.theorem6_part1 M hP hFL
    simpa [pow_one] using hSk 1 le_rfl
  refine ⟨?_, ?_⟩
  · intro V U hV hle
    have h0 := hFL.stationary_drift_zero V hV
    have hsum_int := M.Integrable_add _ _ h0.1 hint_S
    have hE := M.E_mono _ _ hsum_int (M.Integrable_const U) (fun x => by rw [hP]; exact hle x)
    have hlin := M.E_linear 1 1 (fun x => M.P V x - V x) fnS h0.1 hint_S
    simp only [one_mul] at hlin
    rw [hlin, h0.2, M.E_const] at hE
    linarith
  · intro W L hW hge
    have h0 := hFL.stationary_drift_zero W hW
    have hsum_int := M.Integrable_add _ _ h0.1 hint_S
    have hE := M.E_mono _ _ (M.Integrable_const L) hsum_int (fun x => by rw [hP]; exact hge x)
    have hlin := M.E_linear 1 1 (fun x => M.P W x - W x) fnS h0.1 hint_S
    simp only [one_mul] at hlin
    rw [hlin, h0.2, M.E_const] at hE
    linarith

open Lean Elab Command in
run_cmd do
  for n in [``drift_W_poly_bound, ``delayCapture_one, ``theorem6_part1,
      ``theorem6_part2_capture_optimal, ``theorem6_part3_mpr_exceeds_capture,
      ``theorem7_V0_drift_piecewise_const, ``theorem7_exterior_invariance,
      ``theorem7_foster_lyapunov_bounds] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end TwoUserParams

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
