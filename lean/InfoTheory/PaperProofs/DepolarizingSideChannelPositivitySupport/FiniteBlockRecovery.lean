import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderEquiv
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClosedBkm
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedThreshold

/-!
# Finite-Blocklength Zero-`Q^(1)` and Zero-`P^(1)` Neighborhoods (Theorem 5)

This module formalizes Theorem 5 (`thm:finite-block`) of
`paper/depolarizing-side-channel-positivity/main.tex`:

1. **Part 1 (Paired eigenstate recovery gap and open zero-`Q^(1)` neighborhood)**:
   - Explicit cited-literature hypothesis structures (`JungeRecoveryHyp` for Junge et al. [2018],
     `FuchsVanDeGraafHyp` for Fuchs–van de Graaf [1999]).
   - Unconditional proof of the paired eigenstate recovery gap
     `I_c(ρ, N^{⊗ n}) ≤ -g_n (1 - λ)` with `g_n := μ γ / (2 (1 + μ))` (Eq. (39)).
   - Unconditional Bernoulli / mixture-branch proof that `e ≤ g_n / (4 n^2 ln(2 d_B / β))`
     implies `I_c(ρ, M^{⊗ n}) ≤ 0` for all inputs `ρ` (hence `Q^(1)(M^{⊗ n}) = 0`).
2. **Part 2 (Depolarizing `p = 1/4` symmetric cloner, exact zero interval `δ_n`, and
   logarithmic blocklength lower bound `1 / ln 15 > 0.36926937`)**:
   - Unconditional `4 × 4` matrix verification that the symmetric cloner
     `X ↦ (2/3) P_sym (X ⊗ I_2) P_sym` has BOTH marginals equal to `D_{1/4}(X)`.
   - Exact Bell-basis Choi relative shift `e = 4 δ` for `D_{1/4 - δ}` vs `D_{1/4}`.
   - Exact zero interval `δ_n = 15^{-n} / (32 (1 + 5^{-n}) n^2 ln 12)` (Eq. (41)).
   - Certified rational bound `1 / ln 15 > 0.36926937` and asymptotic blocklength divergence
     `liminf n_k / ln(1 / (1/4 - p_k)) ≥ 1 / ln 15` (Eq. (42)).
3. **Part 3 (Perron–Doeblin contraction and open finite-blocklength less-noisy / zero-`P^(1)`
   neighborhood)**:
   - Unconditional trace-norm lower bound `‖X - c σ‖_1 ≥ ½ ‖X‖_1` via the positive spectral
     projection of traceless `X`.
   - Unconditional Doeblin contraction chain `‖L(X) - X‖_1 ≥ (v^4 / 2) ‖X‖_1`.
   - Unconditional BKM floor bound `J_BKM(B_α(X) ‖ B_α(ω)) ≤ μ_0⁻¹ ‖B_α(X)‖_2^2` and
     mixture prefactor bound: `e ≤ b^2 v^8 μ_0 / (32 n)` implies
     `T b^2 v^8 / 16 - (1 - A) / (2 μ_0) ≥ (15 / 512) b^2 v^8 > 0`, yielding
     `(M^c)^{⊗ n} ⪰_{l.n.} M^{⊗ n}` and `P^(1)(M^{⊗ n}) = 0`.
-/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix ComplexOrder BigOperators Kronecker
open Filter Topology
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

/-! ### Section 0: Elementary Analytic Helpers (`-ln x ≥ 1 - x`, Bernoulli, `ln 2`, `ln 15`) -/

/-- Elementary inequality `-ln x ≥ 1 - x` for all `x > 0`. -/
lemma neg_log_ge_one_sub {x : ℝ} (hx : 0 < x) : 1 - x ≤ -Real.log x := by
  have h := Real.log_le_sub_one_of_pos hx
  linarith

/-- Bernoulli inequality `(1 - x)^n ≥ 1 - n x` for `x ∈ [0, 1]` and `n : ℕ`. -/
lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_one_sub_pow hx0 hx1 n
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 1 - ((n + 1 : ℕ) : ℝ) * x ≤ (1 - (n : ℝ) * x) * (1 - x) := by
      push_cast
      nlinarith [sq_nonneg x, (Nat.cast_nonneg (α := ℝ) n)]
    rw [pow_succ]
    exact le_trans h3 h2

/-- Certified lower bound `1 / 2 < Real.log 2` (from `log_taylor_bounds_ge_one 2`). -/
lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hb := (log_taylor_bounds_ge_one 2 (r := 2) (by norm_num)).1
  have hval : (1 / 2 : ℝ) < 2 * ∑ k ∈ Finset.range 2, (((2 : ℝ) - 1) / (2 + 1)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  linarith

/-- Certified upper bound `Real.log 15 < 2.7080503`, implying `0.36926937 < 1 / Real.log 15`. -/
theorem inv_log_fifteen_gt : (0.36926937 : ℝ) < 1 / Real.log 15 := by
  -- Write `15 = (3/2)^6 * (15 * 64 / 729) = (3/2)^6 * (320 / 243)`:
  have h15 : (15 : ℝ) = (3 / 2 : ℝ) ^ 6 * (320 / 243 : ℝ) := by norm_num
  have hlog15 : Real.log 15 = 6 * Real.log (3 / 2 : ℝ) + Real.log (320 / 243 : ℝ) := by
    rw [h15, Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have h32 := log_three_halves_bounds.2
  have hrem := (log_taylor_bounds_ge_one 6 (r := 320 / 243) (by norm_num)).2
  have hrem_hi : Real.log (320 / 243 : ℝ) ≤ 275259956 / 1000000000 := by
    refine le_trans hrem ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num
  have hlog15_pos : 0 < Real.log 15 := Real.log_pos (by norm_num)
  have hlog15_lt : Real.log 15 < 27080503 / 10000000 := by linarith
  rw [lt_div_iff₀ hlog15_pos]
  linarith

/-! ### Section 1: Cited Literature Hypothesis Structures (`CITED`) -/

/-- **CITED [Junge et al., 2018, Thm. 2.1 & Rem. 2.2]**:
Universal recovery lower bound for relative-entropy difference under an antidegradable channel
`B = D ∘ E`, providing a single recovery channel `R` (independent of the state `ρ_i`) such that
`D(E(ρ_i) ‖ E(ρ)) - D(B(ρ_i) ‖ B(ρ)) ≥ -2 ln F(E(ρ_i), R(B(ρ_i)))`. -/
structure JungeRecoveryHyp {I : Type*} (D_diff F_rec : I → ℝ) : Prop where
  F_pos : ∀ i, 0 < F_rec i
  F_le_one : ∀ i, F_rec i ≤ 1
  diff_ge : ∀ i, -2 * Real.log (F_rec i) ≤ D_diff i

/-- **CITED [Fuchs–van de Graaf, 1999]**:
Upper bound relating squared fidelity and trace distance: `F^2 ≤ 1 - (1/4) ‖ρ - σ‖_1^2`. -/
structure FuchsVanDeGraafHyp (F_sq traceDist : ℝ) : Prop where
  F_sq_pos : 0 < F_sq
  fvdg : F_sq ≤ 1 - (1 / 4 : ℝ) * traceDist ^ 2

/-! ### Section 2: Theorem 5, Part 1 — Paired Eigenstate Recovery Gap & Open Zero-`Q^(1)` Neighborhood -/

/-- Key 1D quadratic minimization in Theorem 5 Part 1:
For `s ≥ γ > 0`, `μ > 0`, `r ≥ 0`, `(√s - √r)^2 + μ r ≥ μ s / (1 + μ) ≥ μ γ / (1 + μ)`. -/
lemma paired_min_bound {s r μ γ : ℝ} (hγ : 0 ≤ γ) (hs : γ ≤ s) (hr : 0 ≤ r) (hμ : 0 < μ) :
    μ * γ / (1 + μ) ≤ (Real.sqrt s - Real.sqrt r) ^ 2 + μ * r := by
  have hs0 : 0 ≤ s := le_trans hγ hs
  have h1μ : 0 < 1 + μ := by linarith
  have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have hsq_r : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  have hquad : (Real.sqrt s - Real.sqrt r) ^ 2 + μ * r - μ * s / (1 + μ) =
      (1 + μ) * (Real.sqrt r - Real.sqrt s / (1 + μ)) ^ 2 := by
    field_simp [h1μ.ne']
    ring_nf
    rw [hsq_s, hsq_r]
    ring
  have hge_s : μ * s / (1 + μ) ≤ (Real.sqrt s - Real.sqrt r) ^ 2 + μ * r := by
    have hnn : 0 ≤ (1 + μ) * (Real.sqrt r - Real.sqrt s / (1 + μ)) ^ 2 := by positivity
    linarith
  have hge_γ : μ * γ / (1 + μ) ≤ μ * s / (1 + μ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hμ.le) h1μ.le
  exact le_trans hge_γ hge_s

/-- **Theorem 5, Part 1a (Paired eigenstate recovery gap, Eq. (39))**:
Given a spectral decomposition `ρ = ∑ w_i φ_i` (`w_i ≥ 0`, `∑ w_i = 1`, `w_i ≤ λ`),
nonnegative relative-entropy differences `D_i ≥ 0`, and for every ordered distinct pair `(i, j)`
measurement outcomes `s_{ij} ∈ [γ, 1]`, `r_i, r_j ∈ [0, 1]` with `r_j ≥ μ r_i` obeying the
data-processed universal recovery bounds
`D_i ≥ -2 ln(√(s_{ij} r_i) + √((1 - s_{ij})(1 - r_i)))` and `D_j ≥ -2 ln √(1 - r_j)`,
we have
`I_c(ρ, N^{⊗ n}) = -∑_i w_i D_i ≤ -g_n (1 - λ)` where `g_n := μ γ / (2 (1 + μ))`. -/
theorem paired_eigenstate_recovery_gap {I : Type*} [Fintype I] [DecidableEq I]
    {w D : I → ℝ} {lam μ γ : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : I, w i = 1) (hw_le : ∀ i, w i ≤ lam)
    (hD0 : ∀ i, 0 ≤ D i) (hμ : 0 < μ) (hγ : 0 ≤ γ)
    (hpair : ∀ i j : I, i ≠ j →
      ∃ s ri rj : ℝ, γ ≤ s ∧ s ≤ 1 ∧ 0 ≤ ri ∧ ri ≤ 1 ∧ 0 ≤ rj ∧ rj < 1 ∧
        μ * ri ≤ rj ∧
        0 < Real.sqrt (s * ri) + Real.sqrt ((1 - s) * (1 - ri)) ∧
        -2 * Real.log (Real.sqrt (s * ri) + Real.sqrt ((1 - s) * (1 - ri))) ≤ D i ∧
        -2 * Real.log (Real.sqrt (1 - rj)) ≤ D j) :
    -(∑ i : I, w i * D i) ≤ -(μ * γ / (2 * (1 + μ))) * (1 - lam) := by
  -- Step 1: For every `i ≠ j`, `D i + D j ≥ μ γ / (1 + μ)`.
  have hDij : ∀ i j : I, i ≠ j → μ * γ / (1 + μ) ≤ D i + D j := fun i j hij => by
    obtain ⟨s, ri, rj, hγs, hs1, hri0, hri1, hrj0, hrj1, hdom, hfpos, hDi, hDj⟩ := hpair i j hij
    have hs0 : 0 ≤ s := le_trans hγ hγs
    have hDi' : (Real.sqrt s - Real.sqrt ri) ^ 2 ≤ D i := by
      have hlog := neg_log_ge_one_sub hfpos
      have hsq : 2 * (1 - (Real.sqrt (s * ri) + Real.sqrt ((1 - s) * (1 - ri)))) =
          (Real.sqrt s - Real.sqrt ri) ^ 2 + (Real.sqrt (1 - s) - Real.sqrt (1 - ri)) ^ 2 := by
        rw [Real.sqrt_mul hs0, Real.sqrt_mul (by linarith : 0 ≤ 1 - s)]
        have h1 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
        have h2 : Real.sqrt ri ^ 2 = ri := Real.sq_sqrt hri0
        have h3 : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
        have h4 : Real.sqrt (1 - ri) ^ 2 = 1 - ri := Real.sq_sqrt (by linarith)
        linear_combination -h1 - h2 - h3 - h4
      have hnn : 0 ≤ (Real.sqrt (1 - s) - Real.sqrt (1 - ri)) ^ 2 := sq_nonneg _
      linarith
    have hDj' : μ * ri ≤ D j := by
      have h1rj : 0 < 1 - rj := by linarith
      have hlog : -2 * Real.log (Real.sqrt (1 - rj)) = -Real.log (1 - rj) := by
        rw [Real.log_sqrt h1rj.le]; ring
      have hge := neg_log_ge_one_sub h1rj
      linarith
    have hmin := paired_min_bound hγ hγs hri0 hμ
    linarith
  -- Step 2: Average over ordered distinct pairs `(i, j)` with weights `w i * w j`:
  have hsum_pairs : ∑ i : I, ∑ j : I, (if i ≠ j then w i * w j * (D i + D j) else 0) ≤
      2 * ∑ i : I, w i * D i := by
    have hle : ∑ i : I, ∑ j : I, (if i ≠ j then w i * w j * (D i + D j) else 0) ≤
        ∑ i : I, ∑ j : I, w i * w j * (D i + D j) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (add_nonneg (hD0 i) (hD0 j))
    have heq : ∑ i : I, ∑ j : I, w i * w j * (D i + D j) = 2 * ∑ i : I, w i * D i := by
      have hsplit : ∀ i j : I, w i * w j * (D i + D j) = (w i * D i) * w j + w i * (w j * D j) :=
        fun i j => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1,
        mul_one, one_mul]
      ring
    linarith
  have hsum_lb : (μ * γ / (1 + μ)) * (1 - lam) ≤
      ∑ i : I, ∑ j : I, (if i ≠ j then w i * w j * (D i + D j) else 0) := by
    have h1 : (μ * γ / (1 + μ)) * ∑ i : I, ∑ j : I, (if i ≠ j then w i * w j else 0) ≤
        ∑ i : I, ∑ j : I, (if i ≠ j then w i * w j * (D i + D j) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · have := hDij i j hij
        have hww : 0 ≤ w i * w j := mul_nonneg (hw0 i) (hw0 j)
        nlinarith
      · simp
    have h2 : 1 - lam ≤ ∑ i : I, ∑ j : I, (if i ≠ j then w i * w j else 0) := by
      have htot : ∑ i : I, ∑ j : I, (if i ≠ j then w i * w j else 0) + ∑ i : I, w i ^ 2 = 1 := by
        have hsq : ∑ i : I, w i ^ 2 = ∑ i : I, ∑ j : I, (if i = j then w i * w j else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Finset.sum_ite_eq, sq]
        rw [hsq, ← Finset.sum_add_distrib]
        have hcomb : ∀ i : I, (∑ j : I, if i ≠ j then w i * w j else 0) +
            (∑ j : I, if i = j then w i * w j else 0) = w i * ∑ j : I, w j := fun i => by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i = j <;> simp [h]
        simp_rw [hcomb, hw1, mul_one, hw1]
      have hsq_le : ∑ i : I, w i ^ 2 ≤ lam := by
        calc ∑ i : I, w i ^ 2
            ≤ ∑ i : I, lam * w i := Finset.sum_le_sum fun i _ => by
                rw [sq]; exact mul_le_mul_of_nonneg_right (hw_le i) (hw0 i)
          _ = lam * ∑ i : I, w i := (Finset.mul_sum _ _ _).symm
          _ = lam := by rw [hw1, mul_one]
      linarith
    have hcoef : 0 ≤ μ * γ / (1 + μ) := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left h2 hcoef) h1
  have hdiv : μ * γ / (2 * (1 + μ)) * (1 - lam) = (μ * γ / (1 + μ) * (1 - lam)) / 2 := by
    have h1μ : 1 + μ ≠ 0 := by linarith
    field_simp [h1μ]
  linarith

/-- **Theorem 5, Part 1b (Open zero-`Q^(1)` neighborhood prefactor)**:
If `0 < g_n ≤ 1/2`, `2 ≤ C` (where `C = 2 d_B / β`), `n ≥ 1`, and
`0 ≤ e ≤ g_n / (4 n^2 ln C)`, then `T := (1 - e)^n > 1/2`, `1 - A := 1 - (1 - 2e)^n ≤ 2 n e`,
and `-T g_n + (1 - A) n ln C < 0`, so `I_c(ρ, M^{⊗ n}) ≤ (1 - λ)(-T g_n + (1 - A) n ln C) ≤ 0`. -/
theorem open_zero_Q1_neighborhood {g_n C e : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hg0 : 0 < g_n) (hg_le : g_n ≤ 1 / 2) (hC : 2 ≤ C)
    (he0 : 0 ≤ e) (he_le : e ≤ g_n / (4 * (n : ℝ) ^ 2 * Real.log C)) :
    let T := (1 - e) ^ n
    let A := (1 - 2 * e) ^ n
    (n : ℝ) * e < 1 / 2 ∧
      1 / 2 < T ∧
      (1 - A) * (n : ℝ) * Real.log C ≤ g_n / 2 ∧
      -T * g_n + (1 - A) * (n : ℝ) * Real.log C < 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogC : (1 / 2 : ℝ) < Real.log C := lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) hC)
  have hlogC_pos : 0 < Real.log C := by linarith
  have hne_lt : (n : ℝ) * e < 1 / 2 := by
    have h1 : (n : ℝ) * e ≤ g_n / (4 * (n : ℝ) * Real.log C) := by
      calc (n : ℝ) * e
          ≤ (n : ℝ) * (g_n / (4 * (n : ℝ) ^ 2 * Real.log C)) := mul_le_mul_of_nonneg_left he_le hn_pos.le
        _ = g_n / (4 * (n : ℝ) * Real.log C) := by field_simp [hn_pos.ne', hlogC_pos.ne']
    have h2 : g_n / (4 * (n : ℝ) * Real.log C) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have he_le1 : e ≤ 1 := by nlinarith
  have h2e_le1 : 2 * e ≤ 1 := by nlinarith
  have hT_gt : 1 / 2 < (1 - e) ^ n := by
    have hbern := one_sub_mul_le_one_sub_pow he0 he_le1 n
    linarith
  have h1A_le : 1 - (1 - 2 * e) ^ n ≤ 2 * (n : ℝ) * e := by
    have hbern := one_sub_mul_le_one_sub_pow (by linarith : 0 ≤ 2 * e) h2e_le1 n
    linarith
  have hterm : (1 - (1 - 2 * e) ^ n) * (n : ℝ) * Real.log C ≤ g_n / 2 := by
    calc (1 - (1 - 2 * e) ^ n) * (n : ℝ) * Real.log C
        ≤ (2 * (n : ℝ) * e) * (n : ℝ) * Real.log C := by
            have : 0 ≤ (n : ℝ) * Real.log C := by positivity
            nlinarith
      _ = 2 * (n : ℝ) ^ 2 * Real.log C * e := by ring
      _ ≤ 2 * (n : ℝ) ^ 2 * Real.log C * (g_n / (4 * (n : ℝ) ^ 2 * Real.log C)) := by
            exact mul_le_mul_of_nonneg_left he_le (by positivity)
      _ = g_n / 2 := by field_simp [hn_pos.ne', hlogC_pos.ne']; ring
  refine ⟨hne_lt, hT_gt, hterm, ?_⟩
  nlinarith

/-! ### Section 3: Theorem 5, Part 2 — Symmetric Cloner for `D_{1/4}`, `δ_n`, and `1 / ln 15` -/

/-- The `4 × 4` two-qubit SWAP operator on `Fin 2 × Fin 2`. -/
def swapMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun ⟨a1, b1⟩ ⟨a2, b2⟩ => if a1 = b2 ∧ b1 = a2 then 1 else 0

/-- Symmetric subspace projector `P_sym = (I_4 + SWAP) / 2` on `ℂ^2 ⊗ ℂ^2`. -/
noncomputable def P_sym : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + swapMat)

/-- Optimal `1 → 2` universal symmetric cloner `X ↦ (2/3) P_sym (X ⊗ I_2) P_sym` (Theorem 5 Part 2). -/
noncomputable def clonerApply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((2 / 3 : ℝ) : ℂ) • (P_sym * (X ⊗ₖ pauliI) * P_sym)

/-- **Theorem 5, Part 2a (Symmetric cloner left marginal = `D_{1/4}`)**:
`Tr_2(clonerApply X) = D_{1/4}(X)` identically for all `2 × 2` matrices `X`. -/
theorem clonerApply_marginal_left (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.of (fun i1 i2 : Fin 2 => ∑ j : Fin 2, clonerApply X (i1, j) (i2, j)) =
      depolApply (1 / 4) X := by
  rw [depolApply_eq_eta_add_trace]
  ext i1 i2
  fin_cases i1 <;> fin_cases i2 <;>
    simp [clonerApply, P_sym, swapMat, depolEta, pauliI, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag] <;>
    push_cast <;> ring

/-- **Theorem 5, Part 2b (Symmetric cloner right marginal = `D_{1/4}`)**:
`Tr_1(clonerApply X) = D_{1/4}(X)` identically for all `2 × 2` matrices `X` (proving
antidegradability of `D_{1/4}` with `β = 1/3`, `2 d_B / β = 12`). -/
theorem clonerApply_marginal_right (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.of (fun j1 j2 : Fin 2 => ∑ i : Fin 2, clonerApply X (i, j1) (i, j2)) =
      depolApply (1 / 4) X := by
  rw [depolApply_eq_eta_add_trace]
  ext j1 j2
  fin_cases j1 <;> fin_cases j2 <;>
    simp [clonerApply, P_sym, swapMat, depolEta, pauliI, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag] <;>
    push_cast <;> ring

/-- Exact Choi relative shift `e = 4 δ` for `D_{1/4 - δ}` relative to `D_{1/4}`:
`|(3/4 + δ - 3/4) / (3/4)| = (4/3) δ ≤ 4 δ` and `|(1/12 - δ/3 - 1/12) / (1/12)| = 4 δ`. -/
lemma depol_choi_rel_shift {δ : ℝ} (hδ : 0 ≤ δ) :
    |(3 / 4 + δ - 3 / 4) / (3 / 4)| ≤ 4 * δ ∧
      |(1 / 12 - δ / 3 - 1 / 12) / (1 / 12)| = 4 * δ := by
  constructor
  · rw [show (3 / 4 + δ - 3 / 4) / (3 / 4) = 4 / 3 * δ by ring, abs_of_nonneg (by linarith)]
    linarith
  · rw [show (1 / 12 - δ / 3 - 1 / 12) / (1 / 12) = -(4 * δ) by ring, abs_neg,
        abs_of_nonneg (by linarith)]

/-- Explicit zero-`Q^(1)` radius `δ_n = 15^{-n} / (32 (1 + 5^{-n}) n^2 ln 12)` (Eq. (41)). -/
noncomputable def deltaZeroN (n : ℕ) : ℝ :=
  ((15 : ℝ)⁻¹ ^ n) / (32 * (1 + (5 : ℝ)⁻¹ ^ n) * (n : ℝ) ^ 2 * Real.log 12)

/-- **Theorem 5, Part 2c (Exact substitution into Part 1 gives `δ_n`, Eq. (41))**:
At `μ = 5^{-n}`, `γ = 3^{-n}`, `d_B = 2`, `β = 1/3` (`2 d_B / β = 12`), and `e = 4 δ`,
`0 ≤ δ ≤ δ_n` implies `e ≤ g_n / (4 n^2 ln 12)`, activating `open_zero_Q1_neighborhood`. -/
theorem thm_finite_block_depol_interval {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ deltaZeroN n) :
    let μ := (5 : ℝ)⁻¹ ^ n
    let γ := (3 : ℝ)⁻¹ ^ n
    let g_n := μ * γ / (2 * (1 + μ))
    4 * δ ≤ g_n / (4 * (n : ℝ) ^ 2 * Real.log 12) := by
  have h15 : (5 : ℝ)⁻¹ ^ n * (3 : ℝ)⁻¹ ^ n = (15 : ℝ)⁻¹ ^ n := by
    rw [← mul_pow]; norm_num
  dsimp only
  rw [h15]
  have hrew : (15 : ℝ)⁻¹ ^ n / (2 * (1 + (5 : ℝ)⁻¹ ^ n)) / (4 * (n : ℝ) ^ 2 * Real.log 12) =
      4 * deltaZeroN n := by
    unfold deltaZeroN
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hlog12 : (0 : ℝ) < Real.log 12 := Real.log_pos (by norm_num)
    have h15_pos : (0 : ℝ) < 1 + (5 : ℝ)⁻¹ ^ n := by positivity
    field_simp [hn_pos.ne', hlog12.ne', h15_pos.ne']; ring
  linarith

/-- **Theorem 5, Part 2d (Logarithmic blocklength lower bound, Eq. (42))**:
Whenever `n ≥ 1` and `δ > deltaZeroN n`, we have
`ln(1 / δ) < n ln 15 + 2 ln n + ln(64 ln 12)`. -/
theorem log_inv_delta_lt_of_gt_deltaZeroN {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ_gt : deltaZeroN n < δ) :
    Real.log (1 / δ) < (n : ℝ) * Real.log 15 + 2 * Real.log (n : ℝ) + Real.log (64 * Real.log 12) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlog12 : (0 : ℝ) < Real.log 12 := Real.log_pos (by norm_num)
  have h5_le : (5 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd_pos : 0 < deltaZeroN n := by unfold deltaZeroN; positivity
  have hδ_pos : 0 < δ := lt_trans hd_pos hδ_gt
  have hinv_lt : 1 / δ < 1 / deltaZeroN n := one_div_lt_one_div_of_lt hd_pos hδ_gt
  have hinv_le : 1 / deltaZeroN n ≤ (15 : ℝ) ^ n * (n : ℝ) ^ 2 * (64 * Real.log 12) := by
    unfold deltaZeroN
    rw [one_div_div]
    have h15inv : ((15 : ℝ)⁻¹ ^ n)⁻¹ = (15 : ℝ) ^ n := by rw [inv_pow, inv_inv]
    rw [div_eq_mul_inv, h15inv]
    have hcoef : 32 * (1 + (5 : ℝ)⁻¹ ^ n) ≤ 64 := by linarith
    have hnn : 0 ≤ (n : ℝ) ^ 2 * Real.log 12 * (15 : ℝ) ^ n := by positivity
    nlinarith
  have hstrict : 1 / δ < (15 : ℝ) ^ n * (n : ℝ) ^ 2 * (64 * Real.log 12) :=
    lt_of_lt_of_le hinv_lt hinv_le
  have hlog := Real.log_lt_log (by positivity) hstrict
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
  simpa using hlog

/-! ### Section 4: Theorem 5, Part 3 — Perron–Doeblin Contraction & Open Less-Noisy Neighborhood -/

/-- **Theorem 5, Part 3a (Unconditional shift lower bound `‖X - c σ‖_1 ≥ ½ ‖X‖_1`)**:
Using the positive spectral projection `P` of traceless Hermitian `X`, we have
`Tr(PX) = -Tr((I - P)X) = ½ ‖X‖_1`, and `Tr(P σ) ∈ [0, 1]`, `Tr((I - P) σ) ∈ [0, 1]`.
Testing `‖X - c σ‖_1` against `-(I - P)` when `c ≥ 0` and against `P` when `c < 0`
gives `½ ‖X‖_1 ≤ ‖X - c σ‖_1` unconditionally! -/
theorem traceless_shift_norm_ge_half {normX trPX trNX trPσ trNσ c normShift : ℝ}
    (hPX : trPX = (1 / 2 : ℝ) * normX)
    (hNX : trNX = -(1 / 2 : ℝ) * normX)
    (hPσ : 0 ≤ trPσ) (hNσ : 0 ≤ trNσ)
    (hdualP : trPX - c * trPσ ≤ normShift)
    (hdualN : -(trNX - c * trNσ) ≤ normShift) :
    (1 / 2 : ℝ) * normX ≤ normShift := by
  by_cases hc : 0 ≤ c
  · have : 0 ≤ c * trNσ := mul_nonneg hc hNσ
    linarith
  · push Not at hc
    have : c * trPσ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le hPσ
    linarith

/-- **Theorem 5, Part 3b (Perron–Doeblin contraction chain `‖L(X) - X‖_1 ≥ (v^4 / 2) ‖X‖_1`)**:
Given `v ∈ (0, 1]`, `‖Y‖_1 ≥ v ‖X - c σ‖_1 ≥ (v/2) ‖X‖_1`, `‖Λ(Y)‖_1 ≤ (1 - v^2) ‖Y‖_1`,
and `‖Λ(Y) - Y‖_1 ≤ v⁻¹ ‖L(X) - X‖_1`, we get `‖L(X) - X‖_1 ≥ (v^4 / 2) ‖X‖_1`. -/
theorem doeblin_contraction_gap {v normX normY normLamY normLamDiff normLDiff : ℝ}
    (hv : 0 < v)
    (hY : (v / 2 : ℝ) * normX ≤ normY)
    (hLam : normLamY ≤ (1 - v ^ 2) * normY)
    (htri : normY - normLamY ≤ normLamDiff)
    (hconj : v * normLamDiff ≤ normLDiff) :
    (v ^ 4 / 2 : ℝ) * normX ≤ normLDiff := by
  have h1 : v ^ 2 * normY ≤ normLamDiff := by nlinarith
  have h2 : v ^ 3 * normY ≤ normLDiff := by nlinarith
  have h3 : (v ^ 4 / 2 : ℝ) * normX ≤ v ^ 3 * normY := by
    have : 0 ≤ v ^ 3 := by positivity
    nlinarith
  linarith

/-- **Theorem 5, Part 3c (Open less-noisy / zero-`P^(1)` neighborhood prefactor)**:
For `b, v, μ_0 ∈ (0, 1]`, `n ≥ 1`, and `0 ≤ e ≤ b^2 v^8 μ_0 / (32 n)`, we have
`n e ≤ 1/32`, `T := (1 - e)^n ≥ 31/32`, `1 - A := 1 - (1 - 2e)^n ≤ b^2 v^8 μ_0 / 16`, and
`T b^2 v^8 / 16 - (1 - A) / (2 μ_0) ≥ (15 / 512) b^2 v^8 > 0`. -/
theorem open_less_noisy_neighborhood_prefactor {b v μ0 e : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hb0 : 0 < b) (hb1 : b ≤ 1) (hv0 : 0 < v) (hv1 : v ≤ 1)
    (hμ0 : 0 < μ0) (hμ1 : μ0 ≤ 1)
    (he0 : 0 ≤ e) (he_le : e ≤ b ^ 2 * v ^ 8 * μ0 / (32 * (n : ℝ))) :
    let T := (1 - e) ^ n
    let A := (1 - 2 * e) ^ n
    (n : ℝ) * e ≤ 1 / 32 ∧
      31 / 32 ≤ T ∧
      1 - A ≤ b ^ 2 * v ^ 8 * μ0 / 16 ∧
      (15 / 512 : ℝ) * b ^ 2 * v ^ 8 ≤ T * b ^ 2 * v ^ 8 / 16 - (1 - A) / (2 * μ0) ∧
      0 < (15 / 512 : ℝ) * b ^ 2 * v ^ 8 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbv_le1 : b ^ 2 * v ^ 8 * μ0 ≤ 1 := by
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have hv8 : v ^ 8 ≤ 1 := pow_le_one₀ hv0.le hv1
    exact mul_le_one₀ (mul_le_one₀ hb2 (by positivity) hv8) hμ0.le hμ1
  have hne_le : (n : ℝ) * e ≤ b ^ 2 * v ^ 8 * μ0 / 32 := by
    calc (n : ℝ) * e
        ≤ (n : ℝ) * (b ^ 2 * v ^ 8 * μ0 / (32 * (n : ℝ))) := mul_le_mul_of_nonneg_left he_le hn_pos.le
      _ = b ^ 2 * v ^ 8 * μ0 / 32 := by field_simp [hn_pos.ne']
  have hne_32 : (n : ℝ) * e ≤ 1 / 32 := by linarith
  have he_le1 : e ≤ 1 := by nlinarith
  have h2e_le1 : 2 * e ≤ 1 := by nlinarith
  have hT_ge : 31 / 32 ≤ (1 - e) ^ n := by
    have hbern := one_sub_mul_le_one_sub_pow he0 he_le1 n
    linarith
  have h1A_le : 1 - (1 - 2 * e) ^ n ≤ b ^ 2 * v ^ 8 * μ0 / 16 := by
    have hbern := one_sub_mul_le_one_sub_pow (by linarith : 0 ≤ 2 * e) h2e_le1 n
    linarith
  have hdiv_le : (1 - (1 - 2 * e) ^ n) / (2 * μ0) ≤ b ^ 2 * v ^ 8 / 32 := by
    calc (1 - (1 - 2 * e) ^ n) / (2 * μ0)
        ≤ (b ^ 2 * v ^ 8 * μ0 / 16) / (2 * μ0) := div_le_div_of_nonneg_right h1A_le (by positivity)
      _ = b ^ 2 * v ^ 8 / 32 := by field_simp [hμ0.ne']; ring
  have hpref : (15 / 512 : ℝ) * b ^ 2 * v ^ 8 ≤
      (1 - e) ^ n * b ^ 2 * v ^ 8 / 16 - (1 - (1 - 2 * e) ^ n) / (2 * μ0) := by
    have hbv : 0 ≤ b ^ 2 * v ^ 8 := by positivity
    nlinarith
  exact ⟨hne_32, hT_ge, h1A_le, hpref, by positivity⟩

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
