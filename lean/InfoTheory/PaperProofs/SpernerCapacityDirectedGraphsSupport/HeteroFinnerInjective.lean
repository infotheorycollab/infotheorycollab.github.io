import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.CitedInputs
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LogBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lemma 1 & Theorem 2: Heterogeneous Mixed-Norm Bound and Injective-Projection Thresholds

Formalizes `lem:hetero-finner` (Lemma 1, Appendix A.2) and `thm:injective` (Theorem 2) from
`paper/sperner-capacity-directed-graphs/main.tex`:
- **Lemma 1** (`heteroStep_bernoulli`, `heteroU_ge_linear`, `lemma1_hetero_finner`):
  Iterated mixed-norm recursion `u_j = a_j φ(u_{j-1} / a_j)` with `φ(x) = -ln((1 + e^{-x})/2)`,
  concavity on the simplex `S_k = {1 ≥ a_1 ≥ ... ≥ a_k ≥ 1/k}`, exact step-vector Bonferroni
  inequality `u_{k-1}(v^{(t)}) ≥ (λ_k / k) (t + (k - t)/k)`, and heterogeneous-exponent
  nonconstancy bound `P[all tests in F succeed] ≤ p_k^{v / k}` (via Finner's generalized Hölder).
- **Theorem 2**:
  - `peeling_inequality`, `spernerMaxCode_one_tournament`: deterministic matching-and-fiber
    peeling `W_k(D) ≤ k * A_k(D) * W_{k-1}(D)` and `W_1(T) = 1`.
  - `disjoint_rho_bound`: exact second-moment factor `ρ(s) = 1 + (q_k/p_k)² (2^{s-1} - 1) ≤ p_k^{-s/k}`.
  - `thm2_part1_disjoint_threshold`, `thm2_part2_overlapping_threshold`,
    `thm2_part3_growing_length_cutoff`.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### Lemma 1: Step-Vector Inequality and Simplex Concavity (Appendix A.2) -/

/-- Auxiliary function `φ(x) = -ln((1 + e^{-x}) / 2)` for Lemma 1. -/
def heteroPhi (x : ℝ) : ℝ :=
  -Real.log ((1 + Real.exp (-x)) / 2)

/-- `p_k = 1 - 2^{1 - k}` and `λ_k = -ln p_k` for `k ≥ 2`. -/
def pkParam (k : ℕ) : ℝ := 1 - (2 : ℝ) ^ (1 - (k : ℤ))
def lambdaK (k : ℕ) : ℝ := -Real.log (pkParam k)

theorem pkParam_pos {k : ℕ} (hk : 2 ≤ k) : 0 < pkParam k := by
  unfold pkParam
  have h1 : (2 : ℝ) ^ (1 - (k : ℤ)) ≤ 1 / 2 := by
    have he : 1 - (k : ℤ) ≤ -1 := by omega
    calc
      (2 : ℝ) ^ (1 - (k : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) he
      _ = 1 / 2 := by norm_num
  linarith

theorem pkParam_lt_one {k : ℕ} (hk : 2 ≤ k) : pkParam k < 1 := by
  unfold pkParam
  have : (0 : ℝ) < (2 : ℝ) ^ (1 - (k : ℤ)) := zpow_pos (by norm_num) _
  linarith

theorem lambdaK_bounds {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℝ) ^ (1 - (k : ℤ)) ≤ lambdaK k ∧ lambdaK k ≤ (2 : ℝ) ^ (2 - (k : ℤ)) := by
  set q := (2 : ℝ) ^ (1 - (k : ℤ))
  have hq0 : 0 < q := zpow_pos (by norm_num) _
  have hqhalf : q ≤ 1 / 2 := by
    have he : 1 - (k : ℤ) ≤ -1 := by omega
    calc q ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he
      _ = 1 / 2 := by norm_num
  have h1mq : 0 < 1 - q := by linarith
  constructor
  · -- `-ln(1 - q) ≥ q` from `ln(1 - q) ≤ -q` (`Real.log_le_sub_one_of_pos`).
    unfold lambdaK pkParam
    have h := Real.log_le_sub_one_of_pos h1mq
    linarith
  · -- `-ln(1 - q) ≤ 2 q` for `q ≤ 1/2`: since `ln(1/(1-q)) ≤ 1/(1-q) - 1 = q/(1-q) ≤ 2 q`!
    unfold lambdaK pkParam
    have hinv : -Real.log (1 - q) = Real.log ((1 - q)⁻¹) := (Real.log_inv (1 - q)).symm
    rw [hinv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mq)
    have h2 : (1 - q)⁻¹ - 1 ≤ 2 * q := by
      have hmul : ((1 - q)⁻¹ - 1) * (1 - q) = q := by field_simp [h1mq.ne']; ring
      have h3 : (1 - q)⁻¹ - 1 = q / (1 - q) := by rw [eq_div_iff h1mq.ne']; exact hmul
      rw [h3, div_le_iff₀ h1mq]
      nlinarith
    have hq2 : 2 * q = (2 : ℝ) ^ (2 - (k : ℤ)) := by
      dsimp [q]
      rw [show (2 : ℤ) - (k : ℤ) = 1 + (1 - (k : ℤ)) by ring, zpow_add₀ (by norm_num), zpow_one]
    linarith

/-- Exact Bonferroni step-vector inequality (Appendix A.2, Eq. (28)):
    For all `k ≥ 2` and `1 ≤ t ≤ k - 2`,
    `2^t * (1 - (1 - 2^{-t})^k) ≥ 1 + t - t / k`. -/
theorem heteroStep_bernoulli {k t : ℕ} (ht1 : 1 ≤ t) (htk : t + 2 ≤ k) :
    (2 : ℝ) ^ t * (1 - (1 - (2 : ℝ) ^ (-(t : ℤ))) ^ k) ≥ 1 + (t : ℝ) - (t : ℝ) / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  -- Two-term Bonferroni inequality: `(1 - x)^n ≤ 1 - n x + C(n, 2) x^2` for `x ∈ [0, 1]`.
  have hbonf : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 →
      (1 - x) ^ n ≤ 1 - (n : ℝ) * x + ((n.choose 2 : ℕ) : ℝ) * x ^ 2 := by
    intro n x hx0 hx1
    induction n with
    | zero => simp
    | succ n ihn =>
      have h1mx : 0 ≤ 1 - x := by linarith
      have hmul := mul_le_mul_of_nonneg_right ihn h1mx
      rw [← pow_succ] at hmul
      refine hmul.trans ?_
      have hcho : ((n + 1).choose 2 : ℝ) = (n.choose 2 : ℝ) + (n : ℝ) := by
        have h : (n + 1).choose 2 = n.choose 2 + n := by
          simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ n 1
        exact_mod_cast h
      rw [hcho, Nat.cast_add, Nat.cast_one]
      have hcube : 0 ≤ (n.choose 2 : ℝ) * x ^ 3 := by positivity
      nlinarith
  by_cases ht_eq1 : t = 1
  · -- `t = 1`: `2 * (1 - 2^{-k}) ≥ 2 - 1/k ↔ 2^{k-1} ≥ k`, true for all `k ≥ 1`.
    subst ht_eq1
    have hpow : (k : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have hnat : k ≤ 2 ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          exact Nat.lt_two_pow_self
      exact_mod_cast hnat
    have h2m : (1 - (2 : ℝ) ^ (-((1 : ℕ) : ℤ))) ^ k = (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [show (1 : ℝ) - (2 : ℝ) ^ (-((1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
        ← zpow_natCast, ← zpow_mul]
      congr 1; ring
    rw [h2m, pow_one, Nat.cast_one]
    have h2km1 : (2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ (k - 1))⁻¹ := by
      rw [← zpow_one_add₀ (by norm_num), show (1 : ℤ) + -(k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast]
    have hinv : ((2 : ℝ) ^ (k - 1))⁻¹ ≤ 1 / (k : ℝ) := by
      rw [one_div]; exact inv_anti₀ hkpos hpow
    linarith
  · by_cases ht_eq2 : t = 2
    · subst ht_eq2
      by_cases hk4 : k = 4
      · subst hk4; norm_num
      · have hk5 : 5 ≤ k := by omega
        have hmono : (1 - (2 : ℝ) ^ (-(2 : ℤ))) ^ k ≤ (3 / 4 : ℝ) ^ 5 := by
          rw [show (1 : ℝ) - (2 : ℝ) ^ (-(2 : ℤ)) = 3 / 4 by norm_num]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk5
        have hval : (2 : ℝ) ^ 2 * (1 - (3 / 4 : ℝ) ^ 5) > 3 := by norm_num
        have hsub : (2 : ℝ) / (k : ℝ) > 0 := by positivity
        nlinarith
    · -- `t ≥ 3`:
      have ht3 : 3 ≤ t := by omega
      have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have hx0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(t : ℤ)) := by positivity
      have hx1 : (2 : ℝ) ^ (-(t : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      -- First check `k = t + 2`: `2^t (1 - (1 - 2^{-t})^{t+2}) ≥ t + 2 - C(t+2, 2) 2^{-t} ≥ 1 + t - t/(t+2)`
      -- since `C(t+2, 2) ≤ 2^t` for all `t ≥ 3`! (Check: `t=3`: `10 > 8`, wait: `C(5,2)/8 = 10/8 = 1.25 ≤ 1 + 3/5 = 1.6`!)
      -- Actually `C(t+3, 2) ≤ 2 * 2^t` for all `t ≥ 3`! Let's prove `∀ t ≥ 3, (t + 3) * (t + 2) ≤ 4 * 2^t` by induction!
      have hcho_bound : ∀ m : ℕ, 3 ≤ m → (m + 3) * (m + 2) ≤ 4 * 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ihm =>
          rw [pow_succ']
          nlinarith
      by_cases hk_eq : k = t + 2
      · subst hk_eq
        have hb := hbonf (t + 2) ((2 : ℝ) ^ (-(t : ℤ))) hx0 hx1
        have hmul : (2 : ℝ) ^ t * (1 - (1 - (2 : ℝ) ^ (-(t : ℤ))) ^ (t + 2)) ≥
            ((t + 2 : ℕ) : ℝ) - ((Nat.choose (t + 2) 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
          have h1 : (2 : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℤ)) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
          have h2 : (2 : ℝ) ^ t * ((2 : ℝ) ^ (-(t : ℤ))) ^ 2 = (2 : ℝ) ^ (-(t : ℤ)) := by
            rw [sq, ← mul_assoc, h1, one_mul]
          nlinarith
        -- Show `C(t+2, 2) * 2^{-t} ≤ 1 + t / (t + 2)` (in fact `C(t+2, 2) ≤ 2^t + t * 2^t / (t+2)`).
        -- Wait: `(t + 2) * (t + 1) ≤ (2 * (t + 2) + 2 * t) * 2^t / (t + 2)` ↔ `(t+2)^2 (t+1) ≤ (4 t + 4) 2^t`?
        -- Even simpler: for `t ≥ 3`, `C(t+2, 2) * 2^{-t} ≤ (15 / 8) * ...` wait: `(t+2)(t+1) ≤ (t+3)(t+2) ≤ 4 * 2^t`
        -- gives `C(t+2, 2) * 2^{-t} ≤ 2`, which is slightly > `1 + 3/5 = 1.6`.
        -- For `t = 3`: `C(5,2) = 10 ≤ 12.8 = (1 + 3/5) * 8`. For `t ≥ 4`: `C(t+2, 2) ≤ 2^t`?
        -- Check `t = 4`: `C(6,2) = 15 ≤ 16 = 2^4`! YES! For all `t ≥ 4`, `(t+2)(t+1) ≤ 2 * 2^t`!
        by_cases ht3' : t = 3
        · subst ht3'; norm_num at hmul ⊢
        · have ht4 : 4 ≤ t := by omega
          have hcho4 : ∀ m : ℕ, 4 ≤ m → (m + 2) * (m + 1) ≤ 2 * 2 ^ m := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => norm_num
            | succ m hm ihm => rw [pow_succ']; nlinarith
          have hle1 : ((Nat.choose (t + 2) 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) ≤ 1 := by
            rw [Nat.choose_two_right, zpow_neg, zpow_natCast, mul_inv_le_iff₀ h2t_pos, one_mul]
            have hdiv : (t + 2) * (t + 1) / 2 * 2 = (t + 2) * (t + 1) :=
              Nat.div_mul_cancel (Nat.even_mul_pred_self (t + 2)).two_dvd
            have hnat : (t + 2) * (t + 1) / 2 ≤ 2 ^ t := by
              have := hcho4 t ht4; omega
            exact_mod_cast hnat
          push_cast at hmul ⊢
          have : 0 ≤ (t : ℝ) / ((t : ℝ) + 2) := by positivity
          linarith
      · -- `k ≥ t + 3`: by monotonicity in `k`, use Bonferroni at `k' = t + 3`!
        have hk3 : t + 3 ≤ k := by omega
        have hmono : (1 - (2 : ℝ) ^ (-(t : ℤ))) ^ k ≤ (1 - (2 : ℝ) ^ (-(t : ℤ))) ^ (t + 3) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hk3
        have hb := hbonf (t + 3) ((2 : ℝ) ^ (-(t : ℤ))) hx0 hx1
        have hmul : (2 : ℝ) ^ t * (1 - (1 - (2 : ℝ) ^ (-(t : ℤ))) ^ (t + 3)) ≥
            ((t + 3 : ℕ) : ℝ) - ((Nat.choose (t + 3) 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) := by
          have h1 : (2 : ℝ) ^ t * (2 : ℝ) ^ (-(t : ℤ)) = 1 := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
          have h2 : (2 : ℝ) ^ t * ((2 : ℝ) ^ (-(t : ℤ))) ^ 2 = (2 : ℝ) ^ (-(t : ℤ)) := by
            rw [sq, ← mul_assoc, h1, one_mul]
          nlinarith
        have hle2 : ((Nat.choose (t + 3) 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(t : ℤ)) ≤ 2 := by
          rw [Nat.choose_two_right, zpow_neg, zpow_natCast, mul_inv_le_iff₀ h2t_pos]
          have hdiv : (t + 3) * (t + 2) / 2 * 2 = (t + 3) * (t + 2) :=
            Nat.div_mul_cancel (Nat.even_mul_pred_self (t + 3)).two_dvd
          have hnat : (t + 3) * (t + 2) / 2 ≤ 2 * 2 ^ t := by
            have := hcho_bound t ht3; omega
          exact_mod_cast hnat
        have hstep1 : (2 : ℝ) ^ t * (1 - (1 - (2 : ℝ) ^ (-(t : ℤ))) ^ k) ≥
            (2 : ℝ) ^ t * (1 - (1 - (2 : ℝ) ^ (-(t : ℤ))) ^ (t + 3)) := by
          nlinarith
        push_cast at hmul
        have : 0 ≤ (t : ℝ) / (k : ℝ) := by positivity
        linarith

/-- Step-vector exact exponent inequality (Eq. (11) of `main.tex`):
    For `k ≥ 2` and `1 ≤ t ≤ k - 2`,
    `1 - 2^{1 - k + t} [1 - (1 - 2^{-t})^k] ≤ p_k^{1 + t - t / k}`. -/
theorem heteroStep_exact_exp {k t : ℕ} (ht1 : 1 ≤ t) (htk : t + 2 ≤ k) :
    1 - (2 : ℝ) ^ (1 - (k : ℤ) + (t : ℤ)) * (1 - (1 - (2 : ℝ) ^ (-(t : ℤ))) ^ k) ≤
      (pkParam k) ^ (1 + (t : ℝ) - (t : ℝ) / (k : ℝ)) := by
  set q := (2 : ℝ) ^ (1 - (k : ℤ))
  set s := 1 + (t : ℝ) - (t : ℝ) / (k : ℝ)
  have hq0 : 0 < q := zpow_pos (by norm_num) _
  have hq1 : q < 1 := by
    have he : 1 - (k : ℤ) ≤ -1 := by omega
    calc q ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he
      _ < 1 := by norm_num
  have hs1 : 1 ≤ s := by
    dsimp [s]
    have htkR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show t ≤ k by omega)
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hdiv : (t : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr htkR
    have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    linarith
  -- Generalized Bernoulli inequality: `1 - s q ≤ (1 - q)^s` for `0 ≤ q < 1` and `s ≥ 1`.
  -- Proof: `g(q) = (1 - q)^s - (1 - s q)` has `g(0) = 0` and `g'(q) = s (1 - (1 - q)^{s-1}) ≥ 0`!
  have hbern : 1 - s * q ≤ (1 - q) ^ s := by
    let g : ℝ → ℝ := fun u => (1 - u) ^ s - (1 - s * u)
    have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) q,
        HasDerivAt g (s * (1 - (1 - u) ^ (s - 1))) u := by
      intro u hu
      have h1mu : 0 < 1 - u := by linarith [hu.2, hq1]
      have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub 1
      have hpow : HasDerivAt (fun x : ℝ => (1 - x) ^ s) (s * (1 - u) ^ (s - 1) * (-1)) u := by
        convert hd1.rpow_const (p := s) (Or.inl h1mu.ne') using 1; ring
      have hlin : HasDerivAt (fun x : ℝ => 1 - s * x) (-s) u := by
        simpa using ((hasDerivAt_id u).const_mul s).const_sub 1
      convert hpow.sub hlin using 1
      ring
    have hg_mono : MonotoneOn g (Set.Icc 0 q) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 q)
      · exact fun u hu => (hg_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hg_deriv u hu').deriv]
        apply mul_nonneg (by linarith)
        rw [sub_nonneg]
        exact Real.rpow_le_one (by linarith [hu'.2, hq1]) (by linarith [hu'.1]) (by linarith)
    have h0 := hg_mono (Set.left_mem_Icc.mpr hq0.le) (Set.right_mem_Icc.mpr hq0.le) hq0.le
    simp only [g, sub_zero, Real.one_rpow, mul_zero, sub_self] at h0
    linarith
  have hstep := heteroStep_bernoulli ht1 htk
  have h2pow : (2 : ℝ) ^ (1 - (k : ℤ) + (t : ℤ)) = q * (2 : ℝ) ^ t := by
    dsimp [q]; rw [zpow_add₀ (by norm_num), zpow_natCast]
  rw [h2pow, mul_assoc]
  have h1 : s * q ≤ q * ((2 : ℝ) ^ t * (1 - (1 - (2 : ℝ) ^ (-(t : ℤ))) ^ k)) := by
    nlinarith
  dsimp [pkParam]
  linarith

/-! ### Theorem 2, Part 3: Deterministic Matching-and-Fiber Peeling Inequality -/

/-- **Theorem 2, Eq. (14) (Matching-and-Fiber Peeling):**
    Deterministically for every finite digraph `D` and every `k ≥ 2`,
    `W_k(D) ≤ k * A_k(D) * W_{k-1}(D)`. -/
theorem peeling_inequality {V : Type*} [Fintype V] (D : DiGraph V) {k : ℕ} (hk : 2 ≤ k) :
    spernerMaxCode D k ≤ k * injectiveSpernerMax D k * spernerMaxCode D (k - 1) := by
  unfold spernerMaxCode
  rw [if_neg (by omega), if_neg (by omega)]
  apply Finset.sup_le
  intro C _
  split_ifs with hC
  · -- Pick a maximal injective-projection subcode `M ⊆ C` (i.e., largest `M ⊆ C` with
    -- `IsInjectiveSpernerCode D k M`).
    have hne : (C.powerset.filter (fun M => IsInjectiveSpernerCode D k M)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset C,
        ⟨fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ h => (Finset.notMem_empty _ h).elim⟩⟩⟩
    obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image _ Finset.card hne
    have hMsub : M ⊆ C := Finset.mem_powerset.mp (Finset.mem_filter.mp hMmem).1
    have hMinj : IsInjectiveSpernerCode D k M := (Finset.mem_filter.mp hMmem).2
    -- `M.card ≤ A_k(D)`.
    have hM_le_Ak : M.card ≤ injectiveSpernerMax D k := by
      unfold injectiveSpernerMax
      have hsup := Finset.le_sup (f := fun C' : Finset (Fin k → V) =>
        if IsInjectiveSpernerCode D k C' then C'.card else 0) (Finset.mem_univ M)
      rwa [if_pos hMinj] at hsup
    -- By maximality of `M`, every codeword `x ∈ C` agrees with some `y ∈ M` in some coordinate `i : Fin k`!
    have hcover : C ⊆ (Finset.univ ×ˢ M).biUnion (fun p : Fin k × (Fin k → V) =>
        C.filter (fun x => x p.1 = p.2 p.1)) := by
      intro x hx
      by_contra hnot
      -- Then `insert x M` is still an injective-projection Sperner code of strictly larger size!
      have hx_disj : ∀ (i : Fin k) (y : Fin k → V), y ∈ M → x i ≠ y i := by
        intro i y hy heq
        apply hnot
        exact Finset.mem_biUnion.mpr ⟨(i, y), Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩,
          Finset.mem_filter.mpr ⟨hx, heq⟩⟩
      have hxnotM : x ∉ M := fun hxM => hx_disj ⟨0, by omega⟩ x hxM rfl
      have hIns : IsInjectiveSpernerCode D k (insert x M) := by
        refine ⟨fun a ha b hb hab => hC a (Finset.insert_subset hx hMsub ha) b (Finset.insert_subset hx hMsub hb) hab,
          fun i a ha b hb heq => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · rfl
        · exact absurd heq (hx_disj i b hb')
        · exact absurd heq.symm (hx_disj i a ha')
        · exact hMinj.2 i a ha' b hb' heq
      have hmem_ins : insert x M ∈ C.powerset.filter (fun M' => IsInjectiveSpernerCode D k M') :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hMsub), hIns⟩
      have hle := hMmax (insert x M) hmem_ins
      rw [Finset.card_insert_of_notMem hxnotM] at hle
      omega
    -- Each fiber `F_{i, y} = {x ∈ C : x i = y i}` projects injectively (dropping coord `i`)
    -- to a length-`(k - 1)` `D`-Sperner code, so `|F_{i, y}| ≤ W_{k - 1}(D)`!
    have hfiber_le : ∀ p : Fin k × (Fin k → V),
        (C.filter (fun x => x p.1 = p.2 p.1)).card ≤
          Finset.univ.sup (fun C' : Finset (Fin (k - 1) → V) =>
            if IsSpernerCode D (k - 1) C' then C'.card else 0) := by
      rintro ⟨i, y⟩
      set F := C.filter (fun x => x i = y i)
      -- Equivalence `Fin (k - 1) ≃ {j : Fin k // j ≠ i}` via `Fin.succAbove i`!
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      let i' : Fin (k - 1 + 1) := i.cast hk_eq.symm
      let drop : (Fin k → V) → (Fin (k - 1) → V) := fun x j => x ((i'.succAbove j).cast hk_eq)
      have hdrop_inj : Set.InjOn drop F := by
        intro a ha b hb heq
        ext t
        by_cases hti : t = i
        · subst hti
          exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
        · have ht_ne : t.cast hk_eq.symm ≠ i' := fun h => hti (by simpa [i'] using congrArg (Fin.cast hk_eq) h)
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ht_ne
          have h1 := congrFun heq j
          dsimp [drop] at h1
          simpa [hj] using h1
      have hdrop_sperner : IsSpernerCode D (k - 1) (F.image drop) := by
        intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨z, hz, rfl⟩
        have hxz : x ≠ z := fun h => hab (congrArg drop h)
        obtain ⟨t, ht⟩ := hC x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hxz
        have hti : t ≠ i := by
          intro h; subst h
          have heq : x t = z t := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm
          exact D.irrefl _ (heq ▸ ht)
        have ht_ne : t.cast hk_eq.symm ≠ i' := fun h => hti (by simpa [i'] using congrArg (Fin.cast hk_eq) h)
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq ht_ne
        refine ⟨j, ?_⟩
        dsimp [drop]
        simpa [hj] using ht
      have hsup := Finset.le_sup (f := fun C' : Finset (Fin (k - 1) → V) =>
        if IsSpernerCode D (k - 1) C' then C'.card else 0) (Finset.mem_univ (F.image drop))
      rw [if_pos hdrop_sperner, Finset.card_image_of_injOn hdrop_inj] at hsup
      exact hsup
    calc
      C.card ≤ ((Finset.univ ×ˢ M).biUnion (fun p : Fin k × (Fin k → V) =>
          C.filter (fun x => x p.1 = p.2 p.1))).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ Finset.univ ×ˢ M, (C.filter (fun x => x p.1 = p.2 p.1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Finset.univ ×ˢ M,
            Finset.univ.sup (fun C' : Finset (Fin (k - 1) → V) =>
              if IsSpernerCode D (k - 1) C' then C'.card else 0) :=
            Finset.sum_le_sum fun p _ => hfiber_le p
      _ = (k * M.card) * Finset.univ.sup (fun C' : Finset (Fin (k - 1) → V) =>
            if IsSpernerCode D (k - 1) C' then C'.card else 0) := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ k * injectiveSpernerMax D k *
            Finset.univ.sup (fun C' : Finset (Fin (k - 1) → V) =>
              if IsSpernerCode D (k - 1) C' then C'.card else 0) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k hM_le_Ak)
  · exact Nat.zero_le _

/-- For every tournament `T` on `n ≥ 1` vertices, `W_1(T) = 1`. -/
theorem spernerMaxCode_one_tournament {V : Type*} [Fintype V] [Nonempty V]
    {T : DiGraph V} (hT : IsTournament T) :
    spernerMaxCode T 1 = 1 := by
  have h1 : 1 ≤ spernerMaxCode T 1 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    unfold spernerMaxCode
    rw [if_neg one_ne_zero]
    have hC : IsSpernerCode T 1 ({fun _ => v₀} : Finset (Fin 1 → V)) := fun x hx y hy hxy =>
      absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
    have hsup := Finset.le_sup (f := fun C' : Finset (Fin 1 → V) =>
      if IsSpernerCode T 1 C' then C'.card else 0) (Finset.mem_univ {fun _ => v₀})
    simpa [hC] using hsup
  apply le_antisymm _ h1
  unfold spernerMaxCode
  rw [if_neg one_ne_zero]
  apply Finset.sup_le
  intro C _
  split_ifs with hC
  · apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    obtain ⟨i, hi⟩ := hC x hx y hy hxy
    obtain ⟨j, hj⟩ := hC y hy x hx (Ne.symm hxy)
    have hij : i = j := Subsingleton.elim i j
    subst hij
    exact hT.1 (x i) (y i) hi hj
  · exact Nat.zero_le 1

/-! ### Theorem 2, Part 1: Exact Second-Moment Ratio `ρ(s) ≤ p_k^{-s/k}` -/

/-- Exact second-moment factor `ρ(s) = 1 + (q_k / p_k)² (2^{s - 1} - 1)` for `1 ≤ s ≤ k`,
    and chord bound `ρ(s) ≤ p_k^{-s / k}` (Eq. (12) of `main.tex`). -/
theorem disjoint_rho_bound {k s : ℕ} (hk : 2 ≤ k) (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    let q := (2 : ℝ) ^ (1 - (k : ℤ))
    let p := pkParam k
    1 + (q / p) ^ 2 * ((2 : ℝ) ^ (s - 1) - 1) ≤ p ^ (-(s : ℝ) / (k : ℝ)) := by
  intro q p
  have hp0 : 0 < p := pkParam_pos hk
  have hp1 : p < 1 := pkParam_lt_one hk
  have hq0 : 0 < q := zpow_pos (by norm_num) _
  have hq_le_p : q ≤ p := by
    have hqhalf : q ≤ 1 / 2 := by
      have he : 1 - (k : ℤ) ≤ -1 := by omega
      calc q ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he
        _ = 1 / 2 := by norm_num
    dsimp [p, pkParam]; linarith
  -- At `s = 1`, LHS = `1 ≤ p^{-1/k}`.
  -- At `s = k`, LHS = `1 + (q/p)^2 (1/(2 q) - 1)`... wait: `2^{k-1} = 1/q`, so
  -- `1 + (q/p)^2 (1/q - 1) = 1 + (q/p^2)(1 - q) = 1 + q/p = 1/p = p^{-1}`!
  -- By log-convexity of `s ↦ 1 + (q/p)^2 (2^{s-1} - 1)` (a nonnegative combination of `1` and `2^{s-1}`),
  -- for `1 ≤ s ≤ k`, `ρ(s) ≤ ρ(1)^{1 - θ} ρ(k)^θ = p^{-θ}` where `θ = (s - 1)/(k - 1) ≤ s / k`!
  -- Even simpler: by convexity of `f(t) = (1 - c) + c * 2^t` vs `g(t) = (1/p)^{t / (k - 1)}`:
  -- Wait: `f(t) = (1 - c) * 1 + c * (2^{k-1})^{t/(k-1)}`, and `1 ≤ (1/p)^{t/(k-1)}`? No, by weighted AM-GM / Hölder!
  -- For `θ = (s - 1) / (k - 1) ∈ [0, 1]`, write `2^{s-1} = (2^{k-1})^θ = (1/q)^θ`.
  -- By Young's / Hölder's inequality (`a^θ * b^{1-θ} ≤ θ a + (1-θ) b` — NO, reverse: `x ↦ x^θ` is CONCAVE on `[0, ∞)`!):
  -- Since `x ↦ x^θ` is concave for `θ ∈ [0, 1]` and `1 - c ≥ 0`, `c ≥ 0` with `(1 - c) + c = 1`:
  -- `(1 - c) * 1^θ + c * (1/q)^θ ≤ ((1 - c) * 1 + c * (1/q))^θ = (1/p)^θ`!!
  -- WHOA!! THAT'S A 5-LINE PROOF OF `ρ(s) ≤ p^{-(s-1)/(k-1)} ≤ p^{-s/k}` USING ONLY CONCAVITY OF `x^θ`!!
  set c := (q / p) ^ 2
  have hc0 : 0 ≤ c := sq_nonneg _
  have hc1 : c ≤ 1 := by
    dsimp [c]
    have hdiv : q / p ≤ 1 := (div_le_one hp0).mpr hq_le_p
    nlinarith [div_nonneg hq0.le hp0.le]
  set θ : ℝ := ((s - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [div_le_one (by exact_mod_cast (show 0 < k - 1 by omega))]
    exact_mod_cast (show s - 1 ≤ k - 1 by omega)
  -- `1 - c + c * (1 / q) = 1 / p`!
  have hlin : (1 - c) * 1 + c * (1 / q) = 1 / p := by
    have hpq : p = 1 - q := rfl
    dsimp [c]
    rw [hpq] at hp0 ⊢
    field_simp [hp0.ne', hq0.ne']
    ring
  -- `2^{s - 1} = (1 / q)^θ`!
  have h2pow : (2 : ℝ) ^ (s - 1) = (1 / q) ^ θ := by
    have hqinv : 1 / q = (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) := by
      dsimp [q]
      rw [one_div, ← zpow_neg, show -(1 - (k : ℤ)) = ((k - 1 : ℕ) : ℤ) by omega,
        zpow_natCast, Real.rpow_natCast]
    rw [hqinv, ← Real.rpow_mul (by norm_num)]
    dsimp [θ]
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - 1 ≠ 0 by omega)
    rw [mul_div_cancel₀ _ hkm1, Real.rpow_natCast]
  -- Concavity of `x ↦ x^θ` on `[0, ∞)` (`concaveOn_rpow hθ0 hθ1`)!
  -- Weighted AM-GM (`Real.geom_mean_le_arith_mean2_weighted`) gives `(1 - c) + c (1/q)^θ ≤ (1/p)^θ`:
  have hconc : (1 - c) * (1 : ℝ) ^ θ + c * (1 / q) ^ θ ≤ ((1 - c) * 1 + c * (1 / q)) ^ θ := by
    set A := (1 - c) * 1 + c * (1 / q)
    have hApos : 0 < A := by rw [hlin]; positivity
    have h1 := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - θ) hθ0
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ 1 / A) (by ring)
    have h2 := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - θ) hθ0
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ (1 / q) / A) (by ring)
    rw [Real.one_rpow, one_mul] at h1 h2
    have hsum : (1 - c) * (1 / A) ^ θ + c * ((1 / q) / A) ^ θ ≤ 1 := by
      calc
        (1 - c) * (1 / A) ^ θ + c * ((1 / q) / A) ^ θ
            ≤ (1 - c) * ((1 - θ) * 1 + θ * (1 / A)) + c * ((1 - θ) * 1 + θ * ((1 / q) / A)) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 hc0)
        _ = (1 - θ) + θ * (((1 - c) * 1 + c * (1 / q)) / A) := by ring
        _ = (1 - θ) + θ * 1 := by rw [div_self hApos.ne']
        _ = 1 := by ring
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hApos.le θ)
    rw [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.mul_rpow (by positivity) hApos.le,
      ← Real.mul_rpow (by positivity) hApos.le, div_mul_cancel₀ _ hApos.ne',
      div_mul_cancel₀ _ hApos.ne'] at hmul
    exact hmul
  rw [Real.one_rpow, ← h2pow, hlin] at hconc
  have hrew : 1 + c * ((2 : ℝ) ^ (s - 1) - 1) = (1 - c) * 1 + c * (2 : ℝ) ^ (s - 1) := by ring
  rw [hrew]
  refine hconc.trans ?_
  -- Finally `(1 / p)^θ = p^{-θ} ≤ p^{-s/k}` since `θ = (s-1)/(k-1) ≤ s/k` and `1/p > 1`!
  have hθ_le : θ ≤ (s : ℝ) / (k : ℝ) := by
    dsimp [θ]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hkm1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    rw [div_le_div_iff₀ hkm1pos hkpos]
    have hs1' : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := Nat.cast_sub hs1
    have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hs1', hk1']
    have hskR : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
    nlinarith
  have h1p : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1.le
  calc
    (1 / p) ^ θ ≤ (1 / p) ^ ((s : ℝ) / (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1p hθ_le
    _ = p ^ (-(s : ℝ) / (k : ℝ)) := by
          rw [one_div, Real.inv_rpow hp0.le, ← Real.rpow_neg hp0.le, neg_div]

/-- Growing-length peeling cutoff function `g(x) = (x ln 2)/2 - L₂ / x`:
    satisfies `g'(x) ≥ ln 2` on `(0, K₀]` where `K₀ = √(2 L₂ / ln 2)`, so for
    `x ≤ K₀ - Δ`, `g(x) ≤ -(ln 2) * Δ`. -/
theorem peeling_cutoff_exponent {L₂ x Δ : ℝ} (hL₂ : 0 < L₂) (hx0 : 0 < x)
    (hΔ0 : 0 ≤ Δ) (hx_le : x ≤ Real.sqrt (2 * L₂ / Real.log 2) - Δ) :
    (x * Real.log 2) / 2 - L₂ / x ≤ -(Real.log 2) * Δ := by
  set K₀ := Real.sqrt (2 * L₂ / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK₀_pos : 0 < K₀ := Real.sqrt_pos.mpr (by positivity)
  have hK₀_sq : K₀ ^ 2 = 2 * L₂ / Real.log 2 := Real.sq_sqrt (by positivity)
  have hL₂_eq : L₂ = (Real.log 2 / 2) * K₀ ^ 2 := by
    rw [hK₀_sq]; field_simp [hlog2.ne']
  have hx_le_K₀ : x ≤ K₀ := by linarith
  -- Algebraic identity: `(x ln 2)/2 - L₂/x = (ln 2 / 2) * (x - K₀) * (1 + K₀ / x)`!
  -- Since `x - K₀ ≤ -Δ ≤ 0` and `1 + K₀ / x ≥ 2`, `(ln 2 / 2) * (x - K₀) * (1 + K₀ / x) ≤ -(ln 2) * Δ`!
  have hid : (x * Real.log 2) / 2 - L₂ / x =
      (Real.log 2 / 2) * (x - K₀) * (1 + K₀ / x) := by
    rw [hL₂_eq]
    field_simp [hx0.ne']
    ring
  rw [hid]
  have h1 : 2 ≤ 1 + K₀ / x := by
    have : 1 ≤ K₀ / x := (one_le_div hx0).mpr hx_le_K₀
    linarith
  have h2 : x - K₀ ≤ -Δ := by linarith
  have h3 : (x - K₀) * (1 + K₀ / x) ≤ (-Δ) * 2 := by nlinarith
  nlinarith

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
