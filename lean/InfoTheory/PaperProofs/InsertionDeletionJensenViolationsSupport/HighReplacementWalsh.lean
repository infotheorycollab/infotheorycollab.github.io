import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.HighReplacementWalshBridge
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.DeletionThinning

/-!
# Theorem 4(1) (Rare-Signal Walsh Limit) and Theorem 4(2) Converse

Proves:
1. `walshLimitVal A`: `(1 / (4 ln 2)) * E_{K ~ Pois(A)}[K^2 (1 + 1/(2K - 1)) 1_{K ≥ 1}]`.
2. `thm4_walsh_limit` (**Theorem 4(1)**): If `u_n ∈ (0, 1)` satisfies `n * u_n → A > 0`, then
   `n * idsMaxMI 0 (1 - u_n) n → walshLimitVal A`, attained by the uniform two-constant-word prior `{0^n, 1^n}`.
3. `thm4_high_repl_upper` (**Theorem 4(2) Converse**): Uniformly over `ρ ∈ (0, 1]`,
   `limsup_{u ↓ 0} sup_{0 < ρ ≤ 1} radialCap ρ u / (ρ u^2) ≤ 1 / (4 ln 2)`.
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ### 1. Limiting Value, Summability, and Poisson Moment Bound -/

/-- Limiting value in Theorem 4(1):
`(1 / (4 ln 2)) * ∑_{k ≥ 1} Pois(A)(k) * k^2 * (1 + 1 / (2k - 1))`. -/
noncomputable def walshLimitVal (A : ℝ) : ℝ :=
  (1 / (4 * Real.log 2)) *
    ∑' k : ℕ, if 1 ≤ k then poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ))) else 0

/-- Any polynomial-times-exponential-over-factorial series `∑_k C^k * k^3 / k!` is summable. -/
lemma summable_pow_mul_cube_div_fact (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun k : ℕ => C ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ)) := by
  have hbound : ∀ k : ℕ, (k : ℝ) ^ 3 ≤ 6 * (2 : ℝ) ^ k := by
    intro k
    have hnat : k ^ 3 ≤ 6 * 2 ^ k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
          rcases lt_or_ge k 10 with hk | hk
          · interval_cases k <;> norm_num
          · have h1 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
              have : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by nlinarith
              linarith
            have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
    exact_mod_cast hnat
  have hdom : Summable (fun k : ℕ => 6 * ((2 * C) ^ k / (Nat.factorial k : ℝ))) :=
    (Real.summable_pow_div_factorial (2 * C)).mul_left 6
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
  calc C ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ)
      ≤ C ^ k * (6 * (2 : ℝ) ^ k) / (Nat.factorial k : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound k) (pow_nonneg hC k))
          (Nat.cast_nonneg _)
    _ = 6 * ((2 * C) ^ k / (Nat.factorial k : ℝ)) := by rw [mul_pow]; ring

lemma summable_walshLimit_term (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun k : ℕ => if 1 ≤ k then poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ))) else 0) := by
  have hdom := (summable_pow_mul_cube_div_fact A hA).mul_left (2 * Real.exp (-A))
  refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> [unfold poisPMF; skip] <;> positivity) (fun k => ?_) hdom
  split_ifs with hk
  · unfold poisPMF
    have hinv : 1 / ((2 * k - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < 2 * k - 1 by omega))]
      exact_mod_cast (show 1 ≤ 2 * k - 1 by omega)
    have hk23 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [sq_nonneg (k : ℝ)]
    have hfac : (k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) ^ 3 := by nlinarith
    calc Real.exp (-A) * A ^ k / (Nat.factorial k : ℝ) * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)))
        ≤ Real.exp (-A) * A ^ k / (Nat.factorial k : ℝ) * (2 * (k : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = 2 * Real.exp (-A) * (A ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ)) := by ring
  · positivity

/-- Poisson first and second moment identities, yielding `walshLimitVal A ≤ A^2 / (4 ln 2) * (1 + 2 / A)`. -/
lemma walshLimitVal_le {A : ℝ} (hA : 0 < A) :
    walshLimitVal A ≤ A ^ 2 / (4 * Real.log 2) * (1 + 2 / A) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs0 : Summable (fun k : ℕ => poisPMF A k) := by
    have h1 := (Real.summable_pow_div_factorial A).mul_left (Real.exp (-A))
    refine h1.congr fun k => by unfold poisPMF; ring
  have hs1 : Summable (fun k : ℕ => poisPMF A k * (k : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => by unfold poisPMF; positivity) (fun k => ?_)
      ((summable_pow_mul_cube_div_fact A (le_of_lt hA)).mul_left (Real.exp (-A)))
    unfold poisPMF
    have hk13 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      cases k with
      | zero => simp
      | succ k' =>
          have h1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
          nlinarith [sq_nonneg ((k' + 1 : ℕ) : ℝ)]
    calc Real.exp (-A) * A ^ k / (Nat.factorial k : ℝ) * (k : ℝ)
        ≤ Real.exp (-A) * A ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hk13 (by positivity)
      _ = Real.exp (-A) * (A ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ)) := by ring
  have hs2 : Summable (fun k : ℕ => poisPMF A k * (k : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by unfold poisPMF; positivity) (fun k => ?_)
      ((summable_pow_mul_cube_div_fact A (le_of_lt hA)).mul_left (Real.exp (-A)))
    unfold poisPMF
    have hk23 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
      cases k with
      | zero => simp
      | succ k' =>
          have h1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k'
          nlinarith [sq_nonneg ((k' + 1 : ℕ) : ℝ)]
    calc Real.exp (-A) * A ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ 2
        ≤ Real.exp (-A) * A ^ k / (Nat.factorial k : ℝ) * (k : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hk23 (by positivity)
      _ = Real.exp (-A) * (A ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ)) := by ring
  have hsum0 : ∑' k : ℕ, poisPMF A k = 1 := by
    have hrew : (fun k : ℕ => poisPMF A k) = fun k => Real.exp (-A) * (A ^ k / (Nat.factorial k : ℝ)) := by
      ext k; unfold poisPMF; ring
    have hexpA : ∑' k : ℕ, A ^ k / (Nat.factorial k : ℝ) = Real.exp A := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hrew, tsum_mul_left, hexpA, ← Real.exp_add]
    simp
  have hsum1 : ∑' k : ℕ, poisPMF A k * (k : ℝ) = A := by
    rw [hs1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    have hshift : ∀ k : ℕ, poisPMF A (k + 1) * ((k + 1 : ℕ) : ℝ) = A * poisPMF A k := by
      intro k; unfold poisPMF
      rw [pow_succ, Nat.factorial_succ]; push_cast
      have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hfn : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      field_simp
    simp_rw [hshift, tsum_mul_left, hsum0, mul_one]
  have hsum2 : ∑' k : ℕ, poisPMF A k * (k : ℝ) ^ 2 = A ^ 2 + A := by
    rw [hs2.tsum_eq_zero_add]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    have hshift : ∀ k : ℕ, poisPMF A (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 =
        A * (poisPMF A k * (k : ℝ) + poisPMF A k) := by
      intro k; unfold poisPMF
      rw [pow_succ, Nat.factorial_succ]; push_cast
      have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hfn : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      field_simp
    simp_rw [hshift, tsum_mul_left]
    rw [hs1.tsum_add hs0, hsum1, hsum0]; ring
  have hpt : ∀ k : ℕ,
      (if 1 ≤ k then poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ))) else 0) ≤
      poisPMF A k * (k : ℝ) ^ 2 + poisPMF A k * (k : ℝ) := by
    intro k
    split_ifs with hk
    · have hpos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * k - 1 by omega)
      have hle : (k : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 2 * k - 1 by omega)
      have hdiv : (k : ℝ) ^ 2 * (1 / ((2 * k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) := by
        rw [mul_one_div, div_le_iff₀ hpos]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hpmf_nn : 0 ≤ poisPMF A k := by unfold poisPMF; positivity
      have h1 : (k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) ^ 2 + (k : ℝ) := by linarith
      nlinarith
    · unfold poisPMF; positivity
  have htsum_le := (summable_walshLimit_term A (le_of_lt hA)).tsum_le_tsum hpt (hs2.add hs1)
  have hrhs_eq : ∑' k : ℕ, (poisPMF A k * (k : ℝ) ^ 2 + poisPMF A k * (k : ℝ)) = A ^ 2 + 2 * A := by
    rw [hs2.tsum_add hs1, hsum2, hsum1]; ring
  unfold walshLimitVal
  calc (1 / (4 * Real.log 2)) * ∑' k : ℕ, (if 1 ≤ k then poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ))) else 0)
      ≤ (1 / (4 * Real.log 2)) * (A ^ 2 + 2 * A) := by
        rw [← hrhs_eq]; exact mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = A ^ 2 / (4 * Real.log 2) * (1 + 2 / A) := by
        have hAne : A ≠ 0 := ne_of_gt hA
        field_simp

/-! ### 2. Binomial-to-Poisson Convergence -/

/-- For every fixed `k : ℕ`, if `u_n ∈ (0, 1)` and `n * u_n → A`, then `binomPMF n (u_n) k → poisPMF A k`. -/
lemma binomPMF_tendsto_poisPMF {u : ℕ → ℝ} {A : ℝ}
    (hu : ∀ n, 0 < u n ∧ u n < 1)
    (hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) * u n) Filter.atTop (nhds A)) (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => binomPMF n (u n) k) Filter.atTop (nhds (poisPMF A k)) := by
  -- Write `binomPMF n (u n) k = (n.descFactorial k / n^k) * ((n * u n)^k / k!) * (1 - u n)^(n - k)`!
  -- 1. `n.descFactorial k / n^k → 1`
  have hdesc : Filter.Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ) ^ k) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (Nat.ceil ((k : ℝ) ^ 2 / ε) + 1), fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : Nat.ceil ((k : ℝ) ^ 2 / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [Real.dist_eq]
    have herr : |(n.descFactorial k : ℝ) / (n : ℝ) ^ k - 1| ≤ (k : ℝ) ^ 2 / (n : ℝ) := by
      have hrew : (n.descFactorial k : ℝ) / (n : ℝ) ^ k - 1 =
          ((n.descFactorial k : ℝ) - (n : ℝ) ^ k) / (n : ℝ) ^ k := by
        have hne : (n : ℝ) ^ k ≠ 0 := ne_of_gt (pow_pos hn_pos k)
        field_simp
      rw [hrew, abs_div, abs_of_pos (pow_pos hn_pos k)]
      cases k with
      | zero => simp
      | succ k' =>
          have h1 := descFactorial_sub_pow_abs_le n (k' + 1)
          simp only [Nat.add_sub_cancel] at h1
          rw [div_le_div_iff₀ (pow_pos hn_pos _) hn_pos, pow_succ]
          calc |(n.descFactorial (k' + 1) : ℝ) - (n : ℝ) ^ (k' + 1)| * (n : ℝ)
              ≤ (((k' + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ k') * (n : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
            _ = ((k' + 1 : ℕ) : ℝ) ^ 2 * ((n : ℝ) ^ k' * (n : ℝ)) := by ring
    refine lt_of_le_of_lt herr ?_
    rw [div_lt_iff₀ hn_pos]
    have hlt : (k : ℝ) ^ 2 / ε < (n : ℝ) := by
      have : (Nat.ceil ((k : ℝ) ^ 2 / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith [Nat.le_ceil ((k : ℝ) ^ 2 / ε)]
    rw [div_lt_iff₀ hε] at hlt
    linarith
  -- 2. `(n * u n)^k / k! → A^k / k!`
  have hpow : Filter.Tendsto (fun n : ℕ => ((n : ℝ) * u n) ^ k / (Nat.factorial k : ℝ))
      Filter.atTop (nhds (A ^ k / (Nat.factorial k : ℝ))) :=
    (hlim.pow k).div_const (Nat.factorial k : ℝ)
  -- 3. `(1 - u n)^(n - k) → exp (-A)`:
  -- Since `u n → 0` and `(n - k) * log (1 - u n) → -A`!
  have hu0_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hprod := hlim.mul hinv
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have hlog_lim : Filter.Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) * Real.log (1 - u n))
      Filter.atTop (nhds (-A)) := by
    have hlog_err2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
      intro t ht0 ht12
      have h1 : Real.log (1 - t) ≤ -t := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - t); linarith
      have h2 : -t - 2 * t ^ 2 ≤ Real.log (1 - t) := by
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - t))
        rw [Real.log_inv] at this
        have hinv : (1 - t)⁻¹ - 1 = t / (1 - t) := by
          have hne : 1 - t ≠ 0 := by linarith
          field_simp; ring
        rw [hinv] at this
        have hle : t / (1 - t) ≤ t + 2 * t ^ 2 := by
          rw [div_le_iff₀ (by linarith : 0 < 1 - t)]; nlinarith
        linarith
      rw [abs_le]; constructor <;> linarith [sq_nonneg t]
    -- Show `((n - k : ℕ) : ℝ) * log(1 - u n) - (-(n * u n)) → 0`!
    have hdiff0 : Filter.Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) * Real.log (1 - u n) + (n : ℝ) * u n)
        Filter.atTop (nhds 0) := by
      have hbound_lim : Filter.Tendsto (fun n : ℕ => 2 * ((n : ℝ) * u n) * u n + (k : ℝ) * u n)
          Filter.atTop (nhds 0) := by
        have h1 := ((hlim.const_mul 2).mul hu0_lim).add (hu0_lim.const_mul (k : ℝ))
        simpa using h1
      refine squeeze_zero_norm' ?_ hbound_lim
      rw [Metric.tendsto_atTop] at hu0_lim
      obtain ⟨N1, hN1⟩ := hu0_lim (1 / 2) (by norm_num)
      filter_upwards [Filter.eventually_ge_atTop (max N1 k)] with n hn
      have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
      have hkn : k ≤ n := le_trans (le_max_right _ _) hn
      have hu_lt : u n < 1 / 2 := by
        have := hN1 n hn1; rw [Real.dist_eq, sub_zero, abs_of_pos (hu n).1] at this; exact this
      have herr := hlog_err2 (u n) (le_of_lt (hu n).1) (le_of_lt hu_lt)
      rw [Real.norm_eq_abs, Nat.cast_sub hkn]
      have hsplit : ((n : ℝ) - (k : ℝ)) * Real.log (1 - u n) + (n : ℝ) * u n =
          ((n : ℝ) - (k : ℝ)) * (Real.log (1 - u n) + u n) + (k : ℝ) * u n := by ring
      rw [hsplit]
      have hnk_nn : 0 ≤ (n : ℝ) - (k : ℝ) := by
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        linarith
      have hnk_le : (n : ℝ) - (k : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc |((n : ℝ) - (k : ℝ)) * (Real.log (1 - u n) + u n) + (k : ℝ) * u n|
          ≤ |((n : ℝ) - (k : ℝ)) * (Real.log (1 - u n) + u n)| + |(k : ℝ) * u n| := abs_add_le _ _
        _ = ((n : ℝ) - (k : ℝ)) * |Real.log (1 - u n) + u n| + (k : ℝ) * u n := by
            simp only [abs_mul, abs_of_nonneg hnk_nn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
              abs_of_pos (hu n).1]
        _ ≤ (n : ℝ) * (2 * (u n) ^ 2) + (k : ℝ) * u n := by
            have := mul_le_mul hnk_le herr (abs_nonneg _) (Nat.cast_nonneg n)
            linarith
        _ = 2 * ((n : ℝ) * u n) * u n + (k : ℝ) * u n := by ring
    have hsum := hdiff0.sub hlim
    rw [zero_sub] at hsum
    exact hsum.congr fun n => by ring
  have hexp_lim : Filter.Tendsto (fun n : ℕ => (1 - u n) ^ (n - k)) Filter.atTop (nhds (Real.exp (-A))) := by
    have h1 := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_def]
    have hpos : 0 < 1 - u n := by linarith [(hu n).2]
    have hlogp : ((n - k : ℕ) : ℝ) * Real.log (1 - u n) = Real.log ((1 - u n) ^ (n - k)) := by
      rw [Real.log_pow]
    rw [hlogp, Real.exp_log (pow_pos hpos (n - k))]
  -- Multiply the 3 limits!
  have hprod := (hdesc.mul hpow).mul hexp_lim
  have hlim_eq : 1 * (A ^ k / (Nat.factorial k : ℝ)) * Real.exp (-A) = poisPMF A k := by
    unfold poisPMF; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
  have hkn : k ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  unfold binomPMF
  have hch : (Nat.choose n k : ℝ) = (n.descFactorial k : ℝ) / (Nat.factorial k : ℝ) := by
    have hnat : Nat.factorial k * Nat.choose n k = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    have hcast : (Nat.factorial k : ℝ) * (Nat.choose n k : ℝ) = (n.descFactorial k : ℝ) := by exact_mod_cast hnat
    have hne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    field_simp; linarith
  rw [hch, mul_pow]
  have hne : (n : ℝ) ^ k ≠ 0 := ne_of_gt (pow_pos hn_pos k)
  field_simp

/-! ### 3. Theorem 4(1): Rare-Signal Walsh Limit -/

/-- **Theorem 4(1) (`thm:high-repl`, eq. (17)):**
If `u_n ∈ (0, 1)` satisfies `n * u_n → A > 0`, then:
1. `n * idsMaxMI 0 (1 - u_n) n → walshLimitVal A`, and
2. the uniform two-constant-word prior `{0^n, 1^n}` attains the exact same limit! -/
theorem thm4_walsh_limit {u : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hu : ∀ n, 0 < u n ∧ u n < 1)
    (hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) * u n) Filter.atTop (nhds A)) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * idsMaxMI 0 (1 - u n) n)
      Filter.atTop (nhds (walshLimitVal A)) ∧
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * (if h : 1 ≤ n then idsMI 0 (1 - u n) n (twoConstDist n h) else 0))
      Filter.atTop (nhds (walshLimitVal A)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- For any `ε > 0`, we show that eventually:
  --   `walshLimitVal A - ε < n * idsMI ... (twoConstDist n) ≤ n * idsMaxMI ... < walshLimitVal A + ε`!
  -- Because `idsMI ... (twoConstDist n) ≤ idsMaxMI ...`, both limits follow at once!
  have hboth : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      walshLimitVal A - ε < (n : ℝ) * (if h : 1 ≤ n then idsMI 0 (1 - u n) n (twoConstDist n h) else 0) ∧
      (n : ℝ) * idsMaxMI 0 (1 - u n) n < walshLimitVal A + ε := by
    intro ε hε
    -- Choose truncation `K ≥ 1` so that both the limiting tail and the uniform dominating tail
    -- `∑_{k ≥ K} ((A + 1)^k / k!) * (2^k k^3 / ln 2)` are `< ε / 4`!
    have hdom_summ : Summable (fun k : ℕ => (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2) :=
      (summable_pow_mul_cube_div_fact (2 * (A + 1)) (by positivity)).div_const (Real.log 2)
    have hlim_summ := summable_walshLimit_term A (le_of_lt hA)
    have htail_dom : Filter.Tendsto
        (fun K : ℕ => ∑' k : ℕ, if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0)
        Filter.atTop (nhds 0) := by
      have h2 := hdom_summ.hasSum.tendsto_sum_nat
      have h3 : Filter.Tendsto (fun K : ℕ =>
          (∑' k : ℕ, (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2) -
          ∑ k ∈ Finset.range K, (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2)
          Filter.atTop (nhds 0) := by
        have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2)).sub h2
        rwa [sub_self] at hsub
      refine h3.congr fun K => ?_
      have hsplit : ∑' k : ℕ, (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 =
          (∑ k ∈ Finset.range K, (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2) +
          ∑' k : ℕ, if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0 := by
        have hpart : ∀ k : ℕ, (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 =
            (if k < K then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) +
            (if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) := by
          intro k; by_cases hk : k < K
          · rw [if_pos hk, if_neg (not_le.mpr hk), add_zero]
          · rw [if_neg hk, if_pos (not_lt.mp hk), zero_add]
        have hs1 : Summable (fun k : ℕ => if k < K then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) :=
          summable_of_ne_finset_zero (s := Finset.range K) fun k hk => if_neg (by simpa [Finset.mem_range] using hk)
        have hs2 : Summable (fun k : ℕ => if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) :=
          Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => by split_ifs <;> [exact le_rfl; positivity]) hdom_summ
        calc ∑' k : ℕ, (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2
            = ∑' k : ℕ, ((if k < K then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) +
                (if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0)) := by
              congr 1; ext k; exact hpart k
          _ = (∑' k : ℕ, if k < K then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) +
              (∑' k : ℕ, if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) :=
              hs1.tsum_add hs2
          _ = (∑ k ∈ Finset.range K, (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2) +
              (∑' k : ℕ, if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) := by
              congr 1
              rw [tsum_eq_sum (s := Finset.range K) fun k hk => if_neg (by simpa [Finset.mem_range] using hk)]
              exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
      linarith
    -- Pick `K ≥ 1` such that:
    -- (a) dominating tail `≤ ε / 4`, and
    -- (b) limiting partial sum `(1 / (4 ln 2)) * ∑_{k ∈ range K} ...` is within `ε / 4` of `walshLimitVal A`!
    rw [Metric.tendsto_atTop] at htail_dom
    obtain ⟨K1, hK1⟩ := htail_dom (ε / 4) (by linarith)
    have hlim_part := hlim_summ.hasSum.tendsto_sum_nat.const_mul (1 / (4 * Real.log 2))
    rw [Metric.tendsto_atTop] at hlim_part
    obtain ⟨K2, hK2⟩ := hlim_part (ε / 4) (by linarith)
    let K : ℕ := max 1 (max K1 K2)
    have hK_tail : ∑' k : ℕ, (if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) < ε / 4 := by
      have h := hK1 K (le_trans (le_max_left _ _) (le_max_right _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => by split_ifs <;> positivity)] at h
      exact h
    have hK_lim : |(1 / (4 * Real.log 2)) * ∑ k ∈ Finset.range K,
        (if 1 ≤ k then poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ))) else 0) -
        walshLimitVal A| < ε / 4 := by
      have h := hK2 K (le_trans (le_max_right _ _) (le_max_right _ _))
      rw [Real.dist_eq] at h; exact h
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by dsimp only [K]; omega)
    -- For each `k ∈ Finset.Ico 1 K`, find `N_k` where the `k`-th term is within `ε / (4 * K)`!
    have h_each : ∀ k ∈ Finset.Ico 1 K, ∃ (N_k : ℕ) (_hNk : max k 2 ≤ N_k), ∀ (n : ℕ) (hn : N_k ≤ n),
        (∀ P_in : ProbDist (Fin n → Bool),
          binomPMF n (u n) k * ((n : ℝ) * condMI_k n k P_in) ≤
            (1 / (4 * Real.log 2)) * (poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)))) + ε / (4 * (K : ℝ))) ∧
        ((1 / (4 * Real.log 2)) * (poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)))) - ε / (4 * (K : ℝ)) ≤
          binomPMF n (u n) k * ((n : ℝ) * condMI_k n k (twoConstDist n (by omega)))) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      obtain ⟨C_k, hCk_pos, hbound_k⟩ := condMI_k_upper_and_twoConst k hk.1
      have hbin := binomPMF_tendsto_poisPMF hu hlim k
      have hpHit := mul_sum_pHit_sq_tendsto k hk.1
      have hprod := hbin.mul (hpHit.div_const (2 * Real.log 2))
      have hlim_eq : poisPMF A k * (((k : ℝ) ^ 2 / 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ))) / (2 * Real.log 2)) =
          (1 / (4 * Real.log 2)) * (poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)))) := by ring
      rw [hlim_eq] at hprod
      have herr_lim : Filter.Tendsto (fun n : ℕ => binomPMF n (u n) k * (C_k / Real.sqrt (n : ℝ))) Filter.atTop (nhds 0) := by
        have hsqrt0 : Filter.Tendsto (fun n : ℕ => C_k / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max b 0) ^ 2, fun n hn => by
              have hle : (Nat.ceil (max b 0) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
              have hsq : (Nat.ceil (max b 0) : ℝ) ≤ Real.sqrt (n : ℝ) := by
                rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
                exact Real.sqrt_le_sqrt hle
              exact le_trans (le_trans (le_max_left b 0) (Nat.le_ceil _)) hsq⟩
          exact tendsto_const_nhds.div_atTop h1
        simpa using hbin.mul hsqrt0
      rw [Metric.tendsto_atTop] at hprod herr_lim
      obtain ⟨N1, hN1⟩ := hprod (ε / (8 * (K : ℝ))) (by positivity)
      obtain ⟨N2, hN2⟩ := herr_lim (ε / (8 * (K : ℝ))) (by positivity)
      refine ⟨max (max k 2) (max N1 N2), le_max_left _ _, fun n hn => ?_⟩
      have hnk2 : max k 2 ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hb_nn : 0 ≤ binomPMF n (u n) k := binomPMF_nonneg (le_of_lt (hu n).1) (le_of_lt (hu n).2) k
      have hp1 := hN1 n hn1
      have hp2 := hN2 n hn2
      rw [Real.dist_eq] at hp1 hp2
      rw [sub_zero, abs_of_nonneg (mul_nonneg hb_nn (by positivity))] at hp2
      have hhalf : ε / (8 * (K : ℝ)) + ε / (8 * (K : ℝ)) = ε / (4 * (K : ℝ)) := by ring
      have ⟨hup, hlo⟩ := hbound_k n hnk2
      constructor
      · intro P_in
        have h1 := mul_le_mul_of_nonneg_left (hup P_in) hb_nn
        rw [mul_add] at h1
        have h2 := (abs_lt.mp hp1).2
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hlo hb_nn
        rw [mul_sub] at h1
        have h2 := (abs_lt.mp hp1).1
        linarith
    -- Take `N_fin` = max of `N_k` over `k ∈ Ico 1 K`, plus `N_nu` where `n * u n ≤ A + 1` and `n ≥ max K 2`!
    choose N_fn hN_fn using h_each
    let N_fin : ℕ := (Finset.Ico 1 K).sup (fun k => if hk : k ∈ Finset.Ico 1 K then N_fn k hk else 0)
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N_nu, hN_nu⟩ := hlim 1 (by norm_num)
    refine ⟨max (max K 2) (max N_fin N_nu), fun n hn => ?_⟩
    have hnK : K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_fin : N_fin ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_nu : N_nu ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn1 : 1 ≤ n := by omega
    have hnu_le : (n : ℝ) * u n ≤ A + 1 := by
      have := hN_nu n hn_nu; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    have hN_k_le : ∀ k (hk : k ∈ Finset.Ico 1 K), N_fn k hk ≤ n := fun k hk => by
      have h1 : (if hk' : k ∈ Finset.Ico 1 K then N_fn k hk' else 0) ≤ N_fin :=
        Finset.le_sup (f := fun k => if hk' : k ∈ Finset.Ico 1 K then N_fn k hk' else 0) hk
      rw [dif_pos hk] at h1
      exact le_trans h1 hn_fin
    -- Notice: `(1 / (4 ln 2)) * ∑_{k ∈ range K} ... = ∑_{k ∈ Ico 1 K} (1 / (4 ln 2)) * ...`
    have hpart_eq : (1 / (4 * Real.log 2)) * ∑ k ∈ Finset.range K,
        (if 1 ≤ k then poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ))) else 0) =
        ∑ k ∈ Finset.Ico 1 K, (1 / (4 * Real.log 2)) * (poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)))) := by
      rw [Finset.mul_sum]
      have hsplit : Finset.range K = insert 0 (Finset.Ico 1 K) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0not : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
      rw [hsplit, Finset.sum_insert h0not]
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_Ico.mp hk).1]
    -- Helper: split `n * idsMI 0 (1 - u n) n P_in` into `k ∈ Ico 1 K` and `k ∈ Ico K (n + 1)`!
    have hmi_split : ∀ P_in : ProbDist (Fin n → Bool),
        (n : ℝ) * idsMI 0 (1 - u n) n P_in =
        (∑ k ∈ Finset.Ico 1 K, binomPMF n (u n) k * ((n : ℝ) * condMI_k n k P_in)) +
        (∑ k ∈ Finset.Ico K (n + 1), binomPMF n (u n) k * ((n : ℝ) * condMI_k n k P_in)) := by
      intro P_in
      rw [idsMI_insOnly_eq_sum_condMI (le_of_lt (hu n).1) (le_of_lt (hu n).2) P_in, Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun k => (n : ℝ) * (binomPMF n (u n) k * condMI_k n k P_in)) (n + 1)]
      have hrew : ∀ k : ℕ, (n : ℝ) * (binomPMF n (u n) k * condMI_k n k P_in) =
          binomPMF n (u n) k * ((n : ℝ) * condMI_k n k P_in) := fun k => by ring
      simp_rw [hrew]
      have hsplit1 : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0not : (0 : ℕ) ∉ Finset.Ico 1 (n + 1) := by simp
      rw [hsplit1, Finset.sum_insert h0not, condMI_k_zero, mul_zero, mul_zero, zero_add]
      have hdisj : Disjoint (Finset.Ico 1 K) (Finset.Ico K (n + 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
      have hunion : Finset.Ico 1 K ∪ Finset.Ico K (n + 1) = Finset.Ico 1 (n + 1) := by
        ext k; simp only [Finset.mem_union, Finset.mem_Ico]; dsimp only [K] at *; omega
      rw [← hunion, Finset.sum_union hdisj]
    -- Also note: `condMI_k n k P_in ≥ 0` (by `condDiv_nonneg`? Or even simpler, Jensen / KL divergence nonnegativity!
    -- Wait: for `twoConstDist`, we don't even need `condMI_k ≥ 0` on the tail if we bound `condMI_k ≥ 0`!
    -- Let's prove `0 ≤ condMI_k n k P_in` in 5 lines using `idsMI_nonneg`? No, direct convexity of `t ↦ t logb 2 t`!)
    have hcondMI_nn : ∀ (k : ℕ) (hkn : k ≤ n) (P_in : ProbDist (Fin n → Bool)), 0 ≤ condMI_k n k P_in := by
      intro k hkn P_in
      unfold condMI_k condDiv
      -- `∑_x P(x) f_x(y) log_2 f_x(y) - f̄(y) log_2 f̄(y) = ∑_x P(x) f_x(y) log_2 (f_x(y) / f̄(y)) ≥ ∑_x P(x) (f_x(y) - f̄(y)) / ln 2 = 0`!
      have hpt : ∀ y : Fin (2 * n - k) → Bool,
          0 ≤ (∑ x : Fin n → Bool, P_in.pmf x * (condDensity n k x y * Real.log (condDensity n k x y))) -
            avgCondDensity n k P_in y * Real.log (avgCondDensity n k P_in y) := by
        intro y
        rcases eq_or_lt_of_le (avgCondDensity_nonneg n k P_in y) with havg0 | havg_pos
        · have hall0 : ∀ x, P_in.pmf x * condDensity n k x y = 0 := by
            intro x
            have hle := Finset.single_le_sum (f := fun x' => P_in.pmf x' * condDensity n k x' y)
              (fun x' _ => mul_nonneg (P_in.nonneg x') (condDensity_nonneg n k x' y)) (Finset.mem_univ x)
            have hnn : 0 ≤ P_in.pmf x * condDensity n k x y :=
              mul_nonneg (P_in.nonneg x) (condDensity_nonneg n k x y)
            unfold avgCondDensity at havg0; linarith
          rw [← havg0]; simp only [zero_mul, sub_zero]
          refine Finset.sum_nonneg fun x _ => ?_
          have h0 := hall0 x
          rw [← mul_assoc, h0, zero_mul]
        · have hterm : ∀ x : Fin n → Bool,
              P_in.pmf x * (condDensity n k x y - avgCondDensity n k P_in y) ≤
              P_in.pmf x * (condDensity n k x y * Real.log (condDensity n k x y) -
                condDensity n k x y * Real.log (avgCondDensity n k P_in y)) := by
            intro x
            refine mul_le_mul_of_nonneg_left ?_ (P_in.nonneg x)
            rcases eq_or_lt_of_le (condDensity_nonneg n k x y) with hf0 | hf_pos
            · rw [← hf0]; simp; linarith
            · have h1 := Real.log_le_sub_one_of_pos (div_pos havg_pos hf_pos)
              rw [Real.log_div (ne_of_gt havg_pos) (ne_of_gt hf_pos)] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hf_pos)
              have hne : condDensity n k x y ≠ 0 := ne_of_gt hf_pos
              have h3 : condDensity n k x y * (avgCondDensity n k P_in y / condDensity n k x y - 1) =
                  avgCondDensity n k P_in y - condDensity n k x y := by field_simp
              linarith
          have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Bool))) fun x _ => hterm x
          have hlhs : ∑ x : Fin n → Bool, P_in.pmf x * (condDensity n k x y - avgCondDensity n k P_in y) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P_in.sum_one, one_mul]
            unfold avgCondDensity; ring
          have hrhs : ∑ x : Fin n → Bool, P_in.pmf x * (condDensity n k x y * Real.log (condDensity n k x y) -
              condDensity n k x y * Real.log (avgCondDensity n k P_in y)) =
              (∑ x : Fin n → Bool, P_in.pmf x * (condDensity n k x y * Real.log (condDensity n k x y))) -
              avgCondDensity n k P_in y * Real.log (avgCondDensity n k P_in y) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            congr 1; unfold avgCondDensity; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by ring
          linarith
      have hsum_nn : 0 ≤ (1 / Real.log 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) *
          ∑ y : Fin (2 * n - k) → Bool,
            ((∑ x : Fin n → Bool, P_in.pmf x * (condDensity n k x y * Real.log (condDensity n k x y))) -
              avgCondDensity n k P_in y * Real.log (avgCondDensity n k P_in y))) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => hpt y))
      have heq : (∑ x : Fin n → Bool, P_in.pmf x * ((1 / (2 : ℝ) ^ (2 * n - k)) *
            ∑ y : Fin (2 * n - k) → Bool, condDensity n k x y * Real.logb 2 (condDensity n k x y))) -
          (1 / (2 : ℝ) ^ (2 * n - k)) *
            ∑ y : Fin (2 * n - k) → Bool, avgCondDensity n k P_in y * Real.logb 2 (avgCondDensity n k P_in y) =
          (1 / Real.log 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) *
            ∑ y : Fin (2 * n - k) → Bool,
              ((∑ x : Fin n → Bool, P_in.pmf x * (condDensity n k x y * Real.log (condDensity n k x y))) -
                avgCondDensity n k P_in y * Real.log (avgCondDensity n k P_in y))) := by
        simp only [Real.logb, ← mul_div_assoc]
        simp_rw [← Finset.sum_div, Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have h1 : ∀ x : Fin n → Bool, P_in.pmf x * ((1 / (2 : ℝ) ^ (2 * n - k)) *
            ((∑ y, condDensity n k x y * Real.log (condDensity n k x y)) / Real.log 2)) =
            (1 / Real.log 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) *
              (P_in.pmf x * ∑ y, condDensity n k x y * Real.log (condDensity n k x y))) := fun x => by ring
        simp_rw [h1, ← Finset.mul_sum]; ring
      rw [heq]; exact hsum_nn
    -- Tail upper bound for any `P_in`: `∑_{k ∈ Ico K (n+1)} binomPMF * (n * condMI_k) ≤ ε / 4`!
    have htail_upper : ∀ P_in : ProbDist (Fin n → Bool),
        ∑ k ∈ Finset.Ico K (n + 1), binomPMF n (u n) k * ((n : ℝ) * condMI_k n k P_in) ≤ ε / 4 := by
      intro P_in
      have hterm_le : ∀ k ∈ Finset.Ico K (n + 1),
          binomPMF n (u n) k * ((n : ℝ) * condMI_k n k P_in) ≤
          if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0 := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [if_pos hk.1]
        have hk1 : 1 ≤ k := by dsimp only [K] at *; omega
        have hkn : k ≤ n := by omega
        have hb1 := binomPMF_le_pow_div_fact (n := n) (le_of_lt (hu n).1) (le_of_lt (hu n).2) k
        have hb2 : ((n : ℝ) * u n) ^ k / (Nat.factorial k : ℝ) ≤ (A + 1) ^ k / (Nat.factorial k : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (le_of_lt (hu n).1)) hnu_le k) (Nat.cast_nonneg _)
        have hchi := condMI_k_chi2_bound hk1 hkn P_in
        calc binomPMF n (u n) k * ((n : ℝ) * condMI_k n k P_in)
            ≤ ((A + 1) ^ k / (Nat.factorial k : ℝ)) * ((2 : ℝ) ^ k * (k : ℝ) ^ 3 / Real.log 2) :=
              mul_le_mul (le_trans hb1 hb2) hchi (mul_nonneg (Nat.cast_nonneg n) (hcondMI_nn k hkn P_in)) (by positivity)
          _ = (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 := by rw [mul_pow]; ring
      have hs_tail : Summable (fun k : ℕ => if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => by split_ifs <;> [exact le_rfl; positivity]) hdom_summ
      calc ∑ k ∈ Finset.Ico K (n + 1), binomPMF n (u n) k * ((n : ℝ) * condMI_k n k P_in)
          ≤ ∑ k ∈ Finset.Ico K (n + 1),
              (if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑' k : ℕ, (if K ≤ k then (2 * (A + 1)) ^ k * (k : ℝ) ^ 3 / (Nat.factorial k : ℝ) / Real.log 2 else 0) :=
            hs_tail.sum_le_tsum (Finset.Ico K (n + 1)) (fun k _ => by split_ifs <;> positivity)
        _ ≤ ε / 4 := le_of_lt hK_tail
    constructor
    · -- Lower bound at `twoConstDist n hn1`
      rw [dif_pos hn1, hmi_split (twoConstDist n hn1)]
      have htail_nn : 0 ≤ ∑ k ∈ Finset.Ico K (n + 1),
          binomPMF n (u n) k * ((n : ℝ) * condMI_k n k (twoConstDist n hn1)) :=
        Finset.sum_nonneg fun k hk => mul_nonneg (binomPMF_nonneg (le_of_lt (hu n).1) (le_of_lt (hu n).2) k)
          (mul_nonneg (Nat.cast_nonneg n) (hcondMI_nn k (by rw [Finset.mem_Ico] at hk; omega) _))
      have hmain_ge : (∑ k ∈ Finset.Ico 1 K,
            (1 / (4 * Real.log 2)) * (poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ))))) - ε / 4 ≤
          ∑ k ∈ Finset.Ico 1 K, binomPMF n (u n) k * ((n : ℝ) * condMI_k n k (twoConstDist n hn1)) := by
        have hsum_ge : ∑ k ∈ Finset.Ico 1 K,
            ((1 / (4 * Real.log 2)) * (poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)))) - ε / (4 * (K : ℝ))) ≤
            ∑ k ∈ Finset.Ico 1 K, binomPMF n (u n) k * ((n : ℝ) * condMI_k n k (twoConstDist n hn1)) :=
          Finset.sum_le_sum fun k hk => ((hN_fn k hk).2 n (hN_k_le k hk)).2
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_ge
        have herr_le : ((K - 1 : ℕ) : ℝ) * (ε / (4 * (K : ℝ))) ≤ ε / 4 := by
          have h1 : ((K - 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
            rw [div_le_one hK_pos]; exact_mod_cast Nat.sub_le K 1
          calc ((K - 1 : ℕ) : ℝ) * (ε / (4 * (K : ℝ)))
              = ((K - 1 : ℕ) : ℝ) / (K : ℝ) * (ε / 4) := by ring
            _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = ε / 4 := one_mul _
        linarith
      rw [← hpart_eq] at hmain_ge
      linarith [(abs_lt.mp hK_lim).1]
    · -- Upper bound on `n * idsMaxMI 0 (1 - u n) n`
      have hmax_le : ∀ P_in : ProbDist (Fin n → Bool),
          (n : ℝ) * idsMI 0 (1 - u n) n P_in ≤ walshLimitVal A + 3 * ε / 4 := by
        intro P_in
        rw [hmi_split P_in]
        have hmain_le : ∑ k ∈ Finset.Ico 1 K, binomPMF n (u n) k * ((n : ℝ) * condMI_k n k P_in) ≤
            (∑ k ∈ Finset.Ico 1 K,
              (1 / (4 * Real.log 2)) * (poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ))))) + ε / 4 := by
          have hsum_le : ∑ k ∈ Finset.Ico 1 K, binomPMF n (u n) k * ((n : ℝ) * condMI_k n k P_in) ≤
              ∑ k ∈ Finset.Ico 1 K,
                ((1 / (4 * Real.log 2)) * (poisPMF A k * ((k : ℝ) ^ 2 * (1 + 1 / ((2 * k - 1 : ℕ) : ℝ)))) + ε / (4 * (K : ℝ))) :=
            Finset.sum_le_sum fun k hk => ((hN_fn k hk).2 n (hN_k_le k hk)).1 P_in
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_le
          have herr_le : ((K - 1 : ℕ) : ℝ) * (ε / (4 * (K : ℝ))) ≤ ε / 4 := by
            have h1 : ((K - 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
              rw [div_le_one hK_pos]; exact_mod_cast Nat.sub_le K 1
            calc ((K - 1 : ℕ) : ℝ) * (ε / (4 * (K : ℝ)))
                = ((K - 1 : ℕ) : ℝ) / (K : ℝ) * (ε / 4) := by ring
              _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = ε / 4 := one_mul _
          linarith
        rw [← hpart_eq] at hmain_le
        have htail := htail_upper P_in
        linarith [(abs_lt.mp hK_lim).2]
      have hsup_le : idsMaxMI 0 (1 - u n) n ≤ (walshLimitVal A + 3 * ε / 4) / (n : ℝ) := by
        unfold idsMaxMI
        refine csSup_le ⟨idsMI 0 (1 - u n) n (twoConstDist n hn1), ⟨twoConstDist n hn1, rfl⟩⟩ ?_
        rintro m ⟨P_in, rfl⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        rw [le_div_iff₀ hn_pos, mul_comm]
        exact hmax_le P_in
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hmul := mul_le_mul_of_nonneg_left hsup_le (le_of_lt hn_pos)
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hrew : (n : ℝ) * ((walshLimitVal A + 3 * ε / 4) / (n : ℝ)) = walshLimitVal A + 3 * ε / 4 := by field_simp
      linarith
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hboth ε hε
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have ⟨hlo, hhi⟩ := hN n hnN
    rw [dif_pos hn1] at hlo
    have hle : idsMI 0 (1 - u n) n (twoConstDist n hn1) ≤ idsMaxMI 0 (1 - u n) n :=
      le_csSup (idsMaxMI_bddAbove (by norm_num) (by linarith [(hu n).2]) (by linarith [(hu n).1]) n)
        ⟨twoConstDist n hn1, rfl⟩
    have hmul_le : (n : ℝ) * idsMI 0 (1 - u n) n (twoConstDist n hn1) ≤ (n : ℝ) * idsMaxMI 0 (1 - u n) n :=
      mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hboth ε hε
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have ⟨hlo, hhi⟩ := hN n hnN
    have hle : idsMI 0 (1 - u n) n (twoConstDist n hn1) ≤ idsMaxMI 0 (1 - u n) n :=
      le_csSup (idsMaxMI_bddAbove (by norm_num) (by linarith [(hu n).2]) (by linarith [(hu n).1]) n)
        ⟨twoConstDist n hn1, rfl⟩
    have hmul_le : (n : ℝ) * (if h : 1 ≤ n then idsMI 0 (1 - u n) n (twoConstDist n h) else 0) ≤
        (n : ℝ) * idsMaxMI 0 (1 - u n) n := by
      rw [dif_pos hn1]; exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-! ### 4. Theorem 4(2) Converse (Uniform Upper Bound over `ρ ∈ (0, 1]`) -/

/-- **Theorem 4(2) Converse (`thm:high-repl`, eq. (18) upper bound):**
Uniformly over all `ρ ∈ (0, 1]`,
`∀ ε > 0, ∃ u0 > 0, ∀ u ∈ (0, u0], ∀ ρ ∈ (0, 1], radialCap ρ u / (ρ * u^2) ≤ 1 / (4 ln 2) + ε`. -/
theorem thm4_high_repl_upper :
    ∀ ε > 0, ∃ u0 > 0, ∀ u : ℝ, 0 < u → u ≤ u0 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      radialCap ρ u / (ρ * u ^ 2) ≤ 1 / (4 * Real.log 2) + ε := by
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- First prove the `ρ = 1` upper bound: `∃ u0 > 0, ∀ u ∈ (0, u0], radialCap 1 u / u^2 ≤ 1 / (4 ln 2) + ε`!
  -- Choose `A > 0` large enough that `2 / (A * 4 * ln 2) < ε / 4` (say `A = max 2 (4 / (ε * ln 2))`)!
  let A : ℝ := max 2 (4 / (ε * Real.log 2))
  have hA_pos : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hA_err : 2 / (A * (4 * Real.log 2)) ≤ ε / 4 := by
    have hA_ge : 4 / (ε * Real.log 2) ≤ A := le_max_right _ _
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 4 ≤ A * (ε * Real.log 2) := (div_le_iff₀ (by positivity)).mp hA_ge
    linarith
  -- Apply `thm4_walsh_limit` to the sequence `u_seq n = min (A / (n + 1)) (1 / 2)` (wait: we need `u` to be ANY real in `(0, u0]`,
  -- NOT a fixed sequence!).
  -- How to deduce the continuous `u ↓ 0` upper bound from `thm4_walsh_limit`?
  -- By contradiction! Suppose there is NO `u0 > 0` such that `∀ u ∈ (0, u0], radialCap 1 u / u^2 ≤ 1 / (4 ln 2) + ε`.
  -- Then for every `m : ℕ`, there exists `v_m ∈ (0, 1 / (m + 1))` with `radialCap 1 (v_m) / (v_m)^2 > 1 / (4 ln 2) + ε`!
  -- Wait: for a fixed `v_m`, `n_m = ⌊A / v_m⌋` gives `n_m * v_m → A`, and if we pick a subsequence where `n_m` is strictly increasing,
  -- we can extend `v_m` to a sequence `u : ℕ → ℝ` with `u (n_m) = v_m` and `u n = A / n` elsewhere!
  -- Then `n * u n → A`, so `thm4_walsh_limit` gives `n_m * idsMaxMI 0 (1 - v_m) n_m → walshLimitVal A`,
  -- contradicting `n_m * idsMaxMI 0 (1 - v_m) n_m ≥ (n_m * v_m)^2 * (radialCap 1 v_m / v_m^2) > (n_m * v_m)^2 * (1/(4 ln 2) + ε)`!!
  -- THAT'S SO CLEAN! Zero duplication of the dominated-convergence proof!
  have h_rho1 : ∃ u0 > 0, ∀ u : ℝ, 0 < u → u ≤ u0 →
      radialCap 1 u / u ^ 2 ≤ 1 / (4 * Real.log 2) + ε := by
    by_contra hnot
    push_neg at hnot
    -- Construct a sequence `v : ℕ → ℝ` with `0 < v m ≤ min (1 / 2) (A / (m + 2))` and
    -- `radialCap 1 (v m) / (v m)^2 > 1 / (4 ln 2) + ε`, AND strictly increasing `n_m = ⌊A / v m⌋`!
    have hstep : ∀ M : ℕ, ∃ (n : ℕ) (v : ℝ), M < n ∧ 0 < v ∧ v < 1 ∧
        (n : ℝ) * v ≤ A ∧ A - v < (n : ℝ) * v ∧
        1 / (4 * Real.log 2) + ε < radialCap 1 v / v ^ 2 := by
      intro M
      let δ : ℝ := min (1 / 2) (A / ((M : ℝ) + 2))
      have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
      obtain ⟨v, hv0, hvδ, hgt⟩ := hnot δ hδ
      have hv_lt1 : v < 1 := lt_of_le_of_lt (le_trans hvδ (min_le_left _ _)) (by norm_num)
      have hv_A : v ≤ A / ((M : ℝ) + 2) := le_trans hvδ (min_le_right _ _)
      let n : ℕ := Nat.floor (A / v)
      have hA_div_ge : (M : ℝ) + 2 ≤ A / v := by
        rw [le_div_iff₀ hv0]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 2)).mp hv_A
        linarith
      have hn_gt : M < n := by
        have h1 : M + 2 ≤ n := Nat.le_floor (by push_cast; exact hA_div_ge)
        omega
      have hnv_le : (n : ℝ) * v ≤ A := by
        have h1 : (n : ℝ) ≤ A / v := Nat.floor_le (by positivity)
        exact (le_div_iff₀ hv0).mp h1
      have hnv_gt : A - v < (n : ℝ) * v := by
        have h1 : A / v < (n : ℝ) + 1 := Nat.lt_floor_add_one (A / v)
        have h2 := (div_lt_iff₀ hv0).mp h1
        linarith
      exact ⟨n, v, hn_gt, hv0, hv_lt1, hnv_le, hnv_gt, hgt⟩
    -- Define recursively a strictly increasing sequence `ns : ℕ → ℕ` and witnesses `vs : ℕ → ℝ`
    let build : ℕ → ℕ × ℝ := Nat.rec
      ((hstep 1).choose, (hstep 1).choose_spec.choose)
      (fun _ prev => ((hstep prev.1).choose, (hstep prev.1).choose_spec.choose))
    have hbuild_spec : ∀ m : ℕ,
        (if m = 0 then 1 < (build m).1 else (build (m - 1)).1 < (build m).1) ∧
        0 < (build m).2 ∧ (build m).2 < 1 ∧
        ((build m).1 : ℝ) * (build m).2 ≤ A ∧ A - (build m).2 < ((build m).1 : ℝ) * (build m).2 ∧
        1 / (4 * Real.log 2) + ε < radialCap 1 (build m).2 / (build m).2 ^ 2 := by
      intro m
      cases m with
      | zero =>
          simp only [↓reduceIte]
          exact (hstep 1).choose_spec.choose_spec
      | succ m' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact (hstep (build m').1).choose_spec.choose_spec
    have hns_strict : StrictMono (fun m => (build m).1) :=
      strictMono_nat_of_lt_succ fun m => by
        have := (hbuild_spec (m + 1)).1; simpa using this
    have hns_ge : ∀ m : ℕ, m + 2 ≤ (build m).1 := by
      intro m; induction m with
      | zero => have := (hbuild_spec 0).1; simp at this; omega
      | succ m ih => have := (hbuild_spec (m + 1)).1; simp at this; omega
    -- Define `u_seq : ℕ → ℝ` so that `u_seq (build m).1 = (build m).2` and `u_seq n = min (A / (n + 1)) (1 / 2)` otherwise!
    let u_seq : ℕ → ℝ := fun n =>
      if h : ∃ m : ℕ, (build m).1 = n then (build h.choose).2
      else min (A / ((n : ℝ) + 1)) (1 / 2)
    have hu_seq_bounds : ∀ n : ℕ, 0 < u_seq n ∧ u_seq n < 1 := by
      intro n; dsimp only [u_seq]
      split_ifs with h
      · exact ⟨(hbuild_spec h.choose).2.1, (hbuild_spec h.choose).2.2.1⟩
      · exact ⟨lt_min (by positivity) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have hu_seq_at : ∀ m : ℕ, u_seq (build m).1 = (build m).2 := by
      intro m; dsimp only [u_seq]
      rw [dif_pos ⟨m, rfl⟩]
      have heq : (⟨m, rfl⟩ : ∃ m' : ℕ, (build m').1 = (build m).1).choose = m :=
        hns_strict.injective (⟨m, rfl⟩ : ∃ m' : ℕ, (build m').1 = (build m).1).choose_spec
      rw [heq]
    have hu_seq_lim : Filter.Tendsto (fun n : ℕ => (n : ℝ) * u_seq n) Filter.atTop (nhds A) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      refine ⟨max (Nat.ceil (2 * A) + 1) (Nat.ceil (A / δ) + 1), fun n hn => ?_⟩
      have hn1 : Nat.ceil (2 * A) + 1 ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : Nat.ceil (A / δ) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hA_div_lt : A / (n : ℝ) < δ := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : A / δ < (n : ℝ) := by
          have : (Nat.ceil (A / δ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith [Nat.le_ceil (A / δ)]
        have := (div_lt_iff₀ hδ).mp h1; linarith
      rw [Real.dist_eq]
      dsimp only [u_seq]
      split_ifs with h
      · set m := h.choose
        have hmeq : (build m).1 = n := h.choose_spec
        have hsp := hbuild_spec m
        rw [hmeq] at hsp
        have hv_le : (build m).2 ≤ A / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith [hsp.2.2.2.1])
        rw [abs_lt]; constructor <;> linarith [hsp.2.2.2.1, hsp.2.2.2.2.1]
      · have hmin : min (A / ((n : ℝ) + 1)) (1 / 2) = A / ((n : ℝ) + 1) := by
          refine min_eq_left ?_
          rw [div_le_iff₀ (by positivity)]
          have : (Nat.ceil (2 * A) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith [Nat.le_ceil (2 * A)]
        rw [hmin]
        have hdiff : (n : ℝ) * (A / ((n : ℝ) + 1)) - A = -(A / ((n : ℝ) + 1)) := by
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        rw [hdiff, abs_neg, abs_of_pos (by positivity)]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_left (le_of_lt hA_pos) hn_pos (by linarith)) hA_div_lt
    -- Now apply `thm4_walsh_limit` to `u_seq`!
    have hwalsh := (thm4_walsh_limit hA_pos hu_seq_bounds hu_seq_lim).1
    -- Along `n = (build m).1`, `n * idsMaxMI 0 (1 - u_seq n) n → walshLimitVal A`,
    -- while `n * idsMaxMI 0 (1 - u_seq n) n ≥ (n * v_m)^2 * (radialCap 1 v_m / v_m^2) > (n * v_m)^2 * (1/(4 ln 2) + ε)`!
    have hsub_lim := hwalsh.comp hns_strict.tendsto_atTop
    have hnv_lim : Filter.Tendsto (fun m : ℕ => ((build m).1 : ℝ) * (build m).2) Filter.atTop (nhds A) := by
      have h1 := hu_seq_lim.comp hns_strict.tendsto_atTop
      exact h1.congr fun m => by dsimp only [Function.comp_def]; rw [hu_seq_at m]
    have hlo_lim : Filter.Tendsto
        (fun m : ℕ => (((build m).1 : ℝ) * (build m).2) ^ 2 * (1 / (4 * Real.log 2) + ε))
        Filter.atTop (nhds (A ^ 2 * (1 / (4 * Real.log 2) + ε))) :=
      (hnv_lim.pow 2).mul_const _
    have hle_ev : ∀ m : ℕ,
        (((build m).1 : ℝ) * (build m).2) ^ 2 * (1 / (4 * Real.log 2) + ε) ≤
        ((build m).1 : ℝ) * idsMaxMI 0 (1 - u_seq (build m).1) (build m).1 := by
      intro m
      rw [hu_seq_at m]
      have hsp := hbuild_spec m
      have hnm_pos : 0 < (build m).1 := by have := hns_ge m; omega
      have hcap_le : radialCap 1 (build m).2 ≤ idsMaxMI 0 (1 - (build m).2) (build m).1 / ((build m).1 : ℝ) := by
        unfold radialCap idsCapacity
        have h1 : (1 - (1 : ℝ)) = 0 := by ring
        have h2 : (1 : ℝ) * (1 - (build m).2) = 1 - (build m).2 := by ring
        rw [h1, h2]
        refine csInf_le ?_ ⟨(build m).1, hnm_pos, rfl⟩
        refine ⟨0, ?_⟩
        rintro r ⟨k, hk, rfl⟩
        have hmi_nn : 0 ≤ idsMaxMI 0 (1 - (build m).2) k :=
          le_trans (idsMI_nonneg (by norm_num) (by linarith [hsp.2.2.1]) (by linarith [hsp.2.1]) k ProbDist.uniform)
            (le_csSup (idsMaxMI_bddAbove (by norm_num) (by linarith [hsp.2.2.1]) (by linarith [hsp.2.1]) k)
              ⟨ProbDist.uniform, rfl⟩)
        exact div_nonneg hmi_nn (Nat.cast_nonneg k)
      have hv2_pos : 0 < (build m).2 ^ 2 := sq_pos_of_pos hsp.2.1
      have hnm_rpos : (0 : ℝ) < ((build m).1 : ℝ) := by exact_mod_cast hnm_pos
      have h1 : (build m).2 ^ 2 * (1 / (4 * Real.log 2) + ε) ≤ radialCap 1 (build m).2 := by
        have := (lt_div_iff₀ hv2_pos).mp hsp.2.2.2.2.2; linarith
      have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hcap_le) (sq_nonneg ((build m).1 : ℝ))
      have hrew1 : ((build m).1 : ℝ) ^ 2 * ((build m).2 ^ 2 * (1 / (4 * Real.log 2) + ε)) =
          (((build m).1 : ℝ) * (build m).2) ^ 2 * (1 / (4 * Real.log 2) + ε) := by ring
      have hrew2 : ((build m).1 : ℝ) ^ 2 * (idsMaxMI 0 (1 - (build m).2) (build m).1 / ((build m).1 : ℝ)) =
          ((build m).1 : ℝ) * idsMaxMI 0 (1 - (build m).2) (build m).1 := by
        have hne : ((build m).1 : ℝ) ≠ 0 := ne_of_gt hnm_rpos
        field_simp
      linarith
    have hlim_le : A ^ 2 * (1 / (4 * Real.log 2) + ε) ≤ walshLimitVal A :=
      le_of_tendsto_of_tendsto hlo_lim hsub_lim (Filter.Eventually.of_forall hle_ev)
    have hw_le := walshLimitVal_le hA_pos
    have hcontr : A ^ 2 / (4 * Real.log 2) * (1 + 2 / A) < A ^ 2 * (1 / (4 * Real.log 2) + ε) := by
      have hrew : A ^ 2 / (4 * Real.log 2) * (1 + 2 / A) =
          A ^ 2 * (1 / (4 * Real.log 2) + 2 / (A * (4 * Real.log 2))) := by
        have hAne : A ≠ 0 := ne_of_gt hA_pos
        field_simp
      rw [hrew]
      exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hA_pos)
    linarith
  -- Extend from `ρ = 1` to all `ρ ∈ (0, 1]` via `radialCap_le_mul`!
  obtain ⟨u0, hu0_pos, hu0⟩ := h_rho1
  refine ⟨min u0 1, lt_min hu0_pos (by norm_num), fun u hu_pos hu_le ρ hρ_pos hρ_le => ?_⟩
  have hu1 : u ≤ 1 := le_trans hu_le (min_le_right _ _)
  have hu0' : u ≤ u0 := le_trans hu_le (min_le_left _ _)
  have hthin := radialCap_le_mul (le_of_lt hu_pos) hu1 hρ_pos hρ_le
  calc radialCap ρ u / (ρ * u ^ 2)
      ≤ (ρ * radialCap 1 u) / (ρ * u ^ 2) :=
        div_le_div_of_nonneg_right hthin (by positivity)
    _ = radialCap 1 u / u ^ 2 := mul_div_mul_left _ _ (ne_of_gt hρ_pos)
    _ ≤ 1 / (4 * Real.log 2) + ε := hu0 u hu_pos hu0'

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations

