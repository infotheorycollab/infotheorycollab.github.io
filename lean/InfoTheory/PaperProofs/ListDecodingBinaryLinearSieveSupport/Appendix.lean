import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.Basic

/-!
# Appendix A: Stirling–KL Multinomial Bounds, Conditional Type Counting, Hoeffding, and Entropy Toolkit

Formalizes:
- **Lemma 11 (`lem:stirling-mult`)**: Stirling factorial bounds and Stirling–KL sandwich
  for multinomial probabilities.
- **Lemma 12 (`lem:cond-type`)**: Conditional type counting upper bound
  `|{x ∈ X^m : P̂_x = T ∧ ∀ k, π(x_k) = y_k}| ≤ q^{m(H_q(T) - H_q(π_* T))}`.
- Reusable finite-space entropy lemmas (KL nonnegativity, strict concavity, chain rule,
  strong subadditivity / submodularity, uniform continuity on the simplex) and
  Hoeffding's inequality for independent bounded random variables on finite product spaces.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

/-! ### Elementary Logarithm & KL Inequalities -/

/-- `x * ln(x / y) ≥ x - y` for `x ≥ 0`, `y > 0` (with equality iff `x = y`). -/
lemma mul_log_div_ge_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    have hlog : Real.log (y / x) = - Real.log (x / y) := by
      rw [Real.log_div hy.ne' hxpos.ne', Real.log_div hxpos.ne' hy.ne']; ring
    rw [hlog] at h
    have h1 : x * (y / x - 1) = y - x := by field_simp
    nlinarith

/-- Strict inequality: `x - y < x * ln(x / y)` whenever `x ≥ 0`, `y > 0`, `x ≠ y`. -/
lemma mul_log_div_gt_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    x - y < x * Real.log (x / y) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp; linarith
  · have hne1 : y / x ≠ 1 := by
      intro h
      exact hne ((div_eq_one_iff_eq hxpos.ne').mp h).symm
    have h := Real.log_lt_sub_one_of_pos (div_pos hy hxpos) hne1
    have hlog : Real.log (y / x) = - Real.log (x / y) := by
      rw [Real.log_div hy.ne' hxpos.ne', Real.log_div hxpos.ne' hy.ne']; ring
    rw [hlog] at h
    have h1 : x * (y / x - 1) = y - x := by field_simp
    nlinarith

/-- Upper bound `x * ln(x / y) ≤ (x - y) + (x - y)^2 / y` for `x > 0, y > 0`. -/
lemma mul_log_div_le_quad {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log (x / y) ≤ (x - y) + (x - y) ^ 2 / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hmul : x * Real.log (x / y) ≤ x * (x / y - 1) :=
    mul_le_mul_of_nonneg_left h hx.le
  have halg : x * (x / y - 1) = (x - y) + (x - y) ^ 2 / y := by
    field_simp; ring
  linarith

/-- Gibbs' inequality: `D_KL(P ‖ Q) ≥ 0` when `P, Q` are probability distributions with `Q > 0` on
support of `P`. -/
lemma natKL_nonneg {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (habs : ∀ x, P x > 0 → Q x > 0) :
    0 ≤ natKL P Q := by
  unfold natKL
  have hsum : ∑ x : α, (P x - Q x) = 0 := by
    rw [Finset.sum_sub_distrib, hP.2, hQ.2, sub_self]
  rw [← hsum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hPx : P x = 0
  · rw [hPx, zero_mul, zero_sub]
    linarith [hQ.1 x]
  · have hPpos : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hPx)
    exact mul_log_div_ge_sub (hP.1 x) (habs x hPpos)

/-- Strict Gibbs' inequality: `D_KL(P ‖ Q) > 0` when `P ≠ Q` and `Q > 0` everywhere. -/
lemma natKL_pos_of_ne {α : Type*} [Fintype α] {P Q : α → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) (hQpos : ∀ x, 0 < Q x) (hne : P ≠ Q) :
    0 < natKL P Q := by
  unfold natKL
  have hsum : ∑ x : α, (P x - Q x) = 0 := by
    rw [Finset.sum_sub_distrib, hP.2, hQ.2, sub_self]
  rw [← hsum]
  have hex : ∃ x : α, P x ≠ Q x := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨x₀, hx₀⟩ := hex
  apply Finset.sum_lt_sum
  · intro x _
    exact mul_log_div_ge_sub (hP.1 x) (hQpos x)
  · exact ⟨x₀, mem_univ x₀, mul_log_div_gt_sub (hP.1 x₀) (hQpos x₀) hx₀⟩

/-! ### Lemma 11 (`lem:stirling-mult`): Stirling–KL Bounds for Multinomial Probabilities -/

/-- Auxiliary calculus inequality: `2 * t ≤ ln((1 + t) / (1 - t))` for `t ∈ [0, 1)`. -/
private lemma two_mul_le_log_one_add_div_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro u hu
      have h1 : 0 < 1 + u := by linarith [hu.1]
      have h2 : 0 < 1 - u := by linarith [hu.2]
      exact (((continuousAt_const.add continuousAt_id).log h1.ne').sub
        ((continuousAt_const.sub continuousAt_id).log h2.ne')).sub
        (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have h1 : 0 < 1 + u := by linarith [hu.1]
      have h2 : 0 < 1 - u := by linarith [hu.2]
      have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1.ne'
      have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - u)) u := by
        simpa [neg_div] using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h2.ne'
      have hd3 : HasDerivAt (fun x => 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      exact ((hd1.sub hd2).sub hd3).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have h1 : 0 < 1 + u := by linarith [hu.1]
      have h2 : 0 < 1 - u := by linarith [hu.2]
      have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1.ne'
      have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - u)) u := by
        simpa [neg_div] using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h2.ne'
      have hd3 : HasDerivAt (fun x => 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have hdf : HasDerivAt f (1 / (1 + u) - -1 / (1 - u) - 2) u := (hd1.sub hd2).sub hd3
      rw [hdf.deriv]
      have hcalc : 1 / (1 + u) - -1 / (1 - u) - 2 = 2 * u ^ 2 / ((1 + u) * (1 - u)) := by
        field_simp; ring
      rw [hcalc]
      positivity
  have hle : f 0 ≤ f t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  rw [hf0] at hle
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 - t := by linarith
  rw [Real.log_div h1.ne' h2.ne']
  linarith [hle]

/-- Elementary Stirling upper bound: `n! ≤ e * √n * (n / e)^n` for all `n ≥ 1`. -/
lemma factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Real.exp_ne_zero]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    -- Show `e ≤ ((k + 1) / k)^(k + 1/2)`
    have hstep : Real.exp 1 ≤ (((k + 1 : ℝ) / (k : ℝ)) ^ k) * Real.sqrt ((k + 1 : ℝ) / (k : ℝ)) := by
      have ht0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ) + 1) := by positivity
      have ht1 : (1 : ℝ) / (2 * (k : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hlog := two_mul_le_log_one_add_div_one_sub ht0 ht1
      have hratio : (1 + 1 / (2 * (k : ℝ) + 1)) / (1 - 1 / (2 * (k : ℝ) + 1)) =
          (k + 1 : ℝ) / (k : ℝ) := by
        field_simp; ring
      rw [hratio] at hlog
      have h1 : 1 ≤ ((k : ℝ) + 1 / 2) * Real.log ((k + 1 : ℝ) / (k : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 / 2)
        have hlhs : 2 * (1 / (2 * (k : ℝ) + 1)) * ((k : ℝ) + 1 / 2) = 1 := by
          field_simp
        linarith
      have hexp := Real.exp_le_exp.mpr h1
      have hrhs : Real.exp (((k : ℝ) + 1 / 2) * Real.log ((k + 1 : ℝ) / (k : ℝ))) =
          (((k + 1 : ℝ) / (k : ℝ)) ^ k) * Real.sqrt ((k + 1 : ℝ) / (k : ℝ)) := by
        have hrpos : 0 < (k + 1 : ℝ) / (k : ℝ) := by positivity
        rw [add_mul, Real.exp_add, mul_comm (k : ℝ), Real.exp_mul, Real.exp_log hrpos,
            Real.rpow_natCast, mul_comm (1 / 2 : ℝ), Real.exp_mul, Real.exp_log hrpos,
            ← Real.sqrt_eq_rpow]
      rwa [hrhs] at hexp
    calc ((Nat.factorial (k + 1) : ℕ) : ℝ)
        = ((k + 1 : ℝ)) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (k + 1 : ℝ) * (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ (k + 1 : ℝ) * (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
            ((((k + 1 : ℝ) / (k : ℝ)) ^ k * Real.sqrt ((k + 1 : ℝ) / (k : ℝ))) / Real.exp 1) := by
          have hge1 : 1 ≤ (((k + 1 : ℝ) / (k : ℝ)) ^ k * Real.sqrt ((k + 1 : ℝ) / (k : ℝ))) /
              Real.exp 1 := (one_le_div he_pos).mpr hstep
          have hnn : 0 ≤ (k + 1 : ℝ) * (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by
            positivity
          nlinarith
      _ = Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
          have hsq : Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℝ) / (k : ℝ)) =
              Real.sqrt (k + 1 : ℝ) := by
            rw [← Real.sqrt_mul (by positivity), mul_div_cancel₀ _ hk_pos.ne']
          push_cast
          rw [pow_succ, div_pow, div_pow, div_pow]
          have hpow : (k : ℝ) ^ k * ((k + 1 : ℝ) ^ k / (k : ℝ) ^ k) = (k + 1 : ℝ) ^ k := by
            field_simp
          calc (k + 1 : ℝ) * (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) ^ k / Real.exp 1 ^ k)) *
                ((k + 1 : ℝ) ^ k / (k : ℝ) ^ k * Real.sqrt ((k + 1 : ℝ) / (k : ℝ)) / Real.exp 1)
              = Real.exp 1 * (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℝ) / (k : ℝ))) *
                ((k : ℝ) ^ k * ((k + 1 : ℝ) ^ k / (k : ℝ) ^ k)) * (k + 1 : ℝ) /
                (Real.exp 1 ^ k * Real.exp 1) := by ring
            _ = Real.exp 1 * Real.sqrt (k + 1 : ℝ) * (k + 1 : ℝ) ^ k * (k + 1 : ℝ) /
                (Real.exp 1 ^ k * Real.exp 1) := by rw [hsq, hpow]
            _ = Real.exp 1 * Real.sqrt (k + 1 : ℝ) *
                ((k + 1 : ℝ) ^ k / Real.exp 1 ^ k * ((k + 1 : ℝ) / Real.exp 1)) := by ring

/-- **Lemma 11 (Part 1)**: Stirling factorial bounds for all `n ≥ 1`:
`√(2π n) (n / e)^n ≤ n! ≤ e √n (n / e)^n`. -/
theorem lem_stirling_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) ∧
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  refine ⟨Stirling.le_factorial_stirling n, factorial_le_stirling_upper hn⟩

/-- **Lemma 11 (`lem:stirling-mult`)**: Stirling–KL bounds for multinomial probabilities. -/
theorem lem_stirling_mult {s : ℕ} (n : Fin (s + 1) → ℕ) (hn : ∀ i, 1 ≤ n i)
    (q : Fin (s + 1) → ℝ) (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i, q i = 1) :
    let M : ℕ := ∑ i, n i
    let qhat : Fin (s + 1) → ℝ := fun i => (n i : ℝ) / (M : ℝ)
    0 ≤ natKL qhat q ∧
    (Real.sqrt (2 * Real.pi * (M : ℝ)) /
        (Real.exp 1 ^ (s + 1) * ∏ i, Real.sqrt (n i : ℝ))) *
      Real.exp (-(M : ℝ) * natKL qhat q)
      ≤ ((M.factorial : ℝ) / ∏ i, ((n i).factorial : ℝ)) * ∏ i, q i ^ n i ∧
    ((M.factorial : ℝ) / ∏ i, ((n i).factorial : ℝ)) * ∏ i, q i ^ n i
      ≤ (Real.exp 1 * Real.sqrt (M : ℝ) /
          ((Real.sqrt (2 * Real.pi)) ^ (s + 1) * ∏ i, Real.sqrt (n i : ℝ))) *
        Real.exp (-(M : ℝ) * natKL qhat q) := by
  intro M qhat
  have hM_ge : 1 ≤ M := by
    calc 1 ≤ n 0 := hn 0
      _ ≤ ∑ i : Fin (s + 1), n i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0)
  have hM_pos : (0 : ℝ) < M := by positivity
  have hqhat_prob : IsProbDist qhat := by
    constructor
    · intro i; positivity
    · change ∑ i : Fin (s + 1), (n i : ℝ) / (M : ℝ) = 1
      rw [← Finset.sum_div]
      have hsum : (∑ i : Fin (s + 1), (n i : ℝ)) = (M : ℝ) := by exact_mod_cast rfl
      rw [hsum, div_self hM_pos.ne']
  have hq_prob : IsProbDist q := ⟨fun i => (hq_pos i).le, hq_sum⟩
  have hKL_nonneg : 0 ≤ natKL qhat q := natKL_nonneg hqhat_prob hq_prob (fun i _ => hq_pos i)
  -- Core algebraic identity: `(M/e)^M / ∏ (n_i/e)^{n_i} * ∏ q_i^{n_i} = exp(-M * D_KL(qhat ‖ q))`
  have hmain : (((M : ℝ) / Real.exp 1) ^ M / ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i) *
      ∏ i, q i ^ n i = Real.exp (-(M : ℝ) * natKL qhat q) := by
    have hprod_e : ∏ i : Fin (s + 1), (Real.exp 1 : ℝ) ^ n i = Real.exp 1 ^ M := by
      rw [← Finset.prod_pow_eq_pow_sum]
    have hprod_M : ∏ i : Fin (s + 1), (M : ℝ) ^ n i = (M : ℝ) ^ M := by
      rw [← Finset.prod_pow_eq_pow_sum]
    have h1 : (((M : ℝ) / Real.exp 1) ^ M / ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i) *
        ∏ i, q i ^ n i = ∏ i : Fin (s + 1), (q i / qhat i) ^ n i := by
      have hnum : ∀ i : Fin (s + 1), ((n i : ℝ) / Real.exp 1) ^ n i =
          (n i : ℝ) ^ n i / Real.exp 1 ^ n i := fun i => div_pow _ _ _
      simp_rw [hnum, Finset.prod_div_distrib, hprod_e, div_pow]
      have hne_e : (Real.exp 1 : ℝ) ^ M ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero 1)
      have hne_n : ∏ i : Fin (s + 1), (n i : ℝ) ^ n i ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        have : (0 : ℝ) < n i := by have := hn i; positivity
        exact pow_ne_zero _ this.ne'
      rw [div_div_div_cancel_right₀ hne_e, ← hprod_M, ← Finset.prod_div_distrib,
          ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hni : (0 : ℝ) < n i := by have := hn i; positivity
      change (M : ℝ) ^ n i / (n i : ℝ) ^ n i * q i ^ n i = q i ^ n i / ((n i : ℝ) / (M : ℝ)) ^ n i
      rw [div_pow]
      field_simp
    rw [h1]
    have h2 : -(M : ℝ) * natKL qhat q = ∑ i : Fin (s + 1), (n i : ℝ) * Real.log (q i / qhat i) := by
      unfold natKL
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hni : (0 : ℝ) < n i := by have := hn i; positivity
      have hqh : 0 < qhat i := div_pos hni hM_pos
      have hlog : Real.log (q i / qhat i) = - Real.log (qhat i / q i) := by
        rw [Real.log_div (hq_pos i).ne' hqh.ne', Real.log_div hqh.ne' (hq_pos i).ne']; ring
      rw [hlog]
      change -(M : ℝ) * ((n i : ℝ) / (M : ℝ) * Real.log (qhat i / q i)) =
        (n i : ℝ) * -Real.log (qhat i / q i)
      field_simp
    rw [h2, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    have hni : (0 : ℝ) < n i := by have := hn i; positivity
    have hqh : 0 < qhat i := div_pos hni hM_pos
    rw [mul_comm (n i : ℝ), Real.exp_mul, Real.exp_log (div_pos (hq_pos i) hqh), Real.rpow_natCast]
  have hM_st := lem_stirling_factorial hM_ge
  have hn_st := fun i => lem_stirling_factorial (hn i)
  have hprod_pos : 0 < ∏ i : Fin (s + 1), ((n i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (n i)
  have hprod_q_nonneg : 0 ≤ ∏ i : Fin (s + 1), q i ^ n i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hq_pos i).le _
  refine ⟨hKL_nonneg, ?_, ?_⟩
  · -- Lower bound
    have hden_le : ∏ i : Fin (s + 1), ((n i).factorial : ℝ) ≤
        Real.exp 1 ^ (s + 1) * (∏ i, Real.sqrt (n i : ℝ)) *
          ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i := by
      calc ∏ i : Fin (s + 1), ((n i).factorial : ℝ)
          ≤ ∏ i : Fin (s + 1), (Real.exp 1 * Real.sqrt (n i : ℝ) * ((n i : ℝ) / Real.exp 1) ^ n i) := by
            gcongr with i _
            exact (hn_st i).2
        _ = (∏ _i : Fin (s + 1), Real.exp 1) * (∏ i, Real.sqrt (n i : ℝ)) *
              ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i := by
            simp only [Finset.prod_mul_distrib]
        _ = Real.exp 1 ^ (s + 1) * (∏ i, Real.sqrt (n i : ℝ)) *
              ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i := by simp
    have hden_pos : 0 < Real.exp 1 ^ (s + 1) * (∏ i, Real.sqrt (n i : ℝ)) *
        ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i := by
      have : ∀ i, (0 : ℝ) < n i := fun i => by have := hn i; positivity
      exact mul_pos (mul_pos (pow_pos (Real.exp_pos 1) _)
        (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (this i)))
        (Finset.prod_pos fun i _ => pow_pos (div_pos (this i) (Real.exp_pos 1)) _)
    rw [← hmain]
    have hfrac : (Real.sqrt (2 * Real.pi * (M : ℝ)) * ((M : ℝ) / Real.exp 1) ^ M) /
        (Real.exp 1 ^ (s + 1) * (∏ i, Real.sqrt (n i : ℝ)) *
          ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i) ≤
        (M.factorial : ℝ) / ∏ i, ((n i).factorial : ℝ) :=
      div_le_div₀ (by positivity) hM_st.1 hprod_pos hden_le
    have hmul := mul_le_mul_of_nonneg_right hfrac hprod_q_nonneg
    calc (Real.sqrt (2 * Real.pi * (M : ℝ)) / (Real.exp 1 ^ (s + 1) * ∏ i, Real.sqrt (n i : ℝ))) *
          ((((M : ℝ) / Real.exp 1) ^ M / ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i) * ∏ i, q i ^ n i)
        = (Real.sqrt (2 * Real.pi * (M : ℝ)) * ((M : ℝ) / Real.exp 1) ^ M) /
          (Real.exp 1 ^ (s + 1) * (∏ i, Real.sqrt (n i : ℝ)) *
            ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i) * ∏ i, q i ^ n i := by ring
      _ ≤ ((M.factorial : ℝ) / ∏ i, ((n i).factorial : ℝ)) * ∏ i, q i ^ n i := hmul
  · -- Upper bound
    have hden_ge : (Real.sqrt (2 * Real.pi)) ^ (s + 1) * (∏ i, Real.sqrt (n i : ℝ)) *
        ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i ≤
        ∏ i : Fin (s + 1), ((n i).factorial : ℝ) := by
      calc (Real.sqrt (2 * Real.pi)) ^ (s + 1) * (∏ i, Real.sqrt (n i : ℝ)) *
            ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i
          = (∏ _i : Fin (s + 1), Real.sqrt (2 * Real.pi)) * (∏ i, Real.sqrt (n i : ℝ)) *
              ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i := by simp
        _ = ∏ i : Fin (s + 1), (Real.sqrt (2 * Real.pi * (n i : ℝ)) *
              ((n i : ℝ) / Real.exp 1) ^ n i) := by
            simp only [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl
            intro i _
            rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        _ ≤ ∏ i : Fin (s + 1), ((n i).factorial : ℝ) := by
            gcongr with i _
            exact (hn_st i).1
    have hden_pos : 0 < (Real.sqrt (2 * Real.pi)) ^ (s + 1) * (∏ i, Real.sqrt (n i : ℝ)) *
        ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i := by
      have : ∀ i, (0 : ℝ) < n i := fun i => by have := hn i; positivity
      exact mul_pos (mul_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _)
        (Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (this i)))
        (Finset.prod_pos fun i _ => pow_pos (div_pos (this i) (Real.exp_pos 1)) _)
    rw [← hmain]
    have hfrac : (M.factorial : ℝ) / ∏ i, ((n i).factorial : ℝ) ≤
        (Real.exp 1 * Real.sqrt (M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M) /
        ((Real.sqrt (2 * Real.pi)) ^ (s + 1) * (∏ i, Real.sqrt (n i : ℝ)) *
          ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i) :=
      div_le_div₀ (by positivity) hM_st.2 hden_pos hden_ge
    have hmul := mul_le_mul_of_nonneg_right hfrac hprod_q_nonneg
    calc ((M.factorial : ℝ) / ∏ i, ((n i).factorial : ℝ)) * ∏ i, q i ^ n i
        ≤ (Real.exp 1 * Real.sqrt (M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M) /
          ((Real.sqrt (2 * Real.pi)) ^ (s + 1) * (∏ i, Real.sqrt (n i : ℝ)) *
            ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i) * ∏ i, q i ^ n i := hmul
      _ = (Real.exp 1 * Real.sqrt (M : ℝ) /
            ((Real.sqrt (2 * Real.pi)) ^ (s + 1) * ∏ i, Real.sqrt (n i : ℝ))) *
          ((((M : ℝ) / Real.exp 1) ^ M / ∏ i, ((n i : ℝ) / Real.exp 1) ^ n i) *
            ∏ i, q i ^ n i) := by ring

/-! ### Lemma 12 (`lem:cond-type`): Conditional Type Counting -/

/-- **Lemma 12 (`lem:cond-type`)**: For any finite alphabets `X, Y`, map `π : X → Y`,
length-`m` empirical distribution `T` on `X`, and sequence `y ∈ Y^m` of type `π_* T`,
`|{x ∈ X^m : P̂_x = T ∧ ∀ k, π(x_k) = y_k}| ≤ q^{m(H_q(T) - H_q(π_* T))}`. -/
theorem lem_cond_type {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {q m : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (π : X → Y) (T : X → ℝ) (hT : IsProbDist T) (y : Fin m → Y)
    (hy : empDist y = pushforward π T) :
    ((univ.filter fun x : Fin m → X => empDist x = T ∧ ∀ k : Fin m, π (x k) = y k).card : ℝ)
      ≤ (q : ℝ) ^ ((m : ℝ) * (discEntropy q T - discEntropy q (pushforward π T))) := by
  let S := univ.filter fun x : Fin m → X => empDist x = T ∧ ∀ k : Fin m, π (x k) = y k
  -- Define conditional distribution `Pcond a b = T a / pushforward π T b` on `π⁻¹(b)`
  let Pcond : X → Y → ℝ := fun a b =>
    if π a = b then T a / pushforward π T b else 0
  have hlogq_pos : 0 < Real.log (q : ℝ) := logq_pos_base hq
  have hq_pos : (0 : ℝ) < q := by positivity
  -- Step 1: For every `k : Fin m`, `pushforward π T (y k) > 0`
  have hy_pos : ∀ k : Fin m, 0 < pushforward π T (y k) := by
    intro k
    rw [← congr_fun hy (y k)]
    unfold empDist
    have hcard : 0 < (univ.filter fun i : Fin m => y i = y k).card :=
      Finset.card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, rfl⟩⟩
    positivity
  -- Step 2: For every `k : Fin m`, `∑ a : X, Pcond a (y k) = 1`
  have hsum_cond : ∀ k : Fin m, ∑ a : X, Pcond a (y k) = 1 := by
    intro k
    have h1 : ∑ a : X, Pcond a (y k) =
        (∑ a ∈ univ.filter (fun a : X => π a = y k), T a) / pushforward π T (y k) := by
      unfold Pcond
      rw [← Finset.sum_filter, Finset.sum_div]
    rw [h1]
    exact div_self (hy_pos k).ne'
  -- Step 3: Total mass over all `x : Fin m → X` is `1`
  have htotal : ∑ x : Fin m → X, ∏ k : Fin m, Pcond (x k) (y k) = 1 := by
    have h := Fintype.prod_sum (fun (k : Fin m) (a : X) => Pcond a (y k))
    rw [← h]
    simp [hsum_cond]
  -- Step 4: Every `x ∈ S` has exact probability `q ^ (-m * (H_q(T) - H_q(π_* T)))`
  have hprob_eq : ∀ x ∈ S, ∏ k : Fin m, Pcond (x k) (y k) =
      (q : ℝ) ^ (-((m : ℝ) * (discEntropy q T - discEntropy q (pushforward π T)))) := by
    intro x hx
    simp only [S, mem_filter, mem_univ, true_and] at hx
    rcases hx with ⟨hxT, hxπ⟩
    have hTx_pos : ∀ k : Fin m, 0 < T (x k) := by
      intro k
      rw [← congr_fun hxT (x k)]
      unfold empDist
      have hcard : 0 < (univ.filter fun i : Fin m => x i = x k).card :=
        Finset.card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, rfl⟩⟩
      positivity
    have hprod_pos : 0 < ∏ k : Fin m, Pcond (x k) (y k) := by
      apply Finset.prod_pos
      intro k _
      simp only [Pcond, hxπ k, ↓reduceIte]
      exact div_pos (hTx_pos k) (hy_pos k)
    rw [← Real.exp_log hprod_pos, Real.rpow_def_of_pos hq_pos]
    congr 1
    rw [Real.log_prod (fun k _ => by
      simp only [Pcond, hxπ k, ↓reduceIte]
      exact (div_pos (hTx_pos k) (hy_pos k)).ne')]
    have hlog_step : ∑ k : Fin m, Real.log (Pcond (x k) (y k)) =
        (∑ k : Fin m, Real.log (T (x k))) - ∑ k : Fin m, Real.log (pushforward π T (y k)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Pcond, hxπ k, ↓reduceIte]
      exact Real.log_div (hTx_pos k).ne' (hy_pos k).ne'
    rw [hlog_step]
    have hsum1 : ∑ k : Fin m, Real.log (T (x k)) = -(m : ℝ) * natEntropy T := by
      unfold natEntropy
      rw [mul_neg, neg_mul, neg_neg, Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := x) (s := (univ : Finset (Fin m)))
        (t := (univ : Finset X)) (fun _ _ => mem_univ _)]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2])]
      rw [Finset.sum_const, nsmul_eq_mul]
      have ha : (m : ℝ) * T a = ((univ.filter fun k : Fin m => x k = a).card : ℝ) := by
        rw [← congr_fun hxT a]
        unfold empDist
        field_simp
      rw [← ha, mul_assoc]
    have hsum2 : ∑ k : Fin m, Real.log (pushforward π T (y k)) =
        -(m : ℝ) * natEntropy (pushforward π T) := by
      unfold natEntropy
      rw [mul_neg, neg_mul, neg_neg, Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := y) (s := (univ : Finset (Fin m)))
        (t := (univ : Finset Y)) (fun _ _ => mem_univ _)]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2])]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hb : (m : ℝ) * pushforward π T b = ((univ.filter fun k : Fin m => y k = b).card : ℝ) := by
        rw [← congr_fun hy b]
        unfold empDist
        field_simp
      rw [← hb, mul_assoc]
    rw [hsum1, hsum2, discEntropy_eq_natEntropy_div, discEntropy_eq_natEntropy_div]
    field_simp
    ring
  -- Step 5: `|S| * q^{-E} ≤ ∑_x ∏_k Pcond(x_k, y_k) = 1`
  have hle1 : (S.card : ℝ) *
      (q : ℝ) ^ (-((m : ℝ) * (discEntropy q T - discEntropy q (pushforward π T)))) ≤ 1 := by
    calc (S.card : ℝ) *
          (q : ℝ) ^ (-((m : ℝ) * (discEntropy q T - discEntropy q (pushforward π T))))
        = ∑ _x ∈ S,
          (q : ℝ) ^ (-((m : ℝ) * (discEntropy q T - discEntropy q (pushforward π T)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ S, ∏ k : Fin m, Pcond (x k) (y k) :=
          Finset.sum_congr rfl (fun x hx => (hprob_eq x hx).symm)
      _ ≤ ∑ x : Fin m → X, ∏ k : Fin m, Pcond (x k) (y k) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro x
          apply Finset.prod_nonneg
          intro k _
          unfold Pcond
          split_ifs
          · exact div_nonneg (hT.1 (x k)) (hy_pos k).le
          · exact le_rfl
      _ = 1 := htotal
  have hrpow_pos : 0 < (q : ℝ) ^ ((m : ℝ) * (discEntropy q T - discEntropy q (pushforward π T))) :=
    Real.rpow_pos_of_pos hq_pos _
  rw [Real.rpow_neg hq_pos.le] at hle1
  have hmul := mul_le_mul_of_nonneg_right hle1 hrpow_pos.le
  rwa [mul_assoc, inv_mul_cancel₀ hrpow_pos.ne', mul_one, one_mul] at hmul

/-! ### Finite-Space Entropy Toolkit -/

lemma pushforward_isProbDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {P : α → ℝ} (hP : IsProbDist P) : IsProbDist (pushforward f P) := by
  constructor
  · intro y
    unfold pushforward
    exact Finset.sum_nonneg fun x _ => hP.1 x
  · unfold pushforward
    rw [Finset.sum_fiberwise_of_maps_to (g := f) (s := (univ : Finset α))
      (t := (univ : Finset β)) (fun _ _ => mem_univ _)]
    exact hP.2

lemma natEntropy_nonneg {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProbDist P) :
    0 ≤ natEntropy P := by
  unfold natEntropy
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro x _
  by_cases hx : P x = 0
  · simp [hx]
  · have hpos : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hx)
    have hle1 : P x ≤ 1 := by
      calc P x ≤ ∑ y : α, P y := Finset.single_le_sum (fun y _ => hP.1 y) (mem_univ x)
        _ = 1 := hP.2
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle1)

lemma discEntropy_nonneg {q : ℕ} (hq : 2 ≤ q) {α : Type*} [Fintype α] {P : α → ℝ}
    (hP : IsProbDist P) : 0 ≤ discEntropy q P := by
  rw [discEntropy_eq_natEntropy_div]
  exact div_nonneg (natEntropy_nonneg hP) (logq_pos_base hq).le

lemma natEntropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] {P : α → ℝ}
    (hP : IsProbDist P) : natEntropy P ≤ Real.log (Fintype.card α : ℝ) := by
  let U : α → ℝ := fun _ => 1 / (Fintype.card α : ℝ)
  have hcard_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  have hU : IsProbDist U := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp [U]
  have hKL := natKL_nonneg hP hU (fun _ _ => by positivity)
  have hid : natKL P U = Real.log (Fintype.card α : ℝ) - natEntropy P := by
    unfold natKL natEntropy
    rw [sub_neg_eq_add]
    have h1 : ∀ x : α, P x * Real.log (P x / U x) =
        P x * Real.log (P x) + P x * Real.log (Fintype.card α : ℝ) := by
      intro x
      by_cases hx : P x = 0
      · simp [hx]
      · have hpos : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hx)
        simp only [U, div_div_eq_mul_div, div_one]
        rw [Real.log_mul hpos.ne' hcard_pos.ne']
        ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hP.2, one_mul]
    ring
  linarith

lemma natEntropy_lt_log_card_of_ne_uniform {α : Type*} [Fintype α] [Nonempty α] {P : α → ℝ}
    (hP : IsProbDist P) (hne : P ≠ fun _ => 1 / (Fintype.card α : ℝ)) :
    natEntropy P < Real.log (Fintype.card α : ℝ) := by
  let U : α → ℝ := fun _ => 1 / (Fintype.card α : ℝ)
  have hcard_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  have hU : IsProbDist U := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp [U]
  have hKL := natKL_pos_of_ne hP hU (fun _ => by positivity) hne
  have hid : natKL P U = Real.log (Fintype.card α : ℝ) - natEntropy P := by
    unfold natKL natEntropy
    rw [sub_neg_eq_add]
    have h1 : ∀ x : α, P x * Real.log (P x / U x) =
        P x * Real.log (P x) + P x * Real.log (Fintype.card α : ℝ) := by
      intro x
      by_cases hx : P x = 0
      · simp [hx]
      · have hpos : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hx)
        simp only [U, div_div_eq_mul_div, div_one]
        rw [Real.log_mul hpos.ne' hcard_pos.ne']
        ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hP.2, one_mul]
    ring
  linarith

lemma natEntropy_map_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : α → ℝ) : natEntropy (pushforward e P) = natEntropy P := by
  unfold natEntropy
  congr 1
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  have hpf : pushforward e P (e x) = P x := by
    unfold pushforward
    have : univ.filter (fun a : α => e a = e x) = {x} := by
      ext a
      simp [e.injective.eq_iff]
    rw [this, Finset.sum_singleton]
  rw [hpf]

lemma discEntropy_map_equiv {q : ℕ} {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : α → ℝ) : discEntropy q (pushforward e P) = discEntropy q P := by
  rw [discEntropy_eq_natEntropy_div, discEntropy_eq_natEntropy_div, natEntropy_map_equiv]

/-- Strong subadditivity (submodularity) of `natEntropy`:
`H(X, Y, Z) + H(Z) ≤ H(X, Z) + H(Y, Z)` for any distribution `P` on `α × β × γ`. -/
lemma natEntropy_submodular {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {P : α × β × γ → ℝ} (hP : IsProbDist P) :
    natEntropy P + natEntropy (pushforward (fun p : α × β × γ => p.2.2) P) ≤
      natEntropy (pushforward (fun p : α × β × γ => (p.1, p.2.2)) P) +
      natEntropy (pushforward (fun p : α × β × γ => (p.2.1, p.2.2)) P) := by
  let PX := pushforward (fun p : α × β × γ => (p.1, p.2.2)) P
  let PY := pushforward (fun p : α × β × γ => (p.2.1, p.2.2)) P
  let PZ := pushforward (fun p : α × β × γ => p.2.2) P
  let Q : α × β × γ → ℝ := fun p =>
    if PZ p.2.2 = 0 then 0 else PX (p.1, p.2.2) * PY (p.2.1, p.2.2) / PZ p.2.2
  have hPX : IsProbDist PX := pushforward_isProbDist _ hP
  have hPY : IsProbDist PY := pushforward_isProbDist _ hP
  have hPZ : IsProbDist PZ := pushforward_isProbDist _ hP
  have hPX_ge : ∀ p : α × β × γ, P p ≤ PX (p.1, p.2.2) := by
    intro p
    unfold PX pushforward
    exact Finset.single_le_sum (fun q _ => hP.1 q) (mem_filter.mpr ⟨mem_univ p, rfl⟩)
  have hPY_ge : ∀ p : α × β × γ, P p ≤ PY (p.2.1, p.2.2) := by
    intro p
    unfold PY pushforward
    exact Finset.single_le_sum (fun q _ => hP.1 q) (mem_filter.mpr ⟨mem_univ p, rfl⟩)
  have hPZ_ge : ∀ p : α × β × γ, P p ≤ PZ p.2.2 := by
    intro p
    unfold PZ pushforward
    exact Finset.single_le_sum (fun q _ => hP.1 q) (mem_filter.mpr ⟨mem_univ p, rfl⟩)
  -- Check `∑ Q = 1`
  have hQ_prob : IsProbDist Q := by
    constructor
    · intro p
      dsimp only [Q]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hPX.1 _) (hPY.1 _)) (hPZ.1 _)
    · have hsum_PX : ∀ z : γ, ∑ x : α, PX (x, z) = PZ z := by
        intro z
        unfold PX PZ pushforward
        rw [← Finset.sum_biUnion]
        · congr 1
          ext ⟨a, b, c⟩
          simp
        · intro x₁ _ x₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp1 hp2
          exact hne (hp1.1.symm.trans hp2.1)
      have hsum_PY : ∀ z : γ, ∑ y : β, PY (y, z) = PZ z := by
        intro z
        unfold PY PZ pushforward
        rw [← Finset.sum_biUnion]
        · congr 1
          ext ⟨a, b, c⟩
          simp
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp1 hp2
          exact hne (hp1.1.symm.trans hp2.1)
      calc ∑ p : α × β × γ, Q p
          = ∑ x : α, ∑ y : β, ∑ z : γ, Q (x, y, z) := by
            rw [Fintype.sum_prod_type]
            simp_rw [Fintype.sum_prod_type]
        _ = ∑ z : γ, ∑ x : α, ∑ y : β, Q (x, y, z) := by
            simp_rw [Finset.sum_comm (s := (univ : Finset β)) (t := (univ : Finset γ))]
            rw [Finset.sum_comm]
        _ = ∑ z : γ, PZ z := by
            apply Finset.sum_congr rfl
            intro z _
            by_cases hz : PZ z = 0
            · simp [Q, hz]
            · simp only [Q, hz, ↓reduceIte]
              have : ∀ x : α, ∑ y : β, PX (x, z) * PY (y, z) / PZ z =
                  PX (x, z) * (∑ y : β, PY (y, z)) / PZ z := by
                intro x
                rw [← Finset.sum_div, ← Finset.mul_sum]
              simp_rw [this, hsum_PY z, mul_div_cancel_right₀ _ hz, hsum_PX z]
        _ = 1 := hPZ.2
  have habs : ∀ p, P p > 0 → Q p > 0 := by
    intro p hp
    have h1 : 0 < PX (p.1, p.2.2) := lt_of_lt_of_le hp (hPX_ge p)
    have h2 : 0 < PY (p.2.1, p.2.2) := lt_of_lt_of_le hp (hPY_ge p)
    have h3 : 0 < PZ p.2.2 := lt_of_lt_of_le hp (hPZ_ge p)
    simp only [Q, h3.ne', ↓reduceIte]
    positivity
  have hKL := natKL_nonneg hP hQ_prob habs
  -- Expand `natKL P Q = H(X, Z) + H(Y, Z) - H(X, Y, Z) - H(Z)`
  have hexp : natKL P Q = natEntropy PX + natEntropy PY - natEntropy P - natEntropy PZ := by
    unfold natKL natEntropy
    have hterm : ∀ p : α × β × γ, P p * Real.log (P p / Q p) =
        P p * Real.log (P p) - P p * Real.log (PX (p.1, p.2.2)) -
        P p * Real.log (PY (p.2.1, p.2.2)) + P p * Real.log (PZ p.2.2) := by
      intro p
      by_cases hp : P p = 0
      · simp [hp]
      · have hpos : 0 < P p := lt_of_le_of_ne (hP.1 p) (Ne.symm hp)
        have h1 : 0 < PX (p.1, p.2.2) := lt_of_lt_of_le hpos (hPX_ge p)
        have h2 : 0 < PY (p.2.1, p.2.2) := lt_of_lt_of_le hpos (hPY_ge p)
        have h3 : 0 < PZ p.2.2 := lt_of_lt_of_le hpos (hPZ_ge p)
        simp only [Q, h3.ne', ↓reduceIte]
        rw [Real.log_div hpos.ne' (div_pos (mul_pos h1 h2) h3).ne',
            Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hPX_sum : ∑ p : α × β × γ, P p * Real.log (PX (p.1, p.2.2)) =
        ∑ xz : α × γ, PX xz * Real.log (PX xz) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : α × β × γ => (p.1, p.2.2))
        (s := (univ : Finset (α × β × γ))) (t := (univ : Finset (α × γ))) (fun _ _ => mem_univ _)]
      apply Finset.sum_congr rfl
      intro xz _
      rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2]), ← Finset.sum_mul]
      rfl
    have hPY_sum : ∑ p : α × β × γ, P p * Real.log (PY (p.2.1, p.2.2)) =
        ∑ yz : β × γ, PY yz * Real.log (PY yz) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : α × β × γ => (p.2.1, p.2.2))
        (s := (univ : Finset (α × β × γ))) (t := (univ : Finset (β × γ))) (fun _ _ => mem_univ _)]
      apply Finset.sum_congr rfl
      intro yz _
      rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2]), ← Finset.sum_mul]
      rfl
    have hPZ_sum : ∑ p : α × β × γ, P p * Real.log (PZ p.2.2) =
        ∑ z : γ, PZ z * Real.log (PZ z) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : α × β × γ => p.2.2)
        (s := (univ : Finset (α × β × γ))) (t := (univ : Finset γ)) (fun _ _ => mem_univ _)]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2]), ← Finset.sum_mul]
      rfl
    rw [hPX_sum, hPY_sum, hPZ_sum]
    ring
  linarith

lemma discEntropy_submodular {q : ℕ} (hq : 2 ≤ q) {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {P : α × β × γ → ℝ} (hP : IsProbDist P) :
    discEntropy q P + discEntropy q (pushforward (fun p : α × β × γ => p.2.2) P) ≤
      discEntropy q (pushforward (fun p : α × β × γ => (p.1, p.2.2)) P) +
      discEntropy q (pushforward (fun p : α × β × γ => (p.2.1, p.2.2)) P) := by
  have hlog := logq_pos_base hq
  simp only [discEntropy_eq_natEntropy_div, ← add_div]
  exact div_le_div_of_nonneg_right (natEntropy_submodular hP) hlog.le

/-- Concavity of `natEntropy` for finite mixtures: `H(∑ w_i P_i) ≥ ∑ w_i H(P_i)`. -/
lemma natEntropy_concave {ι α : Type*} [Fintype ι] [Fintype α]
    {w : ι → ℝ} (hw : IsProbDist w) {P : ι → α → ℝ} (hP : ∀ i, IsProbDist (P i)) :
    ∑ i : ι, w i * natEntropy (P i) ≤ natEntropy (fun a => ∑ i : ι, w i * P i a) := by
  let Pbar : α → ℝ := fun a => ∑ i : ι, w i * P i a
  have hPbar : IsProbDist Pbar := by
    refine ⟨fun a => Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hP i).1 a), ?_⟩
    calc ∑ a : α, ∑ i : ι, w i * P i a
        = ∑ i : ι, w i * ∑ a : α, P i a := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = ∑ i : ι, w i * 1 := by simp_rw [(hP _).2]
      _ = 1 := by simp [hw.2]
  have hKL : ∀ i : ι, w i > 0 → 0 ≤ natKL (P i) Pbar := by
    intro i hwi
    apply natKL_nonneg (hP i) hPbar
    intro a hPa
    calc 0 < w i * P i a := mul_pos hwi hPa
      _ ≤ ∑ j : ι, w j * P j a :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hw.1 j) ((hP j).1 a)) (mem_univ i)
  have hsum_nonneg : 0 ≤ ∑ i : ι, w i * natKL (P i) Pbar := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hwi : w i = 0
    · simp [hwi]
    · exact mul_nonneg (hw.1 i) (hKL i (lt_of_le_of_ne (hw.1 i) (Ne.symm hwi)))
  have hid : ∑ i : ι, w i * natKL (P i) Pbar = natEntropy Pbar - ∑ i : ι, w i * natEntropy (P i) := by
    unfold natKL natEntropy
    have h1 : ∀ i : ι, w i * ∑ a : α, P i a * Real.log (P i a / Pbar a) =
        w i * (∑ a : α, P i a * Real.log (P i a)) -
        w i * (∑ a : α, P i a * Real.log (Pbar a)) := by
      intro i
      by_cases hwi : w i = 0
      · simp [hwi]
      · have hwpos : 0 < w i := lt_of_le_of_ne (hw.1 i) (Ne.symm hwi)
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        by_cases hPa : P i a = 0
        · simp [hPa]
        · have hPapos : 0 < P i a := lt_of_le_of_ne ((hP i).1 a) (Ne.symm hPa)
          have hPbarpos : 0 < Pbar a :=
            lt_of_lt_of_le (mul_pos hwpos hPapos)
              (Finset.single_le_sum (fun j _ => mul_nonneg (hw.1 j) ((hP j).1 a)) (mem_univ i))
          rw [Real.log_div hPapos.ne' hPbarpos.ne']; ring
    simp_rw [h1, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    have h2 : ∑ i : ι, w i * ∑ a : α, P i a * Real.log (Pbar a) =
        ∑ a : α, Pbar a * Real.log (Pbar a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      rfl
    rw [h2]
    ring
  linarith

/-- Strict concavity of `natEntropy`: if two positive-weight mixture components differ, then
`∑ w_i H(P_i) < H(∑ w_i P_i)` strictly (assuming `Pbar > 0` everywhere, or on their union). -/
lemma natEntropy_strict_concave {ι α : Type*} [Fintype ι] [Fintype α]
    {w : ι → ℝ} (hw : IsProbDist w) {P : ι → α → ℝ} (hP : ∀ i, IsProbDist (P i))
    {i₁ i₂ : ι} (hw1 : 0 < w i₁) (hw2 : 0 < w i₂) (hne : P i₁ ≠ P i₂)
    (hPbar_pos : ∀ a, 0 < ∑ i : ι, w i * P i a) :
    ∑ i : ι, w i * natEntropy (P i) < natEntropy (fun a => ∑ i : ι, w i * P i a) := by
  let Pbar : α → ℝ := fun a => ∑ i : ι, w i * P i a
  have hPbar : IsProbDist Pbar := by
    refine ⟨fun a => (hPbar_pos a).le, ?_⟩
    calc ∑ a : α, ∑ i : ι, w i * P i a
        = ∑ i : ι, w i * ∑ a : α, P i a := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      _ = ∑ i : ι, w i * 1 := by simp_rw [(hP _).2]
      _ = 1 := by simp [hw.2]
  have hne_bar : P i₁ ≠ Pbar ∨ P i₂ ≠ Pbar := by
    by_contra h
    push Not at h
    exact hne (h.1.trans h.2.symm)
  have hsum_pos : 0 < ∑ i : ι, w i * natKL (P i) Pbar := by
    have hnonneg : ∀ i ∈ (univ : Finset ι), 0 ≤ w i * natKL (P i) Pbar := by
      intro i _
      exact mul_nonneg (hw.1 i) (natKL_nonneg (hP i) hPbar (fun a _ => hPbar_pos a))
    rcases hne_bar with h1 | h2
    · exact Finset.sum_pos' hnonneg ⟨i₁, mem_univ _,
        mul_pos hw1 (natKL_pos_of_ne (hP i₁) hPbar hPbar_pos h1)⟩
    · exact Finset.sum_pos' hnonneg ⟨i₂, mem_univ _,
        mul_pos hw2 (natKL_pos_of_ne (hP i₂) hPbar hPbar_pos h2)⟩
  have hid : ∑ i : ι, w i * natKL (P i) Pbar = natEntropy Pbar - ∑ i : ι, w i * natEntropy (P i) := by
    unfold natKL natEntropy
    have h1 : ∀ i : ι, w i * ∑ a : α, P i a * Real.log (P i a / Pbar a) =
        w i * (∑ a : α, P i a * Real.log (P i a)) -
        w i * (∑ a : α, P i a * Real.log (Pbar a)) := by
      intro i
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      by_cases hPa : P i a = 0
      · simp [hPa]
      · have hPapos : 0 < P i a := lt_of_le_of_ne ((hP i).1 a) (Ne.symm hPa)
        rw [Real.log_div hPapos.ne' (hPbar_pos a).ne']; ring
    simp_rw [h1, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    have h2 : ∑ i : ι, w i * ∑ a : α, P i a * Real.log (Pbar a) =
        ∑ a : α, Pbar a * Real.log (Pbar a) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      rfl
    rw [h2]
    ring
  linarith

/-- Uniform continuity of `discEntropy q` on the probability simplex with respect to `tvDist`. -/
lemma discEntropy_uniformContinuous_simplex {q : ℕ} (hq : 2 ≤ q) {α : Type*} [Fintype α] :
    ∀ ε > 0, ∃ δ > 0, ∀ P Q : α → ℝ, IsProbDist P → IsProbDist Q →
      tvDist P Q ≤ δ → |discEntropy q P - discEntropy q Q| ≤ ε := by
  intro ε hε
  -- The simplex `{P : α → ℝ | IsProbDist P}` is compact in `α → ℝ` (closed subset of `[0, 1]^α`),
  -- and `discEntropy q` is continuous on `α → ℝ`.
  let K : Set (α → ℝ) := {P | IsProbDist P}
  have hK_compact : IsCompact K := by
    have hsub : K ⊆ Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1) := by
      intro P hP x _
      refine ⟨hP.1 x, ?_⟩
      calc P x ≤ ∑ y : α, P y := Finset.single_le_sum (fun y _ => hP.1 y) (mem_univ x)
        _ = 1 := hP.2
    have hclosed : IsClosed K := by
      have h1 : IsClosed {P : α → ℝ | ∀ x : α, 0 ≤ P x} := by
        have : {P : α → ℝ | ∀ x : α, 0 ≤ P x} = ⋂ x : α, {P : α → ℝ | 0 ≤ P x} := by
          ext P; simp
        rw [this]
        exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
      have h2 : IsClosed {P : α → ℝ | ∑ x : α, P x = 1} := by
        have hsum_cont : ∀ s : Finset α, Continuous (fun P : α → ℝ => ∑ x ∈ s, P x) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact continuous_const
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (continuous_apply a).add ih
        exact isClosed_eq (hsum_cont univ) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hcont : Continuous (discEntropy q (α := α)) := by
    unfold discEntropy logq
    apply Continuous.neg
    have hterm : ∀ x : α, Continuous fun P : α → ℝ => P x * (Real.log (P x) / Real.log (q : ℝ)) := by
      intro x
      have hmul : Continuous fun P : α → ℝ => P x * Real.log (P x) :=
        Real.continuous_mul_log.comp (continuous_apply x)
      have heq : (fun P : α → ℝ => P x * (Real.log (P x) / Real.log (q : ℝ))) =
          fun P : α → ℝ => (P x * Real.log (P x)) / Real.log (q : ℝ) := by
        ext P; ring
      rw [heq]
      exact hmul.div_const _
    have hsum : ∀ s : Finset α, Continuous fun P : α → ℝ =>
        ∑ x ∈ s, P x * (Real.log (P x) / Real.log (q : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm a).add ih
    exact hsum univ
  have huc := hK_compact.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  refine ⟨δ / 4, by positivity, ?_⟩
  intro P Q hP hQ htv
  have hdist : dist P Q < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro x
    rw [Real.dist_eq]
    have hle : |P x - Q x| ≤ 2 * tvDist P Q := by
      unfold tvDist
      have : |P x - Q x| ≤ ∑ y : α, |P y - Q y| :=
        Finset.single_le_sum (f := fun y : α => |P y - Q y|) (fun y _ => abs_nonneg _) (mem_univ x)
      linarith
    linarith
  exact (hδ P hP Q hQ hdist).le

/-! ### Hoeffding's Inequality on Finite Product Spaces -/

/-- Auxiliary Hoeffding MGF bound: for a single `[0, 1]`-valued variable `f` under `P`,
`∑ P(x) exp(λ (f(x) - μ)) ≤ exp(λ^2 / 8)`. -/
private lemma hoeffding_mgf_unit {α : Type*} [Fintype α] {P : α → ℝ} (hP : IsProbDist P)
    {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (lam : ℝ) :
    ∑ x : α, P x * Real.exp (lam * (f x - ∑ y : α, P y * f y)) ≤
      Real.exp (lam ^ 2 / 8) := by
  let μ := ∑ y : α, P y * f y
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun y _ => mul_nonneg (hP.1 y) (hf0 y)
  have hμ1 : μ ≤ 1 := by
    calc μ = ∑ y : α, P y * f y := rfl
      _ ≤ ∑ y : α, P y * 1 := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hf1 y) (hP.1 y)
      _ = 1 := by simp [hP.2]
  -- By convexity of `exp`, `exp(lam * u) ≤ (1 - u) * exp 0 + u * exp lam` for `u ∈ [0, 1]`
  have hconv : ∀ x : α, Real.exp (lam * f x) ≤ (1 - f x) + f x * Real.exp lam := by
    intro x
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ lam)
      (sub_nonneg.mpr (hf1 x)) (hf0 x) (by ring)
    simpa [smul_eq_mul, mul_comm (f x) lam] using h
  have hsum_le : ∑ x : α, P x * Real.exp (lam * f x) ≤ (1 - μ) + μ * Real.exp lam := by
    calc ∑ x : α, P x * Real.exp (lam * f x)
        ≤ ∑ x : α, P x * ((1 - f x) + f x * Real.exp lam) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hconv x) (hP.1 x)
      _ = (∑ x : α, P x) - (∑ x : α, P x * f x) + (∑ x : α, P x * f x) * Real.exp lam := by
          simp_rw [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← mul_assoc, ← Finset.sum_mul]
      _ = (1 - μ) + μ * Real.exp lam := by rw [hP.2]
  have hfactor : ∑ x : α, P x * Real.exp (lam * (f x - μ)) =
      Real.exp (-lam * μ) * ∑ x : α, P x * Real.exp (lam * f x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← mul_assoc, mul_comm (Real.exp (-lam * μ)), mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hfactor]
  -- Now prove `exp(-lam * μ) * ((1 - μ) + μ * exp lam) ≤ exp(lam^2 / 8)` via `L(h) = -h μ + ln(1 - μ + μ e^h)`
  have hpos : ∀ h : ℝ, 0 < (1 - μ) + μ * Real.exp h := by
    intro h
    by_cases hμz : μ = 0
    · simp [hμz]
    · have hμp : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
      have : 0 < μ * Real.exp h := mul_pos hμp (Real.exp_pos h)
      linarith
  have hL_bound : ∀ h : ℝ, -h * μ + Real.log ((1 - μ) + μ * Real.exp h) ≤ h ^ 2 / 8 := by
    intro h
    -- Let `g(u) = u^2/8 + u*μ - ln(1 - μ + μ e^u)`. We have `g(0) = 0, g'(0) = 0, g''(u) ≥ 0`.
    let g : ℝ → ℝ := fun u => u ^ 2 / 8 + u * μ - Real.log ((1 - μ) + μ * Real.exp u)
    let g' : ℝ → ℝ := fun u => u / 4 + μ - μ * Real.exp u / ((1 - μ) + μ * Real.exp u)
    have hdg : ∀ u : ℝ, HasDerivAt g (g' u) u := by
      intro u
      have hd1 : HasDerivAt (fun x => x ^ 2 / 8) (u / 4) u := by
        have := ((hasDerivAt_pow 2 u).div_const 8)
        convert this using 1; ring
      have hd2 : HasDerivAt (fun x => x * μ) μ u := by
        simpa using (hasDerivAt_id u).mul_const μ
      have hd3 : HasDerivAt (fun x => (1 - μ) + μ * Real.exp x) (μ * Real.exp u) u :=
        ((Real.hasDerivAt_exp u).const_mul μ).const_add (1 - μ)
      exact (hd1.add hd2).sub (hd3.log (hpos u).ne')
    have hdg' : ∀ u : ℝ, HasDerivAt g'
        (1 / 4 - ((1 - μ) * (μ * Real.exp u)) / ((1 - μ) + μ * Real.exp u) ^ 2) u := by
      intro u
      have hd1 : HasDerivAt (fun x => x / 4) (1 / 4) u := by
        simpa using (hasDerivAt_id u).div_const 4
      have hd2 : HasDerivAt (fun _ => μ) 0 u := hasDerivAt_const u μ
      have hnum : HasDerivAt (fun x => μ * Real.exp x) (μ * Real.exp u) u := by
        simpa using (Real.hasDerivAt_exp u).const_mul μ
      have hden : HasDerivAt (fun x => (1 - μ) + μ * Real.exp x) (μ * Real.exp u) u :=
        hnum.const_add (1 - μ)
      have hd3 := hnum.div hden (hpos u).ne'
      convert (hd1.add hd2).sub hd3 using 1
      field_simp [(hpos u).ne']
      ring
    have hg'_mono : Monotone g' := by
      apply monotone_of_deriv_nonneg (fun u => (hdg' u).differentiableAt)
      intro u
      rw [(hdg' u).deriv]
      have ha : 0 ≤ 1 - μ := by linarith
      have hb : 0 ≤ μ * Real.exp u := mul_nonneg hμ0 (Real.exp_pos u).le
      have hsq : 4 * ((1 - μ) * (μ * Real.exp u)) ≤ ((1 - μ) + μ * Real.exp u) ^ 2 := by
        nlinarith [sq_nonneg ((1 - μ) - μ * Real.exp u)]
      have hden_pos : 0 < ((1 - μ) + μ * Real.exp u) ^ 2 := sq_pos_of_pos (hpos u)
      rw [sub_nonneg, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hg'0 : g' 0 = 0 := by simp [g']
    have hg0 : g 0 = 0 := by simp [g]
    have hg_nonneg : 0 ≤ g h := by
      rcases le_total 0 h with hh | hh
      · have hmono : MonotoneOn g (Set.Icc 0 h) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
            (fun u _ => (hdg u).continuousAt.continuousWithinAt)
            (fun u _ => (hdg u).differentiableAt.differentiableWithinAt)
          intro u hu
          rw [interior_Icc] at hu
          rw [(hdg u).deriv, ← hg'0]
          exact hg'_mono hu.1.le
        rw [← hg0]
        exact hmono (Set.left_mem_Icc.mpr hh) (Set.right_mem_Icc.mpr hh) hh
      · have hanti : AntitoneOn g (Set.Icc h 0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc h 0)
            (fun u _ => (hdg u).continuousAt.continuousWithinAt)
            (fun u _ => (hdg u).differentiableAt.differentiableWithinAt)
          intro u hu
          rw [interior_Icc] at hu
          rw [(hdg u).deriv, ← hg'0]
          exact hg'_mono hu.2.le
        rw [← hg0]
        exact hanti (Set.left_mem_Icc.mpr hh) (Set.right_mem_Icc.mpr hh) hh
    dsimp only [g] at hg_nonneg
    linarith
  calc Real.exp (-lam * μ) * ∑ x : α, P x * Real.exp (lam * f x)
      ≤ Real.exp (-lam * μ) * ((1 - μ) + μ * Real.exp lam) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    _ = Real.exp (-lam * μ + Real.log ((1 - μ) + μ * Real.exp lam)) := by
        rw [Real.exp_add, Real.exp_log (hpos lam)]
    _ ≤ Real.exp (lam ^ 2 / 8) := Real.exp_le_exp.mpr (hL_bound lam)

/-- Hoeffding's upper-tail inequality on a finite product space for `[a, b]`-valued functions. -/
theorem hoeffding_prod_upper {m : ℕ} (hm : 0 < m) {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, α i → ℝ) (hP : ∀ i, IsProbDist (P i))
    (f : ∀ i, α i → ℝ) {a b : ℝ} (hab : a < b)
    (hfa : ∀ i x, a ≤ f i x) (hfb : ∀ i x, f i x ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ : ℝ := ∑ i : Fin m, ∑ x : α i, P i x * f i x
    (∑ x : ∀ i, α i, if t ≤ (∑ i, f i (x i)) - μ then ∏ i, P i (x i) else 0)
      ≤ Real.exp (- 2 * t ^ 2 / ((m : ℝ) * (b - a) ^ 2)) := by
  intro μ
  have hba : 0 < b - a := sub_pos.mpr hab
  have hm_pos : (0 : ℝ) < m := by positivity
  let lam : ℝ := 4 * t / ((m : ℝ) * (b - a) ^ 2)
  have hlam : 0 ≤ lam := by positivity
  -- Chernoff bound
  have hchernoff :
      (∑ x : ∀ i, α i, if t ≤ (∑ i, f i (x i)) - μ then ∏ i, P i (x i) else 0) ≤
      Real.exp (-lam * t) * ∑ x : ∀ i, α i, (∏ i, P i (x i)) *
        Real.exp (lam * ((∑ i, f i (x i)) - μ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have hprod_nn : 0 ≤ ∏ i : Fin m, P i (x i) := Finset.prod_nonneg fun i _ => (hP i).1 (x i)
    split_ifs with h
    · have hle : 1 ≤ Real.exp (-lam * t) * Real.exp (lam * ((∑ i, f i (x i)) - μ)) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        nlinarith
      nlinarith
    · positivity
  -- Factor the MGF across coordinates
  have hmgf : ∑ x : ∀ i, α i, (∏ i, P i (x i)) * Real.exp (lam * ((∑ i, f i (x i)) - μ)) ≤
      Real.exp ((m : ℝ) * (lam * (b - a)) ^ 2 / 8) := by
    have hfact : ∑ x : ∀ i, α i, (∏ i, P i (x i)) * Real.exp (lam * ((∑ i, f i (x i)) - μ)) =
        ∏ i : Fin m, ∑ y : α i, P i y *
          Real.exp ((lam * (b - a)) * ((f i y - a) / (b - a) -
            ∑ z : α i, P i z * ((f i z - a) / (b - a)))) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      have hsub : ∀ i : Fin m,
          (lam * (b - a)) * ((f i (x i) - a) / (b - a) -
            ∑ z : α i, P i z * ((f i z - a) / (b - a))) =
          lam * (f i (x i) - ∑ z : α i, P i z * f i z) := by
        intro i
        have h1 : ∑ z : α i, P i z * ((f i z - a) / (b - a)) =
            ((∑ z : α i, P i z * f i z) - a) / (b - a) := by
          simp_rw [← mul_div_assoc, mul_sub]
          rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, (hP i).2, one_mul]
        rw [h1]
        field_simp [hba.ne']
        ring
      dsimp only [μ]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact (hsub i).symm
    rw [hfact]
    calc ∏ i : Fin m, ∑ y : α i, P i y *
            Real.exp ((lam * (b - a)) * ((f i y - a) / (b - a) -
              ∑ z : α i, P i z * ((f i z - a) / (b - a))))
        ≤ ∏ _i : Fin m, Real.exp ((lam * (b - a)) ^ 2 / 8) := by
          have hnn : ∀ i : Fin m, 0 ≤ ∑ y : α i, P i y *
              Real.exp ((lam * (b - a)) * ((f i y - a) / (b - a) -
                ∑ z : α i, P i z * ((f i z - a) / (b - a)))) := fun i =>
            Finset.sum_nonneg fun y _ => mul_nonneg ((hP i).1 y) (Real.exp_pos _).le
          have hle : ∀ i : Fin m, ∑ y : α i, P i y *
              Real.exp ((lam * (b - a)) * ((f i y - a) / (b - a) -
                ∑ z : α i, P i z * ((f i z - a) / (b - a)))) ≤
              Real.exp ((lam * (b - a)) ^ 2 / 8) := fun i =>
            hoeffding_mgf_unit (hP i)
              (fun y => div_nonneg (sub_nonneg.mpr (hfa i y)) hba.le)
              (fun y => (div_le_one hba).mpr (sub_le_sub_right (hfb i y) a)) _
          have hprod_le : ∀ s : Finset (Fin m),
              ∏ i ∈ s, ∑ y : α i, P i y *
                Real.exp ((lam * (b - a)) * ((f i y - a) / (b - a) -
                  ∑ z : α i, P i z * ((f i z - a) / (b - a)))) ≤
              ∏ _i ∈ s, Real.exp ((lam * (b - a)) ^ 2 / 8) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert i s hi ih =>
              rw [Finset.prod_insert hi, Finset.prod_insert hi]
              exact mul_le_mul (hle i) ih
                (Finset.prod_nonneg fun j _ => hnn j) (Real.exp_pos _).le
          exact hprod_le univ
      _ = Real.exp ((m : ℝ) * (lam * (b - a)) ^ 2 / 8) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  calc (∑ x : ∀ i, α i, if t ≤ (∑ i, f i (x i)) - μ then ∏ i, P i (x i) else 0)
      ≤ Real.exp (-lam * t) * Real.exp ((m : ℝ) * (lam * (b - a)) ^ 2 / 8) :=
        hchernoff.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    _ = Real.exp (- 2 * t ^ 2 / ((m : ℝ) * (b - a) ^ 2)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [lam]
        field_simp [hm_pos.ne', hba.ne']
        ring

/-- Hoeffding's lower-tail inequality on a finite product space. -/
theorem hoeffding_prod_lower {m : ℕ} (hm : 0 < m) {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, α i → ℝ) (hP : ∀ i, IsProbDist (P i))
    (f : ∀ i, α i → ℝ) {a b : ℝ} (hab : a < b)
    (hfa : ∀ i x, a ≤ f i x) (hfb : ∀ i x, f i x ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ : ℝ := ∑ i : Fin m, ∑ x : α i, P i x * f i x
    (∑ x : ∀ i, α i, if (∑ i, f i (x i)) - μ ≤ -t then ∏ i, P i (x i) else 0)
      ≤ Real.exp (- 2 * t ^ 2 / ((m : ℝ) * (b - a) ^ 2)) := by
  intro μ
  have h := hoeffding_prod_upper hm P hP (fun i x => -f i x) (neg_lt_neg hab)
    (fun i x => neg_le_neg (hfb i x)) (fun i x => neg_le_neg (hfa i x)) ht
  have hmu : ∑ i : Fin m, ∑ x : α i, P i x * (-f i x) = -μ := by
    simp [μ, mul_neg, Finset.sum_neg_distrib]
  have hba : (-a - -b) ^ 2 = (b - a) ^ 2 := by ring
  rw [hba] at h
  refine le_trans ?_ h
  apply Finset.sum_le_sum
  intro x _
  have hiff : ((∑ i : Fin m, f i (x i)) - μ ≤ -t) ↔
      (t ≤ (∑ i : Fin m, -f i (x i)) - ∑ i : Fin m, ∑ y : α i, P i y * (-f i y)) := by
    rw [hmu, Finset.sum_neg_distrib]
    constructor <;> intro hh <;> linarith
  simp only [hiff, le_rfl]

/-- Two-sided Hoeffding inequality on a finite product space. -/
theorem hoeffding_prod_abs {m : ℕ} (hm : 0 < m) {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i, α i → ℝ) (hP : ∀ i, IsProbDist (P i))
    (f : ∀ i, α i → ℝ) {a b : ℝ} (hab : a < b)
    (hfa : ∀ i x, a ≤ f i x) (hfb : ∀ i x, f i x ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    let μ : ℝ := ∑ i : Fin m, ∑ x : α i, P i x * f i x
    (∑ x : ∀ i, α i, if t ≤ |(∑ i, f i (x i)) - μ| then ∏ i, P i (x i) else 0)
      ≤ 2 * Real.exp (- 2 * t ^ 2 / ((m : ℝ) * (b - a) ^ 2)) := by
  intro μ
  have hup := hoeffding_prod_upper hm P hP f hab hfa hfb ht
  have hlo := hoeffding_prod_lower hm P hP f hab hfa hfb ht
  have hsplit : (∑ x : ∀ i, α i, if t ≤ |(∑ i, f i (x i)) - μ| then ∏ i, P i (x i) else 0) ≤
      (∑ x : ∀ i, α i, if t ≤ (∑ i, f i (x i)) - μ then ∏ i, P i (x i) else 0) +
      (∑ x : ∀ i, α i, if (∑ i, f i (x i)) - μ ≤ -t then ∏ i, P i (x i) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hnn : 0 ≤ ∏ i : Fin m, P i (x i) := Finset.prod_nonneg fun i _ => (hP i).1 (x i)
    by_cases h1 : t ≤ (∑ i, f i (x i)) - μ
    · have ha : t ≤ |(∑ i, f i (x i)) - μ| := h1.trans (le_abs_self _)
      simp only [ha, h1, ↓reduceIte]
      split_ifs <;> linarith
    · by_cases h2 : (∑ i, f i (x i)) - μ ≤ -t
      · have ha : t ≤ |(∑ i, f i (x i)) - μ| := by
          rw [le_abs]; right; linarith
        simp only [ha, h1, h2, ↓reduceIte, zero_add, le_rfl]
      · have ha : ¬ (t ≤ |(∑ i, f i (x i)) - μ|) := by
          rw [le_abs]; push Not; exact ⟨lt_of_not_ge h1, by linarith⟩
        simp [ha, h1, h2]
  linarith

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
