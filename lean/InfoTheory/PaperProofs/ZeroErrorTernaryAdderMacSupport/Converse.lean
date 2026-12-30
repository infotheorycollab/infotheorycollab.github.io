import Mathlib.Analysis.Calculus.MeanValue
import InfoTheory.Bridge.Mathlib
import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.Bridge.Coding
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Defs
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Constants
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.BinaryConverse

/-!
# Unconditional Ternary Adder MAC Converse (Theorem 1)

Formalizes Theorem 1 (`thm:converse`, Section III & Appendix B) of
"Two-Sided Bounds and Small-Blocklength Optima for the Zero-Error Ternary Adder Channel":
- Bound 1 (four-way `(X+Y, X+2·1-Y)` sum/difference symmetrization):
  `log₂(|A|·|B|) ≤ ∑ i, (F(r_i) - u_i / 2)`.
- Bound 2 (middle-symbol mask revelation):
  assuming `C_0^{(2)} ≤ 3/2 - δ`, `log₂(|A|·|B|) ≤ ∑ i, (F(r_i) - u_i / 2 + h₂(x_i) - u_i - δ v_i)`.
- Theorem 1(a) (`ternary_reduction_bound` and `ternary_strict_separation_of_binary`):
  mixing with `λ ∈ [0, 1]` bounds `C_0^{(3)}` by `sup_{0 ≤ x ≤ y ≤ 1} Φ_λ(x, y)`,
  and `C_0^{(2)} < 3/2` implies `C_0^{(3)} < C_Sh^{(3)}`.
- Theorem 1(b) (`ternary_unconditional_converse`):
  five-region analytic verification at `δ = 0.019`, `λ = 0.02` paired with Lemma 1
  (`binary_adder_converse`) proves `C_0^{(3)} ≤ 2.27137 < C_Sh^{(3)}`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac

/-! ### Elementary analytic helpers for `F_func` and `h₂(x) - c·x` -/

/-- `F(a*) = C_Sh^{(3)}`. -/
lemma F_func_aStar : F_func aStar = Csh3 := by
  have ha0 : 0 < aStar := by linarith [aStar_gt]
  have ha1 : 0 < 1 - aStar := by linarith [aStar_lt]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h1ma : 1 - aStar = 2 - Real.sqrt 2 := by unfold aStar; ring
  have hprod : aStar * (2 + 2 * Real.sqrt 2) = 2 := by unfold aStar; nlinarith
  have hprod2 : (1 - aStar) * (2 + 2 * Real.sqrt 2) = 2 * Real.sqrt 2 := by rw [h1ma]; nlinarith
  have hden : (0 : ℝ) < 2 + 2 * Real.sqrt 2 := by positivity
  have hlog_a : log2 aStar = 1 - Csh3 := by
    have h : aStar = 2 / (2 + 2 * Real.sqrt 2) := by field_simp; linarith
    rw [h]; unfold Csh3 log2
    rw [Real.log_div (by norm_num) hden.ne', sub_div, div_self (ne_of_gt ln2_pos)]
  have hlog_1ma : log2 (1 - aStar) = 3 / 2 - Csh3 := by
    have h : 1 - aStar = (2 * Real.sqrt 2) / (2 + 2 * Real.sqrt 2) := by field_simp; linarith
    rw [h]; unfold Csh3 log2
    rw [Real.log_div (by positivity) hden.ne', Real.log_mul (by norm_num) hsq_pos.ne',
        Real.log_sqrt (by norm_num)]
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt ln2_pos
    field_simp; ring
  unfold F_func binaryEntropy negPLogP
  rw [if_neg (not_le_of_gt ha0), if_neg (not_le_of_gt ha1), hlog_a, hlog_1ma]
  ring

/-- Quadratic concavity bound: `F(r) ≤ C_Sh^{(3)} - 2.88 * (r - a*)²` for all `r ∈ [0, 1]`. -/
lemma F_func_le_quad {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    F_func r ≤ Csh3 - (288 : ℝ) / 100 * (r - aStar) ^ 2 := by
  -- Use `klDivergence_bernoulli_ge`!
  -- Notice `F(a*) - F(r) = D(Bern(r) ‖ Bern(a*))`!
  -- WAIT A SECOND!! Check that identity!!
  -- `D(Bern(r) ‖ Bern(a*)) = -h₂(r) - r log₂ a* - (1-r) log₂(1-a*)`
  -- `= -h₂(r) - r(1 - Csh3) - (1-r)(3/2 - Csh3)`
  -- `= Csh3 - (h₂(r) + 3/2 - r/2) = Csh3 - F(r)`!!
  -- AND by Pinsker (`pinsker_bool`), `D(Bern(r) ‖ Bern(a*)) ≥ (2 / ln 2) * (r - a*)² > 2.88 * (r - a*)²`!!
  -- ZERO DERIVATIVES NEEDED!!
  have ha0 : 0 < aStar := by linarith [aStar_gt]
  have ha1 : aStar < 1 := by linarith [aStar_lt]
  have h1ma : 0 < 1 - aStar := by linarith
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hden : (0 : ℝ) < 2 + 2 * Real.sqrt 2 := by positivity
  have hlog_a : log2 aStar = 1 - Csh3 := by
    have h : aStar = 2 / (2 + 2 * Real.sqrt 2) := by
      unfold aStar; field_simp; nlinarith
    rw [h]; unfold Csh3 log2
    rw [Real.log_div (by norm_num) hden.ne', sub_div, div_self (ne_of_gt ln2_pos)]
  have hlog_1ma : log2 (1 - aStar) = 3 / 2 - Csh3 := by
    have h : 1 - aStar = (2 * Real.sqrt 2) / (2 + 2 * Real.sqrt 2) := by
      unfold aStar; field_simp; nlinarith
    rw [h]; unfold Csh3 log2
    rw [Real.log_div (by positivity) hden.ne', Real.log_mul (by norm_num) hsq_pos.ne',
        Real.log_sqrt (by norm_num)]
    have hln2 : Real.log 2 ≠ 0 := ne_of_gt ln2_pos
    field_simp; ring
  -- Exact identity: `klDivergence (Bern r) (Bern aStar) = Csh3 - F_func r`
  have hkl_eq : klDivergence (ProbDist.bernoulli r hr0 hr1) (ProbDist.bernoulli aStar ha0.le ha1.le) =
      Csh3 - F_func r := by
    unfold klDivergence F_func binaryEntropy negPLogP ProbDist.bernoulli
    rw [Fintype.sum_bool]; dsimp
    have hterm : ∀ (x q : ℝ), 0 ≤ x → 0 < q →
        (if x ≤ 0 then 0 else x * log2 (x / q)) + (if x ≤ 0 then 0 else -x * log2 x) = -x * log2 q := by
      intro x q hx hq
      by_cases hx0 : x ≤ 0
      · have hxe : x = 0 := le_antisymm hx0 hx; simp [hx0, hxe]
      · rw [if_neg hx0, if_neg hx0]
        have hxp : 0 < x := lt_of_not_ge hx0
        have hdiv : log2 (x / q) = log2 x - log2 q := by
          unfold log2; rw [Real.log_div hxp.ne' hq.ne', sub_div]
        rw [hdiv]; ring
    have h1 := hterm r aStar hr0 ha0
    have h2 := hterm (1 - r) (1 - aStar) (by linarith) h1ma
    rw [hlog_a] at h1; rw [hlog_1ma] at h2
    linarith
  -- Apply `pinsker_bool`: `klDivergence (Bern r) (Bern aStar) ≥ (2 / ln 2) * (r - aStar)²`
  have hpinsk : (2 / Real.log 2) * (r - aStar) ^ 2 ≤ Csh3 - F_func r := by
    rw [← hkl_eq]
    have hac : AbsCont (ProbDist.bernoulli r hr0 hr1) (ProbDist.bernoulli aStar ha0.le ha1.le) := by
      intro b hb; cases b <;> dsimp [ProbDist.bernoulli] at hb <;> linarith
    have hp := pinsker_bool (ProbDist.bernoulli r hr0 hr1) (ProbDist.bernoulli aStar ha0.le ha1.le) hac
    dsimp [ProbDist.bernoulli] at hp
    rw [div_mul_eq_mul_div, div_le_iff₀ ln2_pos, mul_comm (klDivergence _ _)]
    exact hp
  have hcoeff : (288 : ℝ) / 100 < 2 / Real.log 2 := by
    have h4 := four_div_ln2_gt_576
    have : 4 / Real.log 2 = 2 * (2 / Real.log 2) := by ring
    linarith
  have hsq_nn : 0 ≤ (r - aStar) ^ 2 := sq_nonneg _
  nlinarith

/-- Gibbs bound for `h₂(x) - c * x`: for all `x ∈ [0, 1]` and `c ∈ ℝ`,
    `h₂(x) - c * x ≤ log₂(1 + 2^(-c)) ≤ 2^(-c) / ln 2`. -/
lemma binaryEntropy_sub_linear_le {x c : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryEntropy x - c * x ≤ (2 : ℝ) ^ (-c) / Real.log 2 := by
  set u : ℝ := (2 : ℝ) ^ (-c)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) (-c)
  have h1pu_pos : 0 < 1 + u := by linarith
  let q : ℝ := u / (1 + u)
  have hq0 : 0 < q := div_pos hu_pos h1pu_pos
  have h1mq : 1 - q = 1 / (1 + u) := by dsimp [q]; field_simp; ring
  have h1mq_pos : 0 < 1 - q := by rw [h1mq]; positivity
  -- `0 ≤ D(Bern(x) ‖ Bern(q)) = log₂(1 + u) - (h₂(x) - c * x)`
  have hkl_nn : 0 ≤ klDivergence (ProbDist.bernoulli x hx0 hx1) (ProbDist.bernoulli q hq0.le (by linarith)) :=
    klDivergence_nonneg _ _ (fun b hb => by cases b <;> dsimp [ProbDist.bernoulli] at hb <;> linarith)
  have hkl_eq : klDivergence (ProbDist.bernoulli x hx0 hx1) (ProbDist.bernoulli q hq0.le (by linarith)) =
      log2 (1 + u) - (binaryEntropy x - c * x) := by
    unfold klDivergence binaryEntropy negPLogP ProbDist.bernoulli
    rw [Fintype.sum_bool]; dsimp
    have hterm : ∀ (t s : ℝ), 0 ≤ t → 0 < s →
        (if t ≤ 0 then 0 else t * log2 (t / s)) + (if t ≤ 0 then 0 else -t * log2 t) = -t * log2 s := by
      intro t s ht hs
      by_cases ht0 : t ≤ 0
      · have hte : t = 0 := le_antisymm ht0 ht; simp [ht0, hte]
      · rw [if_neg ht0, if_neg ht0]
        have htp : 0 < t := lt_of_not_ge ht0
        have hdiv : log2 (t / s) = log2 t - log2 s := by
          unfold log2; rw [Real.log_div htp.ne' hs.ne', sub_div]
        rw [hdiv]; ring
    have h1 := hterm x q hx0 hq0
    have h2 := hterm (1 - x) (1 - q) (by linarith) h1mq_pos
    have hlog_u : log2 u = -c := by
      dsimp [u]; unfold log2
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), mul_div_cancel_right₀ _ (ne_of_gt ln2_pos)]
    have hlog_q : log2 q = -c - log2 (1 + u) := by
      dsimp [q]; unfold log2; rw [Real.log_div hu_pos.ne' h1pu_pos.ne', sub_div]; exact by
        change log2 u - log2 (1 + u) = -c - log2 (1 + u); rw [hlog_u]
    have hlog_1mq : log2 (1 - q) = -log2 (1 + u) := by
      rw [h1mq]; unfold log2; rw [Real.log_div (by norm_num) h1pu_pos.ne', Real.log_one, zero_sub, neg_div]
    rw [hlog_q] at h1; rw [hlog_1mq] at h2
    linarith
  have hlog_le : log2 (1 + u) ≤ u / Real.log 2 := by
    unfold log2
    apply div_le_div_of_nonneg_right _ ln2_pos.le
    have := Real.log_le_sub_one_of_pos h1pu_pos
    linarith
  linarith

/-- For `x ∈ (0, 1]`, `h₂(x) ≤ x * log₂(3 / x)` (since `(1 - x) ln(1/(1-x)) ≤ x` and `e < 3`). -/
lemma binaryEntropy_le_mul_log2_three_div {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    binaryEntropy x ≤ x * log2 (3 / x) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
  unfold binaryEntropy negPLogP log2
  rw [if_neg (not_le_of_gt hx0)]
  rw [Real.log_div (by norm_num) hx0.ne']
  by_cases hx_eq1 : x = 1
  · subst hx_eq1; simp only [sub_self, le_refl, ↓reduceIte, Real.log_one, zero_div, mul_zero,
      neg_zero, add_zero, sub_zero, one_mul]
    exact div_nonneg (by linarith) ln2_pos.le
  · have h1mx : 0 < 1 - x := by linarith [lt_of_le_of_ne hx1 hx_eq1]
    rw [if_neg (not_le_of_gt h1mx)]
    -- `-(1 - x) * log(1 - x) = (1 - x) * log(1 / (1 - x)) ≤ (1 - x) * (1/(1 - x) - 1) = x`
    have h2 : -(1 - x) * Real.log (1 - x) ≤ x := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
      rw [Real.log_inv] at h
      have hmul := mul_le_mul_of_nonneg_left h h1mx.le
      have hsimp : (1 - x) * ((1 - x)⁻¹ - 1) = x := by field_simp; ring
      linarith
    have hdiv : (-x * Real.log x + -(1 - x) * Real.log (1 - x)) / Real.log 2 ≤
        (x * (Real.log 3 - Real.log x)) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ ln2_pos.le
      nlinarith
    have hL : -x * (Real.log x / Real.log 2) + -(1 - x) * (Real.log (1 - x) / Real.log 2) =
        (-x * Real.log x + -(1 - x) * Real.log (1 - x)) / Real.log 2 := by ring
    have hR : x * ((Real.log 3 - Real.log x) / Real.log 2) =
        (x * (Real.log 3 - Real.log x)) / Real.log 2 := by ring
    linarith

/-! ### Bound 1: Four-way sum/difference symmetrization -/

/-- Exact four-way symmetrized mixture distribution `P̄ = (v/4, r/2, u + v/2, r/2, v/4)` on `Fin 5`. -/
noncomputable def symMix5 (u v r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) (hsum : r + u + v = 1) :
    ProbDist (Fin 5) where
  pmf
    | ⟨0, _⟩ => v / 4
    | ⟨1, _⟩ => r / 2
    | ⟨2, _⟩ => u + v / 2
    | ⟨3, _⟩ => r / 2
    | ⟨4, _⟩ => v / 4
  nonneg k := by fin_cases k <;> dsimp <;> linarith
  sum_one := by rw [Fin.sum_univ_five]; dsimp; linarith

/-- Entropy upper bound for `symMix5`: `H(P̄) ≤ F(r) - u / 2`. -/
lemma shannonEntropy_symMix5_le {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hsum : r + u + v = 1) :
    shannonEntropy (symMix5 u v r hu hv hr hsum) ≤ F_func r - u / 2 := by
  by_cases hr1 : r = 1
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    have hlog_half : log2 (1 / 2 : ℝ) = -1 := by
      unfold log2; rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, neg_div,
        div_self (ne_of_gt ln2_pos)]
    have hlog1 : log2 1 = 0 := by unfold log2; simp
    have hlog2i : log2 (2 : ℝ)⁻¹ = -1 := by rw [← one_div]; exact hlog_half
    have hL : shannonEntropy (symMix5 u v r hu hv hr hsum) = 1 := by
      unfold shannonEntropy negPLogP symMix5
      rw [Fin.sum_univ_five]
      change (if v / 4 ≤ 0 then 0 else -(v / 4) * log2 (v / 4)) +
             (if r / 2 ≤ 0 then 0 else -(r / 2) * log2 (r / 2)) +
             (if u + v / 2 ≤ 0 then 0 else -(u + v / 2) * log2 (u + v / 2)) +
             (if r / 2 ≤ 0 then 0 else -(r / 2) * log2 (r / 2)) +
             (if v / 4 ≤ 0 then 0 else -(v / 4) * log2 (v / 4)) = 1
      rw [hr1, hu0, hv0]
      simp only [zero_div, le_refl, ↓reduceIte, add_zero, zero_add, one_div,
        show ¬ ((2 : ℝ)⁻¹ ≤ 0) by norm_num, hlog2i]
      ring
    have hR : F_func r - u / 2 = 1 := by
      unfold F_func binaryEntropy negPLogP
      rw [hr1, hu0]
      simp only [sub_self, le_refl, ↓reduceIte, show ¬ ((1 : ℝ) ≤ 0) by norm_num, hlog1]
      ring
    rw [hL, hR]
  · have h1mr : 0 < 1 - r := by
      have : r ≤ 1 := by linarith
      exact sub_pos.mpr (lt_of_le_of_ne this hr1)
    set z : ℝ := v / (2 * (1 - r))
    have hz0 : 0 ≤ z := div_nonneg hv (by linarith)
    have hz_half : z ≤ 1 / 2 := by
      dsimp [z]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h1mz : 1 - z = (u + v / 2) / (1 - r) := by dsimp [z]; field_simp; linarith
    have hz_eq : (1 - r) * z = v / 2 := by dsimp [z]; field_simp
    -- Expand `H(symMix5) = h₂(r) + r + (1 - r) * (h₂(z) + z)`
    have hexact : shannonEntropy (symMix5 u v r hu hv hr hsum) =
        binaryEntropy r + r + (1 - r) * (binaryEntropy z + z) := by
      unfold shannonEntropy binaryEntropy negPLogP symMix5
      rw [Fin.sum_univ_five]; dsimp
      -- Handle `r/2` terms
      have hterm_r : 2 * (if r / 2 ≤ 0 then 0 else -(r / 2) * log2 (r / 2)) =
          (if r ≤ 0 then 0 else -r * log2 r) + r := by
        by_cases hr0 : r ≤ 0
        · have hre : r = 0 := le_antisymm hr0 hr; simp [hr0, hre]
        · have hrp : 0 < r := lt_of_not_ge hr0
          rw [if_neg (not_le_of_gt (div_pos hrp (by norm_num))), if_neg hr0]
          have hlog : log2 (r / 2) = log2 r - 1 := by
            unfold log2; rw [Real.log_div hrp.ne' (by norm_num), sub_div, div_self (ne_of_gt ln2_pos)]
          rw [hlog]; ring
      -- Handle `v/4` terms
      have hterm_v : 2 * (if v / 4 ≤ 0 then 0 else -(v / 4) * log2 (v / 4)) =
          (1 - r) * ((if z ≤ 0 then 0 else -z * log2 z) + z) - (v / 2) * log2 (1 - r) := by
        by_cases hv0 : v ≤ 0
        · have hve : v = 0 := le_antisymm hv0 hv
          have hze : z = 0 := by dsimp [z]; rw [hve]; simp
          simp [hv0, hve, hze]
        · have hvp : 0 < v := lt_of_not_ge hv0
          have hzp : 0 < z := div_pos hvp (by linarith)
          rw [if_neg (not_le_of_gt (div_pos hvp (by norm_num))), if_neg (not_le_of_gt hzp)]
          have harg : v / 4 = z * (1 - r) / 2 := by dsimp [z]; field_simp; ring
          have hlog : log2 (v / 4) = log2 z + log2 (1 - r) - 1 := by
            rw [harg]; unfold log2
            rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hzp.ne' h1mr.ne']
            have hln2 : Real.log 2 ≠ 0 := ne_of_gt ln2_pos
            field_simp
          rw [hlog]; dsimp [z]; field_simp; ring
      -- Handle `u + v/2` term
      have hterm_m : (if u + v / 2 ≤ 0 then 0 else -(u + v / 2) * log2 (u + v / 2)) =
          (1 - r) * (if 1 - z ≤ 0 then 0 else -(1 - z) * log2 (1 - z)) - (u + v / 2) * log2 (1 - r) := by
        have huv_nn : 0 ≤ u + v / 2 := by linarith
        by_cases hm0 : u + v / 2 ≤ 0
        · have hme : u + v / 2 = 0 := le_antisymm hm0 huv_nn
          have h1mze : 1 - z = 0 := by rw [h1mz, hme]; simp
          simp [hm0, hme, h1mze]
        · have hmp : 0 < u + v / 2 := lt_of_not_ge hm0
          have h1mzp : 0 < 1 - z := by rw [h1mz]; exact div_pos hmp h1mr
          rw [if_neg hm0, if_neg (not_le_of_gt h1mzp)]
          have harg : u + v / 2 = (1 - z) * (1 - r) := by rw [h1mz]; field_simp
          have hlog : log2 (u + v / 2) = log2 (1 - z) + log2 (1 - r) := by
            rw [harg]; unfold log2; rw [Real.log_mul h1mzp.ne' h1mr.ne', add_div]
          rw [hlog]; rw [h1mz]; field_simp; ring
      rw [if_neg (not_le_of_gt h1mr)]
      have hlog1mr : -(v / 2) * log2 (1 - r) + -(u + v / 2) * log2 (1 - r) = -(1 - r) * log2 (1 - r) := by
        have h1 : -(v / 2) * log2 (1 - r) + -(u + v / 2) * log2 (1 - r) =
            -(v / 2 + (u + v / 2)) * log2 (1 - r) := by ring
        rw [h1, show v / 2 + (u + v / 2) = 1 - r by linarith]
      linarith [hterm_r, hterm_v, hterm_m, hlog1mr]
    rw [hexact]
    have hhz : binaryEntropy z ≤ 1 := binaryEntropy_le_one hz0 (by linarith)
    unfold F_func
    nlinarith [hz_eq, hsum]

set_option maxHeartbeats 800000 in
/-- Bound 1 (four-way symmetrization, equation (3)):
    for any ternary UD pair `(A, B) ⊆ {0, 1, 2}^n`,
    `log₂(|A|·|B|) ≤ ∑ i, (F(r_i) - u_i / 2)`. -/
lemma ternary_bound1 {n : ℕ} {A B : Finset (Fin n → Fin 3)} (hUD : IsUD 3 n A B) :
    let p1 (i : Fin n) : ℝ := ((A.filter (fun a => (a i).val = 1)).card : ℝ) / (A.card : ℝ)
    let q1 (i : Fin n) : ℝ := ((B.filter (fun b => (b i).val = 1)).card : ℝ) / (B.card : ℝ)
    log2 ((A.card * B.card : ℕ) : ℝ) ≤
      ∑ i : Fin n, (F_func (p1 i + q1 i - 2 * p1 i * q1 i) - (p1 i * q1 i) / 2) := by
  classical
  intro p1 q1
  haveI : Nonempty {a // a ∈ A} := ⟨⟨hUD.1.choose, hUD.1.choose_spec⟩⟩
  haveI : Nonempty {b // b ∈ B} := ⟨⟨hUD.2.1.choose, hUD.2.1.choose_spec⟩⟩
  let Q : ProbDist ({a // a ∈ A} × {b // b ∈ B}) := ProbDist.uniform
  have hH_Q : shannonEntropy Q = log2 ((A.card * B.card : ℕ) : ℝ) := by
    have h1 : shannonEntropy Q = log2 (Fintype.card ({a // a ∈ A} × {b // b ∈ B}) : ℝ) :=
      (shannonEntropy_eq_log2_card_iff Q).mpr rfl
    rw [h1, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Nat.cast_mul]
  -- Define the four injective maps into `Fin n → Fin 5`
  let Z1 (ab : {a // a ∈ A} × {b // b ∈ B}) : Fin n → Fin 5 :=
    fun i => ⟨(ab.1.1 i).val + (ab.2.1 i).val, by have := (ab.1.1 i).isLt; have := (ab.2.1 i).isLt; omega⟩
  let Z2 (ab : {a // a ∈ A} × {b // b ∈ B}) : Fin n → Fin 5 :=
    fun i => ⟨(ab.1.1 i).val + (2 - (ab.2.1 i).val), by have := (ab.1.1 i).isLt; have := (ab.2.1 i).isLt; omega⟩
  let Z3 (ab : {a // a ∈ A} × {b // b ∈ B}) : Fin n → Fin 5 :=
    fun i => Fin.rev (Z1 ab i)
  let Z4 (ab : {a // a ∈ A} × {b // b ∈ B}) : Fin n → Fin 5 :=
    fun i => Fin.rev (Z2 ab i)
  have hZ1_inj : Function.Injective Z1 := by
    intro x y h
    obtain ⟨h1, h2⟩ := hUD.2.2 x.1.1 x.1.2 y.1.1 y.1.2 x.2.1 x.2.2 y.2.1 y.2.2 (fun i => by
      have := congrArg Fin.val (congr_fun h i); simpa [Z1] using this)
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hZ2_inj : Function.Injective Z2 := by
    intro x y h
    obtain ⟨h1, h2⟩ := isUD_flip_snd hUD x.1.1 x.1.2 y.1.1 y.1.2 x.2.1 x.2.2 y.2.1 y.2.2 (fun i => by
      have := congrArg Fin.val (congr_fun h i); simpa [Z2] using this)
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hZ3_inj : Function.Injective Z3 := fun x y h =>
    hZ1_inj (funext fun i => Fin.rev_injective (congr_fun h i))
  have hZ4_inj : Function.Injective Z4 := fun x y h =>
    hZ2_inj (funext fun i => Fin.rev_injective (congr_fun h i))
  -- Helper: injective map preserves entropy and subadditivity bounds by coordinate sum
  have hinj_subadd : ∀ (Z : {a // a ∈ A} × {b // b ∈ B} → (Fin n → Fin 5)),
      Function.Injective Z →
      log2 ((A.card * B.card : ℕ) : ℝ) ≤ ∑ i : Fin n, shannonEntropy (Q.map (fun ab => Z ab i)) := by
    intro Z hZ
    have hH_eq : shannonEntropy (Q.map Z) = shannonEntropy Q := by
      unfold shannonEntropy
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Z))]
      · rw [Finset.sum_image (fun x _ y _ h => hZ h)]
        apply Finset.sum_congr rfl; intro x _; congr 1
        dsimp [ProbDist.map]
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [hZ.ne hyx]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      · intro y _ hy
        have h0 : (Q.map Z).pmf y = 0 := by
          dsimp [ProbDist.map]
          exact Finset.sum_eq_zero (fun x _ => if_neg (fun h => hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, h⟩)))
        rw [h0, negPLogP_zero]
    -- Subadditivity of `shannonEntropy` on `Fin n → Fin 5`
    have hsub : ∀ (m : ℕ) (R : ProbDist (Fin m → Fin 5)),
        shannonEntropy R ≤ ∑ i : Fin m, shannonEntropy (R.map (fun f => f i)) := by
      intro m
      induction m with
      | zero =>
        intro R; have h := shannonEntropy_le_log2_card R; simp [log2] at h; simpa using h
      | succ k ih =>
        intro R
        let eSplit : (Fin (k + 1) → Fin 5) ≃ (Fin k → Fin 5) × Fin 5 :=
          { toFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
            invFun := fun p => Fin.snoc p.1 p.2
            left_inv := fun f => Fin.snoc_init_self f
            right_inv := fun ⟨f, x⟩ => Prod.ext (by funext i; simp) (by simp) }
        rw [(shannonEntropy_map_equiv eSplit R).symm]
        have h2 := shannonEntropy_subadd (R.map eSplit)
        have hfst : (R.map eSplit).fst = R.map (fun (f : Fin (k + 1) → Fin 5) (i : Fin k) => f i.castSucc) := by
          have hext : ∀ {P Q : ProbDist (Fin k → Fin 5)}, (∀ g, P.pmf g = Q.pmf g) → P = Q := by
            intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
          apply hext; intro g
          dsimp [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro f _
          rw [Finset.sum_eq_single (f (Fin.last k))]
          · have he : eSplit f = (fun i => f i.castSucc, f (Fin.last k)) := rfl
            rw [he]; by_cases h : (fun i => f i.castSucc) = g <;> simp [h]
          · intro b _ hb
            have hne : eSplit f ≠ (g, b) := fun h => hb (congrArg Prod.snd h).symm
            simp [hne]
          · intro hf; exact (hf (Finset.mem_univ _)).elim
        have hsnd : (R.map eSplit).snd = R.map (fun f => f (Fin.last k)) := by
          have hext : ∀ {P Q : ProbDist (Fin 5)}, (∀ x, P.pmf x = Q.pmf x) → P = Q := by
            intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
          apply hext; intro x
          dsimp [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro f _
          rw [Finset.sum_eq_single (fun i => f i.castSucc)]
          · have he : eSplit f = (fun i => f i.castSucc, f (Fin.last k)) := rfl
            rw [he]; by_cases h : f (Fin.last k) = x <;> simp [h]
          · intro g _ hg
            have hne : eSplit f ≠ (g, x) := fun h => hg (congrArg Prod.fst h).symm
            simp [hne]
          · intro hf; exact (hf (Finset.mem_univ _)).elim
        rw [hfst, hsnd] at h2
        have hih := ih (R.map (fun f i => f i.castSucc))
        have hcomp : ∀ i : Fin k,
            (R.map (fun f j => f j.castSucc)).map (fun g => g i) = R.map (fun f => f i.castSucc) :=
          fun i => map_comp_eq R _ _
        simp_rw [hcomp] at hih
        rw [Fin.sum_univ_castSucc]; linarith
    calc log2 ((A.card * B.card : ℕ) : ℝ)
        = shannonEntropy (Q.map Z) := by rw [hH_eq, hH_Q]
      _ ≤ ∑ i : Fin n, shannonEntropy ((Q.map Z).map (fun f => f i)) := hsub n (Q.map Z)
      _ = ∑ i : Fin n, shannonEntropy (Q.map (fun ab => Z ab i)) := by
          apply Finset.sum_congr rfl; intro i _; rw [map_comp_eq]; rfl
  have hb1 := hinj_subadd Z1 hZ1_inj
  have hb2 := hinj_subadd Z2 hZ2_inj
  have hb3 := hinj_subadd Z3 hZ3_inj
  have hb4 := hinj_subadd Z4 hZ4_inj
  -- Average the four bounds and apply concavity of `shannonEntropy` coordinatewise!
  have hcoord : ∀ i : Fin n,
      (shannonEntropy (Q.map (fun ab => Z1 ab i)) + shannonEntropy (Q.map (fun ab => Z2 ab i)) +
       shannonEntropy (Q.map (fun ab => Z3 ab i)) + shannonEntropy (Q.map (fun ab => Z4 ab i))) / 4 ≤
      F_func (p1 i + q1 i - 2 * p1 i * q1 i) - (p1 i * q1 i) / 2 := by
    intro i
    let D1 := Q.map (fun ab => Z1 ab i)
    let D2 := Q.map (fun ab => Z2 ab i)
    let D3 := Q.map (fun ab => Z3 ab i)
    let D4 := Q.map (fun ab => Z4 ab i)
    let M12 := probMix (1 / 2) (by norm_num) (by norm_num) D1 D2
    let M34 := probMix (1 / 2) (by norm_num) (by norm_num) D3 D4
    let M := probMix (1 / 2) (by norm_num) (by norm_num) M12 M34
    have hc1 := shannonEntropy_concave (1 / 2) (by norm_num) (by norm_num) D1 D2
    have hc2 := shannonEntropy_concave (1 / 2) (by norm_num) (by norm_num) D3 D4
    have hc3 := shannonEntropy_concave (1 / 2) (by norm_num) (by norm_num) M12 M34
    have havg_le : (shannonEntropy D1 + shannonEntropy D2 + shannonEntropy D3 + shannonEntropy D4) / 4 ≤
        shannonEntropy M := by linarith
    -- Identify `M = symMix5 (p1 i * q1 i) ((1 - p1 i) * (1 - q1 i)) (p1 i + q1 i - 2 * p1 i * q1 i)`
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hUD.1.card_pos
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hUD.2.1.card_pos
    have hp1_0 : 0 ≤ p1 i := div_nonneg (Nat.cast_nonneg _) hApos.le
    have hp1_1 : p1 i ≤ 1 := by rw [div_le_one hApos]; exact_mod_cast Finset.card_filter_le _ _
    have hq1_0 : 0 ≤ q1 i := div_nonneg (Nat.cast_nonneg _) hBpos.le
    have hq1_1 : q1 i ≤ 1 := by rw [div_le_one hBpos]; exact_mod_cast Finset.card_filter_le _ _
    set u := p1 i * q1 i
    set v := (1 - p1 i) * (1 - q1 i)
    set r := p1 i + q1 i - 2 * p1 i * q1 i
    have hu0 : 0 ≤ u := mul_nonneg hp1_0 hq1_0
    have hv0 : 0 ≤ v := mul_nonneg (by linarith) (by linarith)
    have hr0 : 0 ≤ r := by dsimp [r]; nlinarith
    have hsum : r + u + v = 1 := by dsimp [r, u, v]; ring
    -- Define marginal probabilities `p0, p2, q0, q2`
    let p0 : ℝ := ((A.filter (fun a => (a i).val = 0)).card : ℝ) / (A.card : ℝ)
    let p2 : ℝ := ((A.filter (fun a => (a i).val = 2)).card : ℝ) / (A.card : ℝ)
    let q0 : ℝ := ((B.filter (fun b => (b i).val = 0)).card : ℝ) / (B.card : ℝ)
    let q2 : ℝ := ((B.filter (fun b => (b i).val = 2)).card : ℝ) / (B.card : ℝ)
    have hp_sum : p0 + p1 i + p2 = 1 := by
      dsimp [p0, p1, p2]; rw [← add_div, ← add_div, div_eq_one_iff_eq hApos.ne']
      norm_cast
      have : (A.filter (fun a => (a i).val = 0)).card + (A.filter (fun a => (a i).val = 1)).card +
          (A.filter (fun a => (a i).val = 2)).card = A.card := by
        rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
        · congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
          have := (a i).isLt; by_cases ha : a ∈ A <;> simp [ha] <;> omega
        · rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
        · rw [Finset.disjoint_left]; intro a h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      exact this
    have hq_sum : q0 + q1 i + q2 = 1 := by
      dsimp [q0, q1, q2]; rw [← add_div, ← add_div, div_eq_one_iff_eq hBpos.ne']
      norm_cast
      have : (B.filter (fun b => (b i).val = 0)).card + (B.filter (fun b => (b i).val = 1)).card +
          (B.filter (fun b => (b i).val = 2)).card = B.card := by
        rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
        · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter]
          have := (b i).isLt; by_cases hb : b ∈ B <;> simp [hb] <;> omega
        · rw [Finset.disjoint_left]; intro b h1 h2; simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
        · rw [Finset.disjoint_left]; intro b h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      exact this
    -- Helper to compute `D1.pmf k`, `D2.pmf k`, `D3.pmf k`, `D4.pmf k` in terms of `p0, p1, p2, q0, q1, q2`
    have hprob_pair : ∀ (x y : ℕ),
        (∑ ab : {a // a ∈ A} × {b // b ∈ B},
          if (ab.1.1 i).val = x ∧ (ab.2.1 i).val = y then Q.pmf ab else 0) =
        (((A.filter (fun a => (a i).val = x)).card : ℝ) / (A.card : ℝ)) *
        (((B.filter (fun b => (b i).val = y)).card : ℝ) / (B.card : ℝ)) := by
      intro x y
      dsimp [Q, ProbDist.uniform]
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Nat.cast_mul,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hcard : (Finset.univ.filter (fun ab : {a // a ∈ A} × {b // b ∈ B} =>
          (ab.1.1 i).val = x ∧ (ab.2.1 i).val = y)).card =
          (A.filter (fun a => (a i).val = x)).card * (B.filter (fun b => (b i).val = y)).card := by
        rw [← Finset.card_product]
        apply Finset.card_bij (fun ab _ => (ab.1.1, ab.2.1))
        · intro ab hab; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ab.1.2, hab.1⟩, Finset.mem_filter.mpr ⟨ab.2.2, hab.2⟩⟩
        · intro ab₁ _ ab₂ _ h; exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
        · intro p hp; simp only [Finset.mem_product, Finset.mem_filter] at hp
          exact ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.2.1⟩), by simp [hp.1.2, hp.2.2], rfl⟩
      rw [hcard, Nat.cast_mul]; ring
    have hD3_rev : ∀ k : Fin 5, D3.pmf k = D1.pmf (Fin.rev k) := by
      intro k; dsimp [D3, D1, ProbDist.map, Z3]
      apply Finset.sum_congr rfl; intro ab _
      have : Fin.rev (Z1 ab i) = k ↔ Z1 ab i = Fin.rev k :=
        ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
      simp [this]
    have hD4_rev : ∀ k : Fin 5, D4.pmf k = D2.pmf (Fin.rev k) := by
      intro k; dsimp [D4, D2, ProbDist.map, Z4]
      apply Finset.sum_congr rfl; intro ab _
      have : Fin.rev (Z2 ab i) = k ↔ Z2 ab i = Fin.rev k :=
        ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
      simp [this]
    -- Compute `D1.pmf k` and `D2.pmf k` for all `k : Fin 5`
    have hD1_eval :
        D1.pmf 0 = p0 * q0 ∧
        D1.pmf 1 = p0 * q1 i + p1 i * q0 ∧
        D1.pmf 2 = p0 * q2 + p1 i * q1 i + p2 * q0 ∧
        D1.pmf 3 = p1 i * q2 + p2 * q1 i ∧
        D1.pmf 4 = p2 * q2 := by
      have hsplit : ∀ {P P₁ P₂ : {a // a ∈ A} × {b // b ∈ B} → Prop}
          {dP : DecidablePred P} {dP₁ : DecidablePred P₁} {dP₂ : DecidablePred P₂},
          (∀ x, P x ↔ P₁ x ∨ P₂ x) → (∀ x, ¬ (P₁ x ∧ P₂ x)) →
          (∑ x, @ite _ (P x) (dP x) (Q.pmf x) 0) =
          (∑ x, @ite _ (P₁ x) (dP₁ x) (Q.pmf x) 0) + (∑ x, @ite _ (P₂ x) (dP₂ x) (Q.pmf x) 0) := by
        intro P P₁ P₂ dP dP₁ dP₂ hiff hdisj
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        by_cases h1 : P₁ x <;> by_cases h2 : P₂ x
        · exact (hdisj x ⟨h1, h2⟩).elim
        · have hP : P x := (hiff x).mpr (Or.inl h1)
          rw [if_pos hP, if_pos h1, if_neg h2, add_zero]
        · have hP : P x := (hiff x).mpr (Or.inr h2)
          rw [if_pos hP, if_neg h1, if_pos h2, zero_add]
        · have hP : ¬ P x := fun h => by rcases (hiff x).mp h with h' | h'; exact h1 h'; exact h2 h'
          rw [if_neg hP, if_neg h1, if_neg h2, add_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp [D1, ProbDist.map, Z1]
        rw [← hprob_pair 0 0]; apply Finset.sum_congr rfl; intro ab _
        have hlt1 := (ab.1.1 i).isLt; have hlt2 := (ab.2.1 i).isLt
        have : (⟨(ab.1.1 i).val + (ab.2.1 i).val, by omega⟩ : Fin 5) = 0 ↔
            (ab.1.1 i).val = 0 ∧ (ab.2.1 i).val = 0 := by
          constructor <;> intro h <;> [have := congrArg Fin.val h; ext] <;> dsimp at * <;> omega
        simp [this]
      · dsimp [D1, ProbDist.map, Z1]
        rw [← hprob_pair 0 1, ← hprob_pair 1 0]
        apply hsplit <;> intro ab
        · constructor <;> intro h
          · have := congrArg Fin.val h; dsimp at this; omega
          · ext; dsimp; omega
        · omega
      · dsimp [D1, ProbDist.map, Z1]
        rw [← hprob_pair 0 2, ← hprob_pair 1 1, ← hprob_pair 2 0]
        trans ((∑ ab : {a // a ∈ A} × {b // b ∈ B},
            if ((ab.1.1 i).val = 0 ∧ (ab.2.1 i).val = 2) ∨ ((ab.1.1 i).val = 1 ∧ (ab.2.1 i).val = 1) then Q.pmf ab else 0) +
            (∑ ab : {a // a ∈ A} × {b // b ∈ B},
            if (ab.1.1 i).val = 2 ∧ (ab.2.1 i).val = 0 then Q.pmf ab else 0))
        · apply hsplit <;> intro ab
          · have := (ab.1.1 i).isLt; have := (ab.2.1 i).isLt
            constructor <;> intro h
            · have := congrArg Fin.val h; dsimp at this; omega
            · ext; dsimp; omega
          · omega
        · congr 1
          apply hsplit <;> intro ab <;> [tauto; omega]
      · dsimp [D1, ProbDist.map, Z1]
        rw [← hprob_pair 1 2, ← hprob_pair 2 1]
        apply hsplit <;> intro ab
        · have := (ab.1.1 i).isLt; have := (ab.2.1 i).isLt
          constructor <;> intro h
          · have := congrArg Fin.val h; dsimp at this; omega
          · ext; dsimp; omega
        · omega
      · dsimp [D1, ProbDist.map, Z1]
        rw [← hprob_pair 2 2]; apply Finset.sum_congr rfl; intro ab _
        have hlt1 := (ab.1.1 i).isLt; have hlt2 := (ab.2.1 i).isLt
        have : (⟨(ab.1.1 i).val + (ab.2.1 i).val, by omega⟩ : Fin 5) = 4 ↔
            (ab.1.1 i).val = 2 ∧ (ab.2.1 i).val = 2 := by
          constructor <;> intro h <;> [have := congrArg Fin.val h; ext] <;> dsimp at * <;> omega
        simp [this]
    have hD2_eval :
        D2.pmf 0 = p0 * q2 ∧
        D2.pmf 1 = p0 * q1 i + p1 i * q2 ∧
        D2.pmf 2 = p0 * q0 + p1 i * q1 i + p2 * q2 ∧
        D2.pmf 3 = p1 i * q0 + p2 * q1 i ∧
        D2.pmf 4 = p2 * q0 := by
      have hsplit : ∀ {P P₁ P₂ : {a // a ∈ A} × {b // b ∈ B} → Prop}
          {dP : DecidablePred P} {dP₁ : DecidablePred P₁} {dP₂ : DecidablePred P₂},
          (∀ x, P x ↔ P₁ x ∨ P₂ x) → (∀ x, ¬ (P₁ x ∧ P₂ x)) →
          (∑ x, @ite _ (P x) (dP x) (Q.pmf x) 0) =
          (∑ x, @ite _ (P₁ x) (dP₁ x) (Q.pmf x) 0) + (∑ x, @ite _ (P₂ x) (dP₂ x) (Q.pmf x) 0) := by
        intro P P₁ P₂ dP dP₁ dP₂ hiff hdisj
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        by_cases h1 : P₁ x <;> by_cases h2 : P₂ x
        · exact (hdisj x ⟨h1, h2⟩).elim
        · have hP : P x := (hiff x).mpr (Or.inl h1)
          rw [if_pos hP, if_pos h1, if_neg h2, add_zero]
        · have hP : P x := (hiff x).mpr (Or.inr h2)
          rw [if_pos hP, if_neg h1, if_pos h2, zero_add]
        · have hP : ¬ P x := fun h => by rcases (hiff x).mp h with h' | h'; exact h1 h'; exact h2 h'
          rw [if_neg hP, if_neg h1, if_neg h2, add_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp [D2, ProbDist.map, Z2]
        rw [← hprob_pair 0 2]; apply Finset.sum_congr rfl; intro ab _
        have hlt1 := (ab.1.1 i).isLt; have hlt2 := (ab.2.1 i).isLt
        have : (⟨(ab.1.1 i).val + (2 - (ab.2.1 i).val), by omega⟩ : Fin 5) = 0 ↔
            (ab.1.1 i).val = 0 ∧ (ab.2.1 i).val = 2 := by
          constructor <;> intro h <;> [have := congrArg Fin.val h; ext] <;> dsimp at * <;> omega
        simp [this]
      · dsimp [D2, ProbDist.map, Z2]
        rw [← hprob_pair 0 1, ← hprob_pair 1 2]
        apply hsplit <;> intro ab
        · have := (ab.1.1 i).isLt; have := (ab.2.1 i).isLt
          constructor <;> intro h
          · have := congrArg Fin.val h; dsimp at this; omega
          · ext; dsimp; omega
        · omega
      · dsimp [D2, ProbDist.map, Z2]
        rw [← hprob_pair 0 0, ← hprob_pair 1 1, ← hprob_pair 2 2]
        trans ((∑ ab : {a // a ∈ A} × {b // b ∈ B},
            if ((ab.1.1 i).val = 0 ∧ (ab.2.1 i).val = 0) ∨ ((ab.1.1 i).val = 1 ∧ (ab.2.1 i).val = 1) then Q.pmf ab else 0) +
            (∑ ab : {a // a ∈ A} × {b // b ∈ B},
            if (ab.1.1 i).val = 2 ∧ (ab.2.1 i).val = 2 then Q.pmf ab else 0))
        · apply hsplit <;> intro ab
          · have := (ab.1.1 i).isLt; have := (ab.2.1 i).isLt
            constructor <;> intro h
            · have := congrArg Fin.val h; dsimp at this; omega
            · ext; dsimp; omega
          · omega
        · congr 1
          apply hsplit <;> intro ab <;> [tauto; omega]
      · dsimp [D2, ProbDist.map, Z2]
        rw [← hprob_pair 1 0, ← hprob_pair 2 1]
        apply hsplit <;> intro ab
        · have := (ab.1.1 i).isLt; have := (ab.2.1 i).isLt
          constructor <;> intro h
          · have := congrArg Fin.val h; dsimp at this; omega
          · ext; dsimp; omega
        · omega
      · dsimp [D2, ProbDist.map, Z2]
        rw [← hprob_pair 2 0]; apply Finset.sum_congr rfl; intro ab _
        have hlt1 := (ab.1.1 i).isLt; have hlt2 := (ab.2.1 i).isLt
        have : (⟨(ab.1.1 i).val + (2 - (ab.2.1 i).val), by omega⟩ : Fin 5) = 4 ↔
            (ab.1.1 i).val = 2 ∧ (ab.2.1 i).val = 0 := by
          constructor <;> intro h <;> [have := congrArg Fin.val h; ext] <;> dsimp at * <;> omega
        simp [this]
    have hM_eq : M = symMix5 u v r hu0 hv0 hr0 hsum := by
      have hext : ∀ {P Q : ProbDist (Fin 5)}, (∀ k, P.pmf k = Q.pmf k) → P = Q := by
        intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
      apply hext; intro k
      dsimp [M, M12, M34, probMix, symMix5]
      rw [hD3_rev k, hD4_rev k]
      obtain ⟨d10, d11, d12, d13, d14⟩ := hD1_eval
      obtain ⟨d20, d21, d22, d23, d24⟩ := hD2_eval
      have hp2_eq : p2 = 1 - p0 - p1 i := by linarith [hp_sum]
      have hq2_eq : q2 = 1 - q0 - q1 i := by linarith [hq_sum]
      fin_cases k <;> dsimp [Fin.rev] <;>
        simp only [d10, d11, d12, d13, d14, d20, d21, d22, d23, d24, hp2_eq, hq2_eq] <;>
        dsimp [u, v, r] <;> ring
    rw [hM_eq] at havg_le
    exact havg_le.trans (shannonEntropy_symMix5_le hu0 hv0 hr0 hsum)
  have hsum_avg : log2 ((A.card * B.card : ℕ) : ℝ) ≤
      ∑ i : Fin n, (shannonEntropy (Q.map (fun ab => Z1 ab i)) + shannonEntropy (Q.map (fun ab => Z2 ab i)) +
        shannonEntropy (Q.map (fun ab => Z3 ab i)) + shannonEntropy (Q.map (fun ab => Z4 ab i))) / 4 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [hb1, hb2, hb3, hb4]
  exact hsum_avg.trans (Finset.sum_le_sum (fun i _ => hcoord i))

/-! ### Bound 2: Middle-symbol mask revelation -/

set_option maxHeartbeats 800000 in
/-- Bound 2 (middle-symbol mask revelation, equation (4)):
    if `C_0^{(2)} ≤ 3/2 - δ`, then for any ternary UD pair `(A, B) ⊆ {0, 1, 2}^n`,
    `log₂(|A|·|B|) ≤ ∑ i, (F(r_i) - u_i/2 + h₂(x_i) - u_i - δ v_i)`
    where `x_i = min(p_1^(i), q_1^(i))`, `y_i = max(p_1^(i), q_1^(i))`. -/
lemma ternary_bound2 {δ : ℝ} (hBin : zeroErrorSumCap 2 ≤ 3 / 2 - δ)
    {n : ℕ} {A B : Finset (Fin n → Fin 3)} (hUD : IsUD 3 n A B) :
    let p1 (i : Fin n) : ℝ := ((A.filter (fun a => (a i).val = 1)).card : ℝ) / (A.card : ℝ)
    let q1 (i : Fin n) : ℝ := ((B.filter (fun b => (b i).val = 1)).card : ℝ) / (B.card : ℝ)
    let xi (i : Fin n) : ℝ := min (p1 i) (q1 i)
    let ui (i : Fin n) : ℝ := p1 i * q1 i
    let vi (i : Fin n) : ℝ := (1 - p1 i) * (1 - q1 i)
    let ri (i : Fin n) : ℝ := p1 i + q1 i - 2 * p1 i * q1 i
    log2 ((A.card * B.card : ℕ) : ℝ) ≤
      ∑ i : Fin n, (F_func (ri i) - ui i / 2 + binaryEntropy (xi i) - ui i - δ * vi i) := by
  classical
  intro p1 q1 xi ui vi ri
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hUD.1.card_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hUD.2.1.card_pos
  -- Mask maps `maskOf : (Fin n → Fin 3) → (Fin n → Bool)`
  let maskOf (w : Fin n → Fin 3) : Fin n → Bool := fun i => (w i).val == 1
  let Afib (m : Fin n → Bool) : Finset (Fin n → Fin 3) := A.filter (fun a => maskOf a = m)
  let Bfib (m : Fin n → Bool) : Finset (Fin n → Fin 3) := B.filter (fun b => maskOf b = m)
  let PM_A : ProbDist (Fin n → Bool) :=
    { pmf := fun m => ((Afib m).card : ℝ) / (A.card : ℝ)
      nonneg := fun _ => div_nonneg (Nat.cast_nonneg _) hApos.le
      sum_one := by
        rw [← Finset.sum_div]
        have : A.card = ∑ m : Fin n → Bool, (Afib m).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext a; simp [Afib]
          · intro m₁ _ m₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro a h1 h2
            simp only [Afib, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        have h' : (∑ m : Fin n → Bool, ((Afib m).card : ℝ)) = (A.card : ℝ) := by exact_mod_cast this.symm
        rw [h', div_self hApos.ne'] }
  let PM_B : ProbDist (Fin n → Bool) :=
    { pmf := fun m => ((Bfib m).card : ℝ) / (B.card : ℝ)
      nonneg := fun _ => div_nonneg (Nat.cast_nonneg _) hBpos.le
      sum_one := by
        rw [← Finset.sum_div]
        have : B.card = ∑ m : Fin n → Bool, (Bfib m).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext b; simp [Bfib]
          · intro m₁ _ m₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro b h1 h2
            simp only [Bfib, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        have h' : (∑ m : Fin n → Bool, ((Bfib m).card : ℝ)) = (B.card : ℝ) := by exact_mod_cast this.symm
        rw [h', div_self hBpos.ne'] }
  -- Chain rule for `A` and `B`: `log2 |A| = H(PM_A) + ∑ m, PM_A m * log2 |Afib m|`
  have hchainA : log2 (A.card : ℝ) = shannonEntropy PM_A + ∑ m : Fin n → Bool, PM_A.pmf m * log2 ((Afib m).card : ℝ) := by
    unfold shannonEntropy negPLogP; rw [← Finset.sum_add_distrib]
    have hterm : ∀ m, (if PM_A.pmf m ≤ 0 then 0 else -PM_A.pmf m * log2 (PM_A.pmf m)) +
        PM_A.pmf m * log2 ((Afib m).card : ℝ) = PM_A.pmf m * log2 (A.card : ℝ) := by
      intro m
      by_cases h0 : (Afib m).card = 0
      · have : PM_A.pmf m = 0 := by dsimp [PM_A]; rw [h0]; simp
        simp [this]
      · have hp : (0 : ℝ) < ((Afib m).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hpm : 0 < PM_A.pmf m := div_pos hp hApos
        rw [if_neg (not_le_of_gt hpm)]
        have hlog : log2 (PM_A.pmf m) = log2 ((Afib m).card : ℝ) - log2 (A.card : ℝ) := by
          dsimp [PM_A]; unfold log2; rw [Real.log_div hp.ne' hApos.ne', sub_div]
        rw [hlog]; ring
    simp_rw [hterm, ← Finset.sum_mul, PM_A.sum_one, one_mul]
  have hchainB : log2 (B.card : ℝ) = shannonEntropy PM_B + ∑ m : Fin n → Bool, PM_B.pmf m * log2 ((Bfib m).card : ℝ) := by
    unfold shannonEntropy negPLogP; rw [← Finset.sum_add_distrib]
    have hterm : ∀ m, (if PM_B.pmf m ≤ 0 then 0 else -PM_B.pmf m * log2 (PM_B.pmf m)) +
        PM_B.pmf m * log2 ((Bfib m).card : ℝ) = PM_B.pmf m * log2 (B.card : ℝ) := by
      intro m
      by_cases h0 : (Bfib m).card = 0
      · have : PM_B.pmf m = 0 := by dsimp [PM_B]; rw [h0]; simp
        simp [this]
      · have hp : (0 : ℝ) < ((Bfib m).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hpm : 0 < PM_B.pmf m := div_pos hp hBpos
        rw [if_neg (not_le_of_gt hpm)]
        have hlog : log2 (PM_B.pmf m) = log2 ((Bfib m).card : ℝ) - log2 (B.card : ℝ) := by
          dsimp [PM_B]; unfold log2; rw [Real.log_div hp.ne' hBpos.ne', sub_div]
        rw [hlog]; ring
    simp_rw [hterm, ← Finset.sum_mul, PM_B.sum_one, one_mul]
  -- Subadditivity of mask entropies: `H(PM_A) ≤ ∑ i, h₂(p1 i)`, `H(PM_B) ≤ ∑ i, h₂(q1 i)`
  have hsub_bool : ∀ (m : ℕ) (R : ProbDist (Fin m → Bool)),
      shannonEntropy R ≤ ∑ i : Fin m, shannonEntropy (R.map (fun f => f i)) := by
    intro m
    induction m with
    | zero => intro R; have h := shannonEntropy_le_log2_card R; simp [log2] at h; simpa using h
    | succ k ih =>
      intro R
      let eSplit : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
        { toFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun f => Fin.snoc_init_self f
          right_inv := fun ⟨f, x⟩ => Prod.ext (by funext i; simp) (by simp) }
      rw [(shannonEntropy_map_equiv eSplit R).symm]
      have h2 := shannonEntropy_subadd (R.map eSplit)
      have hfst : (R.map eSplit).fst = R.map (fun (f : Fin (k + 1) → Bool) (i : Fin k) => f i.castSucc) := by
        have hext : ∀ {P Q : ProbDist (Fin k → Bool)}, (∀ g, P.pmf g = Q.pmf g) → P = Q := by
          intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
        apply hext; intro g
        dsimp [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro f _
        rw [Finset.sum_eq_single (f (Fin.last k))]
        · have he : eSplit f = (fun i => f i.castSucc, f (Fin.last k)) := rfl
          rw [he]; by_cases h : (fun i => f i.castSucc) = g <;> simp [h]
        · intro b _ hb
          have hne : eSplit f ≠ (g, b) := fun h => hb (congrArg Prod.snd h).symm
          simp [hne]
        · intro hf; exact (hf (Finset.mem_univ _)).elim
      have hsnd : (R.map eSplit).snd = R.map (fun f => f (Fin.last k)) := by
        have hext : ∀ {P Q : ProbDist Bool}, (∀ x, P.pmf x = Q.pmf x) → P = Q := by
          intro ⟨p1, _, _⟩ ⟨p2, _, _⟩ h; congr 1; exact funext h
        apply hext; intro x
        dsimp [ProbDist.snd, ProbDist.map]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro f _
        rw [Finset.sum_eq_single (fun i => f i.castSucc)]
        · have he : eSplit f = (fun i => f i.castSucc, f (Fin.last k)) := rfl
          rw [he]; by_cases h : f (Fin.last k) = x <;> simp [h]
        · intro g _ hg
          have hne : eSplit f ≠ (g, x) := fun h => hg (congrArg Prod.fst h).symm
          simp [hne]
        · intro hf; exact (hf (Finset.mem_univ _)).elim
      rw [hfst, hsnd] at h2
      have hih := ih (R.map (fun f i => f i.castSucc))
      have hcomp : ∀ i : Fin k,
          (R.map (fun f j => f j.castSucc)).map (fun g => g i) = R.map (fun f => f i.castSucc) :=
        fun i => map_comp_eq R _ _
      simp_rw [hcomp] at hih
      rw [Fin.sum_univ_castSucc]; linarith
  have hH_bool_eq : ∀ (P : ProbDist Bool), shannonEntropy P = binaryEntropy (P.pmf true) := by
    intro P
    have hsum := P.sum_one; rw [Fintype.sum_bool] at hsum
    have hfalse : P.pmf false = 1 - P.pmf true := by linarith
    unfold shannonEntropy binaryEntropy; rw [Fintype.sum_bool, hfalse]
  have hPMA_coord : ∀ i : Fin n, (PM_A.map (fun m => m i)).pmf true = p1 i := by
    intro i; dsimp [PM_A, ProbDist.map]
    trans (∑ m : Fin n → Bool, (if m i = true then ((Afib m).card : ℝ) else 0) / (A.card : ℝ))
    · apply Finset.sum_congr rfl; intro m _; split_ifs <;> simp
    rw [← Finset.sum_div]; congr 1
    have hsum_c : (∑ m : Fin n → Bool, if m i = true then ((Afib m).card : ℝ) else 0) =
        ((A.filter (fun a => (a i).val = 1)).card : ℝ) := by
      have : (∑ m : Fin n → Bool, if m i = true then (Afib m).card else 0) =
          (A.filter (fun a => (a i).val = 1)).card := by
        rw [← Finset.sum_filter, ← Finset.card_biUnion]
        · congr 1; ext a
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Afib]
          constructor
          · rintro ⟨m, hmi, haA, rfl⟩; exact ⟨haA, by simpa [maskOf] using hmi⟩
          · rintro ⟨haA, h1⟩; exact ⟨maskOf a, by simp [maskOf, h1], haA, rfl⟩
        · intro m₁ _ m₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro a h1 h2
          simp only [Afib, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      exact_mod_cast this
    exact hsum_c
  have hPMB_coord : ∀ i : Fin n, (PM_B.map (fun m => m i)).pmf true = q1 i := by
    intro i; dsimp [PM_B, ProbDist.map]
    trans (∑ m : Fin n → Bool, (if m i = true then ((Bfib m).card : ℝ) else 0) / (B.card : ℝ))
    · apply Finset.sum_congr rfl; intro m _; split_ifs <;> simp
    rw [← Finset.sum_div]; congr 1
    have hsum_c : (∑ m : Fin n → Bool, if m i = true then ((Bfib m).card : ℝ) else 0) =
        ((B.filter (fun b => (b i).val = 1)).card : ℝ) := by
      have : (∑ m : Fin n → Bool, if m i = true then (Bfib m).card else 0) =
          (B.filter (fun b => (b i).val = 1)).card := by
        rw [← Finset.sum_filter, ← Finset.card_biUnion]
        · congr 1; ext b
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Bfib]
          constructor
          · rintro ⟨m, hmi, hbB, rfl⟩; exact ⟨hbB, by simpa [maskOf] using hmi⟩
          · rintro ⟨hbB, h1⟩; exact ⟨maskOf b, by simp [maskOf, h1], hbB, rfl⟩
        · intro m₁ _ m₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro b h1 h2
          simp only [Bfib, Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      exact_mod_cast this
    exact hsum_c
  have hH_MA : shannonEntropy PM_A ≤ ∑ i : Fin n, binaryEntropy (p1 i) :=
    (hsub_bool n PM_A).trans (Finset.sum_le_sum (fun i _ => by rw [hH_bool_eq, hPMA_coord i]))
  have hH_MB : shannonEntropy PM_B ≤ ∑ i : Fin n, binaryEntropy (q1 i) :=
    (hsub_bool n PM_B).trans (Finset.sum_le_sum (fun i _ => by rw [hH_bool_eq, hPMB_coord i]))
  -- Fiber bound: for each nonempty `(Afib mX, Bfib mY)`,
  -- `log2 (|Afib mX| * |Bfib mY|) ≤ |S01| + |S10| + (3/2 - δ) * |S00|`!
  let S01 (mX mY : Fin n → Bool) := Finset.univ.filter (fun i : Fin n => mX i = false ∧ mY i = true)
  let S10 (mX mY : Fin n → Bool) := Finset.univ.filter (fun i : Fin n => mX i = true ∧ mY i = false)
  let S00 (mX mY : Fin n → Bool) := Finset.univ.filter (fun i : Fin n => mX i = false ∧ mY i = false)
  have hfib_le : ∀ mX mY : Fin n → Bool, (Afib mX).Nonempty → (Bfib mY).Nonempty →
      log2 ((Afib mX).card : ℝ) + log2 ((Bfib mY).card : ℝ) ≤
      ((S01 mX mY).card : ℝ) + ((S10 mX mY).card : ℝ) + (3 / 2 - δ) * ((S00 mX mY).card : ℝ) := by
    intro mX mY hAne hBne
    -- Partition `Afib mX` by restriction to `S01 mX mY` (values in `{0, 2}`, at most `2^|S01|` fibers)
    let projA (a : Fin n → Fin 3) : {i : Fin n // i ∈ S01 mX mY} → Bool := fun i => (a i.1).val == 2
    let projB (b : Fin n → Fin 3) : {i : Fin n // i ∈ S10 mX mY} → Bool := fun i => (b i.1).val == 2
    have hmaxA : ∃ fA : {i : Fin n // i ∈ S01 mX mY} → Bool,
        ((Afib mX).card : ℝ) ≤ (2 : ℝ) ^ (S01 mX mY).card * (((Afib mX).filter (fun a => projA a = fA)).card : ℝ) := by
      by_contra hnone; push_neg at hnone
      have hsum : ((Afib mX).card : ℝ) = ∑ fA : {i // i ∈ S01 mX mY} → Bool,
          (((Afib mX).filter (fun a => projA a = fA)).card : ℝ) := by
        have : (Afib mX).card = ∑ fA : {i // i ∈ S01 mX mY} → Bool, ((Afib mX).filter (fun a => projA a = fA)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext a; simp
          · intro f₁ _ f₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro a h1 h2
            simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        exact_mod_cast this
      have hlt : ∑ fA : {i // i ∈ S01 mX mY} → Bool, (((Afib mX).filter (fun a => projA a = fA)).card : ℝ) <
          ∑ _fA : {i // i ∈ S01 mX mY} → Bool, ((Afib mX).card : ℝ) / (2 : ℝ) ^ (S01 mX mY).card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun fA _ => by
          rw [lt_div_iff₀ (by positivity)]; linarith [hnone fA])
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)] at hlt
      linarith
    have hmaxB : ∃ fB : {i : Fin n // i ∈ S10 mX mY} → Bool,
        ((Bfib mY).card : ℝ) ≤ (2 : ℝ) ^ (S10 mX mY).card * (((Bfib mY).filter (fun b => projB b = fB)).card : ℝ) := by
      by_contra hnone; push_neg at hnone
      have hsum : ((Bfib mY).card : ℝ) = ∑ fB : {i // i ∈ S10 mX mY} → Bool,
          (((Bfib mY).filter (fun b => projB b = fB)).card : ℝ) := by
        have : (Bfib mY).card = ∑ fB : {i // i ∈ S10 mX mY} → Bool, ((Bfib mY).filter (fun b => projB b = fB)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext b; simp
          · intro f₁ _ f₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro b h1 h2
            simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        exact_mod_cast this
      have hlt : ∑ fB : {i // i ∈ S10 mX mY} → Bool, (((Bfib mY).filter (fun b => projB b = fB)).card : ℝ) <
          ∑ _fB : {i // i ∈ S10 mX mY} → Bool, ((Bfib mY).card : ℝ) / (2 : ℝ) ^ (S10 mX mY).card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun fB _ => by
          rw [lt_div_iff₀ (by positivity)]; linarith [hnone fB])
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)] at hlt
      linarith
    obtain ⟨fA, hfA⟩ := hmaxA
    obtain ⟨fB, hfB⟩ := hmaxB
    set A' := (Afib mX).filter (fun a => projA a = fA)
    set B' := (Bfib mY).filter (fun b => projB b = fB)
    have hA'ne : A'.Nonempty := by
      have hpos : (0 : ℝ) < (A'.card : ℝ) := by
        have h1 : (0 : ℝ) < ((Afib mX).card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
        have h2 : (0 : ℝ) < (2 : ℝ) ^ (S01 mX mY).card := by positivity
        nlinarith
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    have hB'ne : B'.Nonempty := by
      have hpos : (0 : ℝ) < (B'.card : ℝ) := by
        have h1 : (0 : ℝ) < ((Bfib mY).card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
        have h2 : (0 : ℝ) < (2 : ℝ) ^ (S10 mX mY).card := by positivity
        nlinarith
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    -- Every `a₁, a₂ ∈ A'` agree outside `S00 mX mY`, and every `b₁, b₂ ∈ B'` agree outside `S00 mX mY`!
    have hA'_agree : ∀ a₁ ∈ A', ∀ a₂ ∈ A', ∀ i : Fin n, i ∉ S00 mX mY → a₁ i = a₂ i := by
      intro a₁ ha₁ a₂ ha₂ i hi
      simp only [A', Afib, Finset.mem_filter] at ha₁ ha₂
      simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hi
      have hm1 := congr_fun ha₁.1.2 i; have hm2 := congr_fun ha₂.1.2 i
      simp only [maskOf] at hm1 hm2
      cases hmXi : mX i
      · rcases hi with hfalse | hmYi
        · exact (hfalse hmXi).elim
        · have hmYt : mY i = true := by cases h : mY i <;> simp_all
          have hi01 : i ∈ S01 mX mY := by simp [S01, hmXi, hmYt]
          have hf := congr_fun (ha₁.2.trans ha₂.2.symm) ⟨i, hi01⟩
          simp only [projA, beq_iff_eq] at hf
          rw [hmXi] at hm1 hm2; simp only [beq_eq_false_iff_ne] at hm1 hm2
          have := (a₁ i).isLt; have := (a₂ i).isLt
          ext; by_cases h2 : (a₁ i).val = 2 <;> simp_all <;> omega
      · rw [hmXi] at hm1 hm2; simp only [beq_iff_eq] at hm1 hm2
        ext; omega
    have hB'_agree : ∀ b₁ ∈ B', ∀ b₂ ∈ B', ∀ i : Fin n, i ∉ S00 mX mY → b₁ i = b₂ i := by
      intro b₁ hb₁ b₂ hb₂ i hi
      simp only [B', Bfib, Finset.mem_filter] at hb₁ hb₂
      simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hi
      have hm1 := congr_fun hb₁.1.2 i; have hm2 := congr_fun hb₂.1.2 i
      simp only [maskOf] at hm1 hm2
      cases hmYi : mY i
      · rcases hi with hmXi | hfalse
        · have hmXt : mX i = true := by cases h : mX i <;> simp_all
          have hi10 : i ∈ S10 mX mY := by simp [S10, hmXt, hmYi]
          have hf := congr_fun (hb₁.2.trans hb₂.2.symm) ⟨i, hi10⟩
          simp only [projB, beq_iff_eq] at hf
          rw [hmYi] at hm1 hm2; simp only [beq_eq_false_iff_ne] at hm1 hm2
          have := (b₁ i).isLt; have := (b₂ i).isLt
          ext; by_cases h2 : (b₁ i).val = 2 <;> simp_all <;> omega
        · exact (hfalse hmYi).elim
      · rw [hmYi] at hm1 hm2; simp only [beq_iff_eq] at hm1 hm2
        ext; omega
    -- Bound `log2 (|A'| * |B'|) ≤ (3/2 - δ) * |S00 mX mY|`
    have hA'B'_bound : log2 ((A'.card * B'.card : ℕ) : ℝ) ≤ (3 / 2 - δ) * ((S00 mX mY).card : ℝ) := by
      by_cases hS00 : (S00 mX mY).card = 0
      · rw [hS00]; simp only [Nat.cast_zero, mul_zero]
        have hS00_empty : S00 mX mY = ∅ := Finset.card_eq_zero.mp hS00
        have hA'1 : A'.card = 1 := by
          obtain ⟨a₀, ha₀⟩ := hA'ne
          have : A' = {a₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha₀, fun a ha =>
            funext fun i => hA'_agree a ha a₀ ha₀ i (by simp [hS00_empty])⟩
          rw [this]; simp
        have hB'1 : B'.card = 1 := by
          obtain ⟨b₀, hb₀⟩ := hB'ne
          have : B' = {b₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hb₀, fun b hb =>
            funext fun i => hB'_agree b hb b₀ hb₀ i (by simp [hS00_empty])⟩
          rw [this]; simp
        rw [hA'1, hB'1]; simp [log2]
      · set m := (S00 mX mY).card
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hS00
        let e00 : Fin m ≃ {i : Fin n // i ∈ S00 mX mY} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
        let toBin (w : Fin n → Fin 3) : Fin m → Fin 2 := fun k => ⟨(w (e00 k).1).val / 2, by
          have := (w (e00 k).1).isLt; omega⟩
        have hA'_inj : Set.InjOn toBin (A' : Set _) := by
          intro a₁ ha₁ a₂ ha₂ heq
          funext i
          by_cases hi : i ∈ S00 mX mY
          · have hk := congrArg Fin.val (congr_fun heq (e00.symm ⟨i, hi⟩))
            simp only [toBin, Equiv.apply_symm_apply] at hk
            simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [A', Afib, Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
            have hm1 := congr_fun ha₁.1.2 i; have hm2 := congr_fun ha₂.1.2 i
            simp only [maskOf, hi.1, beq_eq_false_iff_ne] at hm1 hm2
            have := (a₁ i).isLt; have := (a₂ i).isLt; ext; omega
          · exact hA'_agree a₁ ha₁ a₂ ha₂ i hi
        have hB'_inj : Set.InjOn toBin (B' : Set _) := by
          intro b₁ hb₁ b₂ hb₂ heq
          funext i
          by_cases hi : i ∈ S00 mX mY
          · have hk := congrArg Fin.val (congr_fun heq (e00.symm ⟨i, hi⟩))
            simp only [toBin, Equiv.apply_symm_apply] at hk
            simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [B', Bfib, Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
            have hm1 := congr_fun hb₁.1.2 i; have hm2 := congr_fun hb₂.1.2 i
            simp only [maskOf, hi.2, beq_eq_false_iff_ne] at hm1 hm2
            have := (b₁ i).isLt; have := (b₂ i).isLt; ext; omega
          · exact hB'_agree b₁ hb₁ b₂ hb₂ i hi
        let U := A'.image toBin
        let V := B'.image toBin
        have hUV_UD : IsUD 2 m U V := by
          refine ⟨hA'ne.image _, hB'ne.image _, ?_⟩
          intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ hsum
          rcases Finset.mem_image.mp hu₁ with ⟨a₁, ha₁, rfl⟩
          rcases Finset.mem_image.mp hu₂ with ⟨a₂, ha₂, rfl⟩
          rcases Finset.mem_image.mp hv₁ with ⟨b₁, hb₁, rfl⟩
          rcases Finset.mem_image.mp hv₂ with ⟨b₂, hb₂, rfl⟩
          have hfull : ∀ i : Fin n, (a₁ i).val + (b₁ i).val = (a₂ i).val + (b₂ i).val := by
            intro i
            by_cases hi : i ∈ S00 mX mY
            · have hk := hsum (e00.symm ⟨i, hi⟩)
              simp only [toBin, Equiv.apply_symm_apply] at hk
              simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp only [A', B', Afib, Bfib, Finset.mem_filter] at ha₁ ha₂ hb₁ hb₂
              have hma1 := congr_fun ha₁.1.2 i; have hma2 := congr_fun ha₂.1.2 i
              have hmb1 := congr_fun hb₁.1.2 i; have hmb2 := congr_fun hb₂.1.2 i
              simp only [maskOf, hi.1, hi.2, beq_eq_false_iff_ne] at hma1 hma2 hmb1 hmb2
              have := (a₁ i).isLt; have := (a₂ i).isLt; have := (b₁ i).isLt; have := (b₂ i).isLt
              omega
            · rw [hA'_agree a₁ ha₁ a₂ ha₂ i hi, hB'_agree b₁ hb₁ b₂ hb₂ i hi]
          have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).1
          have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).1
          have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).1
          have hb₂B : b₂ ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).1
          obtain ⟨ha_eq, hb_eq⟩ := hUD.2.2 a₁ ha₁A a₂ ha₂A b₁ hb₁B b₂ hb₂B hfull
          exact ⟨congrArg toBin ha_eq, congrArg toBin hb_eq⟩
        have hcap := (log2_card_mul_div_le_zeroErrorSumCap (by norm_num) hm1 hUV_UD).trans hBin
        have hUcard : U.card = A'.card := Finset.card_image_of_injOn hA'_inj
        have hVcard : V.card = B'.card := Finset.card_image_of_injOn hB'_inj
        rw [hUcard, hVcard, div_le_iff₀ (Nat.cast_pos.mpr hm1)] at hcap
        exact hcap
    -- Combine `|Afib mX| * |Bfib mY| ≤ 2^(|S01| + |S10|) * (|A'| * |B'|)`
    have hprod_le : ((Afib mX).card : ℝ) * ((Bfib mY).card : ℝ) ≤
        (2 : ℝ) ^ ((S01 mX mY).card + (S10 mX mY).card) * ((A'.card * B'.card : ℕ) : ℝ) := by
      rw [pow_add, Nat.cast_mul]
      calc ((Afib mX).card : ℝ) * ((Bfib mY).card : ℝ)
          ≤ ((2 : ℝ) ^ (S01 mX mY).card * (A'.card : ℝ)) * ((2 : ℝ) ^ (S10 mX mY).card * (B'.card : ℝ)) :=
            mul_le_mul hfA hfB (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
        _ = (2 : ℝ) ^ (S01 mX mY).card * (2 : ℝ) ^ (S10 mX mY).card * ((A'.card : ℝ) * (B'.card : ℝ)) := by ring
    have hlog_add : log2 ((Afib mX).card : ℝ) + log2 ((Bfib mY).card : ℝ) =
        log2 (((Afib mX).card : ℝ) * ((Bfib mY).card : ℝ)) := by
      unfold log2
      rw [Real.log_mul (Nat.cast_pos.mpr hAne.card_pos).ne' (Nat.cast_pos.mpr hBne.card_pos).ne', add_div]
    have hlog_rhs : log2 ((2 : ℝ) ^ ((S01 mX mY).card + (S10 mX mY).card) * ((A'.card * B'.card : ℕ) : ℝ)) =
        ((S01 mX mY).card : ℝ) + ((S10 mX mY).card : ℝ) + log2 ((A'.card * B'.card : ℕ) : ℝ) := by
      unfold log2
      have hpos' : (0 : ℝ) < ((A'.card * B'.card : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hA'ne.card_pos hB'ne.card_pos)
      rw [Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' hpos'.ne', Real.log_pow, add_div,
          mul_div_cancel_right₀ _ (ne_of_gt ln2_pos), Nat.cast_add]
    have hle_log : log2 (((Afib mX).card : ℝ) * ((Bfib mY).card : ℝ)) ≤
        log2 ((2 : ℝ) ^ ((S01 mX mY).card + (S10 mX mY).card) * ((A'.card * B'.card : ℕ) : ℝ)) := by
      unfold log2
      apply div_le_div_of_nonneg_right _ ln2_pos.le
      exact Real.log_le_log (mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos)) hprod_le
    linarith [hlog_add, hlog_rhs, hle_log, hA'B'_bound]
  -- Average `hfib_le` over `(mX, mY) ~ PM_A × PM_B`
  have hexp_sum :
      (∑ mX : Fin n → Bool, PM_A.pmf mX * log2 ((Afib mX).card : ℝ)) +
      (∑ mY : Fin n → Bool, PM_B.pmf mY * log2 ((Bfib mY).card : ℝ)) ≤
      ∑ i : Fin n, (ri i + (3 / 2 - δ) * vi i) := by
    have hL : (∑ mX : Fin n → Bool, PM_A.pmf mX * log2 ((Afib mX).card : ℝ)) +
        (∑ mY : Fin n → Bool, PM_B.pmf mY * log2 ((Bfib mY).card : ℝ)) =
        ∑ mX : Fin n → Bool, ∑ mY : Fin n → Bool,
          PM_A.pmf mX * PM_B.pmf mY * (log2 ((Afib mX).card : ℝ) + log2 ((Bfib mY).card : ℝ)) := by
      have h1 : ∀ mX, ∑ mY : Fin n → Bool, PM_A.pmf mX * PM_B.pmf mY * log2 ((Afib mX).card : ℝ) =
          PM_A.pmf mX * log2 ((Afib mX).card : ℝ) := by
        intro mX
        calc ∑ mY, PM_A.pmf mX * PM_B.pmf mY * log2 ((Afib mX).card : ℝ)
            = (PM_A.pmf mX * log2 ((Afib mX).card : ℝ)) * ∑ mY, PM_B.pmf mY := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
          _ = PM_A.pmf mX * log2 ((Afib mX).card : ℝ) := by rw [PM_B.sum_one, mul_one]
      have h2 : ∑ mX : Fin n → Bool, ∑ mY : Fin n → Bool, PM_A.pmf mX * PM_B.pmf mY * log2 ((Bfib mY).card : ℝ) =
          ∑ mY : Fin n → Bool, PM_B.pmf mY * log2 ((Bfib mY).card : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro mY _
        calc ∑ mX, PM_A.pmf mX * PM_B.pmf mY * log2 ((Bfib mY).card : ℝ)
            = (PM_B.pmf mY * log2 ((Bfib mY).card : ℝ)) * ∑ mX, PM_A.pmf mX := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
          _ = PM_B.pmf mY * log2 ((Bfib mY).card : ℝ) := by rw [PM_A.sum_one, mul_one]
      simp_rw [mul_add, Finset.sum_add_distrib, h1, h2]
    rw [hL]
    have hstep : ∑ mX : Fin n → Bool, ∑ mY : Fin n → Bool,
        PM_A.pmf mX * PM_B.pmf mY * (log2 ((Afib mX).card : ℝ) + log2 ((Bfib mY).card : ℝ)) ≤
        ∑ mX : Fin n → Bool, ∑ mY : Fin n → Bool,
          PM_A.pmf mX * PM_B.pmf mY *
            (((S01 mX mY).card : ℝ) + ((S10 mX mY).card : ℝ) + (3 / 2 - δ) * ((S00 mX mY).card : ℝ)) := by
      apply Finset.sum_le_sum; intro mX _; apply Finset.sum_le_sum; intro mY _
      by_cases hA : (Afib mX).Nonempty
      · by_cases hB : (Bfib mY).Nonempty
        · exact mul_le_mul_of_nonneg_left (hfib_le mX mY hA hB) (mul_nonneg (PM_A.nonneg mX) (PM_B.nonneg mY))
        · have : PM_B.pmf mY = 0 := by
            dsimp [PM_B]; rw [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hB)]; simp
          simp [this]
      · have : PM_A.pmf mX = 0 := by
          dsimp [PM_A]; rw [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)]; simp
        simp [this]
    -- Compute expectations `E[|S01| + |S10|] = ∑ i, ri i` and `E[|S00|] = ∑ i, vi i`
    have hexp_eq :
        ∑ mX : Fin n → Bool, ∑ mY : Fin n → Bool,
          PM_A.pmf mX * PM_B.pmf mY *
            (((S01 mX mY).card : ℝ) + ((S10 mX mY).card : ℝ) + (3 / 2 - δ) * ((S00 mX mY).card : ℝ)) =
        ∑ i : Fin n, (ri i + (3 / 2 - δ) * vi i) := by
      have hcard_sum : ∀ (mX mY : Fin n → Bool),
          (((S01 mX mY).card : ℝ) + ((S10 mX mY).card : ℝ) + (3 / 2 - δ) * ((S00 mX mY).card : ℝ)) =
          ∑ i : Fin n, ((if mX i = false ∧ mY i = true then (1 : ℝ) else 0) +
                        (if mX i = true ∧ mY i = false then (1 : ℝ) else 0) +
                        (3 / 2 - δ) * (if mX i = false ∧ mY i = false then (1 : ℝ) else 0)) := by
        intro mX mY
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, S01, S10, S00]
      simp_rw [hcard_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext mX; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      -- Marginal probabilities of `mX i = true/false` and `mY i = true/false`
      have hp_t : ∑ mX : Fin n → Bool, (if mX i = true then PM_A.pmf mX else 0) = p1 i := by
        rw [← hPMA_coord i]; dsimp [ProbDist.map]
        apply Finset.sum_congr rfl; intro mX _; by_cases h : mX i = true <;> simp [h]
      have hp_f : ∑ mX : Fin n → Bool, (if mX i = false then PM_A.pmf mX else 0) = 1 - p1 i := by
        have htot : ∑ mX : Fin n → Bool, ((if mX i = true then PM_A.pmf mX else 0) +
            (if mX i = false then PM_A.pmf mX else 0)) = 1 := by
          have : ∀ mX : Fin n → Bool, (if mX i = true then PM_A.pmf mX else 0) +
              (if mX i = false then PM_A.pmf mX else 0) = PM_A.pmf mX := by
            intro mX; cases mX i <;> simp
          simp_rw [this]; exact PM_A.sum_one
        rw [Finset.sum_add_distrib, hp_t] at htot; linarith
      have hq_t : ∑ mY : Fin n → Bool, (if mY i = true then PM_B.pmf mY else 0) = q1 i := by
        rw [← hPMB_coord i]; dsimp [ProbDist.map]
        apply Finset.sum_congr rfl; intro mY _; by_cases h : mY i = true <;> simp [h]
      have hq_f : ∑ mY : Fin n → Bool, (if mY i = false then PM_B.pmf mY else 0) = 1 - q1 i := by
        have htot : ∑ mY : Fin n → Bool, ((if mY i = true then PM_B.pmf mY else 0) +
            (if mY i = false then PM_B.pmf mY else 0)) = 1 := by
          have : ∀ mY : Fin n → Bool, (if mY i = true then PM_B.pmf mY else 0) +
              (if mY i = false then PM_B.pmf mY else 0) = PM_B.pmf mY := by
            intro mY; cases mY i <;> simp
          simp_rw [this]; exact PM_B.sum_one
        rw [Finset.sum_add_distrib, hq_t] at htot; linarith
      have hfac : ∀ (bX bY : Bool),
          ∑ mY : Fin n → Bool, ∑ mX : Fin n → Bool,
            PM_A.pmf mX * PM_B.pmf mY * (if mX i = bX ∧ mY i = bY then (1 : ℝ) else 0) =
          (∑ mX : Fin n → Bool, if mX i = bX then PM_A.pmf mX else 0) *
          (∑ mY : Fin n → Bool, if mY i = bY then PM_B.pmf mY else 0) := by
        intro bX bY
        rw [Finset.sum_comm, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro mX _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro mY _
        by_cases h1 : mX i = bX <;> by_cases h2 : mY i = bY <;> simp [h1, h2]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h3 : ∑ mY : Fin n → Bool, ∑ mX : Fin n → Bool,
          PM_A.pmf mX * PM_B.pmf mY * ((3 / 2 - δ) * if mX i = false ∧ mY i = false then (1 : ℝ) else 0) =
          (3 / 2 - δ) * ((∑ mX : Fin n → Bool, if mX i = false then PM_A.pmf mX else 0) *
                         (∑ mY : Fin n → Bool, if mY i = false then PM_B.pmf mY else 0)) := by
        rw [← hfac false false, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro mY _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro mX _; ring
      rw [hfac false true, hfac true false, h3, hp_t, hp_f, hq_t, hq_f]
      dsimp [ri, vi]; ring
    linarith
  -- Combine `hchainA`, `hchainB`, `hH_MA`, `hH_MB`, `hexp_sum`, and `h₂(y_i) ≤ h₂(r_i)`
  have hlog_prod : log2 ((A.card * B.card : ℕ) : ℝ) = log2 (A.card : ℝ) + log2 (B.card : ℝ) := by
    rw [Nat.cast_mul]; unfold log2; rw [Real.log_mul hApos.ne' hBpos.ne', add_div]
  have hcoord_step : ∀ i : Fin n,
      binaryEntropy (p1 i) + binaryEntropy (q1 i) + ri i + (3 / 2 - δ) * vi i ≤
      F_func (ri i) - ui i / 2 + binaryEntropy (xi i) - ui i - δ * vi i := by
    intro i
    have hp0 : 0 ≤ p1 i := div_nonneg (Nat.cast_nonneg _) hApos.le
    have hp1 : p1 i ≤ 1 := by rw [div_le_one hApos]; exact_mod_cast Finset.card_filter_le _ _
    have hq0 : 0 ≤ q1 i := div_nonneg (Nat.cast_nonneg _) hBpos.le
    have hq1 : q1 i ≤ 1 := by rw [div_le_one hBpos]; exact_mod_cast Finset.card_filter_le _ _
    set yi := max (p1 i) (q1 i)
    have hxy_sum : binaryEntropy (p1 i) + binaryEntropy (q1 i) = binaryEntropy (xi i) + binaryEntropy yi := by
      dsimp [xi, yi]; rcases le_total (p1 i) (q1 i) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, add_comm]
    have hhy_le_hr : binaryEntropy yi ≤ binaryEntropy (ri i) := by
      have hy0 : 0 ≤ yi := le_trans hp0 (le_max_left _ _)
      have hy1 : yi ≤ 1 := max_le hp1 hq1
      have hr0 : 0 ≤ ri i := by dsimp [ri]; nlinarith
      have hr1 : ri i ≤ 1 := by dsimp [ri]; nlinarith
      apply binaryEntropy_le_of_mul_le hy0 hy1 hr0 hr1
      -- `r(1-r) - y(1-y) = (y - 1/2)^2 - (r - 1/2)^2 = (y - 1/2)^2 * (1 - (1 - 2x)^2) ≥ 0`!
      have hx0 : 0 ≤ xi i := le_min hp0 hq0
      have hx1 : xi i ≤ 1 := le_trans (min_le_left _ _) hp1
      have hr_xy : ri i = xi i + yi - 2 * xi i * yi := by
        dsimp [ri, xi, yi]; rcases le_total (p1 i) (q1 i) with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h]; ring
      have hdiff : ri i * (1 - ri i) - yi * (1 - yi) =
          (yi - 1 / 2) ^ 2 * (4 * xi i * (1 - xi i)) := by
        rw [hr_xy]; ring
      nlinarith [sq_nonneg (yi - 1 / 2), mul_nonneg hx0 (by linarith : 0 ≤ 1 - xi i)]
    have halg : ri i + (3 / 2 - δ) * vi i = 3 / 2 - ri i / 2 - (3 / 2) * ui i - δ * vi i := by
      dsimp [ri, ui, vi]; ring
    unfold F_func
    linarith [hxy_sum, hhy_le_hr, halg]
  calc log2 ((A.card * B.card : ℕ) : ℝ)
      ≤ ∑ i : Fin n, (binaryEntropy (p1 i) + binaryEntropy (q1 i) + (ri i + (3 / 2 - δ) * vi i)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        linarith [hlog_prod, hchainA, hchainB, hH_MA, hH_MB, hexp_sum]
    _ ≤ ∑ i : Fin n, (F_func (ri i) - ui i / 2 + binaryEntropy (xi i) - ui i - δ * vi i) :=
        Finset.sum_le_sum (fun i _ => by linarith [hcoord_step i])

/-! ### Theorem 1(a): Binary-to-ternary reduction and qualitative strict separation -/

/-- Theorem 1(a) part 1 (equation (2)):
    If `C_0^{(2)} ≤ 3/2 - δ` and `Φ_λ(x, y) ≤ M` for all `0 ≤ x ≤ y ≤ 1`, then `C_0^{(3)} ≤ M`. -/
theorem ternary_reduction_bound {δ lam M : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hBin : zeroErrorSumCap 2 ≤ 3 / 2 - δ)
    (hPhi : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → Phi δ lam x y ≤ M) :
    zeroErrorSumCap 3 ≤ M := by
  apply zeroErrorSumCap_le_of_forall (by norm_num)
  intro n hn A B hUD
  have hb1 := ternary_bound1 hUD
  have hb2 := ternary_bound2 hBin hUD
  dsimp only at hb1 hb2
  set p1 := fun i : Fin n => ((A.filter (fun a => (a i).val = 1)).card : ℝ) / (A.card : ℝ)
  set q1 := fun i : Fin n => ((B.filter (fun b => (b i).val = 1)).card : ℝ) / (B.card : ℝ)
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hUD.1.card_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hUD.2.1.card_pos
  have hcomb : log2 ((A.card * B.card : ℕ) : ℝ) ≤
      ∑ i : Fin n, Phi δ lam (min (p1 i) (q1 i)) (max (p1 i) (q1 i)) := by
    have hlin : log2 ((A.card * B.card : ℕ) : ℝ) ≤
        (1 - lam) * (∑ i : Fin n, (F_func (p1 i + q1 i - 2 * p1 i * q1 i) - p1 i * q1 i / 2)) +
        lam * (∑ i : Fin n, (F_func (p1 i + q1 i - 2 * p1 i * q1 i) - p1 i * q1 i / 2 +
          binaryEntropy (min (p1 i) (q1 i)) - p1 i * q1 i - δ * ((1 - p1 i) * (1 - q1 i)))) := by
      have h1 := mul_le_mul_of_nonneg_left hb1 (by linarith : 0 ≤ 1 - lam)
      have h2 := mul_le_mul_of_nonneg_left hb2 hlam0
      linarith
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at hlin
    refine hlin.trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
    unfold Phi
    rcases le_total (p1 i) (q1 i) with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]
      have h1 : q1 i + p1 i - 2 * q1 i * p1 i = p1 i + q1 i - 2 * p1 i * q1 i := by ring
      rw [h1]; ring
  have hle_M : ∑ i : Fin n, Phi δ lam (min (p1 i) (q1 i)) (max (p1 i) (q1 i)) ≤ ∑ _i : Fin n, M := by
    apply Finset.sum_le_sum; intro i _
    have hp0 : 0 ≤ p1 i := div_nonneg (Nat.cast_nonneg _) hApos.le
    have hp1 : p1 i ≤ 1 := by rw [div_le_one hApos]; exact_mod_cast Finset.card_filter_le _ _
    have hq0 : 0 ≤ q1 i := div_nonneg (Nat.cast_nonneg _) hBpos.le
    have hq1 : q1 i ≤ 1 := by rw [div_le_one hBpos]; exact_mod_cast Finset.card_filter_le _ _
    exact hPhi (min (p1 i) (q1 i)) (max (p1 i) (q1 i)) (le_min hp0 hq0) min_le_max (max_le hp1 hq1)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hle_M
  exact hcomb.trans hle_M

/-- Rewritten form of `Φ_λ(x, y)` (equation (5) in Section III) for `λ ≠ 0`. -/
lemma Phi_rewritten {δ lam x y : ℝ} (hlam : lam ≠ 0) :
    Phi δ lam x y =
      let r := x + y - 2 * x * y
      let c := 1 / (2 * lam) + 1 - δ
      F_func r - lam * δ * (1 - r) + lam * (binaryEntropy x - c * x * y) := by
  unfold Phi; field_simp; ring

/-- Theorem 1(a) part 2: Qualitative implication `C_0^{(2)} < 3/2 → C_0^{(3)} < C_Sh^{(3)}`. -/
theorem ternary_strict_separation_of_binary (hBin : zeroErrorSumCap 2 < 3 / 2) :
    zeroErrorSumCap 3 < Csh3 := by
  set δ := 3 / 2 - zeroErrorSumCap 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hBin_le : zeroErrorSumCap 2 ≤ 3 / 2 - δ := by dsimp [δ]; linarith
  -- Choose `lam > 0` small enough that:
  -- (1) `lam ≤ 1/100` (so `lam < 0.0288`),
  -- (2) `2^(-0.15 * (1/(2*lam) + 1 - δ)) / ln 2 < 0.24 * δ`.
  have hδ_le : δ ≤ 3 / 2 := by
    -- `zeroErrorSumCap 2 ≥ 0` since `M_2(1) ≥ 1`
    have h0 : 0 ≤ zeroErrorSumCap 2 := by
      obtain ⟨A, B, hUD⟩ := exists_isUD (q := 2) (n := 1) (by norm_num)
      have h1 := log2_card_mul_div_le_zeroErrorSumCap (by norm_num) le_rfl hUD
      have hge1 : (1 : ℝ) ≤ ((A.card * B.card : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.mul_pos hUD.1.card_pos hUD.2.1.card_pos)
      have hlog0 : 0 ≤ log2 ((A.card * B.card : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
        unfold log2; simpa using div_nonneg (Real.log_nonneg hge1) ln2_pos.le
      exact hlog0.trans h1
    dsimp [δ]; linarith
  -- Pick `c₀ > 0` such that `2^(-0.15 * c₀) / ln 2 < 0.24 * δ`, then pick `lam` so `1/(2*lam) + 1 - δ ≥ c₀`
  let K : ℝ := max 100 (Real.log (1 / ((24 : ℝ) / 100 * δ * Real.log 2)) / ((15 : ℝ) / 100 * Real.log 2) + 10)
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let lam : ℝ := 1 / (2 * K)
  have hlam_pos : 0 < lam := by positivity
  have hlam_small : lam ≤ 1 / 200 := by
    dsimp [lam]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ K := le_max_left _ _
    linarith
  have hc_ge : K - 1 ≤ 1 / (2 * lam) + 1 - δ := by
    have h1 : 1 / (2 * lam) = K := by dsimp [lam]; field_simp
    linarith
  have h2pow_lt : (2 : ℝ) ^ (-((15 : ℝ) / 100 * (1 / (2 * lam) + 1 - δ))) / Real.log 2 < (24 : ℝ) / 100 * δ := by
    rw [div_lt_iff₀ ln2_pos]
    have hexp : (2 : ℝ) ^ (-((15 : ℝ) / 100 * (1 / (2 * lam) + 1 - δ))) =
        Real.exp (-((15 : ℝ) / 100 * (1 / (2 * lam) + 1 - δ)) * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    rw [hexp]
    have hrhs_pos : 0 < (24 : ℝ) / 100 * δ * Real.log 2 := by have := ln2_pos; positivity
    rw [← Real.exp_log hrhs_pos, Real.exp_lt_exp]
    have hK_ge : Real.log (1 / ((24 : ℝ) / 100 * δ * Real.log 2)) / ((15 : ℝ) / 100 * Real.log 2) + 10 ≤ K :=
      le_max_right _ _
    rw [Real.log_div (by norm_num) hrhs_pos.ne', Real.log_one, zero_sub] at hK_ge
    have hpos_d : 0 < (15 : ℝ) / 100 * Real.log 2 := by have := ln2_pos; positivity
    have hmul := mul_le_mul_of_nonneg_left hK_ge hpos_d.le
    rw [mul_add, mul_div_cancel₀ _ hpos_d.ne'] at hmul
    nlinarith [hc_ge, ln2_pos]
  -- Bound `Phi δ lam x y ≤ Csh3 - min (0.01) (0.24 * lam * δ)` on `0 ≤ x ≤ y ≤ 1`
  set margin := min ((1 : ℝ) / 100) ((24 : ℝ) / 100 * lam * δ)
  have hmargin_pos : 0 < margin := lt_min (by norm_num) (by positivity)
  have hbound : zeroErrorSumCap 3 ≤ Csh3 - margin := by
    apply ternary_reduction_bound hlam_pos.le (by linarith) hBin_le
    intro x y hx0 hxy hy1
    rw [Phi_rewritten hlam_pos.ne']
    set r := x + y - 2 * x * y
    set c := 1 / (2 * lam) + 1 - δ
    have hr0 : 0 ≤ r := by dsimp [r]; nlinarith
    have hr1 : r ≤ 1 := by dsimp [r]; nlinarith
    have hF := F_func_le_quad hr0 hr1
    have hy0 : 0 ≤ y := le_trans hx0 hxy
    have hc_pos : 0 < c := by
      have hK100 : (100 : ℝ) ≤ K := le_max_left _ _
      dsimp [c]; linarith [hc_ge]
    by_cases hfar : (1 : ℝ) / 10 ≤ |r - aStar|
    · have hsq : (1 : ℝ) / 100 ≤ (r - aStar) ^ 2 := by
        rw [← sq_abs (r - aStar)]; nlinarith [abs_nonneg (r - aStar)]
      have hh : binaryEntropy x ≤ 1 := binaryEntropy_le_one hx0 (by linarith)
      have h1 : 0 ≤ c * x * y := by positivity
      have h2 : 0 ≤ lam * δ * (1 - r) := by positivity
      have h3 : margin ≤ 1 / 100 := min_le_left _ _
      nlinarith
    · push_neg at hfar
      have hr_gt : (31 : ℝ) / 100 < r := by
        have := (abs_lt.mp hfar).1; linarith [aStar_gt_0414]
      have hr_lt : r < (52 : ℝ) / 100 := by
        have := (abs_lt.mp hfar).2; linarith [aStar_lt_0415]
      have hy_gt : (15 : ℝ) / 100 < y := by
        have : r ≤ 2 * y := by dsimp [r]; nlinarith
        linarith
      have h1mr : (48 : ℝ) / 100 < 1 - r := by linarith
      have hgibbs := binaryEntropy_sub_linear_le (c := c * y) hx0 (by linarith)
      have hexp_le : (2 : ℝ) ^ (-(c * y)) ≤ (2 : ℝ) ^ (-((15 : ℝ) / 100 * c)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      have hdiv_le : (2 : ℝ) ^ (-(c * y)) / Real.log 2 < (24 : ℝ) / 100 * δ :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right hexp_le ln2_pos.le) h2pow_lt
      have hF_le : F_func r ≤ Csh3 := by nlinarith [sq_nonneg (r - aStar)]
      have hbracket : binaryEntropy x - c * x * y ≤ (24 : ℝ) / 100 * δ := by
        have hrew : c * x * y = c * y * x := by ring
        linarith
      have h3 : margin ≤ (24 : ℝ) / 100 * lam * δ := min_le_right _ _
      nlinarith
  linarith

/-! ### Theorem 1(b): Five-region analytic verification (`C_0^{(3)} ≤ 2.27137 < C_Sh^{(3)}`) -/

set_option maxHeartbeats 800000 in
/-- Appendix B: Five-region analytic bound `Φ_{0.02}(x, y) ≤ 2.27137` at `δ = 0.019`
    for all `0 ≤ x ≤ y ≤ 1`. -/
lemma Phi_five_regions_le {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    Phi ((19 : ℝ) / 1000) ((2 : ℝ) / 100) x y ≤ (227137 : ℝ) / 100000 := by
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  rw [Phi_rewritten (by norm_num)]
  set r := x + y - 2 * x * y
  have hr0 : 0 ≤ r := by dsimp [r]; nlinarith
  have hr1 : r ≤ 1 := by dsimp [r]; nlinarith
  have hc_val : (1 : ℝ) / (2 * ((2 : ℝ) / 100)) + 1 - (19 : ℝ) / 1000 = (25981 : ℝ) / 1000 := by norm_num
  have hld_val : ((2 : ℝ) / 100) * ((19 : ℝ) / 1000) = (38 : ℝ) / 100000 := by norm_num
  rw [hc_val, hld_val]
  have hCsh := Csh3_lt_2271555
  have ha_lo := aStar_gt_0414
  have ha_hi := aStar_lt_0415
  have hinv := inv_ln2_lt_145
  have hF := F_func_le_quad hr0 hr1
  have hgibbs_y : binaryEntropy x - (25981 : ℝ) / 1000 * x * y ≤
      (145 : ℝ) / 100 * (2 : ℝ) ^ (-((25981 : ℝ) / 1000 * y)) := by
    have h1 := binaryEntropy_sub_linear_le (c := (25981 : ℝ) / 1000 * y) hx0 (by linarith)
    have h2 : (2 : ℝ) ^ (-((25981 : ℝ) / 1000 * y)) / Real.log 2 ≤
        (145 : ℝ) / 100 * (2 : ℝ) ^ (-((25981 : ℝ) / 1000 * y)) := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hinv.le) (by positivity)
    linarith [show (25981 : ℝ) / 1000 * x * y = (25981 : ℝ) / 1000 * y * x by ring]
  -- Region 1: `r < 0.32`
  by_cases hr_32 : r < (32 : ℝ) / 100
  · have hhh : binaryEntropy x ≤ 1 := binaryEntropy_le_one hx0 (by linarith)
    have hdiff : (94 : ℝ) / 1000 < aStar - r := by linarith
    have hsq : ((94 : ℝ) / 1000) ^ 2 < (r - aStar) ^ 2 := by nlinarith
    have hnn1 : 0 ≤ (38 : ℝ) / 100000 * (1 - r) := by linarith
    have hnn2 : 0 ≤ (25981 : ℝ) / 1000 * x * y := by positivity
    nlinarith
  push_neg at hr_32
  -- Region 2: `0.32 ≤ r < 0.38`
  by_cases hr_38 : r < (38 : ℝ) / 100
  · have hy_ge : (16 : ℝ) / 100 ≤ y := by
      have : r ≤ 2 * y := by dsimp [r]; nlinarith
      linarith
    have hexp : (2 : ℝ) ^ (-((25981 : ℝ) / 1000 * y)) ≤ 1 / 16 := by
      have h1 : (2 : ℝ) ^ (-((25981 : ℝ) / 1000 * y)) ≤ (2 : ℝ) ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by norm_num
      linarith
    have hdiff : (34 : ℝ) / 1000 < aStar - r := by linarith
    have hsq : ((34 : ℝ) / 1000) ^ 2 < (r - aStar) ^ 2 := by nlinarith
    have hnn1 : 0 ≤ (38 : ℝ) / 100000 * (1 - r) := by linarith
    nlinarith
  push_neg at hr_38
  -- Region 3: `0.38 ≤ r < 0.40`
  by_cases hr_40 : r < (40 : ℝ) / 100
  · have hy_ge : (25 : ℝ) / 100 ≤ y := by
      by_contra hlt; push_neg at hlt
      have : r ≤ 2 * y * (1 - y) := by dsimp [r]; nlinarith
      have : 2 * y * (1 - y) < (375 : ℝ) / 1000 := by nlinarith
      linarith
    have hexp : (2 : ℝ) ^ (-((25981 : ℝ) / 1000 * y)) ≤ 1 / 80 := by
      have h1 : (2 : ℝ) ^ (-((25981 : ℝ) / 1000 * y)) ≤ (2 : ℝ) ^ (-(32 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-(32 / 5 : ℝ)) < 1 / 80 := by
        rw [Real.rpow_neg (by norm_num), one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
        have hpow5 : ((80 : ℝ) ^ 5) < ((2 : ℝ) ^ (32 / 5 : ℝ)) ^ 5 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (32 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra hle; push_neg at hle
        have := pow_le_pow_left₀ (by positivity) hle 5
        linarith
      linarith
    have hdiff : (14 : ℝ) / 1000 < aStar - r := by linarith
    have hsq : ((14 : ℝ) / 1000) ^ 2 < (r - aStar) ^ 2 := by nlinarith
    have hnn1 : 0 ≤ (38 : ℝ) / 100000 * (1 - r) := by linarith
    nlinarith
  push_neg at hr_40
  -- Regions 4 & 5: `r ≥ 0.40`
  have hF_region4 : F_func r - (38 : ℝ) / 100000 * (1 - r) < (22713384 : ℝ) / 10000000 := by
    by_cases hr_43 : (43 : ℝ) / 100 < r
    · have hdiff : (15 : ℝ) / 1000 < r - aStar := by linarith
      have hsq : ((15 : ℝ) / 1000) ^ 2 < (r - aStar) ^ 2 := by nlinarith
      have hnn1 : 0 ≤ (38 : ℝ) / 100000 * (1 - r) := by linarith
      nlinarith
    · push_neg at hr_43
      have hF_le : F_func r ≤ Csh3 := by nlinarith [sq_nonneg (r - aStar)]
      linarith
  by_cases hx_03 : (3 : ℝ) / 100 ≤ x
  · -- Region 4: `r ≥ 0.40` and `x ≥ 0.03`
    have hy_ge : (27 : ℝ) / 100 ≤ y := by
      by_contra hlt; push_neg at hlt
      have : r ≤ 2 * y * (1 - y) := by dsimp [r]; nlinarith
      have : 2 * y * (1 - y) < (3942 : ℝ) / 10000 := by nlinarith
      linarith
    have hx_pos : 0 < x := by linarith
    have hh_le := binaryEntropy_le_mul_log2_three_div hx_pos (by linarith)
    have hlog_lt7 : log2 (3 / x) < 7 := by
      unfold log2; rw [div_lt_iff₀ ln2_pos]
      have h3x : 3 / x ≤ 100 := by rw [div_le_iff₀ hx_pos]; linarith
      have h1 : Real.log (3 / x) ≤ Real.log 100 := Real.log_le_log (by positivity) h3x
      have h2 : Real.log 100 < Real.log (2 ^ 7) := Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h2; push_cast at h2; linarith
    have hbracket_le0 : binaryEntropy x - (25981 : ℝ) / 1000 * x * y ≤ 0 := by nlinarith
    linarith
  · -- Region 5: `r ≥ 0.40` and `x < 0.03`
    push_neg at hx_03
    have hy_gt : (39 : ℝ) / 100 < y := by
      -- `y * (1 - 2x) = r - x ≥ 0.40 - x`, and `(0.40 - x) > 0.39 * (1 - 2x)` for `x < 0.03`!
      have h1 : y * (1 - 2 * x) = r - x := by dsimp [r]; ring
      have h2 : (39 : ℝ) / 100 * (1 - 2 * x) < (40 : ℝ) / 100 - x := by linarith
      have hpos : 0 < 1 - 2 * x := by linarith
      nlinarith
    have hexp : (2 : ℝ) ^ (-((25981 : ℝ) / 1000 * y)) ≤ 1 / 1024 := by
      have h1 : (2 : ℝ) ^ (-((25981 : ℝ) / 1000 * y)) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 := by norm_num
      linarith
    nlinarith

/-- Theorem 1(b) (`thm:converse` part (b)): Unconditional strict separation
    `C_0^{(3)} ≤ 2.27137 < C_Sh^{(3)}`. -/
theorem ternary_unconditional_converse :
    zeroErrorSumCap 3 ≤ (227137 : ℝ) / 100000 ∧ (227137 : ℝ) / 100000 < Csh3 := by
  constructor
  · apply ternary_reduction_bound (δ := (19 : ℝ) / 1000) (lam := (2 : ℝ) / 100)
      (by norm_num) (by norm_num)
    · have h := binary_adder_converse; linarith
    · intro x y hx0 hxy hy1; exact Phi_five_regions_le hx0 hxy hy1
  · -- `2.27137 < log₂(2 + 2√2)`: prove `2.27137 * ln 2 < log(2 + 2√2)` using `4.828426 < 2 + 2√2`
    unfold Csh3 log2
    rw [lt_div_iff₀ ln2_pos]
    have harg : (4828426 : ℝ) / 1000000 < 2 + 2 * Real.sqrt 2 := by linarith [sqrt2_gt]
    have h1 : Real.log ((4828426 : ℝ) / 1000000) < Real.log (2 + 2 * Real.sqrt 2) :=
      Real.log_lt_log (by norm_num) harg
    -- `log(4.828426) = 2 * ln 2 + log(1.2071065)`
    -- Use `log(x) ≥ 2 * (x - 1) / (x + 1)` for `x ≥ 1` (since `log((1+y)/(1-y)) ≥ 2y` for `y ≥ 0`!)
    -- Actually at `y = 2071065 / 22071065`, `2 * y = 0.1876724`, while `0.27137 * 0.693148 = 0.18810`,
    -- so include `2 * (y + y^3/3) = 0.188223 > 0.18810`!!
    have hlog_ge : ∀ y : ℝ, 0 ≤ y → y < 1 →
        2 * (y + y ^ 3 / 3) ≤ Real.log ((1 + y) / (1 - y)) := by
      intro y hy0 hy1
      let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3)
      have hderiv : ∀ t : ℝ, 0 ≤ t → t < 1 → HasDerivAt f (2 * t ^ 4 / (1 - t ^ 2)) t := by
        intro t ht0 ht1
        have h1mt : 1 - t ≠ 0 := by linarith
        have h1pt : 1 + t ≠ 0 := by linarith
        have hdiv : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1pt h1mt
        have hn : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
        have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
        have hq : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
          convert hn.div hd h1mt using 1; field_simp; ring
        have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
        have hl : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
          convert hq.log hdiv using 1; field_simp [h1mt2]; ring
        have hp : HasDerivAt (fun s : ℝ => 2 * (s + s ^ 3 / 3)) (2 * (1 + t ^ 2)) t := by
          have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
            simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
          exact ((hasDerivAt_id' t).add h3).const_mul 2
        convert hl.sub hp using 1
        field_simp [h1mt2]; ring
      suffices h : 0 ≤ f y by dsimp only [f] at h; linarith
      have hf0 : f 0 = 0 := by simp [f]
      rw [← hf0]
      have hmono : MonotoneOn f (Set.Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · intro t ht; exact (hderiv t ht.1 (lt_of_le_of_lt ht.2 hy1)).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Icc] at ht
          exact (hderiv t ht.1.le (lt_trans ht.2 hy1)).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          rw [(hderiv t ht.1.le (lt_trans ht.2 hy1)).deriv]
          have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, lt_trans ht.2 hy1]
          positivity
      exact hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
    let y : ℝ := (2071065 : ℝ) / 22071065
    have h2 : Real.log ((4828426 : ℝ) / 1000000) = 2 * Real.log 2 + Real.log ((1 + y) / (1 - y)) := by
      have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; ring
      rw [h4, ← Real.log_mul (by norm_num) (by norm_num [y])]
      congr 1; norm_num [y]
    have h3 := hlog_ge y (by norm_num [y]) (by norm_num [y])
    have hnum : (27137 : ℝ) / 100000 * ((693148 : ℝ) / 1000000) < 2 * (y + y ^ 3 / 3) := by
      norm_num [y]
    have hln2 := ln2_lt_0693148
    linarith

end InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac
