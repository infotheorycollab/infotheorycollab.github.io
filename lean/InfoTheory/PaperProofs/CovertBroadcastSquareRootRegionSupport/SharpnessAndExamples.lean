/-
  CovertBroadcastSquareRootRegionSupport/SharpnessAndExamples.lean
  ----------------------------------------------------------------
  Analytical sharpness propositions and exact algebraic example theorems:
    - Proposition 1(1) (`prop1_fisher_lessNoisy_iff`, eq. (28)):
        Exact algebraic less-noisy test for `BEC(e, ε)` vs `BSC(p)`.
    - Proposition 2(1) (`prop2_kppm_expansion`, `prop2_kppm_cone_nonneg`, `prop2_kppm_strict_neg`, eqs. (36)–(37)):
        Analytic `K`-PPM `O(K^{-2})` expansion and exact cone boundary `c ≥ a + b`.
    - Proposition 3 (`prop3_swap_obstruction`, eqs. (41)–(42)):
        5-register swap channel obstruction to cross-coordinate output auxiliaries.
    - Example 2 (`example2_tan_lee_converse`, `example2_tan_lee_refutation`):
        `k ≥ L_2` converse and exact algebraic refutation of Tan–Lee (2019) eqs. (29)–(30).
    - Example 5 (`example5_su_degraded_slope`):
        Exact rational chi-square values `9/136`, `1/4`, and stochastic small-`k` slope lower bound `9/25`.
-/
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.HybridConverse
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.SwapRegisters
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.StrictDegradation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-! ## Proposition 1(1): Exact Algebraic Less-Noisy Test for `BEC(e, ε)` vs `BSC(p)` (eq. (28)) -/

section Prop1FisherTest

/-- Noisy binary erasure channel `BEC(e, ε)` on `Bool → Fin 3` (eq. (27)):
    row `false` = `[(1-e)(1-ε), (1-e)ε, e]`, row `true` = `[(1-e)ε, (1-e)(1-ε), e]`. -/
noncomputable def noisyBEC (e ε : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    DMC Bool (Fin 3) where
  trans x y := match x, y with
    | false, ⟨0, _⟩ => (1 - e) * (1 - ε)
    | false, ⟨1, _⟩ => (1 - e) * ε
    | false, ⟨2, _⟩ => e
    | true, ⟨0, _⟩ => (1 - e) * ε
    | true, ⟨1, _⟩ => (1 - e) * (1 - ε)
    | true, ⟨2, _⟩ => e
  nonneg x y := by
    cases x <;> fin_cases y <;> dsimp only <;> nlinarith
  sum_one x := by
    cases x <;> simp [Fin.sum_univ_three] <;> ring

/-- Binary symmetric channel `BSC(p)` on `Bool → Bool`. -/
noncomputable def bscDMC (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : DMC Bool Bool where
  trans x y := if x = y then 1 - p else p
  nonneg x y := by split_ifs <;> linarith
  sum_one x := by cases x <;> simp

/-- Bernoulli distribution on `Bool` with `Pr[true] = t`. -/
noncomputable def bernBool (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ProbDist Bool where
  pmf b := if b then t else 1 - t
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp

/-- Fisher information `J_W(t) := ∑_y (W_1(y) - W_0(y))^2 / ((1-t) W_0(y) + t W_1(y))`
    of a binary-input channel `W : DMC Bool Y` at `t ∈ [0, 1]`. -/
noncomputable def binaryFisher {Y : Type*} [Fintype Y] (W : DMC Bool Y) (t : ℝ) : ℝ :=
  ∑ y : Y, (W.trans true y - W.trans false y) ^ 2 /
    ((1 - t) * W.trans false y + t * W.trans true y)

/-- Explicit Fisher information of `BEC(e, ε)` in terms of `s = t(1 - t)`. -/
lemma binaryFisher_noisyBEC {e ε t : ℝ} (he0 : 0 < e) (he1 : e < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binaryFisher (noisyBEC e ε he0.le he1.le hε0.le hε1.le) t =
      (1 - e) * (1 - 2 * ε) ^ 2 / (ε * (1 - ε) + (1 - 2 * ε) ^ 2 * (t * (1 - t))) := by
  unfold binaryFisher noisyBEC
  rw [Fin.sum_univ_three]
  dsimp only
  have h1e : 0 < 1 - e := by linarith
  have h0_pos : 0 < (1 - t) * ((1 - e) * (1 - ε)) + t * ((1 - e) * ε) := by
    have : (1 - t) * ((1 - e) * (1 - ε)) + t * ((1 - e) * ε) =
        (1 - e) * ((1 - t) * (1 - ε) + t * ε) := by ring
    rw [this]; apply mul_pos h1e; by_cases h : 0 < t <;> nlinarith
  have h1_pos : 0 < (1 - t) * ((1 - e) * ε) + t * ((1 - e) * (1 - ε)) := by
    have : (1 - t) * ((1 - e) * ε) + t * ((1 - e) * (1 - ε)) =
        (1 - e) * ((1 - t) * ε + t * (1 - ε)) := by ring
    rw [this]; apply mul_pos h1e; by_cases h : 0 < t <;> nlinarith
  have hd_pos : 0 < ε * (1 - ε) + (1 - 2 * ε) ^ 2 * (t * (1 - t)) := by
    have ha : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
    have hb : 0 ≤ (1 - 2 * ε) ^ 2 * (t * (1 - t)) := mul_nonneg (sq_nonneg _) (mul_nonneg ht0 (by linarith))
    linarith
  have h3 : (e - e) ^ 2 / ((1 - t) * e + t * e) = 0 := by simp
  rw [h3, add_zero, div_add_div _ _ h0_pos.ne' h1_pos.ne']
  rw [div_eq_div_iff (mul_ne_zero h0_pos.ne' h1_pos.ne') hd_pos.ne']
  ring

/-- Explicit Fisher information of `BSC(p)` in terms of `s = t(1 - t)`. -/
lemma binaryFisher_bsc {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binaryFisher (bscDMC p hp0.le hp1.le) t =
      (1 - 2 * p) ^ 2 / (p * (1 - p) + (1 - 2 * p) ^ 2 * (t * (1 - t))) := by
  unfold binaryFisher bscDMC
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  have h0_pos : 0 < (1 - t) * (1 - p) + t * p := by by_cases h : 0 < t <;> nlinarith
  have h1_pos : 0 < (1 - t) * p + t * (1 - p) := by by_cases h : 0 < t <;> nlinarith
  have hd_pos : 0 < p * (1 - p) + (1 - 2 * p) ^ 2 * (t * (1 - t)) := by
    have ha : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    have hb : 0 ≤ (1 - 2 * p) ^ 2 * (t * (1 - t)) := mul_nonneg (sq_nonneg _) (mul_nonneg ht0 (by linarith))
    linarith
  have hprod : ((1 - t) * (1 - p) + t * p) * ((1 - t) * p + t * (1 - p)) =
      p * (1 - p) + (1 - 2 * p) ^ 2 * (t * (1 - t)) := by ring
  rw [div_add_div _ _ h1_pos.ne' h0_pos.ne']
  have hcomm : ((1 - t) * p + t * (1 - p)) * ((1 - t) * (1 - p) + t * p) =
      p * (1 - p) + (1 - 2 * p) ^ 2 * (t * (1 - t)) := by linarith
  rw [hcomm]; congr 1; ring

/-- Second derivative of `-H_nats((1-t) W_0 + t W_1)` equals `binaryFisher W t` on `(0, 1)`. -/
lemma hasDerivAt_negEnt_binary {Y : Type*} [Fintype Y] (W : DMC Bool Y)
    (hpos : ∀ x y, 0 < W.trans x y) :
    let F : ℝ → ℝ := fun t => ∑ y : Y,
      ((1 - t) * W.trans false y + t * W.trans true y) *
        Real.log ((1 - t) * W.trans false y + t * W.trans true y)
    let F' : ℝ → ℝ := fun t => ∑ y : Y,
      (W.trans true y - W.trans false y) *
        (Real.log ((1 - t) * W.trans false y + t * W.trans true y) + 1)
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' t) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F' (binaryFisher W t) t) := by
  intro F F'
  have hpy_pos : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ y : Y,
      0 < (1 - t) * W.trans false y + t * W.trans true y := by
    intro t ht y
    have h0 := hpos false y
    have h1 := hpos true y
    by_cases h : 0 < t <;> nlinarith [ht.1, ht.2, h0, h1]
  constructor
  · intro t ht
    refine HasDerivAt.fun_sum fun y _ => ?_
    have hq_pos := hpy_pos t ht y
    have hq : HasDerivAt (fun s => (1 - s) * W.trans false y + s * W.trans true y)
        (W.trans true y - W.trans false y) t := by
      have h1 : HasDerivAt (fun s => (1 - s) * W.trans false y) (-W.trans false y) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (W.trans false y)
      have h2 : HasDerivAt (fun s => s * W.trans true y) (W.trans true y) t := by
        simpa using (hasDerivAt_id t).mul_const (W.trans true y)
      convert h1.add h2 using 1; ring
    have hlog : HasDerivAt (fun s => Real.log ((1 - s) * W.trans false y + s * W.trans true y))
        ((W.trans true y - W.trans false y) / ((1 - t) * W.trans false y + t * W.trans true y)) t :=
      hq.log hq_pos.ne'
    convert hq.mul hlog using 1
    rw [mul_div_cancel₀ _ hq_pos.ne']; ring
  · intro t ht
    unfold binaryFisher
    refine HasDerivAt.fun_sum fun y _ => ?_
    have hq_pos := hpy_pos t ht y
    have hq : HasDerivAt (fun s => (1 - s) * W.trans false y + s * W.trans true y)
        (W.trans true y - W.trans false y) t := by
      have h1 : HasDerivAt (fun s => (1 - s) * W.trans false y) (-W.trans false y) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (W.trans false y)
      have h2 : HasDerivAt (fun s => s * W.trans true y) (W.trans true y) t := by
        simpa using (hasDerivAt_id t).mul_const (W.trans true y)
      convert h1.add h2 using 1; ring
    have hlog : HasDerivAt (fun s => Real.log ((1 - s) * W.trans false y + s * W.trans true y) + 1)
        ((W.trans true y - W.trans false y) / ((1 - t) * W.trans false y + t * W.trans true y)) t := by
      simpa using (hq.log hq_pos.ne').add_const 1
    convert hlog.const_mul (W.trans true y - W.trans false y) using 1
    ring

private lemma entNats_bernBool_eq {Y : Type*} [Fintype Y] (W : DMC Bool Y)
    (hWpos : ∀ x y, 0 < W.trans x y) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    entNats (outDist W (bernBool t ht0 ht1)) =
      -(∑ y : Y, ((1 - t) * W.trans false y + t * W.trans true y) *
        Real.log ((1 - t) * W.trans false y + t * W.trans true y)) := by
  rw [entNats_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hpmf : (outDist W (bernBool t ht0 ht1)).pmf y =
      (1 - t) * W.trans false y + t * W.trans true y := by
    simp only [outDist_pmf, Fintype.sum_bool, bernBool]; simp; ring
  have hp : 0 < (outDist W (bernBool t ht0 ht1)).pmf y := by
    rw [hpmf]; by_cases h : 0 < t <;> nlinarith [hWpos false y, hWpos true y]
  rw [if_neg (not_le.mpr hp), hpmf]; ring

private lemma divFunc_bernBool_eq {Y : Type*} [Fintype Y] (W : DMC Bool Y)
    (hWp : ∀ x y, 0 < W.trans x y) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    divFunc W false (bernBool s hs0 hs1) =
      (∑ y : Y, ((1 - s) * W.trans false y + s * W.trans true y) *
        Real.log ((1 - s) * W.trans false y + s * W.trans true y)) -
      ((1 - s) * ∑ y : Y, W.trans false y * Real.log (W.trans false y) +
       s * ∑ y : Y, W.trans true y * Real.log (W.trans false y)) := by
  rw [divFunc, klNats_eq_sum]
  have hpmf : ∀ y : Y, (outDist W (bernBool s hs0 hs1)).pmf y =
      (1 - s) * W.trans false y + s * W.trans true y := fun y => by
    simp only [outDist_pmf, Fintype.sum_bool, bernBool]; simp; ring
  have h1 : (∑ y : Y, if (outDist W (bernBool s hs0 hs1)).pmf y ≤ 0 then 0
      else (outDist W (bernBool s hs0 hs1)).pmf y *
        Real.log ((outDist W (bernBool s hs0 hs1)).pmf y / (dmcRow W false).pmf y)) =
      ∑ y : Y, (((1 - s) * W.trans false y + s * W.trans true y) *
          Real.log ((1 - s) * W.trans false y + s * W.trans true y) -
        ((1 - s) * (W.trans false y * Real.log (W.trans false y)) +
         s * (W.trans true y * Real.log (W.trans false y)))) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hp : 0 < (outDist W (bernBool s hs0 hs1)).pmf y := by
      rw [hpmf y]; by_cases h : 0 < s <;> nlinarith [hWp false y, hWp true y]
    rw [if_neg (not_le.mpr hp), hpmf y, dmcRow,
      Real.log_div (by rw [← hpmf y]; exact hp.ne') (hWp false y).ne']
    ring
  rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma miNats_bernBool_eq {Y : Type*} [Fintype Y] {k : ℕ}
    (PU : ProbDist (Fin k)) (K : DMC (Fin k) Bool) (W : DMC Bool Y)
    (hWp : ∀ x y, 0 < W.trans x y) :
    let t_u : Fin k → ℝ := fun u => K.trans u true
    let tbar : ℝ := ∑ u : Fin k, PU.pmf u * t_u u
    miNats ((dmcComp K W).joint PU) =
      (∑ u : Fin k, PU.pmf u * ∑ y : Y,
        ((1 - t_u u) * W.trans false y + t_u u * W.trans true y) *
          Real.log ((1 - t_u u) * W.trans false y + t_u u * W.trans true y)) -
      (∑ y : Y, ((1 - tbar) * W.trans false y + tbar * W.trans true y) *
        Real.log ((1 - tbar) * W.trans false y + tbar * W.trans true y)) := by
  intro t_u tbar
  have htu_mem : ∀ u, t_u u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨K.nonneg u true, by linarith [K.sum_one u, K.nonneg u false, Fintype.sum_bool (K.trans u)]⟩
  have htbar_mem : tbar ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact Finset.sum_nonneg fun u _ => mul_nonneg (PU.nonneg u) (htu_mem u).1
    · calc tbar ≤ ∑ u : Fin k, PU.pmf u * 1 :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (htu_mem u).2 (PU.nonneg u)
        _ = 1 := by simp [PU.sum_one]
  have h1 : miNats ((dmcComp K W).joint PU) =
      entNats (outDist W (outDist K PU)) - ∑ u : Fin k, PU.pmf u * entNats (outDist W (dmcRow K u)) := by
    have hmarkov := miNats_markov_eq_exp_divFunc_sub W false
      (fun _ y hy => absurd hy (hWp false y).ne') PU K
    have hdiv : ∀ (p : ProbDist Bool),
        divFunc W false p = -entNats (outDist W p) - ∑ y : Y, (outDist W p).pmf y * Real.log (W.trans false y) := by
      intro p
      rw [divFunc, klNats_eq_sum, entNats_eq_sum]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hp : 0 < (outDist W p).pmf y := by
        simp only [outDist_pmf, Fintype.sum_bool]
        have hsum := p.sum_one; rw [Fintype.sum_bool] at hsum
        by_cases h : 0 < p.pmf true
        · nlinarith [p.nonneg false, hWp true y, hWp false y]
        · nlinarith [p.nonneg true, hWp true y, hWp false y]
      rw [if_neg (not_le.mpr hp), if_neg (not_le.mpr hp), dmcRow,
        Real.log_div hp.ne' (hWp false y).ne']
      ring
    rw [hmarkov, hdiv (outDist K PU)]
    simp_rw [hdiv]
    have hlin : (∑ u : Fin k, PU.pmf u * ∑ y : Y, (outDist W (dmcRow K u)).pmf y * Real.log (W.trans false y)) =
        ∑ y : Y, (outDist W (outDist K PU)).pmf y * Real.log (W.trans false y) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      simp only [outDist_pmf, dmcRow, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    linarith
  rw [h1]
  have hbar_eq : outDist K PU = bernBool tbar htbar_mem.1 htbar_mem.2 := by
    apply probDist_ext; intro b; cases b
    · simp only [outDist_pmf, bernBool, Bool.false_eq_true, ↓reduceIte, tbar, t_u]
      have hfalse : ∀ u : Fin k, K.trans u false = 1 - K.trans u true := fun u => by
        have := K.sum_one u; rw [Fintype.sum_bool] at this; linarith
      simp_rw [hfalse, mul_sub, mul_one, Finset.sum_sub_distrib, PU.sum_one]
    · simp [outDist_pmf, bernBool, tbar, t_u]
  have hrow_eq : ∀ u : Fin k, dmcRow K u = bernBool (t_u u) (htu_mem u).1 (htu_mem u).2 := by
    intro u; apply probDist_ext; intro b; cases b
    · simp only [dmcRow, bernBool, Bool.false_eq_true, ↓reduceIte, t_u]
      have := K.sum_one u; rw [Fintype.sum_bool] at this; linarith
    · simp [dmcRow, bernBool, t_u]
  rw [hbar_eq, entNats_bernBool_eq W hWp tbar htbar_mem.1 htbar_mem.2]
  have hsum_u : (∑ u : Fin k, PU.pmf u * entNats (outDist W (dmcRow K u))) =
      -(∑ u : Fin k, PU.pmf u * ∑ y : Y,
        ((1 - t_u u) * W.trans false y + t_u u * W.trans true y) *
          Real.log ((1 - t_u u) * W.trans false y + t_u u * W.trans true y)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hrow_eq u, entNats_bernBool_eq W hWp (t_u u) (htu_mem u).1 (htu_mem u).2]; ring
  rw [hsum_u]; ring

set_option maxHeartbeats 400000 in
/-- **Proposition 1, Part 1 (Exact Algebraic Less-Noisy Test, eq. (28)):**
    For `W_1 = BEC(e, ε)` and `W_2 = BSC(p)` with `0 < e < 1 and 0 < ε, p < 1/2`,
    `W_1 ⪰_ln W_2` holds if and only if
    `(1 - e)(1 - 2ε)^2 ≥ (1 - 2p)^2` and `(1 - e)(1 - 2ε)^2 / (ε(1 - ε)) ≥ (1 - 2p)^2 / (p(1 - p))`. -/
theorem prop1_fisher_lessNoisy_iff_full_erasure_range {e ε p : ℝ}
    (he0 : 0 < e) (he1 : e < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    LessNoisy (noisyBEC e ε he0.le (by linarith) hε0.le (by linarith))
              (bscDMC p hp0.le (by linarith)) ↔
      (1 - e) * (1 - 2 * ε) ^ 2 ≥ (1 - 2 * p) ^ 2 ∧
      (1 - e) * (1 - 2 * ε) ^ 2 / (ε * (1 - ε)) ≥ (1 - 2 * p) ^ 2 / (p * (1 - p)) := by
  let W1 := noisyBEC e ε he0.le (by linarith) hε0.le (by linarith)
  let W2 := bscDMC p hp0.le (by linarith)
  have hW1_pos : ∀ x y, 0 < W1.trans x y := by
    intro x y; cases x <;> fin_cases y <;> dsimp only [W1, noisyBEC] <;> nlinarith
  have hW2_pos : ∀ x y, 0 < W2.trans x y := by
    intro x y; cases x <;> cases y <;> dsimp only [W2, bscDMC] <;> simp <;> linarith
  -- Algebraic equivalence: `∀ t ∈ [0, 1], J_{W1}(t) ≥ J_{W2}(t)` ↔ the two endpoint inequalities (28)!
  have hfisher_iff : (∀ t ∈ Set.Icc (0 : ℝ) 1, binaryFisher W2 t ≤ binaryFisher W1 t) ↔
      (1 - e) * (1 - 2 * ε) ^ 2 ≥ (1 - 2 * p) ^ 2 ∧
      (1 - e) * (1 - 2 * ε) ^ 2 / (ε * (1 - ε)) ≥ (1 - 2 * p) ^ 2 / (p * (1 - p)) := by
    have hA1_pos : 0 < (1 - e) * (1 - 2 * ε) ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
    have hA2_pos : 0 < (1 - 2 * p) ^ 2 := sq_pos_of_pos (by linarith)
    have hB1_pos : 0 < ε * (1 - ε) := mul_pos hε0 (by linarith)
    have hB2_pos : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    constructor
    · intro hall
      constructor
      · have hhalf := hall (1 / 2) ⟨by norm_num, by norm_num⟩
        rw [binaryFisher_noisyBEC he0 (by linarith) hε0 (by linarith) (by norm_num) (by norm_num),
            binaryFisher_bsc hp0 (by linarith) (by norm_num) (by norm_num)] at hhalf
        have hd1 : ε * (1 - ε) + (1 - 2 * ε) ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 4 := by ring
        have hd2 : p * (1 - p) + (1 - 2 * p) ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 4 := by ring
        rw [hd1, hd2] at hhalf
        linarith
      · have hzero := hall 0 ⟨le_rfl, by norm_num⟩
        rw [binaryFisher_noisyBEC he0 (by linarith) hε0 (by linarith) le_rfl (by norm_num),
            binaryFisher_bsc hp0 (by linarith) le_rfl (by norm_num)] at hzero
        simpa using hzero
    · rintro ⟨hc1, hc2⟩ t ht
      rw [binaryFisher_noisyBEC he0 (by linarith) hε0 (by linarith) ht.1 ht.2,
          binaryFisher_bsc hp0 (by linarith) ht.1 ht.2]
      set s := t * (1 - t)
      have hs0 : 0 ≤ s := mul_nonneg ht.1 (by linarith [ht.2])
      have hs1 : s ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have hd1 : 0 < ε * (1 - ε) + (1 - 2 * ε) ^ 2 * s := by nlinarith
      have hd2 : 0 < p * (1 - p) + (1 - 2 * p) ^ 2 * s := by nlinarith
      rw [div_le_div_iff₀ hd2 hd1]
      -- Cross-multiplied difference is linear in `s ∈ [0, 1/4]`, nonnegative at `s = 0` and `s = 1/4`!
      have h0 : (1 - 2 * p) ^ 2 * (ε * (1 - ε)) ≤ (1 - e) * (1 - 2 * ε) ^ 2 * (p * (1 - p)) := by
        have := (div_le_div_iff₀ hB2_pos hB1_pos).mp hc2
        linarith
      have h14 : (1 - 2 * p) ^ 2 * (1 / 4) ≤ (1 - e) * (1 - 2 * ε) ^ 2 * (1 / 4) := by linarith
      have hlin : (1 - e) * (1 - 2 * ε) ^ 2 * (p * (1 - p) + (1 - 2 * p) ^ 2 * s) -
          (1 - 2 * p) ^ 2 * (ε * (1 - ε) + (1 - 2 * ε) ^ 2 * s) =
          (1 - 4 * s) * ((1 - e) * (1 - 2 * ε) ^ 2 * (p * (1 - p)) - (1 - 2 * p) ^ 2 * (ε * (1 - ε))) +
          4 * s * ((1 - e) * (1 - 2 * ε) ^ 2 * (1 / 4) - (1 - 2 * p) ^ 2 * (1 / 4)) := by ring
      nlinarith
  -- Now relate `LessNoisy W1 W2` to `∀ t ∈ [0, 1], J_{W2}(t) ≤ J_{W1}(t)` via convexity of `t ↦ D_1(Bern(t)) - D_2(Bern(t))`!
  -- Note: `D_1(Bern(t)) - D_2(Bern(t))` differs from `F_1(t) - F_2(t)` by an affine function of `t`!
  let F1 : ℝ → ℝ := fun t => ∑ y : Fin 3,
    ((1 - t) * W1.trans false y + t * W1.trans true y) *
      Real.log ((1 - t) * W1.trans false y + t * W1.trans true y)
  let F2 : ℝ → ℝ := fun t => ∑ y : Bool,
    ((1 - t) * W2.trans false y + t * W2.trans true y) *
      Real.log ((1 - t) * W2.trans false y + t * W2.trans true y)
  rw [← hfisher_iff]
  constructor
  · intro hln t ht
    -- By Lemma 1(1), `t ↦ D_1(Bern(t)) - D_2(Bern(t))` is convex, hence `F1 - F2` is convex on `[0, 1]`,
    -- so its second derivative `binaryFisher W1 t - binaryFisher W2 t ≥ 0`!
    obtain ⟨hF1, hF1'⟩ := hasDerivAt_negEnt_binary W1 hW1_pos
    obtain ⟨hF2, hF2'⟩ := hasDerivAt_negEnt_binary W2 hW2_pos
    let G : ℝ → ℝ := fun s => F1 s - F2 s
    let G' : ℝ → ℝ := fun s =>
      (∑ y : Fin 3, (W1.trans true y - W1.trans false y) *
        (Real.log ((1 - s) * W1.trans false y + s * W1.trans true y) + 1)) -
      (∑ y : Bool, (W2.trans true y - W2.trans false y) *
        (Real.log ((1 - s) * W2.trans false y + s * W2.trans true y) + 1))
    -- `G` is convex on `[0, 1]` because `D_1(Bern(s)) - D_2(Bern(s)) = G(s) + linear(s)` is convex by `lemma1_lessNoisy_convex`!
    have hG_conv : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        G ((1 - lam) * a + lam * b) ≤ (1 - lam) * G a + lam * G b := by
      intro a ha b hb lam hlam
      have hconv := lemma1_lessNoisy_convex W1 W2 false
        (fun _ y hy => absurd hy (hW1_pos false y).ne')
        (fun _ y hy => absurd hy (hW2_pos false y).ne')
        hln lam hlam.1 hlam.2 (bernBool a ha.1 ha.2) (bernBool b hb.1 hb.2)
      have hmix_eq : mixDist lam hlam.1 hlam.2 (bernBool a ha.1 ha.2) (bernBool b hb.1 hb.2) =
          bernBool ((1 - lam) * a + lam * b) (by nlinarith [ha.1, hb.1, hlam.1, hlam.2])
            (by nlinarith [ha.2, hb.2, hlam.1, hlam.2]) := by
        apply probDist_ext; intro x; cases x <;> simp [mixDist, bernBool] <;> ring
      rw [hmix_eq] at hconv
      rw [divFunc_bernBool_eq W1 hW1_pos, divFunc_bernBool_eq W2 hW2_pos,
          divFunc_bernBool_eq W1 hW1_pos, divFunc_bernBool_eq W2 hW2_pos,
          divFunc_bernBool_eq W1 hW1_pos, divFunc_bernBool_eq W2 hW2_pos] at hconv
      dsimp only [G, F1, F2]
      linarith
    -- Convexity of `G` on `[0, 1]` implies `G'` is monotone on `[0, 1]`, hence `G''(t) = J_{W1}(t) - J_{W2}(t) ≥ 0`!
    have hG'_mono : MonotoneOn G' (Set.Icc (0 : ℝ) 1) := by
      intro a ha b hb hab
      by_cases heq : a = b
      · rw [heq]
      have hlt : a < b := lt_of_le_of_ne hab heq
      -- For any `h ∈ (0, b - a)`, `(G(a + h) - G(a)) / h ≤ (G(b) - G(a)) / (b - a) ≤ (G(b) - G(b - h)) / h`
      have hsec : ∀ c ∈ Set.Ioo a b, (G c - G a) / (c - a) ≤ (G b - G a) / (b - a) := by
        intro c hc
        let lam := (c - a) / (b - a)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith [hc.1]) (by linarith)
        have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hc.2])
        have hc_eq : (1 - lam) * a + lam * b = c := by dsimp only [lam]; field_simp [(by linarith : b - a ≠ 0)]; ring
        have hle := hG_conv a ha b hb lam ⟨hlam0, hlam1⟩
        rw [hc_eq] at hle
        rw [div_le_div_iff₀ (by linarith [hc.1]) (by linarith)]
        have h1 : G c - G a ≤ lam * (G b - G a) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ b - a)
        have hrhs : lam * (G b - G a) * (b - a) = (G b - G a) * (c - a) := by
          dsimp only [lam]; field_simp [(by linarith : b - a ≠ 0)]
        linarith
      have hsec2 : ∀ c ∈ Set.Ioo a b, (G b - G a) / (b - a) ≤ (G b - G c) / (b - c) := by
        intro c hc
        let lam := (c - a) / (b - a)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith [hc.1]) (by linarith)
        have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hc.2])
        have hc_eq : (1 - lam) * a + lam * b = c := by dsimp only [lam]; field_simp [(by linarith : b - a ≠ 0)]; ring
        have hle := hG_conv a ha b hb lam ⟨hlam0, hlam1⟩
        rw [hc_eq] at hle
        rw [div_le_div_iff₀ (by linarith) (by linarith [hc.2])]
        have h1 : (1 - lam) * (G b - G a) ≤ G b - G c := by linarith
        have h1lam : 1 - lam = (b - c) / (b - a) := by dsimp only [lam]; field_simp [(by linarith : b - a ≠ 0)]; ring
        rw [h1lam] at h1
        have h2 : (b - c) * (G b - G a) ≤ (G b - G c) * (b - a) := by
          have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ b - a)
          have hne : b - a ≠ 0 := by linarith
          have hlhs : (b - c) / (b - a) * (G b - G a) * (b - a) = (b - c) * (G b - G a) := by
            field_simp [hne]
          linarith
        linarith
      have hGa : HasDerivAt G (G' a) a := (hF1 a ha).sub (hF2 a ha)
      have hGb : HasDerivAt G (G' b) b := (hF1 b hb).sub (hF2 b hb)
      have hA_le : G' a ≤ (G b - G a) / (b - a) := by
        apply le_of_tendsto hGa.tendsto_slope_zero_right
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with h hh
        simp only [smul_eq_mul, inv_mul_eq_div]
        have hmem : a + h ∈ Set.Ioo a b := ⟨by linarith [hh.1], by linarith [hh.2]⟩
        simpa [add_sub_cancel_left] using hsec (a + h) hmem
      have hB_ge : (G b - G a) / (b - a) ≤ G' b := by
        apply ge_of_tendsto hGb.tendsto_slope_zero_left
        filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hlt)] with h hh
        simp only [smul_eq_mul, inv_mul_eq_div]
        have hmem : b + h ∈ Set.Ioo a b := ⟨by linarith [hh.1], by linarith [hh.2]⟩
        have h1 := hsec2 (b + h) hmem
        have heq : (G b - G (b + h)) / (b - (b + h)) = (G (b + h) - G b) / h := by
          have hne : h ≠ 0 := hh.2.ne
          field_simp [hne]; ring
        linarith
      linarith
    -- Derivative of monotone `G'` is `≥ 0` on `[0, 1]`!
    have hG'' : HasDerivAt G' (binaryFisher W1 t - binaryFisher W2 t) t := (hF1' t ht).sub (hF2' t ht)
    by_cases ht1 : t < 1
    · have hnn : 0 ≤ binaryFisher W1 t - binaryFisher W2 t := by
        apply ge_of_tendsto hG''.tendsto_slope_zero_right
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht1)] with h hh
        simp only [smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hh.1.le)
          (sub_nonneg.mpr (hG'_mono ht ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩ (by linarith [hh.1])))
      linarith
    · have ht_eq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst ht_eq
      have hnn : 0 ≤ binaryFisher W1 1 - binaryFisher W2 1 := by
        apply ge_of_tendsto hG''.tendsto_slope_zero_left
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with h hh
        simp only [smul_eq_mul]
        have h1 : G' (1 + h) - G' 1 ≤ 0 :=
          sub_nonpos.mpr (hG'_mono ⟨by linarith [hh.1], by linarith [hh.2]⟩ ⟨by norm_num, le_rfl⟩ (by linarith [hh.2]))
        have h2 : h⁻¹ ≤ 0 := inv_nonpos.mpr hh.2.le
        exact mul_nonneg_of_nonpos_of_nonpos h2 h1
      linarith
  · -- Converse direction: `J_{W2} ≤ J_{W1}` on `[0, 1]` implies `F1 - F2` is convex on `[0, 1]`,
    -- which gives `I(U; Y_1) ≥ I(U; Y_2)` for every Markov chain `U → X → (Y_1, Y_2)`!
    intro hJ k PU K
    obtain ⟨hF1, hF1'⟩ := hasDerivAt_negEnt_binary W1 hW1_pos
    obtain ⟨hF2, hF2'⟩ := hasDerivAt_negEnt_binary W2 hW2_pos
    let G : ℝ → ℝ := fun s => F1 s - F2 s
    let G' : ℝ → ℝ := fun s =>
      (∑ y : Fin 3, (W1.trans true y - W1.trans false y) *
        (Real.log ((1 - s) * W1.trans false y + s * W1.trans true y) + 1)) -
      (∑ y : Bool, (W2.trans true y - W2.trans false y) *
        (Real.log ((1 - s) * W2.trans false y + s * W2.trans true y) + 1))
    have hG'_mono : MonotoneOn G' (Set.Icc (0 : ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact fun s hs => ((hF1' s hs).sub (hF2' s hs)).continuousAt.continuousWithinAt
      · exact fun s hs => ((hF1' s (interior_subset hs)).sub (hF2' s (interior_subset hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsm : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
        have hG's : HasDerivAt G' (binaryFisher W1 s - binaryFisher W2 s) s :=
          (hF1' s hsm).sub (hF2' s hsm)
        rw [hG's.deriv]
        linarith [hJ s hsm]
    -- `G` is convex on `[0, 1]`: for any `t_u ∈ [0, 1]` and `tbar = ∑_u P(u) t_u`,
    -- `G(t_u) ≥ G(tbar) + G'(tbar) * (t_u - tbar)` by MVT + monotonicity of `G'`!
    have hG_support : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        G b ≥ G a + G' a * (b - a) := by
      intro a ha b hb
      rcases lt_trichotomy a b with hab | rfl | hba
      · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope G hab
          (fun s hs => ((hF1 s ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩).sub
            (hF2 s ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩)).continuousAt.continuousWithinAt)
          (fun s hs => ((hF1 s ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩).sub
            (hF2 s ⟨by linarith [ha.1, hs.1], by linarith [hb.2, hs.2]⟩)).differentiableAt.differentiableWithinAt)
        have hcm : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1, hc.1], by linarith [hb.2, hc.2]⟩
        have hGc : HasDerivAt G (G' c) c := (hF1 c hcm).sub (hF2 c hcm)
        rw [hGc.deriv] at hderiv
        have hge : G' a ≤ G' c := hG'_mono ha hcm hc.1.le
        have hslope : G b - G a = G' c * (b - a) := by
          have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
          calc G b - G a = ((G b - G a) / (b - a)) * (b - a) := by field_simp [hne]
            _ = G' c * (b - a) := by rw [← hderiv]
        nlinarith
      · ring_nf; exact le_rfl
      · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope G hba
          (fun s hs => ((hF1 s ⟨by linarith [hb.1, hs.1], by linarith [ha.2, hs.2]⟩).sub
            (hF2 s ⟨by linarith [hb.1, hs.1], by linarith [ha.2, hs.2]⟩)).continuousAt.continuousWithinAt)
          (fun s hs => ((hF1 s ⟨by linarith [hb.1, hs.1], by linarith [ha.2, hs.2]⟩).sub
            (hF2 s ⟨by linarith [hb.1, hs.1], by linarith [ha.2, hs.2]⟩)).differentiableAt.differentiableWithinAt)
        have hcm : c ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hb.1, hc.1], by linarith [ha.2, hc.2]⟩
        have hGc : HasDerivAt G (G' c) c := (hF1 c hcm).sub (hF2 c hcm)
        rw [hGc.deriv] at hderiv
        have hle : G' c ≤ G' a := hG'_mono hcm ha hc.2.le
        have hslope : G a - G b = G' c * (a - b) := by
          have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
          calc G a - G b = ((G a - G b) / (a - b)) * (a - b) := by field_simp [hne]
            _ = G' c * (a - b) := by rw [← hderiv]
        have hmul : G' c * (a - b) ≤ G' a * (a - b) :=
          mul_le_mul_of_nonneg_right hle (by linarith)
        linarith
    -- Now `I(U; Y_1) - I(U; Y_2) = ∑_u P(u) G(t_u) - G(tbar) ≥ 0`!
    let t_u : Fin k → ℝ := fun u => K.trans u true
    have htu_mem : ∀ u, t_u u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
      ⟨K.nonneg u true, by linarith [K.sum_one u, K.nonneg u false, Fintype.sum_bool (K.trans u)]⟩
    let tbar : ℝ := ∑ u : Fin k, PU.pmf u * t_u u
    have htbar_mem : tbar ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact Finset.sum_nonneg fun u _ => mul_nonneg (PU.nonneg u) (htu_mem u).1
      · calc tbar ≤ ∑ u : Fin k, PU.pmf u * 1 :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (htu_mem u).2 (PU.nonneg u)
          _ = 1 := by simp [PU.sum_one]
    rw [miNats_bernBool_eq PU K W1 hW1_pos, miNats_bernBool_eq PU K W2 hW2_pos]
    have hdiff : ((∑ u : Fin k, PU.pmf u * F1 (t_u u)) - F1 tbar) -
        ((∑ u : Fin k, PU.pmf u * F2 (t_u u)) - F2 tbar) =
        (∑ u : Fin k, PU.pmf u * G (t_u u)) - G tbar := by
      dsimp only [G]
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    have hge : G tbar ≤ ∑ u : Fin k, PU.pmf u * G (t_u u) := by
      have h1 : ∑ u : Fin k, PU.pmf u * (G tbar + G' tbar * (t_u u - tbar)) ≤
          ∑ u : Fin k, PU.pmf u * G (t_u u) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hG_support tbar htbar_mem (t_u u) (htu_mem u)) (PU.nonneg u)
      have h2 : (∑ u : Fin k, PU.pmf u * (G tbar + G' tbar * (t_u u - tbar))) = G tbar := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PU.sum_one, one_mul]
        have h0 : (∑ u : Fin k, PU.pmf u * (G' tbar * (t_u u - tbar))) = 0 := by
          have : (∑ u : Fin k, PU.pmf u * (G' tbar * (t_u u - tbar))) =
              G' tbar * ((∑ u : Fin k, PU.pmf u * t_u u) - (∑ u : Fin k, PU.pmf u) * tbar) := by
            rw [mul_sub, Finset.mul_sum, mul_comm (G' tbar), mul_assoc, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u _ => by ring
          rw [this, PU.sum_one, one_mul]; dsimp only [tbar]; ring
        linarith
      linarith
    dsimp only [F1, F2] at hdiff
    linarith

/-- Proposition 1(1) on the printed parameter range. -/
theorem prop1_fisher_lessNoisy_iff {e ε p : ℝ}
    (he0 : 0 < e) (he1 : e < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    LessNoisy (noisyBEC e ε he0.le (by linarith) hε0.le (by linarith))
              (bscDMC p hp0.le (by linarith)) ↔
      (1 - e) * (1 - 2 * ε) ^ 2 ≥ (1 - 2 * p) ^ 2 ∧
      (1 - e) * (1 - 2 * ε) ^ 2 / (ε * (1 - ε)) ≥ (1 - 2 * p) ^ 2 / (p * (1 - p)) :=
  prop1_fisher_lessNoisy_iff_full_erasure_range he0 (by linarith) hε0 hε1 hp0 hp1

end Prop1FisherTest

/-! ## Proposition 2(1): Analytic `K`-PPM Cone Boundary Identity (eqs. (36)–(37)) -/

section Prop2KPPM

/-- **Proposition 2, Part 1(a) (Exact Algebraic Identity, eq. (37)):**
    For `a, b ≥ 0`, `c ≥ a + b`, `χ1 ≥ χ2 > 0`, `χZ ≥ 0`, and `a χ1 + b χZ ≥ c χ2`,
    `a χ1^2 + b χZ^2 - c χ2^2 ≥ 0`. -/
theorem prop2_kppm_cone_nonneg {a b c χ1 χ2 χZ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c)
    (h12 : χ2 ≤ χ1) (h2pos : 0 < χ2) (hZnn : 0 ≤ χZ)
    (hlin : c * χ2 ≤ a * χ1 + b * χZ) :
    0 ≤ a * χ1 ^ 2 + b * χZ ^ 2 - c * χ2 ^ 2 := by
  by_cases hZ2 : χ2 ≤ χZ
  · have h1 : a * χ1 * χ2 ≤ a * χ1 ^ 2 := by
      have : 0 ≤ a * χ1 * (χ1 - χ2) := mul_nonneg (mul_nonneg ha (by linarith)) (by linarith)
      linarith
    have h2 : b * χZ * χ2 ≤ b * χZ ^ 2 := by
      have : 0 ≤ b * χZ * (χZ - χ2) := mul_nonneg (mul_nonneg hb hZnn) (by linarith)
      linarith
    nlinarith
  · push Not at hZ2
    have hid : a * χ1 ^ 2 + b * χZ ^ 2 - c * χ2 ^ 2 =
        a * χ1 * (χ1 - χ2) + χ2 * (a * χ1 + b * χZ - c * χ2) - b * χZ * (χ2 - χZ) := by ring
    have ha_diff : b * (χ2 - χZ) ≤ a * (χ1 - χ2) := by nlinarith
    have h1 : b * χ1 * (χ2 - χZ) ≤ a * χ1 * (χ1 - χ2) := by
      have := mul_le_mul_of_nonneg_left ha_diff (by linarith : 0 ≤ χ1)
      linarith
    have h2 : b * χZ * (χ2 - χZ) ≤ b * χ1 * (χ2 - χZ) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : χZ ≤ χ1) hb) (by linarith : 0 ≤ χ2 - χZ)
      linarith
    have h3 : 0 ≤ χ2 * (a * χ1 + b * χZ - c * χ2) := mul_nonneg h2pos.le (by linarith)
    linarith

/-- The nonnegative cone comparison includes an input-independent weak receiver. -/
theorem prop2_kppm_cone_nonneg_including_zero {a b c χ1 χ2 χZ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c)
    (h12 : χ2 ≤ χ1) (h2nn : 0 ≤ χ2) (hZnn : 0 ≤ χZ)
    (hlin : c * χ2 ≤ a * χ1 + b * χZ) :
    0 ≤ a * χ1 ^ 2 + b * χZ ^ 2 - c * χ2 ^ 2 := by
  rcases h2nn.eq_or_lt with hz | hp
  · rw [← hz]
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
    positivity
  · exact prop2_kppm_cone_nonneg ha hb hc h12 hp hZnn hlin

/-- The coefficient comparison for the physically degraded channel in Proposition 2(1). -/
theorem prop2_kppm_cone_nonneg_of_degraded {Y1 Y2 Z : Type*}
    [Fintype Y1] [Fintype Y2] [Fintype Z]
    (W1 : DMC Bool Y1) (W2 : DMC Bool Y2) (WZ : DMC Bool Z)
    (hdeg : StochDegraded W1 W2) (hAC : AbsCont (dmcRow W1 true) (dmcRow W1 false))
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c) :
    let χ1 := chi2 (dmcRow W1 true) (dmcRow W1 false)
    let χ2 := chi2 (dmcRow W2 true) (dmcRow W2 false)
    let χZ := chi2 (dmcRow WZ true) (dmcRow WZ false)
    c * χ2 ≤ a * χ1 + b * χZ → 0 ≤ a * χ1 ^ 2 + b * χZ ^ 2 - c * χ2 ^ 2 := by
  intro χ1 χ2 χZ hlin
  exact prop2_kppm_cone_nonneg_including_zero ha hb hc (chi2_degraded_binary_le W2 W1 hdeg hAC)
    (chi2_nonneg _ _) (chi2_nonneg _ _) hlin

/-- **Proposition 2, Part 1(b) (Strict Negativity for `a < c < a + b`):**
    If `0 ≤ a < c < a + b` and `χ2 > 0`, then for `χ1 > χ2` sufficiently close to `χ2` and
    `χZ = (c χ2 - a χ1) / b`, we have `0 < χZ < χ2 < χ1`, `a χ1 + b χZ = c χ2`, and
    `a χ1^2 + b χZ^2 - c χ2^2 < 0`. -/
theorem prop2_kppm_strict_neg {a b c χ2 : ℝ}
    (ha : 0 ≤ a) (hac : a < c) (hcab : c < a + b) (h2pos : 0 < χ2) :
    ∃ δ > 0, ∀ χ1 : ℝ, χ2 < χ1 → χ1 < χ2 + δ →
      let χZ := (c * χ2 - a * χ1) / b
      0 < χZ ∧ χZ < χ2 ∧ a * χ1 + b * χZ = c * χ2 ∧
      a * χ1 ^ 2 + b * χZ ^ 2 - c * χ2 ^ 2 < 0 := by
  have hb_pos : 0 < b := by linarith
  -- At `χ1 = χ2`, `χZ = ((c - a)/b) * χ2 ∈ (0, χ2)` and `a χ1^2 + b χZ^2 - c χ2^2 = -((c - a)(a + b - c)/b) χ2^2 < 0`!
  let val0 : ℝ := -((c - a) * (a + b - c) / b) * χ2 ^ 2
  have hval0_neg : val0 < 0 := by
    have h1 : 0 < (c - a) * (a + b - c) / b := div_pos (mul_pos (by linarith) (by linarith)) hb_pos
    nlinarith [sq_pos_of_pos h2pos]
  -- Continuity at `χ1 = χ2` gives `δ > 0`
  let f : ℝ → ℝ := fun χ1 => a * χ1 ^ 2 + b * ((c * χ2 - a * χ1) / b) ^ 2 - c * χ2 ^ 2
  have hf_cont : Continuous f := by fun_prop
  have hf_at : f χ2 = val0 := by
    dsimp only [f, val0]
    field_simp [hb_pos.ne']
    ring
  have hg_cont : Continuous (fun χ1 : ℝ => (c * χ2 - a * χ1) / b) := by fun_prop
  have hg_pos : 0 < (c * χ2 - a * χ2) / b := div_pos (by nlinarith) hb_pos
  have hg_lt : (c * χ2 - a * χ2) / b < χ2 := by
    rw [div_lt_iff₀ hb_pos]; nlinarith
  have hopen : IsOpen ({ χ1 : ℝ | 0 < (c * χ2 - a * χ1) / b } ∩
      ({ χ1 : ℝ | (c * χ2 - a * χ1) / b < χ2 } ∩ { χ1 : ℝ | f χ1 < 0 })) :=
    (isOpen_lt continuous_const hg_cont).inter
      ((isOpen_lt hg_cont continuous_const).inter (isOpen_lt hf_cont continuous_const))
  have hmem : χ2 ∈ ({ χ1 : ℝ | 0 < (c * χ2 - a * χ1) / b } ∩
      ({ χ1 : ℝ | (c * χ2 - a * χ1) / b < χ2 } ∩ { χ1 : ℝ | f χ1 < 0 })) :=
    ⟨hg_pos, hg_lt, show f χ2 < 0 by rwa [hf_at]⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen χ2 hmem
  refine ⟨δ, hδ_pos, fun χ1 hgt hlt => ?_⟩
  have hdist : dist χ1 χ2 < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have h1 := hball hdist
  refine ⟨h1.1, h1.2.1, ?_, h1.2.2⟩
  field_simp [hb_pos.ne']; ring

end Prop2KPPM

/-! ## Example 2 (Tan–Lee Refutation) and Example 5 (Single-User Degraded Slope 9/25) -/

section Examples

/-- **Example 2, Part 1 (Universal Key Converse `k ≥ L_2` when `D_Z ≡ 2 D_2`, eq. (43)):**
    Whenever `D_Z(p) = 2 * D_2(p)` for all `p ∈ Δ(X)`, every `(L_1, L_2) ∈ C_stoch(k)`
    satisfies `L_2 ≤ k`. -/
theorem example2_tan_lee_converse {X Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y1] [Fintype Y2] [Fintype Z]
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstd : StandingAssumptions W1 W2 WZ x0)
    (hprop : ∀ p : ProbDist X, divFunc WZ x0 p = 2 * divFunc W2 x0 p)
    {δ k L1 L2 : ℝ} (hδ : 0 < δ) (hmem : (L1, L2) ∈ Cstoch W1 W2 WZ x0 δ k) :
    L2 ≤ k := by
  obtain ⟨π, _, _, hL2, hC⟩ := theorem1_universal_weak_converse W1 W2 WZ x0 hstd hδ hmem
  have hC_eq : BFunc WZ x0 π = 2 * BFunc W2 x0 π := by
    have hlist : ∀ l : Profile X x0, BFunc WZ x0 l = 2 * BFunc W2 x0 l := by
      intro l
      induction l with
      | nil => simp [BFunc]
      | cons e l ih =>
        simp only [BFunc, List.map_cons, List.sum_cons] at ih ⊢
        have hrat : divRatio WZ x0 e.t e.t_nonneg e.t_le_one e.r =
            2 * divRatio W2 x0 e.t e.t_nonneg e.t_le_one e.r := by
          unfold divRatio
          split_ifs
          · ring
          · rw [hprop]; ring
        rw [hrat]; linarith
    exact hlist π
  linarith

/-- **Example 2, Part 2 (Algebraic Refutation of Tan–Lee (2019) Theorem 3, eqs. (29)–(30)):**
    With `(L_1^*, L_2^*, L_Z^*) = (1, 1/4, 1/2) * T_0` (`T_0 > 0`) at `(L_1, L_2) = (T_0/2, T_0/8)`,
    Tan–Lee's time-division equation `(L_1/L_1^*) + (L_2/L_2^*) = 1` holds and their predicted
    key requirement `(L_1/L_1^*)(L_Z^* - L_1^*) + (L_2/L_2^*)(L_Z^* - L_2^*) = -T_0/8 < 0`,
    contradicting the exact converse `k ≥ L_2 = T_0/8 > 0`. -/
theorem example2_tan_lee_refutation {T0 : ℝ} (hT0 : 0 < T0) :
    let L1s := T0
    let L2s := T0 / 4
    let LZs := T0 / 2
    let L1 := T0 / 2
    let L2 := T0 / 8
    L1 / L1s + L2 / L2s = 1 ∧
    (L1 / L1s) * (LZs - L1s) + (L2 / L2s) * (LZs - L2s) = -T0 / 8 ∧
    (L1 / L1s) * (LZs - L1s) + (L2 / L2s) * (LZs - L2s) < 0 ∧
    0 < L2 := by
  dsimp only
  refine ⟨by field_simp [hT0.ne']; ring, by field_simp [hT0.ne']; ring, ?_, by linarith⟩
  have h1 : T0 / 2 / T0 * (T0 / 2 - T0) + T0 / 8 / (T0 / 4) * (T0 / 2 - T0 / 4) = -T0 / 8 := by
    field_simp [hT0.ne']; ring
  linarith

/-- **Example 5 (Single-User Physically Degraded Wiretap Separation — Exact Rational Slope):**
    For `W_Z = [[0.2, 0.8], [0, 1]]` cascaded with `BSC(0.2)` giving `W_Y = [[0.32, 0.68], [0.20, 0.80]]`:
    `χ^2(W_{Y,1} ‖ W_{Y,0}) = 9/136`, `χ^2(Q_1 ‖ Q_0) = 1/4`, and the exact small-`k` stochastic slope
    is `χ^2_Y / (χ^2_Z - χ^2_Y) = 9/25 = 0.36`. -/
theorem example5_su_degraded_slope :
    let WZ : DMC Bool Bool :=
      { trans := fun x y => match x, y with
          | false, false => 1 / 5
          | false, true  => 4 / 5
          | true,  false => 0
          | true,  true  => 1
        nonneg := fun x y => by cases x <;> cases y <;> norm_num
        sum_one := fun x => by cases x <;> simp [Fintype.sum_bool] <;> norm_num }
    let M : DMC Bool Bool := bscDMC (1 / 5) (by norm_num) (by norm_num)
    let WY : DMC Bool Bool := dmcComp WZ M
    chi2 (dmcRow WY true) (dmcRow WY false) = 9 / 136 ∧
    chi2 (dmcRow WZ true) (dmcRow WZ false) = 1 / 4 ∧
    chi2 (dmcRow WY true) (dmcRow WY false) /
      (chi2 (dmcRow WZ true) (dmcRow WZ false) - chi2 (dmcRow WY true) (dmcRow WY false)) = 9 / 25 := by
  intro WZ M WY
  have hWY : chi2 (dmcRow WY true) (dmcRow WY false) = 9 / 136 := by
    unfold chi2 dmcRow WY M WZ bscDMC dmcComp
    rw [Fintype.sum_bool]
    simp only [Fintype.sum_bool]
    norm_num
  have hWZ : chi2 (dmcRow WZ true) (dmcRow WZ false) = 1 / 4 := by
    unfold chi2 dmcRow WZ
    rw [Fintype.sum_bool]
    norm_num
  refine ⟨hWY, hWZ, ?_⟩
  rw [hWY, hWZ]; norm_num

end Examples

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
