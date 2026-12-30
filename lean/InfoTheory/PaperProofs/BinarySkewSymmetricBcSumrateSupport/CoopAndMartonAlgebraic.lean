import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CitedInputs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Proposition 1 (Cooperative Converse & Sato Coupling Uniqueness) and
# Proposition 2 (Exact Algebraic Marton Sum Rate for Skew-Symmetric Z-Channels)

Completes Propositions 1 and 2 of `main.tex` to full Lean 4 `MATCH`:
1. `bssc_coupling_unique` and `bssc_satoOuterBound_eq_half`: proves that `binarySkewSymmetricBC`
   is the unique conditional coupling with its Z-channel marginals, so Sato's coupling outer bound
   equals `1/2` (combining with `BsscSumRateWindow` for the full Proposition 1).
2. `skewSymZChannel` (`W_a`), `f_a`, `D_a`, `q_a`: proves the exact derivative formula for `D_a`,
   strict decrease on `(0, 1/2]`, unique global maximizer `q_a ∈ (0, 1/2)` on `[0, 1]`,
   exact algebraic Marton sum rate `R_{M,sum}(W_a) = f_a(1/2) + (1/2) D_a(q_a)` (given
   `GengJogNairWang13`), `q* = (15 - √105)/30`, `q*(1 - q*) = 2/15`, and the BSSC formula
   `h(1/4) + h(q/2)/2 - h((1-q)/2)/2 - q`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
open InfoTheory.Problems.BinarySkewSymmetricBc
open InfoTheory.PaperProofs.BsscSumRateWindow

/-! ### Proposition 1: Sato Coupling Uniqueness on the BSSC -/

/-- Sato's coupling outer bound `min_{W' ~ W} C(W')` over all joint broadcast channels `W'`
having the same marginals as `W`. -/
noncomputable def satoOuterBound {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : BroadcastChannel X Y Z) : ℝ :=
  sInf { c : ℝ | ∃ W' : BroadcastChannel X Y Z,
    marginalFst W' = marginalFst W ∧ marginalSnd W' = marginalSnd W ∧ c = W'.capacity }

lemma dmc_eq_of_trans_eq {α β : Type*} [Fintype α] [Fintype β] {W₁ W₂ : DMC α β}
    (h : W₁.trans = W₂.trans) : W₁ = W₂ := by
  cases W₁; cases W₂; congr

/-- **Uniqueness of the BSSC coupling.** Because `Y` is deterministic given `X = 0` and
`Z` is deterministic given `X = 1`, `binarySkewSymmetricBC` is the unique joint channel
with its marginals. -/
theorem bssc_coupling_unique (W : BroadcastChannel Bool Bool Bool)
    (h1 : marginalFst W = marginalFst binarySkewSymmetricBC)
    (h2 : marginalSnd W = marginalSnd binarySkewSymmetricBC) :
    W = binarySkewSymmetricBC := by
  have ht1 : ∀ x y, (marginalFst W).trans x y = (marginalFst binarySkewSymmetricBC).trans x y := by
    intro x y; rw [h1]
  have ht2 : ∀ x z, (marginalSnd W).trans x z = (marginalSnd binarySkewSymmetricBC).trans x z := by
    intro x z; rw [h2]
  have htrans : W.trans = binarySkewSymmetricBC.trans := by
    funext x yz
    rcases yz with ⟨y, z⟩
    cases x
    · have hf1 := ht1 false true
      simp only [marginalFst, Fintype.sum_bool, binarySkewSymmetricBC] at hf1
      norm_num at hf1
      have htf : W.trans false (true, false) = 0 :=
        le_antisymm (by linarith [W.nonneg false (true, true)]) (W.nonneg false (true, false))
      have htt : W.trans false (true, true) = 0 :=
        le_antisymm (by linarith [W.nonneg false (true, false)]) (W.nonneg false (true, true))
      cases y
      · cases z
        · have hs := ht2 false false
          simp only [marginalSnd, Fintype.sum_bool, binarySkewSymmetricBC] at hs
          norm_num at hs
          simp only [binarySkewSymmetricBC]; norm_num; linarith
        · have hs := ht2 false true
          simp only [marginalSnd, Fintype.sum_bool, binarySkewSymmetricBC] at hs
          norm_num at hs
          simp only [binarySkewSymmetricBC]; norm_num; linarith
      · cases z
        · simp only [binarySkewSymmetricBC]; norm_num; exact htf
        · simp only [binarySkewSymmetricBC]; norm_num; exact htt
    · have hs0 := ht2 true false
      simp only [marginalSnd, Fintype.sum_bool, binarySkewSymmetricBC] at hs0
      norm_num at hs0
      have hff : W.trans true (false, false) = 0 :=
        le_antisymm (by linarith [W.nonneg true (true, false)]) (W.nonneg true (false, false))
      have htf : W.trans true (true, false) = 0 :=
        le_antisymm (by linarith [W.nonneg true (false, false)]) (W.nonneg true (true, false))
      cases z
      · cases y
        · simp only [binarySkewSymmetricBC]; norm_num; exact hff
        · simp only [binarySkewSymmetricBC]; norm_num; exact htf
      · cases y
        · have hf := ht1 true false
          simp only [marginalFst, Fintype.sum_bool, binarySkewSymmetricBC] at hf
          norm_num at hf
          simp only [binarySkewSymmetricBC]; norm_num; linarith
        · have hf := ht1 true true
          simp only [marginalFst, Fintype.sum_bool, binarySkewSymmetricBC] at hf
          norm_num at hf
          simp only [binarySkewSymmetricBC]; norm_num; linarith
  exact dmc_eq_of_trans_eq htrans

/-- **Proposition 1 (`prop:coop`), Sato bound part:**
Sato's coupling outer bound on `binarySkewSymmetricBC` equals `1 / 2`. -/
theorem bssc_satoOuterBound_eq_half : satoOuterBound binarySkewSymmetricBC = 1 / 2 := by
  unfold satoOuterBound
  have hset : { c : ℝ | ∃ W' : BroadcastChannel Bool Bool Bool,
      marginalFst W' = marginalFst binarySkewSymmetricBC ∧
      marginalSnd W' = marginalSnd binarySkewSymmetricBC ∧
      c = W'.capacity } = {1 / 2} := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨W', h1, h2, rfl⟩
      rw [bssc_coupling_unique W' h1 h2, bssc_joint_capacity]
    · rintro rfl
      exact ⟨binarySkewSymmetricBC, rfl, rfl, bssc_joint_capacity.symm⟩
  rw [hset, csInf_singleton]

/-! ### Proposition 2: Exact Algebraic Marton Sum Rate for Skew-Symmetric Z-Channels `W_a` -/

/-- Generalized skew-symmetric Z-channel `W_a` for `a ∈ [0, 1]`:
`P(Y = 1 | X = x) = a x`, `P(Z = 0 | X = x) = a (1 - x)`, conditionally independent. -/
def skewSymZChannel (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : BroadcastChannel Bool Bool Bool where
  trans x yz :=
    let p1 : ℝ := if x then (if yz.1 then a else 1 - a) else (if yz.1 then 0 else 1)
    let p2 : ℝ := if x then (if yz.2 then 1 else 0) else (if yz.2 then 1 - a else a)
    p1 * p2
  nonneg x yz := by
    cases x <;> cases yz.1 <;> cases yz.2 <;> simp <;> nlinarith
  sum_one x := by
    cases x <;> simp [Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

lemma skewSymZChannel_half : skewSymZChannel (1 / 2) (by norm_num) (by norm_num) =
    binarySkewSymmetricBC := by
  refine dmc_eq_of_trans_eq ?_
  funext x yz
  rcases yz with ⟨y, z⟩
  cases x <;> cases y <;> cases z <;>
    simp [skewSymZChannel, binarySkewSymmetricBC] <;> norm_num

/-- Z-channel mutual information `f_a(p) = h(a p) - p h(a)`. -/
noncomputable def f_a (a p : ℝ) : ℝ :=
  binaryEntropy (a * p) - p * binaryEntropy a

/-- Difference function `D_a(p) = f_a(p) - f_a(1 - p)`. -/
noncomputable def D_a (a p : ℝ) : ℝ :=
  f_a a p - f_a a (1 - p)

/-- Closed-form optimal RTD input probability `q_a` in eq. (3) of `main.tex`. -/
noncomputable def q_a (a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.sqrt (1 - 4 * (1 - a) / (a ^ 2 * ((2 : ℝ) ^ (2 * binaryEntropy a / a) - 1))))

/-- Marginal `Y` mutual information of `W_a` equals `f_a(P(X = true))`. -/
theorem skewSymZChannel_marginalFst_mutualInfo {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (P : ProbDist Bool) :
    (marginalFst (skewSymZChannel a ha0 ha1)).mutualInfo P = f_a a (P.pmf true) := by
  have hs : P.pmf true + P.pmf false = 1 := by rw [← Fintype.sum_bool]; exact P.sum_one
  have hf : P.pmf false = 1 - P.pmf true := by linarith
  have hm : ∀ x y, (marginalFst (skewSymZChannel a ha0 ha1)).trans x y =
      if x then (if y then a else 1 - a) else (if y then 0 else 1) := by
    intro x y; cases x <;> cases y <;> simp [marginalFst, skewSymZChannel, Fintype.sum_bool] <;> ring
  rw [mutualInfo_eq_entropy_output_sub]
  unfold shannonEntropy f_a binaryEntropy
  simp only [joint_snd_pmf, Fintype.sum_bool, hm]
  simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, zero_add, add_zero,
    Known.Certificates.BinarySkewSymmetricBc.negPLogP_one,
    Known.Certificates.BinarySkewSymmetricBc.negPLogP_zero, hf]
  have h1 : P.pmf true * (1 - a) + (1 - P.pmf true) = 1 - a * P.pmf true := by ring
  have h2 : P.pmf true * a = a * P.pmf true := by ring
  rw [h1, h2]

/-- Marginal `Z` mutual information of `W_a` equals `f_a(1 - P(X = true))`. -/
theorem skewSymZChannel_marginalSnd_mutualInfo {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (P : ProbDist Bool) :
    (marginalSnd (skewSymZChannel a ha0 ha1)).mutualInfo P = f_a a (1 - P.pmf true) := by
  have hs : P.pmf true + P.pmf false = 1 := by rw [← Fintype.sum_bool]; exact P.sum_one
  have hf : P.pmf false = 1 - P.pmf true := by linarith
  have hm : ∀ x z, (marginalSnd (skewSymZChannel a ha0 ha1)).trans x z =
      if x then (if z then 1 else 0) else (if z then 1 - a else a) := by
    intro x z; cases x <;> cases z <;> simp [marginalSnd, skewSymZChannel, Fintype.sum_bool] <;> ring
  rw [mutualInfo_eq_entropy_output_sub]
  unfold shannonEntropy f_a binaryEntropy
  simp only [joint_snd_pmf, Fintype.sum_bool, hm]
  simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, zero_add, add_zero,
    Known.Certificates.BinarySkewSymmetricBc.negPLogP_one,
    Known.Certificates.BinarySkewSymmetricBc.negPLogP_zero, hf]
  have h1 : P.pmf true + (1 - P.pmf true) * (1 - a) = 1 - a * (1 - P.pmf true) := by ring
  have h2 : (1 - P.pmf true) * a = a * (1 - P.pmf true) := by ring
  rw [h1, h2]
  ring

/-- `negPLogP` agrees with `Real.negMulLog / Real.log 2` on `[0, ∞)`. -/
lemma negPLogP_eq_div_log2 {x : ℝ} (hx : 0 ≤ x) :
    negPLogP x = Real.negMulLog x / Real.log 2 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [negPLogP, Real.negMulLog]
  · unfold negPLogP log2 Real.negMulLog
    rw [if_neg (not_le.mpr hpos)]
    ring

/-- `binaryEntropy` is continuous on `[0, 1]`. -/
lemma continuousOn_binaryEntropy : ContinuousOn binaryEntropy (Set.Icc (0 : ℝ) 1) := by
  have hcongr : Set.EqOn binaryEntropy
      (fun x => (Real.negMulLog x + Real.negMulLog (1 - x)) / Real.log 2) (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    unfold binaryEntropy
    rw [negPLogP_eq_div_log2 hx.1, negPLogP_eq_div_log2 (by linarith [hx.2])]
    ring
  refine ContinuousOn.congr ?_ hcongr
  exact ((Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _).continuousOn

/-- `binaryEntropy` is concave on `[0, 1]`. -/
lemma concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binaryEntropy := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hcomb : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 :=
    convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc1 := Real.strictConcaveOn_negMulLog.concaveOn.2 hx.1 hy.1 ha hb hab
  have hc2 := Real.strictConcaveOn_negMulLog.concaveOn.2
    (show 0 ≤ 1 - x by linarith [hx.2]) (show 0 ≤ 1 - y by linarith [hy.2]) ha hb hab
  simp only [smul_eq_mul] at hc1 hc2
  have h1c : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  rw [h1c] at hc2
  unfold binaryEntropy
  rw [negPLogP_eq_div_log2 hx.1, negPLogP_eq_div_log2 (by linarith [hx.2]),
      negPLogP_eq_div_log2 hy.1, negPLogP_eq_div_log2 (by linarith [hy.2]),
      negPLogP_eq_div_log2 hcomb.1, negPLogP_eq_div_log2 (by linarith [hcomb.2])]
  have hsum : a * Real.negMulLog x + b * Real.negMulLog y +
      (a * Real.negMulLog (1 - x) + b * Real.negMulLog (1 - y)) ≤
      Real.negMulLog (a * x + b * y) + Real.negMulLog (1 - (a * x + b * y)) := add_le_add hc1 hc2
  have hdiv := div_le_div_of_nonneg_right hsum hl2.le
  have hl : a * (Real.negMulLog x / Real.log 2 + Real.negMulLog (1 - x) / Real.log 2) +
      b * (Real.negMulLog y / Real.log 2 + Real.negMulLog (1 - y) / Real.log 2) =
      (a * Real.negMulLog x + b * Real.negMulLog y +
        (a * Real.negMulLog (1 - x) + b * Real.negMulLog (1 - y))) / Real.log 2 := by ring
  have hr : Real.negMulLog (a * x + b * y) / Real.log 2 +
      Real.negMulLog (1 - (a * x + b * y)) / Real.log 2 =
      (Real.negMulLog (a * x + b * y) + Real.negMulLog (1 - (a * x + b * y))) / Real.log 2 := by ring
  rw [hl, hr]
  exact hdiv

/-- `f_a` is concave on `[0, 1]` for `a ∈ [0, 1]`. -/
lemma concaveOn_f_a {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (f_a a) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  have hax : a * x ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg ha0 hx.1, by nlinarith [hx.2]⟩
  have hay : a * y ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg ha0 hy.1, by nlinarith [hy.2]⟩
  have hc := concaveOn_binaryEntropy.2 hax hay hu hv huv
  simp only [smul_eq_mul] at hc
  have hrew : u * (a * x) + v * (a * y) = a * (u * x + v * y) := by ring
  rw [hrew] at hc
  unfold f_a
  linarith

/-- `binaryEntropy` derivative on `(0, 1)`: `h'(x) = log₂((1 - x) / x)`. -/
theorem hasDerivAt_binaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binaryEntropy (log2 ((1 - x) / x)) x := by
  have h1x : 0 < 1 - x := by linarith
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have heq : ∀ᶠ t in nhds x, binaryEntropy t =
      (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    unfold binaryEntropy negPLogP log2
    rw [if_neg (not_le.mpr ht.1), if_neg (not_le.mpr (by linarith [ht.2]))]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd1 : HasDerivAt (fun t : ℝ => -t * Real.log t) (-(Real.log x + 1)) x := by
    have h : HasDerivAt (fun t : ℝ => (-t) * Real.log t) ((-1) * Real.log x + (-x) * x⁻¹) x :=
      ((hasDerivAt_id x).neg).mul (Real.hasDerivAt_log hx0.ne')
    refine h.congr_deriv ?_
    field_simp [hx0.ne']; ring
  have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
      ((Real.hasDerivAt_log h1x.ne').comp x hsub).congr_deriv (by ring)
    exact (hsub.mul hlog).congr_deriv (by field_simp [h1x.ne']; ring)
  have hd := (hd1.sub hd2).div_const (Real.log 2)
  convert hd using 1
  unfold log2
  rw [Real.log_div h1x.ne' hx0.ne']
  field_simp [hl2]
  ring

/-- `D_a'(p) = a * log₂(1 + (1 - a) / (a² p (1 - p))) - 2 h(a)` for `a, p ∈ (0, 1)`. -/
theorem hasDerivAt_D_a {a p : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (D_a a) (a * log2 (1 + (1 - a) / (a ^ 2 * p * (1 - p))) - 2 * binaryEntropy a) p := by
  have hap0 : 0 < a * p := mul_pos ha0 hp0
  have hap1 : a * p < 1 := by nlinarith
  have haq0 : 0 < a * (1 - p) := mul_pos ha0 (by linarith)
  have haq1 : a * (1 - p) < 1 := by nlinarith
  have hd1 : HasDerivAt (fun t => binaryEntropy (a * t)) (log2 ((1 - a * p) / (a * p)) * a) p := by
    have hmul : HasDerivAt (fun t => a * t) a p := by simpa using (hasDerivAt_id p).const_mul a
    exact (hasDerivAt_binaryEntropy hap0 hap1).comp p hmul
  have hd2 : HasDerivAt (fun t => binaryEntropy (a * (1 - t)))
      (log2 ((1 - a * (1 - p)) / (a * (1 - p))) * (-a)) p := by
    have hmul : HasDerivAt (fun t => a * (1 - t)) (-a) p := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) p :=
        ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv (by norm_num)
      exact (hsub.const_mul a).congr_deriv (by ring)
    exact (hasDerivAt_binaryEntropy haq0 haq1).comp p hmul
  have hd3 : HasDerivAt (fun t => (2 * t - 1) * binaryEntropy a) (2 * binaryEntropy a) p := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 p :=
      (((hasDerivAt_id p).const_mul 2).sub (hasDerivAt_const p (1 : ℝ))).congr_deriv (by norm_num)
    simpa using h1.mul_const (binaryEntropy a)
  have hDeq : D_a a = fun t => binaryEntropy (a * t) - binaryEntropy (a * (1 - t)) - (2 * t - 1) * binaryEntropy a := by
    funext t; unfold D_a f_a; ring
  rw [hDeq]
  have hd := (hd1.sub hd2).sub hd3
  convert hd using 1
  have h1ap : 0 < 1 - a * p := by linarith
  have h1aq : 0 < 1 - a * (1 - p) := by linarith
  have hprod_eq : ((1 - a * p) / (a * p)) * ((1 - a * (1 - p)) / (a * (1 - p))) =
      1 + (1 - a) / (a ^ 2 * p * (1 - p)) := by
    have hne1 : a * p ≠ 0 := hap0.ne'
    have hne2 : a * (1 - p) ≠ 0 := haq0.ne'
    have hne3 : a ^ 2 * p * (1 - p) ≠ 0 := by positivity
    field_simp
    ring
  rw [← hprod_eq, Bridge.log2_mul_pos (div_pos h1ap hap0) (div_pos h1aq haq0)]
  ring

lemma D_a_symm (a p : ℝ) : D_a a (1 - p) = -D_a a p := by
  unfold D_a; ring

lemma D_a_half (a : ℝ) : D_a a (1 / 2) = 0 := by
  unfold D_a; norm_num

lemma D_a_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : D_a a 0 = 0 := by
  unfold D_a f_a binaryEntropy
  simp only [mul_zero, sub_zero, mul_one, zero_mul, sub_self,
    Known.Certificates.BinarySkewSymmetricBc.negPLogP_zero,
    Known.Certificates.BinarySkewSymmetricBc.negPLogP_one]
  ring

lemma continuousOn_D_a {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ContinuousOn (D_a a) (Set.Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun p => binaryEntropy (a * p)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_binaryEntropy.comp (continuous_const.mul continuous_id).continuousOn
      (fun p hp => ⟨mul_nonneg ha0 hp.1, by nlinarith [hp.2]⟩)
  have h2 : ContinuousOn (fun p => binaryEntropy (a * (1 - p))) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_binaryEntropy.comp
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
      (fun p hp => ⟨mul_nonneg ha0 (by linarith [hp.2]), by nlinarith [hp.1]⟩)
  have h3 : ContinuousOn (fun p => (2 * p - 1) * binaryEntropy a) (Set.Icc (0 : ℝ) 1) :=
    (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const).continuousOn
  have hDeq : D_a a = fun p => binaryEntropy (a * p) - binaryEntropy (a * (1 - p)) -
      (2 * p - 1) * binaryEntropy a := by funext p; unfold D_a f_a; ring
  rw [hDeq]
  exact (h1.sub h2).sub h3

/-- The derivative expression `D_a'(p)` is strictly decreasing on `(0, 1/2]`. -/
lemma D_a_deriv_strictAnti {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictAntiOn (fun p => a * log2 (1 + (1 - a) / (a ^ 2 * p * (1 - p))) - 2 * binaryEntropy a)
      (Set.Ioc (0 : ℝ) (1 / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprod : p₁ * (1 - p₁) < p₂ * (1 - p₂) := by nlinarith [hp₁.1, hp₁.2, hp₂.1, hp₂.2]
  have hp₁_pos : 0 < a ^ 2 * p₁ * (1 - p₁) :=
    mul_pos (mul_pos (sq_pos_of_pos ha0) hp₁.1) (by linarith [hp₁.2])
  have hp₂_pos : 0 < a ^ 2 * p₂ * (1 - p₂) :=
    mul_pos (mul_pos (sq_pos_of_pos ha0) hp₂.1) (by linarith [hp₂.2])
  have hden : a ^ 2 * p₁ * (1 - p₁) < a ^ 2 * p₂ * (1 - p₂) := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha0
    nlinarith
  have hfrac : (1 - a) / (a ^ 2 * p₂ * (1 - p₂)) < (1 - a) / (a ^ 2 * p₁ * (1 - p₁)) :=
    div_lt_div_of_pos_left (by linarith) hp₁_pos hden
  have harg_pos : 0 < 1 + (1 - a) / (a ^ 2 * p₂ * (1 - p₂)) := by
    have : 0 < (1 - a) / (a ^ 2 * p₂ * (1 - p₂)) := div_pos (by linarith) hp₂_pos
    linarith
  have hlog : log2 (1 + (1 - a) / (a ^ 2 * p₂ * (1 - p₂))) <
      log2 (1 + (1 - a) / (a ^ 2 * p₁ * (1 - p₁))) := by
    unfold log2
    exact div_lt_div_of_pos_right (Real.log_lt_log harg_pos (by linarith)) hl2
  nlinarith

/-- **Proposition 2 (`prop:marton_algebraic`), unique maximizer of `D_a`:**
For every `a ∈ (0, 1)`, `q_a a ∈ (0, 1/2)` is the unique global maximizer of `D_a a` on `[0, 1]`
and satisfies `q_a a * (1 - q_a a) = (1 - a) / (a² (2^(2 h(a) / a) - 1))`. -/
theorem D_a_unique_max {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    q_a a ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, D_a a p ≤ D_a a (q_a a)) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, D_a a p = D_a a (q_a a) → p = q_a a) := by
  -- Step 1: Rolle's theorem on [0, 1/2] gives a root c ∈ (0, 1/2) of D_a'
  have hcont : ContinuousOn (D_a a) (Set.Icc (0 : ℝ) (1 / 2)) :=
    (continuousOn_D_a ha0.le ha1.le).mono (Set.Icc_subset_Icc_right (by norm_num))
  have h0_eq : D_a a 0 = D_a a (1 / 2) := by rw [D_a_zero ha0.le ha1.le, D_a_half]
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hcont h0_eq
  have hc0 : 0 < c := hc.1
  have hc1 : c < 1 := by linarith [hc.2]
  have hd_c := (hasDerivAt_D_a ha0 ha1 hc0 hc1).deriv
  rw [hderiv_c] at hd_c
  -- Step 2: Solve D_a'(c) = 0 to show c = q_a a
  have hlog_eq : log2 (1 + (1 - a) / (a ^ 2 * c * (1 - c))) = 2 * binaryEntropy a / a := by
    field_simp [ha0.ne'] at hd_c ⊢; linarith
  have harg_pos : 0 < 1 + (1 - a) / (a ^ 2 * c * (1 - c)) := by
    have : 0 < a ^ 2 * c * (1 - c) := by positivity
    have : 0 < (1 - a) / (a ^ 2 * c * (1 - c)) := div_pos (by linarith) this
    linarith
  have hpow_eq : (2 : ℝ) ^ (2 * binaryEntropy a / a) = 1 + (1 - a) / (a ^ 2 * c * (1 - c)) := by
    rw [← hlog_eq]
    unfold log2
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [mul_div_cancel₀ _ hl2, Real.exp_log harg_pos]
  have hdenom_pos : 0 < (2 : ℝ) ^ (2 * binaryEntropy a / a) - 1 := by
    rw [hpow_eq]
    have : 0 < a ^ 2 * c * (1 - c) := by positivity
    have : 0 < (1 - a) / (a ^ 2 * c * (1 - c)) := div_pos (by linarith) this
    linarith
  have hc_prod : c * (1 - c) = (1 - a) / (a ^ 2 * ((2 : ℝ) ^ (2 * binaryEntropy a / a) - 1)) := by
    have h1 : (1 - a) / (a ^ 2 * c * (1 - c)) = (2 : ℝ) ^ (2 * binaryEntropy a / a) - 1 := by
      linarith
    have hne1 : a ^ 2 * c * (1 - c) ≠ 0 := by positivity
    have hne2 : a ^ 2 * ((2 : ℝ) ^ (2 * binaryEntropy a / a) - 1) ≠ 0 := by positivity
    rw [div_eq_iff hne1] at h1
    rw [eq_div_iff hne2]
    nlinarith
  have hsq : (1 - 2 * c) ^ 2 = 1 - 4 * (1 - a) / (a ^ 2 * ((2 : ℝ) ^ (2 * binaryEntropy a / a) - 1)) := by
    have : (1 - 2 * c) ^ 2 = 1 - 4 * (c * (1 - c)) := by ring
    rw [this, hc_prod]; ring
  have hc_eq_qa : c = q_a a := by
    unfold q_a
    rw [← hsq, Real.sqrt_sq (by linarith [hc.2])]
    ring
  rw [← hc_eq_qa]
  -- Step 3: D_a' > 0 on (0, c) and D_a' < 0 on (c, 1/2], so D_a is strictly increasing on [0, c]
  -- and strictly decreasing on [c, 1/2]
  have hanti := D_a_deriv_strictAnti ha0 ha1
  have hpos_left : ∀ x ∈ Set.Ioo (0 : ℝ) c, 0 < deriv (D_a a) x := by
    intro x hx
    rw [(hasDerivAt_D_a ha0 ha1 hx.1 (by linarith [hx.2, hc.2])).deriv]
    have := hanti ⟨hx.1, by linarith [hx.2, hc.2]⟩ ⟨hc.1, hc.2.le⟩ hx.2
    linarith [hd_c]
  have hneg_right : ∀ x ∈ Set.Ioo c (1 / 2 : ℝ), deriv (D_a a) x < 0 := by
    intro x hx
    rw [(hasDerivAt_D_a ha0 ha1 (by linarith [hx.1, hc.1]) (by linarith [hx.2])).deriv]
    have := hanti ⟨hc.1, hc.2.le⟩ ⟨by linarith [hx.1, hc.1], hx.2.le⟩ hx.1
    linarith [hd_c]
  have hinc : StrictMonoOn (D_a a) (Set.Icc (0 : ℝ) c) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 c)
      (hcont.mono (Set.Icc_subset_Icc_right hc.2.le))
      (fun x hx => by rw [interior_Icc] at hx; exact hpos_left x hx)
  have hdec : StrictAntiOn (D_a a) (Set.Icc c (1 / 2 : ℝ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc c (1 / 2))
      (hcont.mono (Set.Icc_subset_Icc_left hc.1.le))
      (fun x hx => by rw [interior_Icc] at hx; exact hneg_right x hx)
  have hDc_pos : 0 < D_a a c := by
    have := hinc ⟨le_rfl, hc.1.le⟩ ⟨hc.1.le, le_rfl⟩ hc.1
    rwa [D_a_zero ha0.le ha1.le] at this
  have hnonneg_half : ∀ p ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ), 0 ≤ D_a a p := by
    intro p hp
    rcases le_total p c with hpc | hcp
    · have := hinc.monotoneOn ⟨le_rfl, hc.1.le⟩ ⟨hp.1, hpc⟩ hp.1
      rwa [D_a_zero ha0.le ha1.le] at this
    · have := hdec.antitoneOn ⟨hcp, hp.2⟩ ⟨hc.2.le, le_rfl⟩ hp.2
      rwa [D_a_half] at this
  refine ⟨hc, ?_, ?_⟩
  · intro p hp
    rcases le_total p (1 / 2 : ℝ) with hp12 | hp12
    · rcases le_total p c with hpc | hcp
      · exact hinc.monotoneOn ⟨hp.1, hpc⟩ ⟨hc.1.le, le_rfl⟩ hpc
      · exact hdec.antitoneOn ⟨le_rfl, hc.2.le⟩ ⟨hcp, hp12⟩ hcp
    · have h1p : 1 - p ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := ⟨by linarith [hp.2], by linarith⟩
      have hneg : D_a a p ≤ 0 := by
        have := hnonneg_half (1 - p) h1p
        rw [D_a_symm] at this; linarith
      linarith
  · intro p hp heq
    rcases le_total p (1 / 2 : ℝ) with hp12 | hp12
    · rcases lt_trichotomy p c with hlt | rfl | hgt
      · exfalso
        have := hinc ⟨hp.1, hlt.le⟩ ⟨hc.1.le, le_rfl⟩ hlt
        linarith
      · rfl
      · exfalso
        have := hdec ⟨le_rfl, hc.2.le⟩ ⟨hgt.le, hp12⟩ hgt
        linarith
    · exfalso
      have h1p : 1 - p ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := ⟨by linarith [hp.2], by linarith⟩
      have hneg : D_a a p ≤ 0 := by
        have := hnonneg_half (1 - p) h1p
        rw [D_a_symm] at this; linarith
      linarith

/-- **Proposition 2 (`prop:marton_algebraic`), BSSC closed-form `q*` (eq. `eq:qstar_bssc`):**
At `a = 1/2`, `q* = (15 - √105) / 30` and `q*(1 - q*) = 2/15`. -/
theorem q_a_half_eq :
    q_a (1 / 2) = (15 - Real.sqrt 105) / 30 ∧
    q_a (1 / 2) * (1 - q_a (1 / 2)) = 2 / 15 := by
  have hh : binaryEntropy (1 / 2) = 1 := by
    unfold binaryEntropy
    norm_num
    rw [Known.Certificates.BinarySkewSymmetricBc.negPLogP_half]
    norm_num
  have hqa : q_a (1 / 2) = (15 - Real.sqrt 105) / 30 := by
    unfold q_a
    rw [hh]
    norm_num
    have hsqrt : Real.sqrt 7 / Real.sqrt 15 = Real.sqrt 105 / 15 := by
      have h15 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [div_eq_div_iff h15 (by norm_num)]
      calc Real.sqrt 7 * 15 = Real.sqrt 7 * (Real.sqrt 15 * Real.sqrt 15) := by
            rw [Real.mul_self_sqrt (by norm_num)]
        _ = (Real.sqrt 7 * Real.sqrt 15) * Real.sqrt 15 := by ring
        _ = Real.sqrt (7 * 15) * Real.sqrt 15 := by rw [← Real.sqrt_mul (by norm_num)]
        _ = Real.sqrt 105 * Real.sqrt 15 := by norm_num
    rw [hsqrt]
    ring
  refine ⟨hqa, ?_⟩
  rw [hqa]
  have hsq : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- **Proposition 2 (`prop:marton_algebraic`), BSSC RTD sum-rate identity:**
`f_{1/2}(1/2) + (1/2) D_{1/2}(q) = h(1/4) + (1/2) h(q/2) - (1/2) h((1 - q)/2) - q`. -/
theorem bssc_rtd_formula (q : ℝ) :
    f_a (1 / 2) (1 / 2) + (1 / 2 : ℝ) * D_a (1 / 2) q =
      binaryEntropy (1 / 4) + (1 / 2 : ℝ) * binaryEntropy (q / 2) -
        (1 / 2 : ℝ) * binaryEntropy ((1 - q) / 2) - q := by
  have hh : binaryEntropy (1 / 2) = 1 := by
    unfold binaryEntropy
    norm_num
    rw [Known.Certificates.BinarySkewSymmetricBc.negPLogP_half]
    norm_num
  unfold D_a f_a
  rw [hh]
  have h1 : (1 / 2 : ℝ) * (1 / 2) = 1 / 4 := by norm_num
  have h2 : (1 / 2 : ℝ) * q = q / 2 := by ring
  have h3 : (1 / 2 : ℝ) * (1 - q) = (1 - q) / 2 := by ring
  rw [h1, h2, h3]
  ring

/-- Product rule for `-p log₂ p`: for `a, b ≥ 0`,
`negPLogP (a * b) = b * negPLogP a + a * negPLogP b`. -/
lemma negPLogP_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = b * negPLogP a + a * negPLogP b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [negPLogP]
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [negPLogP]
  unfold negPLogP
  rw [if_neg (not_le.mpr (mul_pos ha' hb')), if_neg (not_le.mpr ha'), if_neg (not_le.mpr hb'),
    Bridge.log2_mul_pos ha' hb']
  ring

/-- Conditional entropy expansion by fibers: for any `Q : ProbDist (A × B)`,
`H(A, B) = H(A) + ∑ a, if Q.fst.pmf a = 0 then 0 else Q.fst.pmf a * H(B | A = a)`. -/
lemma shannonEntropy_prod_eq_fst_add_fiber {A B : Type*} [Fintype A] [Fintype B]
    (Q : ProbDist (A × B)) :
    shannonEntropy Q = shannonEntropy Q.fst +
      ∑ a : A, if h : Q.fst.pmf a = 0 then 0 else
        Q.fst.pmf a * ∑ b : B, negPLogP (Q.pmf (a, b) / Q.fst.pmf a) := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : Q.fst.pmf a = 0
  · rw [dif_pos ha, ha, Known.Certificates.BinarySkewSymmetricBc.negPLogP_zero, add_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hle : Q.pmf (a, b) ≤ Q.fst.pmf a :=
      Finset.single_le_sum (fun b' _ => Q.nonneg (a, b')) (Finset.mem_univ b)
    have h0 : Q.pmf (a, b) = 0 := le_antisymm (by linarith) (Q.nonneg (a, b))
    rw [h0, Known.Certificates.BinarySkewSymmetricBc.negPLogP_zero]
  · rw [dif_neg ha]
    have hapos : 0 < Q.fst.pmf a := lt_of_le_of_ne (Q.fst.nonneg a) (Ne.symm ha)
    have hterm : ∀ b : B, negPLogP (Q.pmf (a, b)) =
        (Q.pmf (a, b) / Q.fst.pmf a) * negPLogP (Q.fst.pmf a) +
        Q.fst.pmf a * negPLogP (Q.pmf (a, b) / Q.fst.pmf a) := by
      intro b
      have hmul : Q.pmf (a, b) = Q.fst.pmf a * (Q.pmf (a, b) / Q.fst.pmf a) := by
        field_simp [ha]
      conv_lhs => rw [hmul]
      exact negPLogP_mul_nonneg hapos.le (div_nonneg (Q.nonneg (a, b)) hapos.le)
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
    have hsum : (∑ b : B, Q.pmf (a, b)) / Q.fst.pmf a = 1 := div_self ha
    rw [hsum, one_mul]

/-- **Chain-rule decomposition for Markov chains `W₀ — X — Y`:**
`I(W₀; Y) + ∑_w P(w) I(X; Y | W₀ = w) = I(X; Y)`. -/
lemma dmc_mutualInfo_markov_decomp {W₀ X Y : Type*} [Fintype W₀] [Fintype X] [Fintype Y]
    (M : DMC X Y) (P : ProbDist (W₀ × X)) :
    let Qwy : ProbDist (W₀ × Y) :=
      { pmf := fun wy => ∑ x : X, P.pmf (wy.1, x) * M.trans x wy.2
        nonneg := fun wy => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (M.nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y x => P.pmf (_, x) * M.trans x y)]
          simp_rw [← Finset.mul_sum, M.sum_one, mul_one]
          rw [← Fintype.sum_prod_type]
          exact P.sum_one }
    mutualInfo Qwy +
      ∑ w : W₀, (if hw : P.fst.pmf w = 0 then 0 else
        P.fst.pmf w * M.mutualInfo
          { pmf := fun x => P.pmf (w, x) / P.fst.pmf w
            nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P.fst.nonneg w)
            sum_one := by rw [← Finset.sum_div]; exact div_self hw }) =
      M.mutualInfo P.snd := by
  intro Qwy
  have hQfst : Qwy.fst = P.fst := by
    cases h : Qwy.fst with | mk pmf _ _ =>
    cases hP : P.fst with | mk pmfP _ _ =>
    congr 1; funext w
    have h1 : pmf w = Qwy.fst.pmf w := by rw [h]
    have h2 : pmfP w = P.fst.pmf w := by rw [hP]
    rw [h1, h2]
    simp only [ProbDist.fst, Qwy]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, M.sum_one, mul_one]
  have hQsnd : Qwy.snd = (M.joint P.snd).snd := by
    cases h : Qwy.snd with | mk pmf _ _ =>
    cases hM : (M.joint P.snd).snd with | mk pmfM _ _ =>
    congr 1; funext y
    have h1 : pmf y = Qwy.snd.pmf y := by rw [h]
    have h2 : pmfM y = (M.joint P.snd).snd.pmf y := by rw [hM]
    rw [h1, h2]
    simp only [ProbDist.snd, Qwy, DMC.joint]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
  rw [mutualInfo, shannonEntropy_prod_eq_fst_add_fiber Qwy, hQfst, hQsnd]
  rw [mutualInfo_eq_entropy_output_sub]
  -- Expand each fiber M.mutualInfo
  have hfiber : ∀ w : W₀, (if hw : P.fst.pmf w = 0 then 0 else
      P.fst.pmf w * M.mutualInfo
        { pmf := fun x => P.pmf (w, x) / P.fst.pmf w
          nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P.fst.nonneg w)
          sum_one := by rw [← Finset.sum_div]; exact div_self hw }) =
      (if hw : P.fst.pmf w = 0 then 0 else
        P.fst.pmf w * ∑ y : Y, negPLogP (Qwy.pmf (w, y) / P.fst.pmf w)) -
      ∑ x : X, P.pmf (w, x) * ∑ y : Y, negPLogP (M.trans x y) := by
    intro w
    by_cases hw : P.fst.pmf w = 0
    · rw [dif_pos hw, dif_pos hw, zero_sub]
      symm
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hle : P.pmf (w, x) ≤ P.fst.pmf w :=
        Finset.single_le_sum (fun x' _ => P.nonneg (w, x')) (Finset.mem_univ x)
      have h0 : P.pmf (w, x) = 0 := le_antisymm (by linarith) (P.nonneg (w, x))
      rw [h0, zero_mul]
    · rw [dif_neg hw, dif_neg hw, mutualInfo_eq_entropy_output_sub]
      unfold shannonEntropy
      simp only [joint_snd_pmf]
      have h1 : ∀ y : Y, (∑ x : X, P.pmf (w, x) / P.fst.pmf w * M.trans x y) =
          Qwy.pmf (w, y) / P.fst.pmf w := by
        intro y; simp only [Qwy, div_mul_eq_mul_div, ← Finset.sum_div]
      simp_rw [h1, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      field_simp [hw]
  simp_rw [hfiber, Finset.sum_sub_distrib]
  have hcond : (∑ w : W₀, ∑ x : X, P.pmf (w, x) * ∑ y : Y, negPLogP (M.trans x y)) =
      ∑ x : X, P.snd.pmf x * ∑ y : Y, negPLogP (M.trans x y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]; rfl
  rw [hcond]
  ring

/-- The randomized time-division objective for a specified law of `(W₀, X)`. -/
noncomputable def skewSymZRtdValue {k : ℕ} (W : BroadcastChannel Bool Bool Bool)
    (P : ProbDist (Fin k × Bool)) : ℝ :=
  let J := bcMartonJoint W (P.map fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2))
  min (mutualInfo (J.map fun z => (z.1.1, z.2.1)))
    (mutualInfo (J.map fun z => (z.1.1, z.2.2))) +
  ∑ w : Fin k, if hw : P.fst.pmf w = 0 then 0 else
    let pw : ProbDist Bool :=
      { pmf := fun x => P.pmf (w, x) / P.fst.pmf w
        nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P.fst.nonneg w)
        sum_one := by rw [← Finset.sum_div]; exact div_self hw }
    P.fst.pmf w * max ((marginalFst W).mutualInfo pw) ((marginalSnd W).mutualInfo pw)

/-- **Proposition 2 (`prop:marton_algebraic`), exact sum rate and optimizing RTD law.**
The two point masses of `W₀` are `1/2`. The conditional probabilities of `X = true` are
`q_a a` and `1 - q_a a`, respectively. The branch inequality selects `U = X` for the first
point and `V = X` for the second, since the two marginal mutual informations swap. -/
theorem martonSumRate_skewSymZChannel_with_rtd {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hGJNW : GengJogNairWang13 (skewSymZChannel a ha0.le ha1.le)) :
    let W := skewSymZChannel a ha0.le ha1.le
    martonSumRate W = f_a a (1 / 2) + (1 / 2 : ℝ) * D_a a (q_a a) ∧
    ∃ P : ProbDist (Fin 2 × Bool),
      (∀ w, P.fst.pmf w = 1 / 2) ∧
      P.pmf (0, true) / P.fst.pmf 0 = q_a a ∧
      P.pmf (1, true) / P.fst.pmf 1 = 1 - q_a a ∧
      f_a a (1 - q_a a) ≤ f_a a (q_a a) ∧
      skewSymZRtdValue W P = martonSumRate W := by
  dsimp only
  obtain ⟨hqa_mem, hqa_max, _⟩ := D_a_unique_max ha0 ha1
  set W := skewSymZChannel a ha0.le ha1.le
  have hD_abs_le : ∀ p ∈ Set.Icc (0 : ℝ) 1, |D_a a p| ≤ D_a a (q_a a) := by
    intro p hp
    rw [abs_le]
    refine ⟨?_, hqa_max p hp⟩
    have h1p : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have := hqa_max (1 - p) h1p
    rw [D_a_symm] at this
    linarith
  have hmax_eq : ∀ p : ℝ, max (f_a a p) (f_a a (1 - p)) =
      (f_a a p + f_a a (1 - p)) / 2 + |D_a a p| / 2 := by
    intro p; unfold D_a
    rcases le_total (f_a a p) (f_a a (1 - p)) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  have hfa_symm_le : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      (f_a a p + f_a a (1 - p)) / 2 ≤ f_a a (1 / 2) := by
    intro p hp
    have h1p : 1 - p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hconc := concaveOn_f_a ha0.le ha1.le
    have hc := hconc.2 hp h1p (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at hc
    have hcomb : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = 1 / 2 := by ring
    rw [hcomb] at hc
    linarith
  have hW1 : ∀ Q : ProbDist Bool, (marginalFst W).mutualInfo Q = f_a a (Q.pmf true) :=
    skewSymZChannel_marginalFst_mutualInfo ha0.le ha1.le
  have hW2 : ∀ Q : ProbDist Bool, (marginalSnd W).mutualInfo Q = f_a a (1 - Q.pmf true) :=
    skewSymZChannel_marginalSnd_mutualInfo ha0.le ha1.le
  have hPmap_pmf : ∀ (kW : ℕ) (P : ProbDist (Fin kW × Bool)) (w : Fin kW) (u v : Fin 1) (x : Bool),
      (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2))).pmf (w, u, v, x) = P.pmf (w, x) := by
    intro kW P w u v x
    classical
    fin_cases u; fin_cases v
    simp only [ProbDist.map, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single w]
    · cases x <;> simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun x' _ => by simp [hw']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- Identify the W₀-Y and W₀-Z marginals of bcMartonJoint with Qwy / Qwz
  have hmapY : ∀ (kW : ℕ) (P : ProbDist (Fin kW × Bool)),
      (bcMartonJoint W (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2)))).map
        (fun z => (z.1.1, z.2.1)) =
      { pmf := fun wy => ∑ x : Bool, P.pmf (wy.1, x) * (marginalFst W).trans x wy.2
        nonneg := fun wy => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg _) ((marginalFst W).nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun y x => P.pmf (_, x) * (marginalFst W).trans x y)]
          simp_rw [← Finset.mul_sum, (marginalFst W).sum_one, mul_one]
          rw [← Fintype.sum_prod_type]; exact P.sum_one } := by
    intro kW P
    classical
    cases h : (bcMartonJoint W (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2)))).map
        (fun z => (z.1.1, z.2.1)) with | mk pmf _ _ =>
    congr 1; funext wy
    rcases wy with ⟨w0, y0⟩
    have h1 : pmf (w0, y0) = ((bcMartonJoint W (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2)))).map
        (fun z => (z.1.1, z.2.1))).pmf (w0, y0) := by rw [h]
    rw [h1]
    simp only [ProbDist.map, bcMartonJoint, marginalFst, Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [Finset.sum_eq_single w0]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y0]
      · simp only [↓reduceIte]; cases x <;> simp <;> ring
      · intro y _ hy; refine Finset.sum_eq_zero fun z _ => by simp [hy]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro w' _ hw'
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => by simp [hw']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hmapZ : ∀ (kW : ℕ) (P : ProbDist (Fin kW × Bool)),
      (bcMartonJoint W (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2)))).map
        (fun z => (z.1.1, z.2.2)) =
      { pmf := fun wz => ∑ x : Bool, P.pmf (wz.1, x) * (marginalSnd W).trans x wz.2
        nonneg := fun wz => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg _) ((marginalSnd W).nonneg _ _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun z x => P.pmf (_, x) * (marginalSnd W).trans x z)]
          simp_rw [← Finset.mul_sum, (marginalSnd W).sum_one, mul_one]
          rw [← Fintype.sum_prod_type]; exact P.sum_one } := by
    intro kW P
    classical
    cases h : (bcMartonJoint W (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2)))).map
        (fun z => (z.1.1, z.2.2)) with | mk pmf _ _ =>
    congr 1; funext wz
    rcases wz with ⟨w0, z0⟩
    have h1 : pmf (w0, z0) = ((bcMartonJoint W (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2)))).map
        (fun z => (z.1.1, z.2.2))).pmf (w0, z0) := by rw [h]
    rw [h1]
    simp only [ProbDist.map, bcMartonJoint, marginalSnd, Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [Finset.sum_eq_single w0]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single z0]
      · simp only [↓reduceIte]; cases x <;> simp <;> ring
      · intro z _ hz; refine Finset.sum_eq_zero fun y _ => by simp [hz]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro w' _ hw'
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun z _ => by simp [hw']
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- Construct the symmetric 2-point RTD distribution attaining f_a(1/2) + (1/2) D_a(q_a)
  let Pstar : ProbDist (Fin 2 × Bool) :=
    { pmf := fun wx =>
        if wx.1 = 0 then (if wx.2 then q_a a / 2 else (1 - q_a a) / 2)
        else (if wx.2 then (1 - q_a a) / 2 else q_a a / 2)
      nonneg := fun wx => by
        rcases wx with ⟨w, x⟩
        fin_cases w <;> cases x <;> simp <;> linarith [hqa_mem.1, hqa_mem.2]
      sum_one := by
        simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring }
  have hPstar_fst0 : Pstar.fst.pmf 0 = 1 / 2 := by
    simp [ProbDist.fst, Pstar, Fintype.sum_bool]; ring
  have hPstar_fst1 : Pstar.fst.pmf 1 = 1 / 2 := by
    simp [ProbDist.fst, Pstar, Fintype.sum_bool]; ring
  have hp0 : Pstar.pmf (0, true) / (1 / 2 : ℝ) = q_a a := by simp [Pstar]
  have hp1 : Pstar.pmf (1, true) / (1 / 2 : ℝ) = 1 - q_a a := by simp [Pstar]
  have hle_f : f_a a (1 - q_a a) ≤ f_a a (q_a a) := by
    have hD := hqa_max 0 ⟨le_rfl, zero_le_one⟩
    rw [D_a_zero ha0.le ha1.le, D_a] at hD
    exact sub_nonneg.mp hD
  have hPstar_val : skewSymZRtdValue W Pstar =
      f_a a (1 / 2) + (1 / 2 : ℝ) * D_a a (q_a a) := by
    unfold skewSymZRtdValue
    dsimp only
    have hdecY := dmc_mutualInfo_markov_decomp (marginalFst W) Pstar
    have hdecZ := dmc_mutualInfo_markov_decomp (marginalSnd W) Pstar
    rw [hmapY 2 Pstar, hmapZ 2 Pstar]
    have hPstar_snd : Pstar.snd.pmf true = 1 / 2 := by
      simp [ProbDist.snd, Pstar, Fin.sum_univ_two]; ring
    have hIY_snd : (marginalFst W).mutualInfo Pstar.snd = f_a a (1 / 2) := by
      rw [hW1, hPstar_snd]
    have hIZ_snd : (marginalSnd W).mutualInfo Pstar.snd = f_a a (1 / 2) := by
      rw [hW2, hPstar_snd]; norm_num
    simp only [Fin.sum_univ_two, hW1, hW2, hPstar_fst0, hPstar_fst1,
      show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceDIte] at hdecY hdecZ ⊢
    simp only [hp0, hp1, sub_sub_cancel, hIY_snd, hIZ_snd] at hdecY hdecZ ⊢
    rw [hPstar_snd, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hdecZ
    rw [hPstar_snd] at hdecY
    rw [max_eq_left hle_f, max_eq_right hle_f]
    have hmin_eq : ∀ x y z : ℝ, x + z = f_a a (1 / 2) → y + z = f_a a (1 / 2) →
        min x y = f_a a (1 / 2) - z := fun x y z hx hy => by
      rw [show x = f_a a (1 / 2) - z by linarith, show y = f_a a (1 / 2) - z by linarith, min_self]
    rw [add_comm ((1 / 2 : ℝ) * f_a a (1 - q_a a)) ((1 / 2 : ℝ) * f_a a (q_a a))] at hdecZ
    have hm := hmin_eq _ _ ((1 / 2 : ℝ) * f_a a (q_a a) + (1 / 2 : ℝ) * f_a a (1 - q_a a))
      hdecY hdecZ
    rw [hm]
    unfold D_a
    ring
  -- General upper bound for any kW, P
  have hub : ∀ (kW : ℕ) (P : ProbDist (Fin kW × Bool)),
      min (mutualInfo ((bcMartonJoint W (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2)))).map
            (fun z => (z.1.1, z.2.1))))
          (mutualInfo ((bcMartonJoint W (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2)))).map
            (fun z => (z.1.1, z.2.2)))) +
      ∑ w : Fin kW, (if hw : P.fst.pmf w = 0 then 0 else
        let pw : ProbDist Bool :=
          { pmf := fun x => P.pmf (w, x) / P.fst.pmf w
            nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P.fst.nonneg w)
            sum_one := by rw [← Finset.sum_div]; exact div_self hw }
        P.fst.pmf w * max ((marginalFst W).mutualInfo pw) ((marginalSnd W).mutualInfo pw)) ≤
      f_a a (1 / 2) + (1 / 2 : ℝ) * D_a a (q_a a) := by
    intro kW P
    rw [hmapY kW P, hmapZ kW P]
    have hdecY := dmc_mutualInfo_markov_decomp (marginalFst W) P
    have hdecZ := dmc_mutualInfo_markov_decomp (marginalSnd W) P
    have hmin_le : ∀ x y : ℝ, min x y ≤ (x + y) / 2 := fun x y => by
      rcases le_total x y with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have hP_snd_mem : P.snd.pmf true ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨P.snd.nonneg true, ?_⟩
      have hs : P.snd.pmf true + P.snd.pmf false = 1 := by rw [← Fintype.sum_bool]; exact P.snd.sum_one
      linarith [P.snd.nonneg false]
    have hsum_step :
        (∑ w : Fin kW, if hw : P.fst.pmf w = 0 then 0 else
          let pw : ProbDist Bool :=
            { pmf := fun x => P.pmf (w, x) / P.fst.pmf w
              nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P.fst.nonneg w)
              sum_one := by rw [← Finset.sum_div]; exact div_self hw }
          P.fst.pmf w * max ((marginalFst W).mutualInfo pw) ((marginalSnd W).mutualInfo pw)) -
        (1 / 2 : ℝ) * (∑ w : Fin kW, if hw : P.fst.pmf w = 0 then 0 else
          P.fst.pmf w * (marginalFst W).mutualInfo
            { pmf := fun x => P.pmf (w, x) / P.fst.pmf w
              nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P.fst.nonneg w)
              sum_one := by rw [← Finset.sum_div]; exact div_self hw }) -
        (1 / 2 : ℝ) * (∑ w : Fin kW, if hw : P.fst.pmf w = 0 then 0 else
          P.fst.pmf w * (marginalSnd W).mutualInfo
            { pmf := fun x => P.pmf (w, x) / P.fst.pmf w
              nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P.fst.nonneg w)
              sum_one := by rw [← Finset.sum_div]; exact div_self hw }) ≤
        (1 / 2 : ℝ) * D_a a (q_a a) := by
      have hcomb :
          (∑ w : Fin kW, if hw : P.fst.pmf w = 0 then 0 else
            let pw : ProbDist Bool :=
              { pmf := fun x => P.pmf (w, x) / P.fst.pmf w
                nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P.fst.nonneg w)
                sum_one := by rw [← Finset.sum_div]; exact div_self hw }
            P.fst.pmf w * max ((marginalFst W).mutualInfo pw) ((marginalSnd W).mutualInfo pw)) -
          (1 / 2 : ℝ) * (∑ w : Fin kW, if hw : P.fst.pmf w = 0 then 0 else
            P.fst.pmf w * (marginalFst W).mutualInfo
              { pmf := fun x => P.pmf (w, x) / P.fst.pmf w
                nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P.fst.nonneg w)
                sum_one := by rw [← Finset.sum_div]; exact div_self hw }) -
          (1 / 2 : ℝ) * (∑ w : Fin kW, if hw : P.fst.pmf w = 0 then 0 else
            P.fst.pmf w * (marginalSnd W).mutualInfo
              { pmf := fun x => P.pmf (w, x) / P.fst.pmf w
                nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P.fst.nonneg w)
                sum_one := by rw [← Finset.sum_div]; exact div_self hw }) =
          ∑ w : Fin kW, if hw : P.fst.pmf w = 0 then 0 else
            P.fst.pmf w * ((1 / 2 : ℝ) * |D_a a (P.pmf (w, true) / P.fst.pmf w)|) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : P.fst.pmf w = 0
        · simp [hw]
        · simp only [dite_eq_right hw, hW1, hW2, hmax_eq]
          ring
      rw [hcomb]
      calc ∑ w : Fin kW, (if hw : P.fst.pmf w = 0 then 0 else
              P.fst.pmf w * ((1 / 2 : ℝ) * |D_a a (P.pmf (w, true) / P.fst.pmf w)|))
          ≤ ∑ w : Fin kW, P.fst.pmf w * ((1 / 2 : ℝ) * D_a a (q_a a)) := by
            refine Finset.sum_le_sum fun w _ => ?_
            by_cases hw : P.fst.pmf w = 0
            · simp [hw]
            · simp only [dite_eq_right hw]
              have hp_mem : P.pmf (w, true) / P.fst.pmf w ∈ Set.Icc (0 : ℝ) 1 := by
                have hapos : 0 < P.fst.pmf w := lt_of_le_of_ne (P.fst.nonneg w) (Ne.symm hw)
                refine ⟨div_nonneg (P.nonneg _) hapos.le, ?_⟩
                rw [div_le_one hapos]
                exact Finset.single_le_sum (fun x _ => P.nonneg (w, x)) (Finset.mem_univ true)
              have := hD_abs_le _ hp_mem
              have hnn := P.fst.nonneg w
              nlinarith
        _ = (∑ w : Fin kW, P.fst.pmf w) * ((1 / 2 : ℝ) * D_a a (q_a a)) := (Finset.sum_mul _ _ _).symm
        _ = (1 / 2 : ℝ) * D_a a (q_a a) := by rw [P.fst.sum_one, one_mul]
    have h2 := hfa_symm_le (P.snd.pmf true) hP_snd_mem
    rw [hW1] at hdecY
    rw [hW2] at hdecZ
    have hle_avg : ∀ x y s : ℝ, min x y + s ≤ (x + y) / 2 + s := fun x y s => by
      linarith [hmin_le x y]
    exact (hle_avg _ _ _).trans (by linarith)
  have hrate : martonSumRate W = f_a a (1 / 2) + (1 / 2 : ℝ) * D_a a (q_a a) := by
    rw [hGJNW.rtd_eq_martonSumRate]
    apply le_antisymm
    · refine csSup_le ⟨_, 2, Pstar, rfl⟩ ?_
      rintro v ⟨kW, P, rfl⟩
      exact hub kW P
    · refine le_csSup ?_ ⟨2, Pstar, hPstar_val.symm⟩
      exact ⟨_, by rintro v ⟨kW, P, rfl⟩; exact hub kW P⟩
  refine ⟨hrate, Pstar, ?_, ?_, ?_, hle_f, hPstar_val.trans hrate.symm⟩
  · intro w
    fin_cases w
    · exact hPstar_fst0
    · exact hPstar_fst1
  · simpa only [hPstar_fst0] using hp0
  · simpa only [hPstar_fst1] using hp1

/-- The exact optimal value in Proposition 2 of the manuscript. -/
theorem martonSumRate_skewSymZChannel {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hGJNW : GengJogNairWang13 (skewSymZChannel a ha0.le ha1.le)) :
    martonSumRate (skewSymZChannel a ha0.le ha1.le) =
      f_a a (1 / 2) + (1 / 2 : ℝ) * D_a a (q_a a) :=
  (martonSumRate_skewSymZChannel_with_rtd ha0 ha1 hGJNW).1

/-- The exact binary skew-symmetric broadcast channel value in `eq:marton_cert`. -/
theorem bssc_martonSumRate_eq_rtd (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) :
    let q := q_a (1 / 2)
    martonSumRate binarySkewSymmetricBC =
      binaryEntropy (1 / 4) + (1 / 2 : ℝ) * binaryEntropy (q / 2) -
        (1 / 2 : ℝ) * binaryEntropy ((1 - q) / 2) - q := by
  have hGJNW' : GengJogNairWang13 (skewSymZChannel (1 / 2) (by norm_num) (by norm_num)) := by
    rwa [skewSymZChannel_half]
  have h := martonSumRate_skewSymZChannel (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hGJNW'
  rw [skewSymZChannel_half] at h
  exact h.trans (bssc_rtd_formula (q_a (1 / 2)))

private lemma binaryEntropy_of_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    binaryEntropy (x / (x + y)) =
      log2 (x + y) - (x / (x + y)) * log2 x - (y / (x + y)) * log2 y := by
  have hz : 0 < x + y := add_pos hx hy
  have hcomp : 1 - x / (x + y) = y / (x + y) := by
    field_simp [hz.ne'] <;> ring
  unfold binaryEntropy
  rw [hcomp]
  simp only [negPLogP, ite_eq_right (not_le.mpr (div_pos hx hz)),
    ite_eq_right (not_le.mpr (div_pos hy hz)), log2, Real.log_div hx.ne' hz.ne',
    Real.log_div hy.ne' hz.ne']
  field_simp [hz.ne', (Real.log_pos one_lt_two).ne'] <;> ring

/-- The entropy expression in Proposition 2 equals the certified RTD rate at `q = 1/5`. -/
theorem bssc_rtd_fifth_eq :
    f_a (1 / 2) (1 / 2) + (1 / 2 : ℝ) * D_a (1 / 2) (1 / 5) =
      BsscRtdMartonPoint.rtdSum := by
  rw [bssc_rtd_formula, show (1 / 5 : ℝ) / 2 = 1 / 10 by norm_num,
    show (1 - (1 / 5 : ℝ)) / 2 = 2 / 5 by norm_num]
  have h14 := binaryEntropy_of_ratio (x := 1) (y := 3) (by norm_num) (by norm_num)
  have h110 := binaryEntropy_of_ratio (x := 1) (y := 9) (by norm_num) (by norm_num)
  have h25 := binaryEntropy_of_ratio (x := 2) (y := 3) (by norm_num) (by norm_num)
  norm_num at h14 h110 h25
  rw [h14, h110, h25]
  have h1 : log2 1 = 0 := by simp [log2]
  have h2 : log2 2 = 1 := div_self (Real.log_pos one_lt_two).ne'
  have h4 : log2 4 = log2 2 + log2 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Bridge.log2_mul_pos (by norm_num) (by norm_num)]
  have h9 : log2 9 = log2 3 + log2 3 := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num, Bridge.log2_mul_pos (by norm_num) (by norm_num)]
  have h10 : log2 10 = log2 2 + log2 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Bridge.log2_mul_pos (by norm_num) (by norm_num)]
  rw [h4, h9, h10, h1, h2]
  unfold BsscRtdMartonPoint.rtdSum log2
  ring

/-- The entropy expression in Proposition 2 equals the certified RTD rate at `q = 3/19`. -/
theorem bssc_rtd_three_nineteenths_eq :
    f_a (1 / 2) (1 / 2) + (1 / 2 : ℝ) * D_a (1 / 2) (3 / 19) = rtdSum319 := by
  rw [bssc_rtd_formula, show (3 / 19 : ℝ) / 2 = 3 / 38 by norm_num,
    show (1 - (3 / 19 : ℝ)) / 2 = 8 / 19 by norm_num]
  have h14 := binaryEntropy_of_ratio (x := 1) (y := 3) (by norm_num) (by norm_num)
  have h338 := binaryEntropy_of_ratio (x := 3) (y := 35) (by norm_num) (by norm_num)
  have h819 := binaryEntropy_of_ratio (x := 8) (y := 11) (by norm_num) (by norm_num)
  norm_num at h14 h338 h819
  rw [h14, h338, h819]
  have h1 : log2 1 = 0 := by simp [log2]
  have h2 : log2 2 = 1 := div_self (Real.log_pos one_lt_two).ne'
  have h4 : log2 4 = log2 2 + log2 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Bridge.log2_mul_pos (by norm_num) (by norm_num)]
  have h8 : log2 8 = log2 2 + log2 4 := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num, Bridge.log2_mul_pos (by norm_num) (by norm_num)]
  have h35 : log2 35 = log2 5 + log2 7 := by
    rw [show (35 : ℝ) = 5 * 7 by norm_num, Bridge.log2_mul_pos (by norm_num) (by norm_num)]
  have h38 : log2 38 = log2 2 + log2 19 := by
    rw [show (38 : ℝ) = 2 * 19 by norm_num, Bridge.log2_mul_pos (by norm_num) (by norm_num)]
  rw [h8, h4, h35, h38, h1, h2]
  unfold rtdSum319 BsscRtdMartonPoint.L3 BsscRtdMartonPoint.L5 L7 L11 log2
  ring

/-! ### Proposition 2: Real Analyticity of `a ↦ R_{M,sum}(W_a)` on `(0, 1)` -/

section Analyticity

open Filter Set

lemma analyticAt_binaryEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    AnalyticAt ℝ binaryEntropy x := by
  have h1x : 0 < 1 - x := by linarith
  have heq : binaryEntropy =ᶠ[nhds x]
      fun t => (-t * Real.log t - (1 - t) * Real.log (1 - t)) / Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    unfold binaryEntropy negPLogP log2
    rw [if_neg (not_le.mpr ht.1), if_neg (not_le.mpr (by linarith [ht.2]))]
    ring
  refine AnalyticAt.congr ?_ heq.symm
  have hlog1 : AnalyticAt ℝ Real.log x := analyticAt_log hx0
  have hlog2 : AnalyticAt ℝ (fun t => Real.log (1 - t)) x :=
    (analyticAt_log h1x).comp (analyticAt_const.sub analyticAt_id)
  exact (((analyticAt_id.neg.mul hlog1).sub
    ((analyticAt_const.sub analyticAt_id).mul hlog2)).div analyticAt_const
      (Real.log_pos one_lt_two).ne')

lemma analyticAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ Real.sqrt x := by
  have heq : Real.sqrt =ᶠ[nhds x] fun t => Real.exp ((1 / 2 : ℝ) * Real.log t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
    ring_nf
  refine AnalyticAt.congr ?_ heq.symm
  exact (analyticAt_const.mul (analyticAt_log hx)).rexp'

/-- **Proposition 2 (`prop:marton_algebraic`), real analyticity on `(0, 1)`:**
Both `q_a` and the closed-form Marton sum rate `a ↦ f_a(1/2) + (1/2) D_a(q_a)` are real analytic
on `(0, 1)`. -/
theorem analyticOn_martonSumRate_skewSymZChannel :
    AnalyticOn ℝ q_a (Set.Ioo (0 : ℝ) 1) ∧
    AnalyticOn ℝ (fun a => f_a a (1 / 2) + (1 / 2 : ℝ) * D_a a (q_a a)) (Set.Ioo (0 : ℝ) 1) := by
  have hqa_at : ∀ a ∈ Set.Ioo (0 : ℝ) 1, AnalyticAt ℝ q_a a := by
    intro a ha
    have ha0 : 0 < a := ha.1
    have ha1 : a < 1 := ha.2
    obtain ⟨hqa_mem, _, _⟩ := D_a_unique_max ha0 ha1
    -- Show the argument inside sqrt is strictly positive
    let rad : ℝ → ℝ := fun t =>
      1 - 4 * (1 - t) / (t ^ 2 * ((2 : ℝ) ^ (2 * binaryEntropy t / t) - 1))
    have hrad_pos : 0 < rad a := by
      by_contra hle
      push Not at hle
      have hsq0 : Real.sqrt (rad a) = 0 := Real.sqrt_eq_zero_of_nonpos hle
      have hqa_half : q_a a = 1 / 2 := by
        unfold q_a
        change (1 / 2 : ℝ) * (1 - Real.sqrt (rad a)) = 1 / 2
        rw [hsq0]; ring
      linarith [hqa_mem.2]
    have hh_pos : 0 < binaryEntropy a := by
      unfold binaryEntropy
      have h1 : 0 < negPLogP a := by
        unfold negPLogP log2
        rw [if_neg (not_le.mpr ha0)]
        have hlog_neg : Real.log a < 0 := Real.log_neg ha0 ha1
        have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hlog2_neg : Real.log a / Real.log 2 < 0 := div_neg_of_neg_of_pos hlog_neg hl2
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos ha0) hlog2_neg
      have h2 : 0 ≤ negPLogP (1 - a) := Bridge.negPLogP_nonneg (by linarith)
      linarith
    have hexp_pos : 0 < 2 * binaryEntropy a / a := div_pos (by linarith) ha0
    have hpow_gt : 1 < (2 : ℝ) ^ (2 * binaryEntropy a / a) :=
      Real.one_lt_rpow one_lt_two hexp_pos
    have hden_ne : a ^ 2 * ((2 : ℝ) ^ (2 * binaryEntropy a / a) - 1) ≠ 0 := by
      have h1 : 0 < a ^ 2 := sq_pos_of_pos ha0
      have h2 : 0 < (2 : ℝ) ^ (2 * binaryEntropy a / a) - 1 := by linarith
      exact (mul_pos h1 h2).ne'
    have hpow_an : AnalyticAt ℝ (fun t => (2 : ℝ) ^ (2 * binaryEntropy t / t)) a := by
      have heq : (fun t => (2 : ℝ) ^ (2 * binaryEntropy t / t)) =
          fun t => Real.exp ((2 * binaryEntropy t / t) * Real.log 2) := by
        funext t; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
      rw [heq]
      exact (((analyticAt_const.mul (analyticAt_binaryEntropy ha0 ha1)).div
          analyticAt_id ha0.ne').mul analyticAt_const).rexp'
    have hrad_an : AnalyticAt ℝ rad a :=
      analyticAt_const.sub
        ((analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
          ((analyticAt_id.pow 2).mul (hpow_an.sub analyticAt_const)) hden_ne)
    have hsqrt_an : AnalyticAt ℝ (fun t => Real.sqrt (rad t)) a :=
      (analyticAt_sqrt_of_pos hrad_pos).comp hrad_an
    exact analyticAt_const.mul (analyticAt_const.sub hsqrt_an)
  refine ⟨fun a ha => (hqa_at a ha).analyticWithinAt, fun a ha => ?_⟩
  have ha0 : 0 < a := ha.1
  have ha1 : a < 1 := ha.2
  obtain ⟨hqa_mem, _, _⟩ := D_a_unique_max ha0 ha1
  have hfa_an : ∀ (p : ℝ → ℝ), AnalyticAt ℝ p a → 0 < p a → p a < 1 →
      AnalyticAt ℝ (fun t => f_a t (p t)) a := by
    intro p hp hp0 hp1
    have hap0 : 0 < a * p a := mul_pos ha0 hp0
    have hap1 : a * p a < 1 := by
      calc
        a * p a < a * 1 := mul_lt_mul_of_pos_left hp1 ha0
        _ < 1 := by simpa only [mul_one] using ha1
    unfold f_a
    have hmul_an : AnalyticAt ℝ (fun t => t * p t) a := analyticAt_id.mul hp
    have hcomp : AnalyticAt ℝ (fun t => binaryEntropy (t * p t)) a :=
      AnalyticAt.comp (g := binaryEntropy) (f := fun t => t * p t) (analyticAt_binaryEntropy hap0 hap1) hmul_an
    exact hcomp.sub (hp.mul (analyticAt_binaryEntropy ha0 ha1))
  have h1 : AnalyticAt ℝ (fun t => f_a t (1 / 2)) a :=
    hfa_an (fun _ => 1 / 2) analyticAt_const (by norm_num) (by norm_num)
  have h2 : AnalyticAt ℝ (fun t => f_a t (q_a t)) a :=
    hfa_an q_a (hqa_at a ha) hqa_mem.1 (by linarith [hqa_mem.2])
  have h3 : AnalyticAt ℝ (fun t => f_a t (1 - q_a t)) a :=
    hfa_an (fun t => 1 - q_a t) (analyticAt_const.sub (hqa_at a ha))
      (by linarith [hqa_mem.2]) (by linarith [hqa_mem.1])
  exact (h1.add (analyticAt_const.mul (h2.sub h3))).analyticWithinAt

/-- The Marton sum rate itself is real analytic on the open channel-parameter interval.
The defining value outside `[0, 1]` is immaterial to this statement. -/
theorem analyticOn_skewSymZChannel_martonSumRate
    (hGJNW : ∀ (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1),
      GengJogNairWang13 (skewSymZChannel a ha.1.le ha.2.le)) :
    AnalyticOn ℝ (fun a => if h : a ∈ Set.Icc (0 : ℝ) 1 then
      martonSumRate (skewSymZChannel a h.1 h.2) else 0) (Set.Ioo (0 : ℝ) 1) := by
  refine analyticOn_martonSumRate_skewSymZChannel.2.congr ?_
  intro a ha
  dsimp only
  rw [dite_eq_left (Set.Ioo_subset_Icc_self ha)]
  exact martonSumRate_skewSymZChannel ha.1 ha.2 (hGJNW a ha)

end Analyticity

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.q_a_half_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonSumRate_skewSymZChannel_with_rtd,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_martonSumRate_eq_rtd,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_rtd_fifth_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_rtd_three_nineteenths_eq,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.analyticOn_skewSymZChannel_martonSumRate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
