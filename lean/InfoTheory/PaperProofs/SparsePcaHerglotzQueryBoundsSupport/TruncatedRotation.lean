import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.GaussianRotation
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.GaussianMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! Lemma 4 (core analytical engine):
1. The truncated Gaussian moment constant `c = E[N² 1_{|N| ≤ 1}] ∈ [0.198748, 0.198749]` and
   `156 / (π c) < 250`.
2. The truncated Gaussian rotation identity `E_Y[(v₁·Y)(u·Y) 1_{|u·Y| ≤ ‖u‖}] = c (v₁·u)` via
   Householder reflection invariance of `gaussVec`.
3. Trigonometric polynomial root counting (at most `2 L` zeros in `[0, 2π)`).
4. Piecewise-monotone circular integration-by-parts bound `(K + 1) * 4 B`. -/

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Set
open scoped BigOperators NNReal ENNReal

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-! ### Part 1: Truncated Gaussian moment constant `c = E[N² 1_{|N| ≤ 1}]` -/

/-- The truncated Gaussian second moment `c := E[N² 1_{|N| ≤ 1}]` for `N ~ N(0, 1)`. -/
def truncConst : ℝ :=
  ∫ x : ℝ, (if |x| ≤ 1 then x ^ 2 else 0) ∂(gaussianReal 0 1)

private theorem intervalIntegral_finset_sum_and_integrable {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b ∧
      ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact ⟨h1.add h2.1, (intervalIntegral.integral_add h1 h2.1).trans (by rw [h2.2])⟩

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t :=
  (intervalIntegral_finset_sum_and_integrable s f a b hf).2

private theorem continuous_sum_aux {ι : Type*} {α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem integral_neg_pow_div_fact (u : ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..u, ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ) =
      1 - ∑ k ∈ Finset.range (n + 1), (-u) ^ k / (k.factorial : ℝ) := by
  rw [intervalIntegral_finset_sum]
  · have hterm : ∀ k : ℕ, ∫ t in (0 : ℝ)..u, (-t) ^ k / (k.factorial : ℝ) =
        -((-u) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      intro k
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u,
          HasDerivAt (fun s => -((-s) ^ (k + 1) / ((k + 1).factorial : ℝ)))
            ((-t) ^ k / (k.factorial : ℝ)) t := fun t _ => by
        have h1 := ((hasDerivAt_neg t).pow (k + 1)).div_const ((k + 1).factorial : ℝ) |>.neg
        convert h1 using 1
        rw [Nat.factorial_succ]
        push_cast
        have hfac : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hfac, hk1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_neg.pow k).div_const _).intervalIntegrable 0 u)]
      simp [zero_pow (Nat.succ_ne_zero k)]
    simp_rw [hterm, Finset.sum_neg_distrib]
    rw [Finset.sum_range_succ']
    simp
  · intro k _
    exact ((continuous_neg.pow k).div_const _).intervalIntegrable 0 u

private theorem integral_exp_neg (u : ℝ) :
    ∫ t in (0 : ℝ)..u, Real.exp (-t) = 1 - Real.exp (-u) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t := fun t _ => by
    have h1 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    convert h1.neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 u)]
  simp [sub_neg_eq_add]; ring

/-- Alternating Taylor bounds for `exp(-u)` on `u ≥ 0`:
`∑_{k=0}^{2m+1} (-u)^k / k! ≤ exp(-u) ≤ ∑_{k=0}^{2m} (-u)^k / k!`. -/
private theorem exp_neg_taylor_bounds :
    ∀ (m : ℕ),
      (∀ u : ℝ, 0 ≤ u → ∑ k ∈ Finset.range (2 * m + 2), (-u) ^ k / (k.factorial : ℝ) ≤ Real.exp (-u)) ∧
      (∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ ∑ k ∈ Finset.range (2 * m + 1), (-u) ^ k / (k.factorial : ℝ))
  | 0 => ⟨fun u _ => by
      simp [Finset.sum_range_succ]
      have := Real.add_one_le_exp (-u); linarith,
    fun u hu => by
      simp [hu]⟩
  | m + 1 => by
    have hupper : ∀ u : ℝ, 0 ≤ u →
        Real.exp (-u) ≤ ∑ k ∈ Finset.range (2 * (m + 1) + 1), (-u) ^ k / (k.factorial : ℝ) := by
      intro u hu
      have hint1 : IntervalIntegrable
          (fun t => ∑ k ∈ Finset.range (2 * m + 2), (-t) ^ k / (k.factorial : ℝ)) volume 0 u :=
        (continuous_sum_aux _ _ fun k _ =>
          ((continuous_neg.pow k).div_const _)).intervalIntegrable 0 u
      have hint2 : IntervalIntegrable (fun t => Real.exp (-t)) volume 0 u :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 u
      have hineq := intervalIntegral.integral_mono_on hu hint1 hint2 fun t ht =>
        (exp_neg_taylor_bounds m).1 t ht.1
      rw [integral_neg_pow_div_fact, integral_exp_neg] at hineq
      have heq : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
      rw [heq] at hineq
      linarith
    refine ⟨?_, hupper⟩
    intro u hu
    have hint1 : IntervalIntegrable (fun t => Real.exp (-t)) volume 0 u :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 u
    have hint2 : IntervalIntegrable
        (fun t => ∑ k ∈ Finset.range (2 * (m + 1) + 1), (-t) ^ k / (k.factorial : ℝ)) volume 0 u :=
      (continuous_sum_aux _ _ fun k _ =>
        ((continuous_neg.pow k).div_const _)).intervalIntegrable 0 u
    have hineq := intervalIntegral.integral_mono_on hu hint1 hint2 fun t ht =>
      hupper t ht.1
    rw [integral_exp_neg, integral_neg_pow_div_fact] at hineq
    have heq : 2 * (m + 1) + 1 + 1 = 2 * (m + 1) + 2 := by omega
    rw [heq] at hineq
    linarith

/-- Lower and upper certified bounds `0.198748 ≤ truncConst ≤ 0.198749`. -/
theorem truncConst_bounds : 0.198748 ≤ truncConst ∧ truncConst ≤ 0.198749 := by
  -- Express `truncConst = (2 / √(2π)) * ∫ x in 0..1, x^2 * exp(-x^2 / 2)`
  have hrew : truncConst =
      (2 / Real.sqrt (2 * Real.pi)) * ∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
    unfold truncConst
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    have hfn : (fun x : ℝ => gaussianPDFReal 0 1 x • (if |x| ≤ 1 then x ^ 2 else 0)) =
        Set.indicator (Set.Icc (-1 : ℝ) 1)
          (fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * Real.exp (-(x ^ 2 / 2)))) := by
      ext x
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
      · have habs : |x| ≤ 1 := abs_le.mpr hx
        simp only [Set.indicator_of_mem hx, ite_eq_left habs, smul_eq_mul, gaussianPDFReal]
        norm_num; ring_nf
      · have habs : ¬ |x| ≤ 1 := fun h => hx (abs_le.mp h)
        simp [Set.indicator_of_notMem hx, habs]
    rw [hfn, integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsplit : ∫ x in (-1 : ℝ)..1, (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * Real.exp (-(x ^ 2 / 2))) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ((∫ x in (-1 : ℝ)..0, x ^ 2 * Real.exp (-(x ^ 2 / 2))) +
           (∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp (-(x ^ 2 / 2)))) := by
      rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add_adjacent_intervals]
      · exact ((continuous_pow 2).mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _
      · exact ((continuous_pow 2).mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable _ _
    have heven : ∫ x in (-1 : ℝ)..0, x ^ 2 * Real.exp (-(x ^ 2 / 2)) =
        ∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (fun x => x ^ 2 * Real.exp (-(x ^ 2 / 2)))
      simpa using h.symm
    rw [hsplit, heven]
    ring
  rw [hrew]
  -- Bound `∫_0^1 x^2 exp(-x^2 / 2) dx` using 9/10-term Taylor bounds on `exp(-x^2 / 2)`
  have hlow_int : (0.24909373 : ℝ) ≤ ∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
    have hpt : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        x ^ 2 * ∑ k ∈ Finset.range 10, (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ) ≤
          x ^ 2 * Real.exp (-(x ^ 2 / 2)) := fun x _ =>
      mul_le_mul_of_nonneg_left ((exp_neg_taylor_bounds 4).1 (x ^ 2 / 2) (by positivity)) (sq_nonneg x)
    have hint1 : IntervalIntegrable
        (fun x : ℝ => x ^ 2 * ∑ k ∈ Finset.range 10, (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ)) volume 0 1 :=
      ((continuous_pow 2).mul (continuous_sum_aux _ _ fun k _ => by fun_prop)).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2 / 2))) volume 0 1 :=
      ((continuous_pow 2).mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 hpt
    have hval : ∫ x in (0 : ℝ)..1,
          x ^ 2 * ∑ k ∈ Finset.range 10, (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ) =
        ∑ k ∈ Finset.range 10, (-1 / 2 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 3)) := by
      simp_rw [Finset.mul_sum]
      rw [intervalIntegral_finset_sum (Finset.range 10)
        (fun k x => x ^ 2 * ((-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ))) 0 1
        fun k _ => ((continuous_pow 2).mul (by fun_prop)).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : (fun x : ℝ => x ^ 2 * ((-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ))) =
          fun x => ((-1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ (2 * k + 2) := by
        ext x
        rw [show -(x ^ 2 / 2) = (-1 / 2 : ℝ) * x ^ 2 by ring, mul_pow, ← pow_mul, pow_add]
        ring
      rw [hterm, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      field_simp
      ring
    rw [hval] at hmono
    have hnum : (0.24909373 : ℝ) ≤
        ∑ k ∈ Finset.range 10, (-1 / 2 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 3)) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    exact hnum.trans hmono
  have hhigh_int : ∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp (-(x ^ 2 / 2)) ≤ (0.2490942 : ℝ) := by
    have hpt : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        x ^ 2 * Real.exp (-(x ^ 2 / 2)) ≤
          x ^ 2 * ∑ k ∈ Finset.range 9, (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ) := fun x _ =>
      mul_le_mul_of_nonneg_left ((exp_neg_taylor_bounds 4).2 (x ^ 2 / 2) (by positivity)) (sq_nonneg x)
    have hint1 : IntervalIntegrable (fun x : ℝ => x ^ 2 * Real.exp (-(x ^ 2 / 2))) volume 0 1 :=
      ((continuous_pow 2).mul (Real.continuous_exp.comp (by fun_prop))).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun x : ℝ => x ^ 2 * ∑ k ∈ Finset.range 9, (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ)) volume 0 1 :=
      ((continuous_pow 2).mul (continuous_sum_aux _ _ fun k _ => by fun_prop)).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2 hpt
    have hval : ∫ x in (0 : ℝ)..1,
          x ^ 2 * ∑ k ∈ Finset.range 9, (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ) =
        ∑ k ∈ Finset.range 9, (-1 / 2 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 3)) := by
      simp_rw [Finset.mul_sum]
      rw [intervalIntegral_finset_sum (Finset.range 9)
        (fun k x => x ^ 2 * ((-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ))) 0 1
        fun k _ => ((continuous_pow 2).mul (by fun_prop)).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : (fun x : ℝ => x ^ 2 * ((-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ))) =
          fun x => ((-1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ (2 * k + 2) := by
        ext x
        rw [show -(x ^ 2 / 2) = (-1 / 2 : ℝ) * x ^ 2 by ring, mul_pow, ← pow_mul, pow_add]
        ring
      rw [hterm, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      field_simp
      ring
    rw [hval] at hmono
    have hnum : ∑ k ∈ Finset.range 9, (-1 / 2 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 3)) ≤
        (0.2490942 : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    exact hmono.trans hnum
  -- Bound `√(2π) ∈ [2.506627, 2.5066283]` using `Real.pi_gt_d6` and `Real.pi_lt_d20`
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.14159266 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  have hsq_lo : (2.506627 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hsq_hi : Real.sqrt (2 * Real.pi) ≤ (2.5066283 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hinv_pos : 0 < 2 / Real.sqrt (2 * Real.pi) := by positivity
  constructor
  · have h1 : (2 : ℝ) / 2.5066283 ≤ 2 / Real.sqrt (2 * Real.pi) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsq_hi
    nlinarith [hlow_int]
  · have h1 : 2 / Real.sqrt (2 * Real.pi) ≤ (2 : ℝ) / 2.506627 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq_lo
    nlinarith [hhigh_int]

theorem truncConst_pos : 0 < truncConst := by
  linarith [truncConst_bounds.1]

/-- Certified circular IBP prefactor `156 / (π c) < 250`. -/
theorem circular_ibp_const_lt : 156 / (Real.pi * truncConst) < 250 := by
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hc : (0.198748 : ℝ) ≤ truncConst := truncConst_bounds.1
  rw [div_lt_iff₀ (mul_pos Real.pi_pos truncConst_pos)]
  nlinarith

/-! ### Part 2: Householder reflection invariance and truncated Gaussian rotation identity -/

/-- Householder reflection across a vector `w`: `H_w(y) = y - 2 (⟨w, y⟩ / ‖w‖²) w`. -/
def householderCLM {N : ℕ} (w : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.id ℝ (Fin N → ℝ) -
    (2 / ∑ a : Fin N, (w a) ^ 2) • (dotL w).smulRight w

theorem householderCLM_apply {N : ℕ} (w y : Fin N → ℝ) (a : Fin N) :
    householderCLM w y a = y a - (2 * (∑ b, w b * y b) / ∑ b, (w b) ^ 2) * w a := by
  simp [householderCLM, dotL_apply]; ring

/-- Householder reflection preserves `gaussVec N` for any nonzero `w`. -/
theorem gaussVec_map_householder {N : ℕ} {w : Fin N → ℝ} (hw : ∑ a : Fin N, (w a) ^ 2 ≠ 0) :
    (gaussVec N).map (householderCLM w) = gaussVec N := by
  classical
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, gaussVec_eq_gaussOn, charFunDual_gaussOn, charFunDual_gaussOn]
  congr 3
  rw [Complex.ofReal_inj]
  set s := ∑ a : Fin N, (w a) ^ 2
  have hL : ∀ i : Fin N,
      (L.comp (householderCLM w)) (Pi.single i 1) =
        L (Pi.single i 1) - (2 * w i / s) * L w := by
    intro i
    have hH : householderCLM w (Pi.single i 1) =
        Pi.single i (1 : ℝ) - (2 * w i / s) • w := by
      ext a
      rw [householderCLM_apply]
      have hdot : ∑ b : Fin N, w b * (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) b = w i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [hdot]; simp [s]
    simp only [ContinuousLinearMap.comp_apply, hH, map_sub, map_smul, smul_eq_mul]
  simp_rw [hL]
  have hLw : L w = ∑ i : Fin N, w i * L (Pi.single i 1) := by
    have hw_exp : w = ∑ i : Fin N, w i • Pi.single i (1 : ℝ) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw_exp, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hexp : ∑ i : Fin N, (L (Pi.single i 1) - (2 * w i / s) * L w) ^ 2 =
      (∑ i : Fin N, (L (Pi.single i 1)) ^ 2) -
      (4 / s) * (L w) * (∑ i : Fin N, w i * L (Pi.single i 1)) +
      (4 / s ^ 2) * (L w) ^ 2 * (∑ i : Fin N, (w i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, ← hLw]
  change (∑ i, (L (Pi.single i 1)) ^ 2) - 4 / s * L w * L w + 4 / s ^ 2 * L w ^ 2 * s = _
  field_simp [hw]
  ring

/-- Lemma 4(1) core directional identity:
`E_Y[(v₁ · Y)(u · Y) 1_{|u · Y| ≤ ‖u‖}] = c (v₁ · u)` for all `v₁, u ∈ ℝ^N`. -/
theorem truncated_gaussian_dir_identity {N : ℕ} (v₁ u : Fin N → ℝ) :
    ∫ y : Fin N → ℝ,
      (∑ a, v₁ a * y a) * (∑ a, u a * y a) *
        (if |∑ a, u a * y a| ≤ Real.sqrt (∑ a, (u a) ^ 2) then (1 : ℝ) else 0)
      ∂(gaussVec N) =
      truncConst * (∑ a, v₁ a * u a) := by
  by_cases hu : ∑ a : Fin N, (u a) ^ 2 = 0
  · have hu0 : ∀ a : Fin N, u a = 0 := fun a => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hu a (Finset.mem_univ a)
      exact sq_eq_zero_iff.mp h
    simp [hu0]
  · have hupos : 0 < ∑ a : Fin N, (u a) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hu)
    set nu2 := ∑ a : Fin N, (u a) ^ 2
    set c₁ := (∑ a, v₁ a * u a) / nu2
    set vperp : Fin N → ℝ := fun a => v₁ a - c₁ * u a
    have horth : ∑ a : Fin N, vperp a * u a = 0 := by
      simp only [vperp, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change (∑ a, v₁ a * u a) - c₁ * (∑ a, u a * u a) = 0
      have hsq : ∑ a : Fin N, u a * u a = nu2 := Finset.sum_congr rfl fun _ _ => (sq _).symm
      rw [hsq]
      unfold c₁
      field_simp [hu]; ring
    have hsplit : ∀ y : Fin N → ℝ,
        (∑ a, v₁ a * y a) * (∑ a, u a * y a) *
          (if |∑ a, u a * y a| ≤ Real.sqrt nu2 then (1 : ℝ) else 0) =
        c₁ * ((∑ a, u a * y a) ^ 2 * (if |∑ a, u a * y a| ≤ Real.sqrt nu2 then (1 : ℝ) else 0)) +
        (∑ a, vperp a * y a) * (∑ a, u a * y a) *
          (if |∑ a, u a * y a| ≤ Real.sqrt nu2 then (1 : ℝ) else 0) := by
      intro y
      have hv1 : ∑ a, v₁ a * y a = c₁ * (∑ a, u a * y a) + ∑ a, vperp a * y a := by
        simp only [vperp, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]; ring
      rw [hv1]; ring
    have hint_dot : ∀ w : Fin N → ℝ, Integrable (fun y : Fin N → ℝ => (∑ a, w a * y a) ^ 2) (gaussVec N) := by
      intro w
      have hmap := gaussOn_map_dot w
      change (gaussVec N).map (fun y => ∑ a, w a * y a) = _ at hmap
      have hmeas : AEMeasurable (fun y : Fin N → ℝ => ∑ a, w a * y a) (gaussVec N) :=
        (continuous_sum_aux _ _ fun a _ => continuous_const.mul (continuous_apply a)).measurable.aemeasurable
      have h1 : Integrable (fun x : ℝ => x ^ 2) ((gaussVec N).map (fun y => ∑ a, w a * y a)) := by
        rw [hmap]
        have hmem := memLp_id_gaussianReal (μ := 0) (v := (∑ a, w a ^ 2).toNNReal) (2 : ℝ≥0)
        simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          hmem.integrable_norm_rpow (by norm_num) ENNReal.coe_ne_top
      exact h1.comp_aemeasurable hmeas
    have hint1 : Integrable (fun y : Fin N → ℝ =>
        c₁ * ((∑ a, u a * y a) ^ 2 * (if |∑ a, u a * y a| ≤ Real.sqrt nu2 then (1 : ℝ) else 0)))
        (gaussVec N) := by
      refine Integrable.const_mul ?_ _
      refine (hint_dot u).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
      · have hcu : Continuous (fun y : Fin N → ℝ => ∑ a, u a * y a) :=
          continuous_sum_aux _ _ fun a _ => continuous_const.mul (continuous_apply a)
        exact ((hcu.pow 2).measurable.mul
          (Measurable.ite (measurableSet_le (continuous_abs.comp hcu).measurable measurable_const)
            measurable_const measurable_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        split_ifs <;> simp [sq_nonneg]
    have hint2 : Integrable (fun y : Fin N → ℝ =>
        (∑ a, vperp a * y a) * (∑ a, u a * y a) *
          (if |∑ a, u a * y a| ≤ Real.sqrt nu2 then (1 : ℝ) else 0)) (gaussVec N) := by
      have hdom : Integrable (fun y : Fin N → ℝ =>
          (∑ a, vperp a * y a) ^ 2 + (∑ a, u a * y a) ^ 2) (gaussVec N) :=
        (hint_dot vperp).add (hint_dot u)
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
      · have hcu : Continuous (fun y : Fin N → ℝ => ∑ a, u a * y a) :=
          continuous_sum_aux _ _ fun a _ => continuous_const.mul (continuous_apply a)
        have hcv : Continuous (fun y : Fin N → ℝ => ∑ a, vperp a * y a) :=
          continuous_sum_aux _ _ fun a _ => continuous_const.mul (continuous_apply a)
        exact ((hcv.measurable.mul hcu.measurable).mul
          (Measurable.ite (measurableSet_le (continuous_abs.comp hcu).measurable measurable_const)
            measurable_const measurable_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        split_ifs
        · simp only [abs_one, mul_one]
          have h1 := sq_nonneg (|∑ a, vperp a * y a| - |∑ a, u a * y a|)
          have h2 : |∑ a, vperp a * y a| ^ 2 = (∑ a, vperp a * y a) ^ 2 := sq_abs _
          have h3 : |∑ a, u a * y a| ^ 2 = (∑ a, u a * y a) ^ 2 := sq_abs _
          nlinarith
        · simp only [abs_zero, mul_zero]; positivity
    simp_rw [hsplit]
    rw [integral_add hint1 hint2, integral_const_mul]
    have hterm1 : ∫ y : Fin N → ℝ,
        (∑ a, u a * y a) ^ 2 * (if |∑ a, u a * y a| ≤ Real.sqrt nu2 then (1 : ℝ) else 0)
        ∂(gaussVec N) = nu2 * truncConst := by
      have hmap := gaussOn_map_dot u
      change (gaussVec N).map (fun y => ∑ a, u a * y a) = gaussianReal 0 nu2.toNNReal at hmap
      have hmeas : AEMeasurable (fun y : Fin N → ℝ => ∑ a, u a * y a) (gaussVec N) :=
        (continuous_sum_aux _ _ fun a _ => continuous_const.mul (continuous_apply a)).measurable.aemeasurable
      have h1 : ∫ y : Fin N → ℝ,
          (∑ a, u a * y a) ^ 2 * (if |∑ a, u a * y a| ≤ Real.sqrt nu2 then (1 : ℝ) else 0)
          ∂(gaussVec N) =
          ∫ x : ℝ, x ^ 2 * (if |x| ≤ Real.sqrt nu2 then (1 : ℝ) else 0)
            ∂(gaussianReal 0 nu2.toNNReal) := by
        rw [← hmap, integral_map hmeas]
        exact (((measurable_id (α := ℝ)).pow_const 2).mul
          (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
            measurable_const measurable_const)).aestronglyMeasurable
      rw [h1]
      have hscale : gaussianReal 0 nu2.toNNReal =
          (gaussianReal 0 1).map (fun x => Real.sqrt nu2 * x) := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · simp
        · ext; simp [Real.sq_sqrt hupos.le, Real.coe_toNNReal _ hupos.le]
      rw [hscale, integral_map (by fun_prop)]
      · have hpt : ∀ x : ℝ, (Real.sqrt nu2 * x) ^ 2 *
            (if |Real.sqrt nu2 * x| ≤ Real.sqrt nu2 then (1 : ℝ) else 0) =
            nu2 * (if |x| ≤ 1 then x ^ 2 else 0) := by
          intro x
          have hsr : 0 < Real.sqrt nu2 := Real.sqrt_pos.mpr hupos
          rw [abs_mul, abs_of_pos hsr, mul_pow, Real.sq_sqrt hupos.le]
          have hiff : Real.sqrt nu2 * |x| ≤ Real.sqrt nu2 ↔ |x| ≤ 1 := by
            constructor
            · intro h; nlinarith
            · intro h; nlinarith
          simp_rw [hiff]
          split_ifs <;> ring
        simp_rw [hpt, integral_const_mul]
        rfl
      · exact (((measurable_id (α := ℝ)).pow_const 2).mul
          (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
            measurable_const measurable_const)).aestronglyMeasurable
    have hterm2 : ∫ y : Fin N → ℝ,
        (∑ a, vperp a * y a) * (∑ a, u a * y a) *
          (if |∑ a, u a * y a| ≤ Real.sqrt nu2 then (1 : ℝ) else 0)
        ∂(gaussVec N) = 0 := by
      by_cases hv : ∑ a : Fin N, (vperp a) ^ 2 = 0
      · have hv0 : ∀ a : Fin N, vperp a = 0 := fun a => by
          have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hv a (Finset.mem_univ a)
          exact sq_eq_zero_iff.mp h
        simp [hv0]
      · have hmp : MeasurePreserving (householderCLM vperp) (gaussVec N) (gaussVec N) :=
          ⟨(householderCLM vperp).continuous.measurable, gaussVec_map_householder hv⟩
        let F : (Fin N → ℝ) → ℝ := fun y =>
          (∑ a, vperp a * y a) * (∑ a, u a * y a) *
            (if |∑ a, u a * y a| ≤ Real.sqrt nu2 then (1 : ℝ) else 0)
        have hneg : ∀ y : Fin N → ℝ, F (householderCLM vperp y) = -F y := by
          intro y
          have hu_fix : ∑ a, u a * householderCLM vperp y a = ∑ a, u a * y a := by
            simp_rw [householderCLM_apply, mul_sub, Finset.sum_sub_distrib]
            have h0 : ∑ a, u a * (2 * (∑ b, vperp b * y b) / (∑ b, vperp b ^ 2) * vperp a) = 0 := by
              have : ∑ a, u a * (2 * (∑ b, vperp b * y b) / (∑ b, vperp b ^ 2) * vperp a) =
                  (2 * (∑ b, vperp b * y b) / (∑ b, vperp b ^ 2)) * ∑ a, vperp a * u a := by
                conv_rhs => rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [this, horth, mul_zero]
            rw [h0, sub_zero]
          have hv_neg : ∑ a, vperp a * householderCLM vperp y a = -(∑ a, vperp a * y a) := by
            simp_rw [householderCLM_apply, mul_sub, Finset.sum_sub_distrib]
            have h2 : ∑ a, vperp a * (2 * (∑ b, vperp b * y b) / (∑ b, vperp b ^ 2) * vperp a) =
                2 * (∑ b, vperp b * y b) := by
              have : ∑ a, vperp a * (2 * (∑ b, vperp b * y b) / (∑ b, vperp b ^ 2) * vperp a) =
                  (2 * (∑ b, vperp b * y b) / (∑ b, vperp b ^ 2)) * ∑ a, vperp a ^ 2 := by
                conv_rhs => rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [this]; field_simp [hv]
            rw [h2]; ring
          simp only [F, hu_fix, hv_neg]; ring
        have hcomp : ∫ y, F (householderCLM vperp y) ∂(gaussVec N) = ∫ y, F y ∂(gaussVec N) := by
          rw [← integral_map (householderCLM vperp).continuous.measurable.aemeasurable
            (hmp.map_eq.symm ▸ hint2.aestronglyMeasurable), hmp.map_eq]
        simp_rw [hneg, integral_neg] at hcomp
        linarith
    rw [hterm1, hterm2, add_zero]
    unfold c₁
    field_simp [hu]

/-! ### Part 3: Trigonometric polynomial zero counting and piecewise-monotone circular IBP -/

/-- A real function `A : ℝ → ℝ` is a trigonometric polynomial of degree `≤ L` if there exists
`P : ℂ[X]` with `P.natDegree ≤ 2 * L` such that `P.eval (e^{iθ}) = e^{i L θ} * A(θ)`. -/
def IsTrigPolyDeg (L : ℕ) (A : ℝ → ℝ) : Prop :=
  ∃ P : Polynomial ℂ, P.natDegree ≤ 2 * L ∧
    ∀ θ : ℝ, P.eval (Complex.exp (θ * Complex.I)) =
      Complex.exp ((L : ℂ) * (θ * Complex.I)) * (A θ : ℂ)

/-- Any trigonometric polynomial of degree `≤ L` that is not identically zero has at most `2 * L`
zeros in `[0, 2π)`. -/
theorem trigPoly_zeros_card_le {L : ℕ} {A : ℝ → ℝ} (hA : IsTrigPolyDeg L A)
    (hne : ∃ θ₀ : ℝ, A θ₀ ≠ 0) :
    ∃ Z : Finset ℝ, Z.card ≤ 2 * L ∧
      ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), A θ = 0 → θ ∈ Z := by
  classical
  rcases hA with ⟨P, hdeg, hP⟩
  have hPne : P ≠ 0 := by
    intro h0
    rcases hne with ⟨θ₀, hθ₀⟩
    have := hP θ₀
    rw [h0, Polynomial.eval_zero] at this
    have hexp : Complex.exp ((L : ℂ) * (θ₀ * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
    have hA0 : (A θ₀ : ℂ) = 0 := (mul_eq_zero.mp this.symm).resolve_left hexp
    exact hθ₀ (Complex.ofReal_eq_zero.mp hA0)
  -- The map `θ ↦ exp(θ * I)` is injective on `[0, 2π)`
  have hinj : Set.InjOn (fun θ : ℝ => Complex.exp (θ * Complex.I)) (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
    intro θ₁ h₁ θ₂ h₂ heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨n, hn⟩
    have hre : θ₁ = θ₂ + n * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, zero_add, add_zero, Complex.add_im, Complex.intCast_re,
        Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re] at him
      linarith
    have hn0 : n = 0 := by
      by_contra h
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
      have h2 : |θ₁ - θ₂| < 2 * Real.pi := by
        rw [abs_lt]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
      have h3 : |θ₁ - θ₂| = |(n : ℝ)| * (2 * Real.pi) := by
        rw [show θ₁ - θ₂ = (n : ℝ) * (2 * Real.pi) by linarith, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    subst hn0; simp [hre]
  -- Every zero `θ ∈ [0, 2π)` maps to a root of `P`
  let R : Finset ℂ := P.roots.toFinset
  have hRcard : R.card ≤ 2 * L :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)
  -- Pull back each root in `R` to its unique preimage in `[0, 2π)` (if any)
  let Z : Finset ℝ := R.biUnion fun z =>
    if h : ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), Complex.exp (θ * Complex.I) = z then
      {Classical.choose h}
    else ∅
  refine ⟨Z, ?_, ?_⟩
  · calc Z.card ≤ ∑ z ∈ R, (if h : ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), Complex.exp (θ * Complex.I) = z then
          ({Classical.choose h} : Finset ℝ).card else (∅ : Finset ℝ).card) := by
          refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun z _ => ?_)
          split_ifs <;> simp
      _ ≤ ∑ _z ∈ R, 1 := Finset.sum_le_sum fun z _ => by split_ifs <;> simp
      _ = R.card := by simp
      _ ≤ 2 * L := hRcard
  · intro θ hθ hA0
    have hroot : Complex.exp (θ * Complex.I) ∈ R := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def, hP θ, hA0]
      simp
    rw [Finset.mem_biUnion]
    refine ⟨Complex.exp (θ * Complex.I), hroot, ?_⟩
    have hex : ∃ θ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        Complex.exp (θ' * Complex.I) = Complex.exp (θ * Complex.I) := ⟨θ, hθ, rfl⟩
    rw [dite_eq_left hex, Finset.mem_singleton]
    have hch := Classical.choose_spec hex
    exact hinj hθ hch.1 hch.2.symm

/-- Integration by parts bound on a single active monotone arc `[a, b]`:
if `h` is `C^1` with `|h| ≤ 1`, and `R` is `C^1` on `[a, b]` with `|R| ≤ B` and `R'` of constant sign,
then `|∫_a^b h'(θ) R(θ) dθ| ≤ 4 B`. -/
theorem arc_ibp_bound {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    {h R : ℝ → ℝ}
    (hh_diff : ∀ θ ∈ Set.uIcc a b, HasDerivAt h (deriv h θ) θ)
    (hR_diff : ∀ θ ∈ Set.uIcc a b, HasDerivAt R (deriv R θ) θ)
    (hh_int : IntervalIntegrable (deriv h) volume a b)
    (hR_int : IntervalIntegrable (deriv R) volume a b)
    (hh_bdd : ∀ θ ∈ Set.Icc a b, |h θ| ≤ 1)
    (hR_bdd : ∀ θ ∈ Set.Icc a b, |R θ| ≤ B)
    (hR_mono : (∀ θ ∈ Set.Icc a b, 0 ≤ deriv R θ) ∨ (∀ θ ∈ Set.Icc a b, deriv R θ ≤ 0)) :
    |∫ θ in a..b, deriv h θ * R θ| ≤ 4 * B := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := h) (v := R) (u' := deriv h) (v' := deriv R) hh_diff hR_diff hh_int hR_int
  -- `∫ h * R' = h(b) R(b) - h(a) R(a) - ∫ h' * R`, so `∫ h' * R = h(b) R(b) - h(a) R(a) - ∫ h * R'`
  have heq : ∫ θ in a..b, deriv h θ * R θ =
      (h b * R b - h a * R a) - ∫ θ in a..b, h θ * deriv R θ := by
    linarith
  rw [heq]
  have h1 : |h b * R b - h a * R a| ≤ 2 * B := by
    have hb : |h b * R b| ≤ B := by
      rw [abs_mul]
      calc |h b| * |R b| ≤ 1 * B :=
            mul_le_mul (hh_bdd b ⟨hab, le_rfl⟩) (hR_bdd b ⟨hab, le_rfl⟩) (abs_nonneg _) (by norm_num)
        _ = B := one_mul B
    have ha : |h a * R a| ≤ B := by
      rw [abs_mul]
      calc |h a| * |R a| ≤ 1 * B :=
            mul_le_mul (hh_bdd a ⟨le_rfl, hab⟩) (hR_bdd a ⟨le_rfl, hab⟩) (abs_nonneg _) (by norm_num)
        _ = B := one_mul B
    calc |h b * R b - h a * R a| ≤ |h b * R b| + |h a * R a| := abs_sub _ _
      _ ≤ B + B := add_le_add hb ha
      _ = 2 * B := by ring
  have h2 : |∫ θ in a..b, h θ * deriv R θ| ≤ 2 * B := by
    have hftc : ∫ θ in a..b, deriv R θ = R b - R a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hR_diff hR_int
    have hcont_h : ContinuousOn h (Set.uIcc a b) := fun θ hθ =>
      (hh_diff θ hθ).continuousAt.continuousWithinAt
    have hint_prod : IntervalIntegrable (fun θ => h θ * deriv R θ) volume a b :=
      hR_int.continuousOn_mul hcont_h
    rcases hR_mono with hpos | hneg
    · have hle : ∀ θ ∈ Set.Icc a b, |h θ * deriv R θ| ≤ deriv R θ := fun θ hθ => by
        rw [abs_mul, abs_of_nonneg (hpos θ hθ)]
        calc |h θ| * deriv R θ ≤ 1 * deriv R θ :=
              mul_le_mul_of_nonneg_right (hh_bdd θ hθ) (hpos θ hθ)
          _ = deriv R θ := one_mul _
      have habs_int : |∫ θ in a..b, h θ * deriv R θ| ≤ ∫ θ in a..b, deriv R θ := by
        calc |∫ θ in a..b, h θ * deriv R θ|
            ≤ ∫ θ in a..b, |h θ * deriv R θ| :=
              intervalIntegral.abs_integral_le_integral_abs hab
          _ ≤ ∫ θ in a..b, deriv R θ :=
              intervalIntegral.integral_mono_on hab hint_prod.abs hR_int hle
      rw [hftc] at habs_int
      calc |∫ θ in a..b, h θ * deriv R θ| ≤ R b - R a := habs_int
        _ ≤ |R b - R a| := le_abs_self _
        _ ≤ |R b| + |R a| := abs_sub _ _
        _ ≤ B + B := add_le_add (hR_bdd b ⟨hab, le_rfl⟩) (hR_bdd a ⟨le_rfl, hab⟩)
        _ = 2 * B := by ring
    · have hle : ∀ θ ∈ Set.Icc a b, |h θ * deriv R θ| ≤ -deriv R θ := fun θ hθ => by
        rw [abs_mul, abs_of_nonpos (hneg θ hθ)]
        calc |h θ| * (-deriv R θ) ≤ 1 * (-deriv R θ) :=
              mul_le_mul_of_nonneg_right (hh_bdd θ hθ) (neg_nonneg.mpr (hneg θ hθ))
          _ = -deriv R θ := one_mul _
      have habs_int : |∫ θ in a..b, h θ * deriv R θ| ≤ ∫ θ in a..b, -deriv R θ := by
        calc |∫ θ in a..b, h θ * deriv R θ|
            ≤ ∫ θ in a..b, |h θ * deriv R θ| :=
              intervalIntegral.abs_integral_le_integral_abs hab
          _ ≤ ∫ θ in a..b, -deriv R θ :=
              intervalIntegral.integral_mono_on hab hint_prod.abs hR_int.neg hle
      rw [intervalIntegral.integral_neg, hftc] at habs_int
      calc |∫ θ in a..b, h θ * deriv R θ| ≤ -(R b - R a) := habs_int
        _ = R a - R b := by ring
        _ ≤ |R a - R b| := le_abs_self _
        _ ≤ |R a| + |R b| := abs_sub _ _
        _ ≤ B + B := add_le_add (hR_bdd a ⟨le_rfl, hab⟩) (hR_bdd b ⟨hab, le_rfl⟩)
        _ = 2 * B := by ring
  calc |(h b * R b - h a * R a) - ∫ θ in a..b, h θ * deriv R θ|
      ≤ |h b * R b - h a * R a| + |∫ θ in a..b, h θ * deriv R θ| := abs_sub _ _
    _ ≤ 2 * B + 2 * B := add_le_add h1 h2
    _ = 4 * B := by ring

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
