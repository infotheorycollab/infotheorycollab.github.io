import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.OriginCriterion
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Theorem 2 (Parts 1 & 2): Boundary Mass Dominance and Binary Threshold Transversality (`thm:structure`)

Formalizes Parts 1 and 2 of Theorem 2 in `main.tex`:
1. `boundary_mass_dominance`: For any canonical `P` with `K ≥ 3` and `i_P(x_K) = i_P(x_{K-1})`,
   `m_K > m_{K-1}` strictly; with corollaries `ternary_stationary_weight_lt_third` (`w < 1/3`)
   and `fourLevel_stationary_weight_lt_half` (`α < 1/2`).
2. `binary_threshold_transversality`: `g(t) = i_{B_{√t}}(0) - i_{B_{√t}}(√t)` is strictly convex
   on `(0, ∞)` and has a unique positive root `t₂⋆ > 0` with `g'(t₂⋆) > 0`; `B_A` satisfies global
   KKT optimality iff `A ≤ √t₂⋆`.

(Part 3 — four-level profile reduction — is in `FourLevelProfile.lean`.)
-/

open scoped BigOperators Real
open MeasureTheory Filter

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

/-! ### Shared elementary helpers -/

lemma log_stdGauss (u : ℝ) :
    Real.log (stdGauss u) = -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - u ^ 2 / 2 := by
  unfold stdGauss
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  rw [Real.log_mul hsqrt (Real.exp_ne_zero _), Real.log_inv, Real.log_sqrt h2pi.le, Real.log_exp]
  ring

lemma log_outPdf (P : DiscreteLaw) (y : ℝ) :
    Real.log (P.outPdf y) = -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - y ^ 2 / 2 + Real.log (P.MFun y) := by
  unfold DiscreteLaw.outPdf
  rw [Real.log_mul (stdGauss_pos y).ne' (P.MFun_pos y).ne', log_stdGauss]

lemma integrable_add_fun {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x => f x + g x) volume := hf.add hg

lemma integrable_stdGauss_sub_mul_log_outPdf (P : DiscreteLaw) (x : ℝ) :
    Integrable (fun y : ℝ => stdGauss (y - x) * Real.log (P.outPdf y)) volume := by
  have hrew : (fun y : ℝ => stdGauss (y - x) * Real.log (P.outPdf y)) =
      fun y => stdGauss (y - x) * (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - y ^ 2 / 2) +
        stdGauss (y - x) * Real.log (P.MFun y) := by
    ext y; rw [log_outPdf]; ring
  rw [hrew]
  refine Integrable.add ?_ (P.integrable_stdGauss_sub_mul_log_MFun x)
  have hpoly : Integrable (fun z : ℝ =>
      (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - x ^ 2 / 2) * stdGauss z -
        x * (z * stdGauss z) - (1 / 2 : ℝ) * (z ^ 2 * stdGauss z)) volume :=
    ((integrable_stdGauss.const_mul _).sub (integrable_mul_stdGauss.const_mul _)).sub
      (integrable_sq_mul_stdGauss.const_mul _)
  refine (hpoly.comp_sub_right x).congr (ae_of_all _ fun y => ?_)
  change (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - x ^ 2 / 2) * stdGauss (y - x) -
    x * ((y - x) * stdGauss (y - x)) - (1 / 2 : ℝ) * ((y - x) ^ 2 * stdGauss (y - x)) =
    stdGauss (y - x) * (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - y ^ 2 / 2)
  ring

lemma infoDensity_eq_neg_entropy_sub (P : DiscreteLaw) (x : ℝ) :
    P.infoDensity x = -(1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) -
      ∫ y : ℝ, stdGauss (y - x) * Real.log (P.outPdf y) := by
  rw [P.infoDensity_eq_kl x]
  have hlog_g : ∀ y : ℝ, stdGauss (y - x) * Real.log (stdGauss (y - x) / P.outPdf y) =
      stdGauss (y - x) * Real.log (stdGauss (y - x)) -
        stdGauss (y - x) * Real.log (P.outPdf y) := fun y => by
    rw [Real.log_div (stdGauss_pos _).ne' (P.outPdf_pos y).ne', mul_sub]
  simp_rw [hlog_g]
  have hint1 : Integrable (fun y : ℝ => stdGauss (y - x) * Real.log (stdGauss (y - x))) volume := by
    have h0 : Integrable (fun z : ℝ =>
        (-(1 / 2 : ℝ) * Real.log (2 * Real.pi)) * stdGauss z -
          (1 / 2 : ℝ) * (z ^ 2 * stdGauss z)) volume :=
      (integrable_stdGauss.const_mul _).sub (integrable_sq_mul_stdGauss.const_mul _)
    refine (h0.comp_sub_right x).congr (ae_of_all _ fun y => ?_)
    dsimp only [Function.comp_apply]; rw [log_stdGauss]; ring
  rw [integral_sub hint1 (integrable_stdGauss_sub_mul_log_outPdf P x)]
  have hval1 : ∫ y : ℝ, stdGauss (y - x) * Real.log (stdGauss (y - x)) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) := by
    rw [integral_sub_right_eq_self (μ := volume) (fun z : ℝ => stdGauss z * Real.log (stdGauss z)) x]
    have hrew : (fun z : ℝ => stdGauss z * Real.log (stdGauss z)) =
        fun z => (-(1 / 2 : ℝ) * Real.log (2 * Real.pi)) * stdGauss z -
          (1 / 2 : ℝ) * (z ^ 2 * stdGauss z) := by
      ext z; rw [log_stdGauss]; ring
    rw [hrew, integral_sub (integrable_stdGauss.const_mul _) (integrable_sq_mul_stdGauss.const_mul _),
      integral_const_mul, integral_const_mul, integral_stdGauss, integral_sq_mul_stdGauss,
      Real.log_mul (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
    ring
  rw [hval1]

lemma continuous_tanh' : Continuous Real.tanh := by
  have heq : Real.tanh = fun u => Real.sinh u / Real.cosh u := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun u => (Real.cosh_pos u).ne')

lemma hasDerivAt_tanh' (u : ℝ) : HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := by
  have heq : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  convert h using 1
  have hsq : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hcne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  field_simp [hcne]
  linarith

/-! ### Part 1: Strict boundary-atom mass dominance -/

lemma stdGauss_lt_of_abs_gt {u v : ℝ} (h : |v| < |u|) : stdGauss u < stdGauss v := by
  unfold stdGauss
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  have hsq : v ^ 2 < u ^ 2 := by
    rw [← sq_abs u, ← sq_abs v]
    exact sq_lt_sq' (by linarith [abs_nonneg v]) h
  linarith

lemma infoDensity_sub_eq_integral (P : DiscreteLaw) (x₁ x₂ : ℝ) :
    P.infoDensity x₂ - P.infoDensity x₁ =
      ∫ y : ℝ, (stdGauss (y - x₁) - stdGauss (y - x₂)) * Real.log (P.outPdf y) := by
  rw [infoDensity_eq_neg_entropy_sub P x₂, infoDensity_eq_neg_entropy_sub P x₁]
  have hsub : (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) -
      ∫ y : ℝ, stdGauss (y - x₂) * Real.log (P.outPdf y)) -
      (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1) -
      ∫ y : ℝ, stdGauss (y - x₁) * Real.log (P.outPdf y)) =
      (∫ y : ℝ, stdGauss (y - x₁) * Real.log (P.outPdf y)) -
      (∫ y : ℝ, stdGauss (y - x₂) * Real.log (P.outPdf y)) := by ring
  rw [hsub, ← integral_sub (integrable_stdGauss_sub_mul_log_outPdf P x₁)
    (integrable_stdGauss_sub_mul_log_outPdf P x₂)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  ring

/-- Theorem 2(1): Strict boundary-atom mass dominance (`m_K > m_{K-1}`). -/
theorem boundary_mass_dominance {P : DiscreteLaw} (hcan : P.Canonical) (hn : 3 ≤ P.n)
    (heq : P.infoDensity (P.x ⟨P.n - 1, by omega⟩) = P.infoDensity (P.x ⟨P.n - 2, by omega⟩)) :
    P.w ⟨P.n - 2, by omega⟩ < P.w ⟨P.n - 1, by omega⟩ := by
  by_contra hle; push Not at hle
  let iK : Fin P.n := ⟨P.n - 1, by omega⟩
  let iK1 : Fin P.n := ⟨P.n - 2, by omega⟩
  let c : ℝ := (P.x iK1 + P.x iK) / 2
  let δ : ℝ := (P.x iK - P.x iK1) / 2
  have hδ : 0 < δ := by
    have : P.x iK1 < P.x iK := hcan.1 (show iK1 < iK by simp [iK1, iK, Fin.lt_def]; omega)
    dsimp only [δ]; linarith
  have hxK : P.x iK = c + δ := by dsimp only [c, δ]; ring
  have hxK1 : P.x iK1 = c - δ := by dsimp only [c, δ]; ring
  have hp_lt : ∀ t > 0, P.outPdf (c + t) < P.outPdf (c - t) := by
    intro t ht
    rw [P.outPdf_eq_sum, P.outPdf_eq_sum]
    have hpair_le : P.w iK * stdGauss (c + t - P.x iK) + P.w iK1 * stdGauss (c + t - P.x iK1) ≤
        P.w iK * stdGauss (c - t - P.x iK) + P.w iK1 * stdGauss (c - t - P.x iK1) := by
      have h1 : c + t - P.x iK = t - δ := by rw [hxK]; ring
      have h2 : c + t - P.x iK1 = t + δ := by rw [hxK1]; ring
      have h3 : c - t - P.x iK = -(t + δ) := by rw [hxK]; ring
      have h4 : c - t - P.x iK1 = -(t - δ) := by rw [hxK1]; ring
      rw [h1, h2, h3, h4, stdGauss_even, stdGauss_even]
      have hφ : stdGauss (t + δ) < stdGauss (t - δ) := by
        refine stdGauss_lt_of_abs_gt ?_
        rw [abs_of_pos (show 0 < t + δ by linarith)]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      nlinarith
    have hrest_lt : ∀ j : Fin P.n, j ≠ iK → j ≠ iK1 →
        P.w j * stdGauss (c + t - P.x j) < P.w j * stdGauss (c - t - P.x j) := by
      intro j hj1 hj2
      have hj_lt : j < iK1 := by
        have hne1 : j.1 ≠ P.n - 1 := fun h => hj1 (Fin.ext h)
        have hne2 : j.1 ≠ P.n - 2 := fun h => hj2 (Fin.ext h)
        simp only [Fin.lt_def, iK1]; omega
      have hxj : P.x j < P.x iK1 := hcan.1 hj_lt
      have hcx : δ < c - P.x j := by linarith [hxK1]
      refine mul_lt_mul_of_pos_left (stdGauss_lt_of_abs_gt ?_) (hcan.2 j)
      rw [abs_of_pos (show 0 < c + t - P.x j by linarith)]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    let pair : Finset (Fin P.n) := {iK, iK1}
    have hne_pair : iK ≠ iK1 := by intro h; have := congrArg Fin.val h; dsimp [iK, iK1] at this; omega
    have h0_not : (⟨0, by omega⟩ : Fin P.n) ∉ pair := by
      simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> (intro h; have := congrArg Fin.val h; dsimp [iK, iK1] at this; omega)
    rw [← Finset.sum_sdiff (Finset.subset_univ pair), ← Finset.sum_sdiff (Finset.subset_univ pair)]
    have hpair_sum : ∀ y : ℝ, ∑ i ∈ pair, P.w i * stdGauss (y - P.x i) =
        P.w iK * stdGauss (y - P.x iK) + P.w iK1 * stdGauss (y - P.x iK1) :=
      fun y => Finset.sum_pair hne_pair
    rw [hpair_sum, hpair_sum]
    have hsdiff_lt : ∑ i ∈ Finset.univ \ pair, P.w i * stdGauss (c + t - P.x i) <
        ∑ i ∈ Finset.univ \ pair, P.w i * stdGauss (c - t - P.x i) := by
      refine Finset.sum_lt_sum (fun j hj => ?_) ⟨⟨0, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0_not⟩, ?_⟩
      · have hnot := (Finset.mem_sdiff.mp hj).2
        simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact (hrest_lt j hnot.1 hnot.2).le
      · simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at h0_not
        exact hrest_lt ⟨0, by omega⟩ h0_not.1 h0_not.2
    linarith
  have hpos : 0 < P.infoDensity (P.x iK) - P.infoDensity (P.x iK1) := by
    rw [infoDensity_sub_eq_integral P (P.x iK1) (P.x iK)]
    have hshift : ∫ y : ℝ, (stdGauss (y - P.x iK1) - stdGauss (y - P.x iK)) * Real.log (P.outPdf y) =
        ∫ t : ℝ, (stdGauss (t + δ) - stdGauss (t - δ)) * Real.log (P.outPdf (c + t)) := by
      rw [← integral_add_left_eq_self (μ := volume)
        (fun y : ℝ => (stdGauss (y - P.x iK1) - stdGauss (y - P.x iK)) * Real.log (P.outPdf y)) c]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [show c + t - P.x iK1 = t + δ by rw [hxK1]; ring,
        show c + t - P.x iK = t - δ by rw [hxK]; ring]
    rw [hshift]
    let F : ℝ → ℝ := fun t => (stdGauss (t + δ) - stdGauss (t - δ)) * Real.log (P.outPdf (c + t))
    have hF_int : Integrable F volume := by
      have hint_one : ∀ a : ℝ, Integrable (fun t : ℝ => stdGauss (t - a) * Real.log (P.outPdf (c + t))) volume := by
        intro a
        have hrew : (fun t : ℝ => stdGauss (t - a) * Real.log (P.outPdf (c + t))) =
            fun t => (fun y => stdGauss (y - (c + a)) * Real.log (P.outPdf y)) (c + t) := by
          ext t; congr 2; ring
        rw [hrew]
        exact (integrable_stdGauss_sub_mul_log_outPdf P (c + a)).comp_add_left c
      have hsub_eq : F = fun t => stdGauss (t - (-δ)) * Real.log (P.outPdf (c + t)) -
          stdGauss (t - δ) * Real.log (P.outPdf (c + t)) := by
        ext t; dsimp [F]; rw [sub_neg_eq_add]; ring
      rw [hsub_eq]
      exact (hint_one (-δ)).sub (hint_one δ)
    have hfold : ∫ t : ℝ, F t = (1 / 2 : ℝ) * ∫ t : ℝ, (F t + F (-t)) := by
      have hneg := integral_neg_eq_self F volume
      rw [integral_add hF_int (hF_int.comp_neg), hneg]
      ring
    rw [hfold]
    refine mul_pos (by norm_num) ?_
    have hsym_pos : ∀ t : ℝ, 0 ≤ F t + F (-t) := by
      intro t
      have hrew : F t + F (-t) =
          (stdGauss (t + δ) - stdGauss (t - δ)) *
            (Real.log (P.outPdf (c + t)) - Real.log (P.outPdf (c - t))) := by
        dsimp only [F]
        have h1 : stdGauss (-t + δ) = stdGauss (t - δ) := by rw [← stdGauss_even]; congr 1; ring
        have h2 : stdGauss (-t - δ) = stdGauss (t + δ) := by rw [← stdGauss_even]; congr 1; ring
        rw [h1, h2, ← sub_eq_add_neg]; ring
      rw [hrew]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have hφ : stdGauss (t - δ) < stdGauss (t + δ) := by
          refine stdGauss_lt_of_abs_gt ?_
          rw [abs_of_neg (show t - δ < 0 by linarith)]
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hlog : Real.log (P.outPdf (c - t)) < Real.log (P.outPdf (c + t)) := by
          have := hp_lt (-t) (by linarith)
          have h1 : c + -t = c - t := by ring
          have h2 : c - -t = c + t := by ring
          rw [h1, h2] at this
          exact Real.log_lt_log (P.outPdf_pos _) this
        exact mul_nonneg (sub_nonneg.mpr hφ.le) (sub_nonneg.mpr hlog.le)
      · simp
      · have hφ : stdGauss (t + δ) < stdGauss (t - δ) := by
          refine stdGauss_lt_of_abs_gt ?_
          rw [abs_of_pos (show 0 < t + δ by linarith)]
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hlog : Real.log (P.outPdf (c + t)) < Real.log (P.outPdf (c - t)) :=
          Real.log_lt_log (P.outPdf_pos _) (hp_lt t ht)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hφ.le) (sub_nonpos.mpr hlog.le)
    have hcont : Continuous (fun t => F t + F (-t)) := by
      have hFc : Continuous F := by
        dsimp only [F]
        refine ((continuous_stdGauss.comp (continuous_id.add continuous_const)).sub
          (continuous_stdGauss.comp (continuous_id.sub continuous_const))).mul ?_
        exact ((continuous_stdGauss.mul P.continuous_MFun).comp
          (continuous_const.add continuous_id)).log (fun t => (P.outPdf_pos _).ne')
      exact hFc.add (hFc.comp continuous_neg)
    have hne : F 1 + F (-1) ≠ 0 := by
      have hrew : F 1 + F (-1) =
          (stdGauss (1 + δ) - stdGauss (1 - δ)) *
            (Real.log (P.outPdf (c + 1)) - Real.log (P.outPdf (c - 1))) := by
        dsimp only [F]
        have h1 : stdGauss (-1 + δ) = stdGauss (1 - δ) := by rw [← stdGauss_even]; congr 1; ring
        have h2 : stdGauss (-1 - δ) = stdGauss (1 + δ) := by rw [← stdGauss_even]; congr 1; ring
        rw [h1, h2, ← sub_eq_add_neg]; ring
      rw [hrew]
      have hφ : stdGauss (1 + δ) < stdGauss (1 - δ) := by
        refine stdGauss_lt_of_abs_gt ?_
        rw [abs_of_pos (show 0 < 1 + δ by linarith)]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hlog : Real.log (P.outPdf (c + 1)) < Real.log (P.outPdf (c - 1)) :=
        Real.log_lt_log (P.outPdf_pos _) (hp_lt 1 one_pos)
      exact (mul_pos_of_neg_of_neg (sub_neg.mpr hφ) (sub_neg.mpr hlog)).ne'
    exact integral_pos_of_integrable_nonneg_ne_zero hcont (hF_int.add hF_int.comp_neg) hsym_pos hne
  linarith

/-- Corollary of Theorem 2(1) for ternary inputs: `i_{P_w}(A) = i_{P_w}(0) → w < 1/3`. -/
theorem ternary_stationary_weight_lt_third {A w : ℝ} (hA : 0 < A) (hw0 : 0 < w) (hw1 : w < 1)
    (heq : (DiscreteLaw.ternaryLaw A w hw0.le hw1.le).infoDensity A =
      (DiscreteLaw.ternaryLaw A w hw0.le hw1.le).infoDensity 0) : w < 1 / 3 := by
  let P := DiscreteLaw.ternaryLaw A w hw0.le hw1.le
  have hcan : P.Canonical := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [P, DiscreteLaw.ternaryLaw] <;> linarith
    · intro i
      fin_cases i <;> dsimp [P, DiscreteLaw.ternaryLaw] <;> linarith
  have hdom := boundary_mass_dominance hcan (by simp [P, DiscreteLaw.ternaryLaw]) (by
    simpa [P, DiscreteLaw.ternaryLaw] using heq)
  have h1 : P.w ⟨P.n - 2, by simp [P, DiscreteLaw.ternaryLaw]⟩ = w := rfl
  have h2 : P.w ⟨P.n - 1, by simp [P, DiscreteLaw.ternaryLaw]⟩ = (1 - w) / 2 := rfl
  rw [h1, h2] at hdom
  linarith

/-- Corollary of Theorem 2(1) for four-level inputs: `i_{P_{a,α}}(A) = i_{P_{a,α}}(a) → α < 1/2`. -/
theorem fourLevel_stationary_weight_lt_half {A a α : ℝ} (ha0 : 0 < a) (haA : a < A)
    (hα0 : 0 < α) (hα1 : α < 1)
    (heq : (DiscreteLaw.fourLevelLaw A a α hα0.le hα1.le).infoDensity A =
      (DiscreteLaw.fourLevelLaw A a α hα0.le hα1.le).infoDensity a) : α < 1 / 2 := by
  let P := DiscreteLaw.fourLevelLaw A a α hα0.le hα1.le
  have hcan : P.Canonical := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [P, DiscreteLaw.fourLevelLaw] <;> linarith
    · intro i
      fin_cases i <;> dsimp [P, DiscreteLaw.fourLevelLaw] <;> linarith
  have hdom := boundary_mass_dominance hcan (by simp [P, DiscreteLaw.fourLevelLaw]) (by
    simpa [P, DiscreteLaw.fourLevelLaw] using heq)
  have h1 : P.w ⟨P.n - 2, by simp [P, DiscreteLaw.fourLevelLaw]⟩ = α / 2 := rfl
  have h2 : P.w ⟨P.n - 1, by simp [P, DiscreteLaw.fourLevelLaw]⟩ = (1 - α) / 2 := rfl
  rw [h1, h2] at hdom
  linarith

/-! ### Part 2: Binary threshold transversality -/

/-- The binary origin KKT gap `g(t) = i_{B_{√t}}(0) - i_{B_{√t}}(√t)` for `t ≥ 0`. -/
noncomputable def binaryOriginGap (t : ℝ) : ℝ :=
  (DiscreteLaw.binaryLaw (Real.sqrt t)).shiftedKKT (Real.sqrt t) 0

/-- Binary MMSE `M(t) = exp(-t/2) * E[sech(√t Z)]`. -/
noncomputable def binaryMMSE (t : ℝ) : ℝ :=
  Real.exp (-t / 2) * ∫ y : ℝ, stdGauss y * (Real.cosh (Real.sqrt t * y))⁻¹

lemma MFun_binaryLaw (r y : ℝ) :
    (DiscreteLaw.binaryLaw r).MFun y = Real.exp (-(r ^ 2) / 2) * Real.cosh (r * y) := by
  unfold DiscreteLaw.MFun DiscreteLaw.binaryLaw
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Real.cosh_eq]
  have h1 : Real.exp ((-r) * y - (-r) ^ 2 / 2) = Real.exp (-(r ^ 2) / 2) * Real.exp (-(r * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (r * y - r ^ 2 / 2) = Real.exp (-(r ^ 2) / 2) * Real.exp (r * y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]; ring

lemma binaryOriginGap_eq {t : ℝ} (ht : 0 ≤ t) :
    binaryOriginGap t = -t / 2 +
      (∫ z : ℝ, stdGauss z * Real.log (Real.cosh (t + Real.sqrt t * z))) -
      (∫ z : ℝ, stdGauss z * Real.log (Real.cosh (Real.sqrt t * z))) := by
  unfold binaryOriginGap DiscreteLaw.shiftedKKT DiscreteLaw.infoDensity
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have hlog : ∀ u : ℝ, Real.log ((DiscreteLaw.binaryLaw (Real.sqrt t)).MFun u) =
      -t / 2 + Real.log (Real.cosh (Real.sqrt t * u)) := fun u => by
    rw [MFun_binaryLaw, hsq, Real.log_mul (Real.exp_ne_zero _) (Real.cosh_pos _).ne', Real.log_exp]
  have hint_c : ∀ x : ℝ, Integrable (fun z : ℝ => stdGauss z * Real.log (Real.cosh (Real.sqrt t * (x + z)))) volume := by
    intro x
    have h1 := (DiscreteLaw.binaryLaw (Real.sqrt t)).integrable_stdGauss_mul_log_MFun x
    have h2 : Integrable (fun z : ℝ => (-t / 2) * stdGauss z) volume := integrable_stdGauss.const_mul _
    refine (h1.sub h2).congr (ae_of_all _ fun z => ?_)
    change stdGauss z * Real.log ((DiscreteLaw.binaryLaw (Real.sqrt t)).MFun (x + z)) - (-t / 2) * stdGauss z = _
    rw [hlog]; ring
  have h1 : ∫ z : ℝ, stdGauss z * Real.log ((DiscreteLaw.binaryLaw (Real.sqrt t)).MFun (0 + z)) =
      -t / 2 + ∫ z : ℝ, stdGauss z * Real.log (Real.cosh (Real.sqrt t * z)) := by
    have hrew : (fun z : ℝ => stdGauss z * Real.log ((DiscreteLaw.binaryLaw (Real.sqrt t)).MFun (0 + z))) =
        fun z => (-t / 2) * stdGauss z + stdGauss z * Real.log (Real.cosh (Real.sqrt t * z)) := by
      ext z; rw [zero_add, hlog]; ring
    rw [hrew, integral_add (integrable_stdGauss.const_mul _) (by simpa using hint_c 0),
      integral_const_mul, integral_stdGauss, mul_one]
  have h2 : ∫ z : ℝ, stdGauss z * Real.log ((DiscreteLaw.binaryLaw (Real.sqrt t)).MFun (Real.sqrt t + z)) =
      -t / 2 + ∫ z : ℝ, stdGauss z * Real.log (Real.cosh (t + Real.sqrt t * z)) := by
    have hrew : (fun z : ℝ => stdGauss z * Real.log ((DiscreteLaw.binaryLaw (Real.sqrt t)).MFun (Real.sqrt t + z))) =
        fun z => (-t / 2) * stdGauss z + stdGauss z * Real.log (Real.cosh (t + Real.sqrt t * z)) := by
      ext z
      rw [hlog, show Real.sqrt t * (Real.sqrt t + z) = t + Real.sqrt t * z by rw [mul_add, ← sq, hsq]]
      ring
    rw [hrew, integral_add (integrable_stdGauss.const_mul _) (by
      refine (hint_c (Real.sqrt t)).congr (ae_of_all _ fun z => ?_)
      dsimp only; rw [mul_add, ← sq, hsq]),
      integral_const_mul, integral_stdGauss, mul_one]
  rw [h1, h2, hsq]; ring

/-- Gaussian integration by parts: `∫ z φ(z) tanh(a z + b) dz = a ∫ φ(z) sech²(a z + b) dz`. -/
lemma gaussian_ibp_tanh (a b : ℝ) :
    ∫ z : ℝ, z * stdGauss z * Real.tanh (a * z + b) =
      a * ∫ z : ℝ, stdGauss z * (Real.cosh (a * z + b))⁻¹ ^ 2 := by
  let F : ℝ → ℝ := fun z => -stdGauss z * Real.tanh (a * z + b)
  let F' : ℝ → ℝ := fun z => z * stdGauss z * Real.tanh (a * z + b) -
      a * (stdGauss z * (Real.cosh (a * z + b))⁻¹ ^ 2)
  have hF_deriv : ∀ z, HasDerivAt F (F' z) z := fun z => by
    have h1 : HasDerivAt (fun u => -stdGauss u) (z * stdGauss z) z := by
      have := (hasDerivAt_stdGauss z).neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun u => Real.tanh (a * u + b)) (a * (Real.cosh (a * z + b))⁻¹ ^ 2) z := by
      have ha : HasDerivAt (fun u => a * u + b) a z := by
        simpa using ((hasDerivAt_id z).const_mul a).add_const b
      have hcomp := HasDerivAt.comp z (hasDerivAt_tanh' (a * z + b)) ha
      have hval : (Real.cosh (a * z + b))⁻¹ ^ 2 * a = a * (Real.cosh (a * z + b))⁻¹ ^ 2 := mul_comm _ _
      rw [hval] at hcomp; exact hcomp
    convert h1.mul h2 using 1
    dsimp only [F']; ring
  have htanh_le : ∀ u : ℝ, |Real.tanh u| ≤ 1 := fun u => by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u), div_le_one (Real.cosh_pos u)]
    have hsq : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    have hle : |Real.sinh u| ^ 2 ≤ Real.cosh u ^ 2 := by rw [sq_abs]; linarith
    have := sq_le_sq.mp hle
    rwa [abs_abs, abs_of_pos (Real.cosh_pos u)] at this
  have hsech_le : ∀ u : ℝ, (Real.cosh u)⁻¹ ^ 2 ≤ 1 := fun u => by
    have h1 : (Real.cosh u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)
    nlinarith [inv_pos.mpr (Real.cosh_pos u)]
  have hint1 : Integrable (fun z : ℝ => z * stdGauss z * Real.tanh (a * z + b)) volume := by
    refine (integrable_abs_pow_mul_stdGauss 1).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((continuous_id.mul continuous_stdGauss).mul
        (continuous_tanh'.comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
      calc |z| * stdGauss z * |Real.tanh (a * z + b)|
          ≤ |z| * stdGauss z * 1 := mul_le_mul_of_nonneg_left (htanh_le _)
            (mul_nonneg (abs_nonneg z) (stdGauss_nonneg z))
        _ = |z| * stdGauss z := mul_one _
  have hint2 : Integrable (fun z : ℝ => stdGauss z * (Real.cosh (a * z + b))⁻¹ ^ 2) volume := by
    refine integrable_stdGauss.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (continuous_stdGauss.mul
        ((Real.continuous_cosh.comp (by fun_prop)).inv₀ (fun _ => (Real.cosh_pos _).ne') |>.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z) (sq_nonneg _))]
      calc stdGauss z * (Real.cosh (a * z + b))⁻¹ ^ 2
          ≤ stdGauss z * 1 := mul_le_mul_of_nonneg_left (hsech_le _) (stdGauss_nonneg z)
        _ = stdGauss z := mul_one _
  have hF_top : Tendsto F atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun z => stdGauss z) (fun z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (stdGauss_pos z)]
      calc stdGauss z * |Real.tanh (a * z + b)| ≤ stdGauss z * 1 :=
            mul_le_mul_of_nonneg_left (htanh_le _) (stdGauss_nonneg z)
        _ = stdGauss z := mul_one _
    · unfold stdGauss
      have h1 : Tendsto (fun z : ℝ => -(z ^ 2) / 2) atTop atBot := by
        have hsq : Tendsto (fun z : ℝ => z ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        have hneg : Tendsto (fun z : ℝ => -(z ^ 2)) atTop atBot := tendsto_neg_atTop_atBot.comp hsq
        exact Tendsto.atBot_div_const (by norm_num) hneg
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hF_bot : Tendsto F atBot (nhds 0) := by
    refine squeeze_zero_norm (a := fun z => stdGauss z) (fun z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (stdGauss_pos z)]
      calc stdGauss z * |Real.tanh (a * z + b)| ≤ stdGauss z * 1 :=
            mul_le_mul_of_nonneg_left (htanh_le _) (stdGauss_nonneg z)
        _ = stdGauss z := mul_one _
    · have h1 : Tendsto (fun z : ℝ => stdGauss (-z)) atBot (nhds 0) := by
        have htop : Tendsto (fun z : ℝ => stdGauss z) atTop (nhds 0) := by
          unfold stdGauss
          have hsq : Tendsto (fun z : ℝ => z ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
          have hneg : Tendsto (fun z : ℝ => -(z ^ 2)) atTop atBot := tendsto_neg_atTop_atBot.comp hsq
          have hdiv : Tendsto (fun z : ℝ => -(z ^ 2) / 2) atTop atBot :=
            Tendsto.atBot_div_const (by norm_num) hneg
          simpa using (Real.tendsto_exp_atBot.comp hdiv).const_mul (Real.sqrt (2 * Real.pi))⁻¹
        exact htop.comp tendsto_neg_atBot_atTop
      simpa [stdGauss_even] using h1
  have hzero := integral_of_hasDerivAt_of_tendsto hF_deriv (hint1.sub (hint2.const_mul a)) hF_bot hF_top
  rw [sub_self] at hzero
  change ∫ z : ℝ, (z * stdGauss z * Real.tanh (a * z + b) -
    a * (stdGauss z * (Real.cosh (a * z + b))⁻¹ ^ 2)) = 0 at hzero
  rw [integral_sub hint1 (hint2.const_mul a), integral_const_mul] at hzero
  linarith

/-- Key identity connecting `E[tanh(t + √t Z)]` and `E[sech²(t + √t Z)]` to `binaryMMSE t`. -/
lemma binary_sech_tanh_identities {t : ℝ} (ht : 0 ≤ t) :
    (∫ z : ℝ, stdGauss z * (Real.cosh (t + Real.sqrt t * z))⁻¹ ^ 2 = binaryMMSE t) ∧
    (∫ z : ℝ, stdGauss z * Real.tanh (t + Real.sqrt t * z) = 1 - binaryMMSE t) := by
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have hshift_fn : ∀ g : ℝ → ℝ,
      ∫ z : ℝ, stdGauss z * g (t + Real.sqrt t * z) =
        ∫ y : ℝ, stdGauss y * Real.exp (-t / 2) * Real.exp (Real.sqrt t * y) * g (Real.sqrt t * y) := by
    intro g
    rw [← integral_sub_right_eq_self (μ := volume)
      (fun z : ℝ => stdGauss z * g (t + Real.sqrt t * z)) (Real.sqrt t)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have harg : t + Real.sqrt t * (y - Real.sqrt t) = Real.sqrt t * y := by
      rw [mul_sub, ← sq, hsq]; ring
    rw [harg]
    unfold stdGauss
    have hexp : Real.exp (-((y - Real.sqrt t) ^ 2) / 2) =
        Real.exp (-(y ^ 2) / 2) * Real.exp (-t / 2) * Real.exp (Real.sqrt t * y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; nlinarith [hsq]
    rw [hexp]; ring
  have hsech_le : ∀ u : ℝ, (Real.cosh u)⁻¹ ^ 2 ≤ 1 := fun u => by
    have h1 : (Real.cosh u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)
    nlinarith [inv_pos.mpr (Real.cosh_pos u)]
  have htanh_le : ∀ u : ℝ, |Real.tanh u| ≤ 1 := fun u => by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u), div_le_one (Real.cosh_pos u)]
    have hsq' : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    have hle : |Real.sinh u| ^ 2 ≤ Real.cosh u ^ 2 := by rw [sq_abs]; linarith
    have := sq_le_sq.mp hle
    rwa [abs_abs, abs_of_pos (Real.cosh_pos u)] at this
  constructor
  · rw [hshift_fn (fun u => (Real.cosh u)⁻¹ ^ 2)]
    let F : ℝ → ℝ := fun y => stdGauss y * Real.exp (-t / 2) *
      Real.exp (Real.sqrt t * y) * (Real.cosh (Real.sqrt t * y))⁻¹ ^ 2
    have hF_int : Integrable F volume := by
      refine ((integrable_exp_mul_stdGauss (Real.sqrt t)).const_mul (Real.exp (-t / 2))).mono'
        ?_ (ae_of_all _ fun y => ?_)
      · exact (((continuous_stdGauss.mul continuous_const).mul
          (Real.continuous_exp.comp (by fun_prop))).mul
          ((Real.continuous_cosh.comp (by fun_prop)).inv₀ (fun _ => (Real.cosh_pos _).ne') |>.pow 2)).aestronglyMeasurable
      · have hnn : 0 ≤ stdGauss y * Real.exp (-t / 2) * Real.exp (Real.sqrt t * y) :=
          mul_nonneg (mul_nonneg (stdGauss_nonneg y) (Real.exp_pos _).le) (Real.exp_pos _).le
        rw [Real.norm_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
        calc stdGauss y * Real.exp (-t / 2) * Real.exp (Real.sqrt t * y) *
              (Real.cosh (Real.sqrt t * y))⁻¹ ^ 2
            ≤ stdGauss y * Real.exp (-t / 2) * Real.exp (Real.sqrt t * y) * 1 :=
              mul_le_mul_of_nonneg_left (hsech_le _) hnn
          _ = Real.exp (-t / 2) * (Real.exp (Real.sqrt t * y) * stdGauss y) := by ring
    have hfold : ∫ y : ℝ, F y = (1 / 2 : ℝ) * ∫ y : ℝ, (F y + F (-y)) := by
      rw [integral_add hF_int hF_int.comp_neg, integral_neg_eq_self F volume]; ring
    change ∫ y : ℝ, F y = binaryMMSE t
    rw [hfold]
    have hsym : ∀ y : ℝ, (1 / 2 : ℝ) * (F y + F (-y)) =
        Real.exp (-t / 2) * (stdGauss y * (Real.cosh (Real.sqrt t * y))⁻¹) := by
      intro y
      dsimp only [F]
      rw [stdGauss_even, mul_neg, Real.cosh_neg]
      have hcosh : Real.cosh (Real.sqrt t * y) =
          (Real.exp (Real.sqrt t * y) + Real.exp (-(Real.sqrt t * y))) / 2 := Real.cosh_eq _
      have hcne : Real.cosh (Real.sqrt t * y) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp [hcne]
      rw [hcosh]; ring
    rw [← integral_const_mul]
    simp_rw [hsym]
    rw [integral_const_mul]
    rfl
  · rw [hshift_fn Real.tanh]
    let F : ℝ → ℝ := fun y => stdGauss y * Real.exp (-t / 2) *
      Real.exp (Real.sqrt t * y) * Real.tanh (Real.sqrt t * y)
    have hF_int : Integrable F volume := by
      refine ((integrable_exp_mul_stdGauss (Real.sqrt t)).const_mul (Real.exp (-t / 2))).mono'
        ?_ (ae_of_all _ fun y => ?_)
      · exact (((continuous_stdGauss.mul continuous_const).mul
          (Real.continuous_exp.comp (by fun_prop))).mul
          (continuous_tanh'.comp (by fun_prop))).aestronglyMeasurable
      · have hpos : 0 < stdGauss y * Real.exp (-t / 2) * Real.exp (Real.sqrt t * y) :=
          mul_pos (mul_pos (stdGauss_pos y) (Real.exp_pos _)) (Real.exp_pos _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
        calc stdGauss y * Real.exp (-t / 2) * Real.exp (Real.sqrt t * y) * |Real.tanh (Real.sqrt t * y)|
            ≤ stdGauss y * Real.exp (-t / 2) * Real.exp (Real.sqrt t * y) * 1 :=
              mul_le_mul_of_nonneg_left (htanh_le _) hpos.le
          _ = Real.exp (-t / 2) * (Real.exp (Real.sqrt t * y) * stdGauss y) := by ring
    have hfold : ∫ y : ℝ, F y = (1 / 2 : ℝ) * ∫ y : ℝ, (F y + F (-y)) := by
      rw [integral_add hF_int hF_int.comp_neg, integral_neg_eq_self F volume]; ring
    change ∫ y : ℝ, F y = 1 - binaryMMSE t
    rw [hfold, ← integral_const_mul]
    have hsym : ∀ y : ℝ, (1 / 2 : ℝ) * (F y + F (-y)) =
        Real.exp (-t / 2) * (Real.cosh (Real.sqrt t * y) * stdGauss y) -
        Real.exp (-t / 2) * (stdGauss y * (Real.cosh (Real.sqrt t * y))⁻¹) := by
      intro y
      dsimp only [F]
      rw [stdGauss_even, mul_neg, Real.tanh_neg, Real.tanh_eq_sinh_div_cosh]
      have hcne : Real.cosh (Real.sqrt t * y) ≠ 0 := (Real.cosh_pos _).ne'
      have hsq' : Real.sinh (Real.sqrt t * y) ^ 2 = Real.cosh (Real.sqrt t * y) ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt t * y)]
      have hsinh : Real.sinh (Real.sqrt t * y) =
          (Real.exp (Real.sqrt t * y) - Real.exp (-(Real.sqrt t * y))) / 2 := Real.sinh_eq _
      field_simp [hcne]
      have hdiff : Real.exp (Real.sqrt t * y) + -Real.exp (-(Real.sqrt t * y)) =
          2 * Real.sinh (Real.sqrt t * y) := by rw [hsinh]; ring
      rw [hdiff, show stdGauss y * Real.sinh (Real.sqrt t * y) * (2 * Real.sinh (Real.sqrt t * y)) =
        2 * stdGauss y * Real.sinh (Real.sqrt t * y) ^ 2 by ring, hsq']
    simp_rw [hsym]
    have hint1 : Integrable (fun y : ℝ => Real.exp (-t / 2) * (Real.cosh (Real.sqrt t * y) * stdGauss y)) volume := by
      rw [show (fun y : ℝ => Real.exp (-t / 2) * (Real.cosh (Real.sqrt t * y) * stdGauss y)) =
        fun y => Real.exp (-t / 2) * ((1 / 2 : ℝ) * (Real.exp (Real.sqrt t * y) * stdGauss y +
          Real.exp ((-Real.sqrt t) * y) * stdGauss y)) from by ext y; rw [Real.cosh_eq, neg_mul]; ring]
      exact (((integrable_exp_mul_stdGauss (Real.sqrt t)).add
        (integrable_exp_mul_stdGauss (-Real.sqrt t))).const_mul (1 / 2)).const_mul _
    have hint2 : Integrable (fun y : ℝ => Real.exp (-t / 2) * (stdGauss y * (Real.cosh (Real.sqrt t * y))⁻¹)) volume := by
      refine (integrable_stdGauss.const_mul (Real.exp (-t / 2))).mono' ?_ (ae_of_all _ fun y => ?_)
      · exact (continuous_const.mul (continuous_stdGauss.mul
          ((Real.continuous_cosh.comp (by fun_prop)).inv₀ (fun _ => (Real.cosh_pos _).ne')))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (stdGauss_nonneg y) (inv_nonneg.mpr (Real.cosh_pos _).le)))]
        have h1 : (Real.cosh (Real.sqrt t * y))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
        calc Real.exp (-t / 2) * (stdGauss y * (Real.cosh (Real.sqrt t * y))⁻¹)
            ≤ Real.exp (-t / 2) * (stdGauss y * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (stdGauss_nonneg y)) (Real.exp_pos _).le
          _ = Real.exp (-t / 2) * stdGauss y := by ring
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul]
    have hval1 : Real.exp (-t / 2) * ∫ y : ℝ, Real.cosh (Real.sqrt t * y) * stdGauss y = 1 := by
      have hrew : (fun y : ℝ => Real.cosh (Real.sqrt t * y) * stdGauss y) =
          fun y => (1 / 2 : ℝ) * (Real.exp (Real.sqrt t * y) * stdGauss y +
            Real.exp ((-Real.sqrt t) * y) * stdGauss y) := by
        ext y; rw [Real.cosh_eq, neg_mul]; ring
      rw [hrew, integral_const_mul,
        integral_add (integrable_exp_mul_stdGauss (Real.sqrt t))
          (integrable_exp_mul_stdGauss (-Real.sqrt t)),
        integral_exp_mul_stdGauss, integral_exp_mul_stdGauss, neg_sq, hsq]
      have : Real.exp (-t / 2) * ((1 / 2 : ℝ) * (Real.exp (t / 2) + Real.exp (t / 2))) =
          Real.exp (-t / 2 + t / 2) := by rw [Real.exp_add]; ring
      rw [this, neg_div, neg_add_cancel, Real.exp_zero]
    rw [hval1]; rfl

/-- Exact derivative of `binaryOriginGap` for `t > 0`:
    `g'(t) = ½ (1 - binaryMMSE(t) - E[sech²(√t Z)])`. -/
theorem hasDerivAt_binaryOriginGap {t : ℝ} (ht : 0 < t) :
    HasDerivAt binaryOriginGap
      ((1 / 2 : ℝ) * (1 - binaryMMSE t - ∫ z : ℝ, stdGauss z * (Real.cosh (Real.sqrt t * z))⁻¹ ^ 2)) t := by
  have hev : binaryOriginGap =ᶠ[nhds t] fun s =>
      -s / 2 + (∫ z : ℝ, stdGauss z * Real.log (Real.cosh (s + Real.sqrt s * z))) -
        (∫ z : ℝ, stdGauss z * Real.log (Real.cosh (Real.sqrt s * z))) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => binaryOriginGap_eq (le_of_lt hs)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have htanh_le : ∀ u : ℝ, |Real.tanh u| ≤ 1 := fun u => by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos u), div_le_one (Real.cosh_pos u)]
    have hsq' : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    have hle : |Real.sinh u| ^ 2 ≤ Real.cosh u ^ 2 := by rw [sq_abs]; linarith
    have := sq_le_sq.mp hle
    rwa [abs_abs, abs_of_pos (Real.cosh_pos u)] at this
  have hlogcosh_le : ∀ u : ℝ, |Real.log (Real.cosh u)| ≤ |u| := fun u => by
    rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh u))]
    have hle : Real.cosh u ≤ Real.exp |u| := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (le_abs_self u), Real.exp_le_exp.mpr (neg_le_abs u)]
    have := Real.log_le_log (Real.cosh_pos u) hle; rwa [Real.log_exp] at this
  have hmem : Set.Ioo (t / 2) (3 * t / 2) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hbd_sqrt : ∀ s ∈ Set.Ioo (t / 2) (3 * t / 2), (2 * Real.sqrt s)⁻¹ ≤ (2 * Real.sqrt (t / 2))⁻¹ := by
    intro s hs
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.1.le) (by norm_num))
  have hI1 : HasDerivAt (fun s => ∫ z : ℝ, stdGauss z * Real.log (Real.cosh (s + Real.sqrt s * z)))
      (∫ z : ℝ, stdGauss z * (Real.tanh (t + Real.sqrt t * z) * (1 + z / (2 * Real.sqrt t)))) t := by
    have hint_F : ∀ s : ℝ, Integrable (fun z : ℝ => stdGauss z * Real.log (Real.cosh (s + Real.sqrt s * z))) volume := by
      intro s
      refine ((integrable_stdGauss.const_mul |s|).add
        ((integrable_abs_pow_mul_stdGauss 1).const_mul (Real.sqrt s))).mono' ?_ (ae_of_all _ fun z => ?_)
      · exact (continuous_stdGauss.mul ((Real.continuous_cosh.comp
          (continuous_const.add (continuous_const.mul continuous_id))).log
          (fun _ => (Real.cosh_pos _).ne'))).aestronglyMeasurable
      · change ‖stdGauss z * Real.log (Real.cosh (s + Real.sqrt s * z))‖ ≤
          |s| * stdGauss z + Real.sqrt s * (|z| ^ 1 * stdGauss z)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
        have h1 := (hlogcosh_le (s + Real.sqrt s * z)).trans (abs_add_le s (Real.sqrt s * z))
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)] at h1
        have := mul_le_mul_of_nonneg_left h1 (stdGauss_nonneg z)
        linarith
    have hint_F' : Integrable (fun z : ℝ => stdGauss z * (Real.tanh (t + Real.sqrt t * z) *
        (1 + z / (2 * Real.sqrt t)))) volume := by
      refine (integrable_stdGauss.add ((integrable_abs_pow_mul_stdGauss 1).const_mul
        (2 * Real.sqrt t)⁻¹)).mono' ?_ (ae_of_all _ fun z => ?_)
      · exact (continuous_stdGauss.mul ((continuous_tanh'.comp
          (continuous_const.add (continuous_const.mul continuous_id))).mul
          (continuous_const.add (continuous_id.div_const _)))).aestronglyMeasurable
      · change ‖stdGauss z * (Real.tanh (t + Real.sqrt t * z) * (1 + z / (2 * Real.sqrt t)))‖ ≤
          stdGauss z + (2 * Real.sqrt t)⁻¹ * (|z| ^ 1 * stdGauss z)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
        have h1 : |Real.tanh (t + Real.sqrt t * z)| ≤ 1 := htanh_le _
        have h2 : |1 + z / (2 * Real.sqrt t)| ≤ 1 + |z| * (2 * Real.sqrt t)⁻¹ := by
          calc |1 + z / (2 * Real.sqrt t)| ≤ |1| + |z / (2 * Real.sqrt t)| := abs_add_le _ _
            _ = 1 + |z| * (2 * Real.sqrt t)⁻¹ := by
                rw [abs_one, div_eq_mul_inv, abs_mul, abs_of_pos (show 0 < (2 * Real.sqrt t)⁻¹ by positivity)]
        have h3 : |Real.tanh (t + Real.sqrt t * z)| * |1 + z / (2 * Real.sqrt t)| ≤
            1 + |z| * (2 * Real.sqrt t)⁻¹ := by nlinarith [abs_nonneg (1 + z / (2 * Real.sqrt t))]
        have := mul_le_mul_of_nonneg_left h3 (stdGauss_nonneg z)
        linarith
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s z => stdGauss z * Real.log (Real.cosh (s + Real.sqrt s * z)))
      (F' := fun s z => stdGauss z * (Real.tanh (s + Real.sqrt s * z) * (1 + z / (2 * Real.sqrt s))))
      (x₀ := t) (s := Set.Ioo (t / 2) (3 * t / 2)) hmem
      (bound := fun z => stdGauss z + (2 * Real.sqrt (t / 2))⁻¹ * (|z| ^ 1 * stdGauss z))
      (Eventually.of_forall fun s => (hint_F s).aestronglyMeasurable)
      (hint_F t) hint_F'.aestronglyMeasurable
      (ae_of_all _ fun z s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
        have h1 := htanh_le (s + Real.sqrt s * z)
        have h2 : |1 + z / (2 * Real.sqrt s)| ≤ 1 + |z| * (2 * Real.sqrt (t / 2))⁻¹ := by
          have hs0 : 0 < s := by linarith [hs.1]
          calc |1 + z / (2 * Real.sqrt s)| ≤ 1 + |z| * (2 * Real.sqrt s)⁻¹ := by
                calc |1 + z / (2 * Real.sqrt s)| ≤ |1| + |z / (2 * Real.sqrt s)| := abs_add_le _ _
                  _ = 1 + |z| * (2 * Real.sqrt s)⁻¹ := by
                      rw [abs_one, div_eq_mul_inv, abs_mul, abs_of_pos (show 0 < (2 * Real.sqrt s)⁻¹ by positivity)]
            _ ≤ 1 + |z| * (2 * Real.sqrt (t / 2))⁻¹ := by gcongr; exact hs.1.le
        have h3 : |Real.tanh (s + Real.sqrt s * z)| * |1 + z / (2 * Real.sqrt s)| ≤
            1 + |z| * (2 * Real.sqrt (t / 2))⁻¹ := by nlinarith [abs_nonneg (1 + z / (2 * Real.sqrt s))]
        have := mul_le_mul_of_nonneg_left h3 (stdGauss_nonneg z)
        linarith)
      (integrable_add_fun integrable_stdGauss ((integrable_abs_pow_mul_stdGauss 1).const_mul _))
      (ae_of_all _ fun z s hs => by
        have hs0 : 0 < s := by linarith [hs.1]
        have harg : HasDerivAt (fun u => u + Real.sqrt u * z) (1 + z / (2 * Real.sqrt s)) s := by
          have hsq' : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hs0.ne'
          convert (hasDerivAt_id' s).add (hsq'.mul_const z) using 1; ring
        have hcosh : HasDerivAt (fun u => Real.cosh (u + Real.sqrt u * z))
            (Real.sinh (s + Real.sqrt s * z) * (1 + z / (2 * Real.sqrt s))) s :=
          HasDerivAt.comp s (Real.hasDerivAt_cosh _) harg
        have hlog : HasDerivAt (fun u => Real.log (Real.cosh (u + Real.sqrt u * z)))
            (Real.tanh (s + Real.sqrt s * z) * (1 + z / (2 * Real.sqrt s))) s := by
          have := hcosh.log (Real.cosh_pos _).ne'
          convert this using 1
          rw [Real.tanh_eq_sinh_div_cosh]; ring
        exact hlog.const_mul (stdGauss z))
    exact hdiff.2
  have hI2 : HasDerivAt (fun s => ∫ z : ℝ, stdGauss z * Real.log (Real.cosh (Real.sqrt s * z)))
      (∫ z : ℝ, stdGauss z * (Real.tanh (Real.sqrt t * z) * (z / (2 * Real.sqrt t)))) t := by
    have hint_F : ∀ s : ℝ, Integrable (fun z : ℝ => stdGauss z * Real.log (Real.cosh (Real.sqrt s * z))) volume := by
      intro s
      refine ((integrable_abs_pow_mul_stdGauss 1).const_mul (Real.sqrt s)).mono' ?_ (ae_of_all _ fun z => ?_)
      · exact (continuous_stdGauss.mul ((Real.continuous_cosh.comp
          (continuous_const.mul continuous_id)).log (fun _ => (Real.cosh_pos _).ne'))).aestronglyMeasurable
      · change ‖stdGauss z * Real.log (Real.cosh (Real.sqrt s * z))‖ ≤
          Real.sqrt s * (|z| ^ 1 * stdGauss z)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
        have h1 := hlogcosh_le (Real.sqrt s * z)
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)] at h1
        have := mul_le_mul_of_nonneg_left h1 (stdGauss_nonneg z)
        linarith
    have hint_F' : Integrable (fun z : ℝ => stdGauss z * (Real.tanh (Real.sqrt t * z) *
        (z / (2 * Real.sqrt t)))) volume := by
      refine ((integrable_abs_pow_mul_stdGauss 1).const_mul (2 * Real.sqrt t)⁻¹).mono' ?_ (ae_of_all _ fun z => ?_)
      · exact (continuous_stdGauss.mul ((continuous_tanh'.comp (continuous_const.mul continuous_id)).mul
          (continuous_id.div_const _))).aestronglyMeasurable
      · change ‖stdGauss z * (Real.tanh (Real.sqrt t * z) * (z / (2 * Real.sqrt t)))‖ ≤
          (2 * Real.sqrt t)⁻¹ * (|z| ^ 1 * stdGauss z)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGauss_pos z), pow_one,
          div_eq_mul_inv, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.sqrt t)⁻¹)]
        have h1 := htanh_le (Real.sqrt t * z)
        have h2 : |Real.tanh (Real.sqrt t * z)| * (|z| * (2 * Real.sqrt t)⁻¹) ≤
            |z| * (2 * Real.sqrt t)⁻¹ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ |z| * (2 * Real.sqrt t)⁻¹)
        have := mul_le_mul_of_nonneg_left h2 (stdGauss_nonneg z)
        linarith
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s z => stdGauss z * Real.log (Real.cosh (Real.sqrt s * z)))
      (F' := fun s z => stdGauss z * (Real.tanh (Real.sqrt s * z) * (z / (2 * Real.sqrt s))))
      (x₀ := t) (s := Set.Ioo (t / 2) (3 * t / 2)) hmem
      (bound := fun z => (2 * Real.sqrt (t / 2))⁻¹ * (|z| ^ 1 * stdGauss z))
      (Eventually.of_forall fun s => (hint_F s).aestronglyMeasurable)
      (hint_F t) hint_F'.aestronglyMeasurable
      (ae_of_all _ fun z s hs => by
        have hs0 : 0 < s := by linarith [hs.1]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (stdGauss_pos z), pow_one,
          div_eq_mul_inv, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.sqrt s)⁻¹)]
        have h1 := htanh_le (Real.sqrt s * z)
        have h2 : |z| * (2 * Real.sqrt s)⁻¹ ≤ |z| * (2 * Real.sqrt (t / 2))⁻¹ :=
          mul_le_mul_of_nonneg_left (hbd_sqrt s hs) (abs_nonneg z)
        have h3 : |Real.tanh (Real.sqrt s * z)| * (|z| * (2 * Real.sqrt s)⁻¹) ≤
            |z| * (2 * Real.sqrt (t / 2))⁻¹ :=
          calc |Real.tanh (Real.sqrt s * z)| * (|z| * (2 * Real.sqrt s)⁻¹)
              ≤ 1 * (|z| * (2 * Real.sqrt s)⁻¹) :=
                mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ |z| * (2 * Real.sqrt s)⁻¹)
            _ = |z| * (2 * Real.sqrt s)⁻¹ := one_mul _
            _ ≤ |z| * (2 * Real.sqrt (t / 2))⁻¹ := h2
        have := mul_le_mul_of_nonneg_left h3 (stdGauss_nonneg z)
        linarith)
      ((integrable_abs_pow_mul_stdGauss 1).const_mul _)
      (ae_of_all _ fun z s hs => by
        have hs0 : 0 < s := by linarith [hs.1]
        have harg : HasDerivAt (fun u => Real.sqrt u * z) (z / (2 * Real.sqrt s)) s := by
          have hsq' : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := Real.hasDerivAt_sqrt hs0.ne'
          convert hsq'.mul_const z using 1; ring
        have hcosh : HasDerivAt (fun u => Real.cosh (Real.sqrt u * z))
            (Real.sinh (Real.sqrt s * z) * (z / (2 * Real.sqrt s))) s :=
          HasDerivAt.comp s (Real.hasDerivAt_cosh _) harg
        have hlog : HasDerivAt (fun u => Real.log (Real.cosh (Real.sqrt u * z)))
            (Real.tanh (Real.sqrt s * z) * (z / (2 * Real.sqrt s))) s := by
          have := hcosh.log (Real.cosh_pos _).ne'
          convert this using 1
          rw [Real.tanh_eq_sinh_div_cosh]; ring
        exact hlog.const_mul (stdGauss z))
    exact hdiff.2
  have hlin : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) t := by
    convert ((hasDerivAt_id' t).neg).div_const 2 using 1
  have hcomb := (hlin.add hI1).sub hI2
  convert hcomb using 1
  have h_ibp1 := gaussian_ibp_tanh (Real.sqrt t) t
  have h_ibp2 := gaussian_ibp_tanh (Real.sqrt t) 0
  have ⟨hsech_id, htanh_id⟩ := binary_sech_tanh_identities ht.le
  have hint_t1 : Integrable (fun z : ℝ => stdGauss z * Real.tanh (t + Real.sqrt t * z)) volume := by
    refine integrable_stdGauss.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (continuous_stdGauss.mul (continuous_tanh'.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z)]
      calc stdGauss z * |Real.tanh (t + Real.sqrt t * z)| ≤ stdGauss z * 1 :=
            mul_le_mul_of_nonneg_left (htanh_le _) (stdGauss_nonneg z)
        _ = stdGauss z := mul_one _
  have hint_t2 : Integrable (fun z : ℝ => (2 * Real.sqrt t)⁻¹ * (z * stdGauss z * Real.tanh (t + Real.sqrt t * z))) volume := by
    refine ((integrable_abs_pow_mul_stdGauss 1).const_mul (2 * Real.sqrt t)⁻¹).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (continuous_const.mul ((continuous_id.mul continuous_stdGauss).mul
        (continuous_tanh'.comp (continuous_const.add (continuous_const.mul continuous_id))))).aestronglyMeasurable
    · change ‖(2 * Real.sqrt t)⁻¹ * (z * stdGauss z * Real.tanh (t + Real.sqrt t * z))‖ ≤
        (2 * Real.sqrt t)⁻¹ * (|z| ^ 1 * stdGauss z)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.sqrt t)⁻¹),
        abs_of_pos (stdGauss_pos z), pow_one]
      have h1 := mul_le_mul_of_nonneg_left (htanh_le (t + Real.sqrt t * z))
        (mul_nonneg (abs_nonneg z) (stdGauss_nonneg z))
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * Real.sqrt t)⁻¹)
      linarith
  have hval1 : ∫ z : ℝ, stdGauss z * (Real.tanh (t + Real.sqrt t * z) * (1 + z / (2 * Real.sqrt t))) =
      (1 - binaryMMSE t) + (1 / 2 : ℝ) * binaryMMSE t := by
    have hrew : (fun z : ℝ => stdGauss z * (Real.tanh (t + Real.sqrt t * z) * (1 + z / (2 * Real.sqrt t)))) =
        fun z => stdGauss z * Real.tanh (t + Real.sqrt t * z) +
          (2 * Real.sqrt t)⁻¹ * (z * stdGauss z * Real.tanh (t + Real.sqrt t * z)) := by
      ext z; ring
    rw [hrew, integral_add hint_t1 hint_t2, integral_const_mul, htanh_id]
    have harg : (fun z : ℝ => z * stdGauss z * Real.tanh (t + Real.sqrt t * z)) =
        fun z => z * stdGauss z * Real.tanh (Real.sqrt t * z + t) := by ext z; ring_nf
    rw [harg, h_ibp1]
    have harg2 : (fun z : ℝ => stdGauss z * (Real.cosh (Real.sqrt t * z + t))⁻¹ ^ 2) =
        fun z => stdGauss z * (Real.cosh (t + Real.sqrt t * z))⁻¹ ^ 2 := by ext z; ring_nf
    rw [harg2, hsech_id]
    have hsqne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hsqne]
  have hval2 : ∫ z : ℝ, stdGauss z * (Real.tanh (Real.sqrt t * z) * (z / (2 * Real.sqrt t))) =
      (1 / 2 : ℝ) * ∫ z : ℝ, stdGauss z * (Real.cosh (Real.sqrt t * z))⁻¹ ^ 2 := by
    have hrew : (fun z : ℝ => stdGauss z * (Real.tanh (Real.sqrt t * z) * (z / (2 * Real.sqrt t)))) =
        fun z => (2 * Real.sqrt t)⁻¹ * (z * stdGauss z * Real.tanh (Real.sqrt t * z + 0)) := by
      ext z; rw [add_zero]; ring
    rw [hrew, integral_const_mul, h_ibp2]
    simp only [add_zero]
    have hsqne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hsqne]
  rw [hval1, hval2]; ring

lemma integrable_stdGauss_sech (c : ℝ) :
    Integrable (fun y : ℝ => stdGauss y * (Real.cosh (c * y))⁻¹) volume := by
  refine integrable_stdGauss.mono' ?_ (ae_of_all _ fun y => ?_)
  · exact (continuous_stdGauss.mul ((Real.continuous_cosh.comp
      (continuous_const.mul continuous_id)).inv₀ (fun _ => (Real.cosh_pos _).ne'))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg y) (inv_nonneg.mpr (Real.cosh_pos _).le))]
    calc stdGauss y * (Real.cosh (c * y))⁻¹ ≤ stdGauss y * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (Real.one_le_cosh _)) (stdGauss_nonneg y)
      _ = stdGauss y := mul_one _

/-- `binaryMMSE` is strictly decreasing on `(0, ∞)`. -/
lemma binaryMMSE_strictAnti : StrictAntiOn binaryMMSE (Set.Ioi 0) := by
  intro s hs t ht hst
  unfold binaryMMSE
  have hexp : Real.exp (-t / 2) < Real.exp (-s / 2) := Real.exp_lt_exp.mpr (by linarith)
  have hint_pos : 0 < ∫ y : ℝ, stdGauss y * (Real.cosh (Real.sqrt t * y))⁻¹ :=
    integral_pos_of_integrable_nonneg_ne_zero
      (f := fun y : ℝ => stdGauss y * (Real.cosh (Real.sqrt t * y))⁻¹) (x := 0)
      (continuous_stdGauss.mul ((Real.continuous_cosh.comp
        (continuous_const.mul continuous_id)).inv₀ (fun _ => (Real.cosh_pos _).ne')))
      (integrable_stdGauss_sech (Real.sqrt t))
      (fun y => mul_nonneg (stdGauss_nonneg y) (inv_nonneg.mpr (Real.cosh_pos _).le))
      (mul_pos (stdGauss_pos 0) (inv_pos.mpr (Real.cosh_pos (Real.sqrt t * 0)))).ne'
  have hint_le : ∫ y : ℝ, stdGauss y * (Real.cosh (Real.sqrt t * y))⁻¹ ≤
      ∫ y : ℝ, stdGauss y * (Real.cosh (Real.sqrt s * y))⁻¹ := by
    refine integral_mono (integrable_stdGauss_sech (Real.sqrt t)) (integrable_stdGauss_sech (Real.sqrt s)) fun y => ?_
    refine mul_le_mul_of_nonneg_left ?_ (stdGauss_nonneg y)
    refine inv_anti₀ (Real.cosh_pos _) ?_
    have habs : |Real.sqrt s * y| ≤ |Real.sqrt t * y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s), abs_of_nonneg (Real.sqrt_nonneg t)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hst.le) (abs_nonneg y)
    exact Real.cosh_le_cosh.mpr habs
  calc Real.exp (-t / 2) * ∫ y : ℝ, stdGauss y * (Real.cosh (Real.sqrt t * y))⁻¹
      < Real.exp (-s / 2) * ∫ y : ℝ, stdGauss y * (Real.cosh (Real.sqrt t * y))⁻¹ :=
        mul_lt_mul_of_pos_right hexp hint_pos
    _ ≤ Real.exp (-s / 2) * ∫ y : ℝ, stdGauss y * (Real.cosh (Real.sqrt s * y))⁻¹ :=
        mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le

/-- `t ↦ E[sech²(√t Z)]` is antitone on `[0, ∞)`. -/
lemma sechSq_antitone : AntitoneOn (fun t => ∫ z : ℝ, stdGauss z * (Real.cosh (Real.sqrt t * z))⁻¹ ^ 2) (Set.Ici 0) := by
  intro s hs t ht hst
  have hint : ∀ u : ℝ, Integrable (fun z : ℝ => stdGauss z * (Real.cosh (Real.sqrt u * z))⁻¹ ^ 2) volume := fun u => by
    refine integrable_stdGauss.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (continuous_stdGauss.mul (((Real.continuous_cosh.comp
        (continuous_const.mul continuous_id)).inv₀ (fun _ => (Real.cosh_pos _).ne')).pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z) (sq_nonneg _))]
      have h1 : (Real.cosh (Real.sqrt u * z))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
      have h2 : (Real.cosh (Real.sqrt u * z))⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr (Real.cosh_pos (Real.sqrt u * z))]
      calc stdGauss z * (Real.cosh (Real.sqrt u * z))⁻¹ ^ 2 ≤ stdGauss z * 1 :=
            mul_le_mul_of_nonneg_left h2 (stdGauss_nonneg z)
        _ = stdGauss z := mul_one _
  refine integral_mono (hint t) (hint s) fun z => ?_
  refine mul_le_mul_of_nonneg_left ?_ (stdGauss_nonneg z)
  have hle : (Real.cosh (Real.sqrt t * z))⁻¹ ≤ (Real.cosh (Real.sqrt s * z))⁻¹ := by
    refine inv_anti₀ (Real.cosh_pos _) ?_
    have habs : |Real.sqrt s * z| ≤ |Real.sqrt t * z| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s), abs_of_nonneg (Real.sqrt_nonneg t)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hst) (abs_nonneg z)
    exact Real.cosh_le_cosh.mpr habs
  exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos _).le) hle 2

/-- Theorem 2(2): Binary threshold transversality. -/
theorem binary_threshold_transversality :
    StrictConvexOn ℝ (Set.Ioi 0) binaryOriginGap ∧
    ∃! t₂ : ℝ, 0 < t₂ ∧ binaryOriginGap t₂ = 0 ∧ 0 < deriv binaryOriginGap t₂ ∧
      ∀ A > 0, (∀ x ∈ Set.Icc (-A) A, (DiscreteLaw.binaryLaw A).shiftedKKT A x ≤ 0) ↔
        A ≤ Real.sqrt t₂ := by
  have hderiv_strictMono : StrictMonoOn (deriv binaryOriginGap) (Set.Ioi 0) := by
    intro s hs t ht hst
    rw [(hasDerivAt_binaryOriginGap hs).deriv, (hasDerivAt_binaryOriginGap ht).deriv]
    have h1 := binaryMMSE_strictAnti hs ht hst
    have h2 := sechSq_antitone (Set.mem_Ici.mpr (le_of_lt hs)) (Set.mem_Ici.mpr (le_of_lt ht)) hst.le
    linarith
  have hcont_Ici : ContinuousOn binaryOriginGap (Set.Ici 0) := by
    have hcont_eq : ∀ t ∈ Set.Ici (0 : ℝ), binaryOriginGap t =
        -t / 2 + (∫ z : ℝ, stdGauss z * Real.log (Real.cosh (t + Real.sqrt t * z))) -
          (∫ z : ℝ, stdGauss z * Real.log (Real.cosh (Real.sqrt t * z))) :=
      fun t ht => binaryOriginGap_eq ht
    refine ContinuousOn.congr ?_ hcont_eq
    have hlogcosh_le : ∀ u : ℝ, |Real.log (Real.cosh u)| ≤ |u| := fun u => by
      rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh u))]
      have hle : Real.cosh u ≤ Real.exp |u| := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (le_abs_self u), Real.exp_le_exp.mpr (neg_le_abs u)]
      have := Real.log_le_log (Real.cosh_pos u) hle; rwa [Real.log_exp] at this
    have hc1 : Continuous (fun t : ℝ => ∫ z : ℝ, stdGauss z * Real.log (Real.cosh (t + Real.sqrt t * z))) := by
      refine continuous_iff_continuousAt.mpr fun t₀ => ?_
      let M := |t₀| + 1
      let S := Real.sqrt (|t₀| + 1)
      refine continuousAt_of_dominated (bound := fun z => M * stdGauss z + S * (|z| ^ 1 * stdGauss z))
        (Eventually.of_forall fun t => (continuous_stdGauss.mul ((Real.continuous_cosh.comp
          (continuous_const.add (continuous_const.mul continuous_id))).log
          (fun _ => (Real.cosh_pos _).ne'))).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ one_pos) fun t ht => ae_of_all _ fun z => by
          have htM : |t| ≤ M := by
            have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
            have := abs_add_le (t - t₀) t₀; simp only [sub_add_cancel] at this; linarith
          have hts : Real.sqrt t ≤ S := Real.sqrt_le_sqrt (by linarith [le_abs_self t])
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
          have h1 := (hlogcosh_le (t + Real.sqrt t * z)).trans (abs_add_le t (Real.sqrt t * z))
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)] at h1
          have h2 : |t| + Real.sqrt t * |z| ≤ M + S * |z| := by nlinarith [abs_nonneg z]
          have := mul_le_mul_of_nonneg_left (h1.trans h2) (stdGauss_nonneg z)
          linarith)
        (integrable_add_fun (integrable_stdGauss.const_mul M) ((integrable_abs_pow_mul_stdGauss 1).const_mul S))
        (ae_of_all _ fun z =>
          continuousAt_const.mul (ContinuousAt.log
            (Real.continuous_cosh.continuousAt.comp
              (continuousAt_id.add (Real.continuous_sqrt.continuousAt.mul continuousAt_const)))
            (Real.cosh_pos _).ne'))
    have hc2 : Continuous (fun t : ℝ => ∫ z : ℝ, stdGauss z * Real.log (Real.cosh (Real.sqrt t * z))) := by
      refine continuous_iff_continuousAt.mpr fun t₀ => ?_
      let S := Real.sqrt (|t₀| + 1)
      refine continuousAt_of_dominated (bound := fun z => S * (|z| ^ 1 * stdGauss z))
        (Eventually.of_forall fun t => (continuous_stdGauss.mul ((Real.continuous_cosh.comp
          (continuous_const.mul continuous_id)).log
          (fun _ => (Real.cosh_pos _).ne'))).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ one_pos) fun t ht => ae_of_all _ fun z => by
          have htM : |t| ≤ |t₀| + 1 := by
            have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
            have := abs_add_le (t - t₀) t₀; simp only [sub_add_cancel] at this; linarith
          have hts : Real.sqrt t ≤ S := Real.sqrt_le_sqrt (by linarith [le_abs_self t])
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z), pow_one]
          have h1 := hlogcosh_le (Real.sqrt t * z)
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)] at h1
          have h2 : Real.sqrt t * |z| ≤ S * |z| := mul_le_mul_of_nonneg_right hts (abs_nonneg z)
          have := mul_le_mul_of_nonneg_left (h1.trans h2) (stdGauss_nonneg z)
          linarith)
        ((integrable_abs_pow_mul_stdGauss 1).const_mul S)
        (ae_of_all _ fun z =>
          continuousAt_const.mul (ContinuousAt.log
            (Real.continuous_cosh.continuousAt.comp
              (Real.continuous_sqrt.continuousAt.mul continuousAt_const))
            (Real.cosh_pos _).ne'))
    exact ((continuous_id.neg.div_const 2).add hc1 |>.sub hc2).continuousOn
  have hstrictConv : StrictConvexOn ℝ (Set.Ioi 0) binaryOriginGap := by
    refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hlt_case : ∀ u v : ℝ, 0 < u → 0 < v → u < v → ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
        binaryOriginGap (α * u + β * v) < α * binaryOriginGap u + β * binaryOriginGap v := by
      intro u v hu hv huv α β hα hβ hαβ
      let m := α * u + β * v
      have hum : u < m := by dsimp [m]; nlinarith
      have hmv : m < v := by dsimp [m]; nlinarith
      obtain ⟨ξ₁, hξ₁, h1⟩ := exists_deriv_eq_slope binaryOriginGap hum
        (hcont_Ici.mono (fun z hz => Set.mem_Ici.mpr (by linarith [hz.1])))
        (fun z hz => (hasDerivAt_binaryOriginGap (by linarith [hz.1])).differentiableAt.differentiableWithinAt)
      obtain ⟨ξ₂, hξ₂, h2⟩ := exists_deriv_eq_slope binaryOriginGap hmv
        (hcont_Ici.mono (fun z hz => Set.mem_Ici.mpr (by linarith [hz.1])))
        (fun z hz => (hasDerivAt_binaryOriginGap (by linarith [hz.1])).differentiableAt.differentiableWithinAt)
      have hderiv_lt : deriv binaryOriginGap ξ₁ < deriv binaryOriginGap ξ₂ :=
        hderiv_strictMono (lt_trans hu hξ₁.1) (lt_trans (lt_trans hu hum) hξ₂.1) (lt_trans hξ₁.2 hξ₂.1)
      rw [h1, h2] at hderiv_lt
      have hm1 : m - u = β * (v - u) := by dsimp [m]; nlinarith
      have hm2 : v - m = α * (v - u) := by dsimp [m]; nlinarith
      rw [hm1, hm2, div_lt_div_iff₀ (mul_pos hβ (sub_pos.mpr huv)) (mul_pos hα (sub_pos.mpr huv))] at hderiv_lt
      have hvu : 0 < v - u := sub_pos.mpr huv
      have hcancel : (binaryOriginGap m - binaryOriginGap u) * α < (binaryOriginGap v - binaryOriginGap m) * β :=
        lt_of_mul_lt_mul_right (by linarith :
          (binaryOriginGap m - binaryOriginGap u) * α * (v - u) <
            (binaryOriginGap v - binaryOriginGap m) * β * (v - u)) hvu.le
      have h1' : binaryOriginGap m * (α + β) < α * binaryOriginGap u + β * binaryOriginGap v := by linarith
      rw [hαβ, mul_one] at h1'
      exact h1'
    simp only [smul_eq_mul]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hlt_case x y hx hy hlt a b ha hb hab
    · rw [add_comm (a * x), add_comm (a * binaryOriginGap x)]
      exact hlt_case y x hy hx hgt b a hb ha (by linarith)
  have hg0 : binaryOriginGap 0 = 0 := by rw [binaryOriginGap_eq le_rfl]; simp
  have hsech_lb : ∀ u : ℝ, 1 - |u| ≤ (Real.cosh u)⁻¹ := by
    intro u
    by_cases hu : |u| < 1
    · rw [le_inv_comm₀ (by linarith) (Real.cosh_pos u)]
      rw [← Real.cosh_abs u, Real.cosh_eq]
      have h1 : (1 - |u|) * Real.exp |u| ≤ 1 := by
        have hle : 1 - |u| ≤ Real.exp (-|u|) := by linarith [Real.add_one_le_exp (-|u|)]
        calc (1 - |u|) * Real.exp |u| ≤ Real.exp (-|u|) * Real.exp |u| :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : (1 - |u|) * Real.exp (-|u|) ≤ 1 := by
        have he : Real.exp (-|u|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg u])
        nlinarith [abs_nonneg u, Real.exp_pos (-|u|)]
      have hprod : (1 - |u|) * ((Real.exp |u| + Real.exp (-|u|)) / 2) ≤ 1 := by linarith
      rw [← one_div]
      exact (le_div_iff₀' (by linarith : (0 : ℝ) < 1 - |u|)).mpr hprod
    · push Not at hu; linarith [inv_pos.mpr (Real.cosh_pos u)]
  have hsech2_lb : ∀ u : ℝ, 1 - 2 * |u| ≤ (Real.cosh u)⁻¹ ^ 2 := fun u => by
    have h1 := hsech_lb u
    by_cases hu : |u| < 1
    · have h2 : (1 - |u|) ^ 2 ≤ (Real.cosh u)⁻¹ ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      nlinarith [sq_nonneg |u|]
    · push Not at hu; linarith [sq_nonneg (Real.cosh u)⁻¹]
  have hint_abs : Integrable (fun z : ℝ => |z| * stdGauss z) volume := by
    simpa only [pow_one] using integrable_abs_pow_mul_stdGauss 1
  have hint_abs_le_one : ∫ z : ℝ, |z| * stdGauss z ≤ 1 := by
    have hpt : ∀ z : ℝ, |z| * stdGauss z ≤ (1 / 2 : ℝ) * stdGauss z + (1 / 2 : ℝ) * (z ^ 2 * stdGauss z) := by
      intro z
      have h1 : |z| ≤ (1 + z ^ 2) / 2 := by
        have : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
        nlinarith [sq_nonneg (|z| - 1)]
      have := mul_le_mul_of_nonneg_right h1 (stdGauss_nonneg z)
      linarith
    have hle : ∫ z : ℝ, |z| * stdGauss z ≤
        ∫ z : ℝ, ((1 / 2 : ℝ) * stdGauss z + (1 / 2 : ℝ) * (z ^ 2 * stdGauss z)) :=
      integral_mono hint_abs
        (integrable_add_fun (integrable_stdGauss.const_mul _) (integrable_sq_mul_stdGauss.const_mul _)) hpt
    rw [integral_add (integrable_stdGauss.const_mul _) (integrable_sq_mul_stdGauss.const_mul _),
      integral_const_mul, integral_const_mul, integral_stdGauss, integral_sq_mul_stdGauss] at hle
    linarith
  have hd_small : deriv binaryOriginGap (1 / 100) < 0 := by
    rw [(hasDerivAt_binaryOriginGap (by norm_num : (0 : ℝ) < 1 / 100)).deriv]
    have hsqrt : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hM_lb : (4 / 5 : ℝ) ≤ binaryMMSE (1 / 100) := by
      unfold binaryMMSE; rw [hsqrt]
      have hint_sech := integrable_stdGauss_sech (1 / 10 : ℝ)
      have hint_lb : (9 / 10 : ℝ) ≤ ∫ y : ℝ, stdGauss y * (Real.cosh ((1 / 10 : ℝ) * y))⁻¹ := by
        have hle : ∫ y : ℝ, (stdGauss y - (1 / 10 : ℝ) * (|y| * stdGauss y)) ≤
            ∫ y : ℝ, stdGauss y * (Real.cosh ((1 / 10 : ℝ) * y))⁻¹ :=
          integral_mono (integrable_stdGauss.sub (hint_abs.const_mul (1 / 10 : ℝ)))
            hint_sech fun y => by
              have h1 := hsech_lb ((1 / 10 : ℝ) * y)
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at h1
              have := mul_le_mul_of_nonneg_left h1 (stdGauss_nonneg y)
              dsimp only; linarith
        rw [integral_sub integrable_stdGauss (hint_abs.const_mul (1 / 10 : ℝ)),
          integral_const_mul, integral_stdGauss] at hle
        linarith [hint_abs_le_one]
      have hexp_lb : (199 / 200 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ) / 2) := by
        linarith [Real.add_one_le_exp (-(1 / 100 : ℝ) / 2)]
      nlinarith
    have hsech2_int_lb : (4 / 5 : ℝ) ≤ ∫ z : ℝ, stdGauss z * (Real.cosh (Real.sqrt (1 / 100) * z))⁻¹ ^ 2 := by
      rw [hsqrt]
      have hint_s2 : Integrable (fun z : ℝ => stdGauss z * (Real.cosh ((1 / 10 : ℝ) * z))⁻¹ ^ 2) volume := by
        refine integrable_stdGauss.mono' ?_ (ae_of_all _ fun z => ?_)
        · exact (continuous_stdGauss.mul (((Real.continuous_cosh.comp (by fun_prop)).inv₀
            (fun _ => (Real.cosh_pos _).ne')).pow 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z) (sq_nonneg _))]
          have h1 : (Real.cosh ((1 / 10 : ℝ) * z))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
          have h2 : (Real.cosh ((1 / 10 : ℝ) * z))⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr (Real.cosh_pos ((1 / 10 : ℝ) * z))]
          calc stdGauss z * (Real.cosh ((1 / 10 : ℝ) * z))⁻¹ ^ 2 ≤ stdGauss z * 1 :=
                mul_le_mul_of_nonneg_left h2 (stdGauss_nonneg z)
            _ = stdGauss z := mul_one _
      have hle : ∫ z : ℝ, (stdGauss z - (1 / 5 : ℝ) * (|z| * stdGauss z)) ≤
          ∫ z : ℝ, stdGauss z * (Real.cosh ((1 / 10 : ℝ) * z))⁻¹ ^ 2 :=
        integral_mono (integrable_stdGauss.sub (hint_abs.const_mul (1 / 5 : ℝ)))
          hint_s2 fun z => by
            have h1 := hsech2_lb ((1 / 10 : ℝ) * z)
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at h1
            have := mul_le_mul_of_nonneg_left h1 (stdGauss_nonneg z)
            dsimp only; linarith
      rw [integral_sub integrable_stdGauss (hint_abs.const_mul (1 / 5 : ℝ)),
        integral_const_mul, integral_stdGauss] at hle
      linarith [hint_abs_le_one]
    linarith
  have hg_small : binaryOriginGap (1 / 100) < 0 := by
    obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope binaryOriginGap (by norm_num : (0 : ℝ) < 1 / 100)
      (hcont_Ici.mono (fun x hx => hx.1))
      (fun x hx => (hasDerivAt_binaryOriginGap hx.1).differentiableAt.differentiableWithinAt)
    rw [hg0, sub_zero, sub_zero, eq_div_iff (by norm_num)] at hmv
    have hlt := hderiv_strictMono hξ.1 (by norm_num) hξ.2
    nlinarith
  have hd_large : (1 / 10 : ℝ) < deriv binaryOriginGap 100 := by
    rw [(hasDerivAt_binaryOriginGap (by norm_num : (0 : ℝ) < 100)).deriv]
    have hsqrt : Real.sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hM_ub : binaryMMSE 100 ≤ 1 / 50 := by
      unfold binaryMMSE
      have hint_sech : Integrable (fun y : ℝ => stdGauss y * (Real.cosh (Real.sqrt 100 * y))⁻¹) volume := by
        refine integrable_stdGauss.mono' ?_ (ae_of_all _ fun y => ?_)
        · exact (continuous_stdGauss.mul ((Real.continuous_cosh.comp (by fun_prop)).inv₀
            (fun _ => (Real.cosh_pos _).ne'))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg y) (inv_nonneg.mpr (Real.cosh_pos _).le))]
          calc stdGauss y * (Real.cosh (Real.sqrt 100 * y))⁻¹ ≤ stdGauss y * 1 :=
                mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (Real.one_le_cosh _)) (stdGauss_nonneg y)
            _ = stdGauss y := mul_one _
      have hint_le : ∫ y : ℝ, stdGauss y * (Real.cosh (Real.sqrt 100 * y))⁻¹ ≤ 1 := by
        calc ∫ y : ℝ, stdGauss y * (Real.cosh (Real.sqrt 100 * y))⁻¹
            ≤ ∫ y : ℝ, stdGauss y := integral_mono hint_sech integrable_stdGauss fun y => by
              calc stdGauss y * (Real.cosh (Real.sqrt 100 * y))⁻¹ ≤ stdGauss y * 1 :=
                    mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (Real.one_le_cosh _)) (stdGauss_nonneg y)
                _ = stdGauss y := mul_one _
          _ = 1 := integral_stdGauss
      have hexp_le : Real.exp (-(100 : ℝ) / 2) ≤ 1 / 50 := by
        have h1 : (51 : ℝ) ≤ Real.exp 50 := by linarith [Real.add_one_le_exp (50 : ℝ)]
        have h2 : Real.exp (-50 : ℝ) = (Real.exp 50)⁻¹ := Real.exp_neg 50
        rw [show -(100 : ℝ) / 2 = -50 by norm_num, h2]
        exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
      have hint_nn : 0 ≤ ∫ y : ℝ, stdGauss y * (Real.cosh (Real.sqrt 100 * y))⁻¹ :=
        integral_nonneg fun y => mul_nonneg (stdGauss_nonneg y) (inv_nonneg.mpr (Real.cosh_pos _).le)
      nlinarith
    have hsech2_ub : ∫ z : ℝ, stdGauss z * (Real.cosh (Real.sqrt 100 * z))⁻¹ ^ 2 ≤ 1 / 2 := by
      rw [hsqrt]
      have hcosh_lb : ∀ u : ℝ, (5 / 2 : ℝ) < |u| → (3 : ℝ) ≤ Real.cosh u := fun u hu => by
        rw [← Real.cosh_abs u, Real.cosh_eq]
        have h1 : (6 : ℝ) ≤ Real.exp |u| := by
          have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg u) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
            Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
            div_one] at hsum
          nlinarith
        linarith [Real.exp_pos (-|u|)]
      have hstd_le : ∀ z : ℝ, stdGauss z ≤ 1 / 2 := fun z => by
        unfold stdGauss
        have hexp : Real.exp (-(z ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
        have h2pi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
          calc (2 : ℝ) = Real.sqrt 4 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt h2pi
        have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) hsqrt2
        nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr (show 0 < 2 * Real.pi by positivity))]
      have hpt : ∀ z : ℝ, stdGauss z * (Real.cosh (10 * z))⁻¹ ^ 2 ≤
          Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun _ => (1 / 2 : ℝ)) z +
            (1 / 9 : ℝ) * stdGauss z := by
        intro z
        by_cases hz : z ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
        · rw [Set.indicator_of_mem hz]
          have h1 : (Real.cosh (10 * z))⁻¹ ^ 2 ≤ 1 := by
            have := inv_le_one_of_one_le₀ (Real.one_le_cosh (10 * z))
            nlinarith [inv_pos.mpr (Real.cosh_pos (10 * z))]
          nlinarith [hstd_le z, stdGauss_nonneg z]
        · rw [Set.indicator_of_notMem hz, zero_add]
          have habs : (1 / 4 : ℝ) < |z| := by
            by_contra hle; push Not at hle
            exact hz ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
          have habs10 : (5 / 2 : ℝ) < |10 * z| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; linarith
          have hcosh3 : (3 : ℝ) ≤ Real.cosh (10 * z) := hcosh_lb (10 * z) habs10
          have hinv : (Real.cosh (10 * z))⁻¹ ≤ 1 / 3 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) hcosh3
          have hsqinv : (Real.cosh (10 * z))⁻¹ ^ 2 ≤ 1 / 9 := by
            nlinarith [inv_pos.mpr (Real.cosh_pos (10 * z))]
          have := mul_le_mul_of_nonneg_left hsqinv (stdGauss_nonneg z)
          linarith
      have hint_lhs : Integrable (fun z : ℝ => stdGauss z * (Real.cosh (10 * z))⁻¹ ^ 2) volume := by
        refine integrable_stdGauss.mono' ?_ (ae_of_all _ fun z => ?_)
        · exact (continuous_stdGauss.mul (((Real.continuous_cosh.comp (by fun_prop)).inv₀
            (fun _ => (Real.cosh_pos _).ne')).pow 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z) (sq_nonneg _))]
          have h1 : (Real.cosh (10 * z))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
          have h2 : (Real.cosh (10 * z))⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr (Real.cosh_pos (10 * z))]
          calc stdGauss z * (Real.cosh (10 * z))⁻¹ ^ 2 ≤ stdGauss z * 1 :=
                mul_le_mul_of_nonneg_left h2 (stdGauss_nonneg z)
            _ = stdGauss z := mul_one _
      have hint_ind : Integrable (Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun _ => (1 / 2 : ℝ))) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
      have hle : ∫ z : ℝ, stdGauss z * (Real.cosh (10 * z))⁻¹ ^ 2 ≤
          ∫ z : ℝ, (Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun _ => (1 / 2 : ℝ)) z +
            (1 / 9 : ℝ) * stdGauss z) :=
        integral_mono hint_lhs (integrable_add_fun hint_ind (integrable_stdGauss.const_mul _)) hpt
      rw [integral_add hint_ind (integrable_stdGauss.const_mul _),
        integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
        integral_const_mul, integral_stdGauss] at hle
      linarith
    linarith
  let M : ℝ := 100 + 20 * (|binaryOriginGap 100| + 1)
  have hM_gt : 100 < M := by dsimp [M]; linarith [abs_nonneg (binaryOriginGap 100)]
  have hg_large : 0 < binaryOriginGap M := by
    obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope binaryOriginGap hM_gt
      (hcont_Ici.mono (fun x hx => Set.mem_Ici.mpr (by linarith [hx.1])))
      (fun x hx => (hasDerivAt_binaryOriginGap (by linarith [hx.1])).differentiableAt.differentiableWithinAt)
    rw [eq_div_iff (sub_pos.mpr hM_gt).ne'] at hmv
    have hdξ : (1 / 10 : ℝ) < deriv binaryOriginGap ξ :=
      lt_trans hd_large (hderiv_strictMono (Set.mem_Ioi.mpr (by norm_num))
        (Set.mem_Ioi.mpr (by linarith [hξ.1])) hξ.1)
    have h1 : -|binaryOriginGap 100| ≤ binaryOriginGap 100 := neg_abs_le _
    have hdiff : M - 100 = 20 * (|binaryOriginGap 100| + 1) := by dsimp [M]; ring
    nlinarith [abs_nonneg (binaryOriginGap 100)]
  obtain ⟨t₂, ht₂_mem, ht₂_zero⟩ := intermediate_value_Icc (by linarith : (1 / 100 : ℝ) ≤ M)
    (hcont_Ici.mono (fun x hx => Set.mem_Ici.mpr (by linarith [hx.1]))) ⟨hg_small.le, hg_large.le⟩
  have ht₂_pos : 0 < t₂ := by linarith [ht₂_mem.1]
  have hd_t₂_pos : 0 < deriv binaryOriginGap t₂ := by
    obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope binaryOriginGap ht₂_pos
      (hcont_Ici.mono (fun x hx => hx.1))
      (fun x hx => (hasDerivAt_binaryOriginGap hx.1).differentiableAt.differentiableWithinAt)
    rw [ht₂_zero, hg0, sub_self, zero_div] at hmv
    have := hderiv_strictMono hξ.1 ht₂_pos hξ.2
    linarith
  have hg_sign : ∀ t > 0, (t < t₂ → binaryOriginGap t < 0) ∧ (t₂ < t → 0 < binaryOriginGap t) := by
    intro t ht
    constructor
    · intro hlt
      by_contra hge; push Not at hge
      obtain ⟨ξ₁, hξ₁, hmv1⟩ := exists_deriv_eq_slope binaryOriginGap ht
        (hcont_Ici.mono (fun x hx => hx.1))
        (fun x hx => (hasDerivAt_binaryOriginGap hx.1).differentiableAt.differentiableWithinAt)
      obtain ⟨ξ₂, hξ₂, hmv2⟩ := exists_deriv_eq_slope binaryOriginGap hlt
        (hcont_Ici.mono (fun x hx => Set.mem_Ici.mpr (by linarith [hx.1])))
        (fun x hx => (hasDerivAt_binaryOriginGap (by linarith [hx.1])).differentiableAt.differentiableWithinAt)
      rw [hg0, sub_zero, sub_zero] at hmv1
      rw [ht₂_zero, zero_sub] at hmv2
      have h1 : 0 ≤ deriv binaryOriginGap ξ₁ := by rw [hmv1]; exact div_nonneg hge ht.le
      have h2 : deriv binaryOriginGap ξ₂ ≤ 0 := by rw [hmv2]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have h3 := hderiv_strictMono hξ₁.1 (lt_trans ht hξ₂.1) (lt_trans hξ₁.2 hξ₂.1)
      linarith
    · intro hgt
      obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope binaryOriginGap hgt
        (hcont_Ici.mono (fun x hx => Set.mem_Ici.mpr (by linarith [hx.1])))
        (fun x hx => (hasDerivAt_binaryOriginGap (by linarith [hx.1])).differentiableAt.differentiableWithinAt)
      rw [ht₂_zero, sub_zero, eq_div_iff (sub_pos.mpr hgt).ne'] at hmv
      have h1 := hderiv_strictMono ht₂_pos (lt_trans ht₂_pos hξ.1) hξ.1
      nlinarith
  refine ⟨hstrictConv, t₂, ⟨ht₂_pos, ht₂_zero, hd_t₂_pos, ?_⟩, ?_⟩
  · intro A hA
    have hstat : (DiscreteLaw.binaryLaw A).IsStationary A := by
      refine ⟨⟨?_, ?_⟩, ?_, le_rfl, ?_, ?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [DiscreteLaw.binaryLaw] <;> linarith
      · intro i; fin_cases i <;> (dsimp [DiscreteLaw.binaryLaw]; norm_num)
      · intro i; fin_cases i <;> simp [DiscreteLaw.binaryLaw]
      · simp [DiscreteLaw.binaryLaw]
      · intro i
        fin_cases i
        · dsimp [DiscreteLaw.binaryLaw]
          rw [DiscreteLaw.shiftedKKT_even_of_symm (fun j => by fin_cases j <;> simp [DiscreteLaw.binaryLaw])]
          simp [DiscreteLaw.shiftedKKT]
        · simp [DiscreteLaw.binaryLaw, DiscreteLaw.shiftedKKT]
      · intro i hi
        fin_cases i <;> simp [DiscreteLaw.binaryLaw, abs_of_pos hA] at hi
    rw [origin_criterion_iff hA hstat]
    have hS : originFunctional (DiscreteLaw.binaryLaw A) A = binaryOriginGap (A ^ 2) := by
      unfold originFunctional binaryOriginGap
      have hev : Even (DiscreteLaw.binaryLaw A).n := ⟨1, rfl⟩
      rw [if_pos hev, Real.sqrt_sq hA.le]
    rw [hS]
    constructor
    · intro hle
      by_contra hgt; push Not at hgt
      have hsq_gt : t₂ < A ^ 2 := by
        rw [← Real.sq_sqrt ht₂_pos.le]
        exact sq_lt_sq' (by linarith [Real.sqrt_nonneg t₂]) hgt
      linarith [(hg_sign (A ^ 2) (sq_pos_of_pos hA)).2 hsq_gt]
    · intro hle
      have hsq_le : A ^ 2 ≤ t₂ := by
        rw [← Real.sq_sqrt ht₂_pos.le]
        exact pow_le_pow_left₀ hA.le hle 2
      rcases eq_or_lt_of_le hsq_le with heq | hlt
      · rw [heq, ht₂_zero]
      · exact ((hg_sign (A ^ 2) (sq_pos_of_pos hA)).1 hlt).le
  · intro t' ⟨ht'_pos, ht'_zero, _, _⟩
    rcases lt_trichotomy t' t₂ with hlt | rfl | hgt
    · linarith [(hg_sign t' ht'_pos).1 hlt]
    · rfl
    · linarith [(hg_sign t' ht'_pos).2 hgt]

end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport
