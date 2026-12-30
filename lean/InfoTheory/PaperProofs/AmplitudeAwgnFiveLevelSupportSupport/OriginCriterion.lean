import InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupportSupport.ZeroCount
import Mathlib.Analysis.Calculus.Taylor

/-!
# Theorem 1: Universal Scalar Origin Optimality Criterion (`thm:origin-criterion`)

Formalizes all four parts of Theorem 1 in `main.tex`:
For any symmetric `K`-point stationary input `P` on `[-A, A]` (`A > 0`, `K ≥ 2`, `±A ∈ supp(P)`),
define the scalar origin functional:
- `S(P) = G_P(0) = i_P(0) - i_P(A)` for even `K`,
- `S(P) = G_P''(0) = i_P''(0)` for odd `K`.

Then:
1. `origin_criterion_iff`: `(∀ x ∈ Set.Icc (-A) A, G_P x ≤ 0) ↔ S(P) ≤ 0`.
2. `origin_criterion_neg`: If `S(P) < 0`, then `G_P x < 0` for all `x ∈ [-A, A] \ supp(P)` and
   `G_P''(a) < 0` at every interior atom `a ∈ supp(P) ∩ (-A, A)`.
3. `origin_criterion_zero`: If `S(P) = 0`, then `G_P` vanishes at `0` to exact order `2` (with
   `G_P''(0) < 0`) for even `K`, and exact order `4` (with `G_P^{(4)}(0) < 0`) for odd `K`;
   moreover `G_P''(a) < 0` at every nonzero interior atom and `G_P x < 0` for all
   `x ∈ (-A, A) \ (supp(P) ∪ {0})`.
4. `origin_criterion_pos`: If `S(P) > 0`, then `G_P` is strictly positive on `(0, ε)` and strictly
   negative on `(A - ε, A)` for some `ε > 0`, and has a unique sign-changing zero `c ∈ (0, A)`
   (with `G_P ≥ 0` on `(0, c)` and `G_P ≤ 0` on `(c, A)`).
-/

open scoped BigOperators Real
open MeasureTheory Filter

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

/-- The scalar origin functional `S(P)` of Theorem 1. -/
noncomputable def originFunctional (P : DiscreteLaw) (A : ℝ) : ℝ :=
  if Even P.n then P.shiftedKKT A 0 else deriv (deriv (P.shiftedKKT A)) 0

/-! ### Helper lemmas on smoothness, evenness, Taylor sign, and multiplicity budget -/

lemma shiftedKKT_deriv_eq (P : DiscreteLaw) (A : ℝ) :
    deriv (P.shiftedKKT A) = deriv P.infoDensity := by
  ext x
  unfold DiscreteLaw.shiftedKKT
  exact deriv_sub_const (P.infoDensity A)

lemma stationary_min_atom {P : DiscreteLaw} {A : ℝ} (hstat : P.IsStationary A) :
    P.x ⟨0, P.n_pos⟩ = -A := by
  have hrev := (hstat.symm ⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩).1
  have hrev_idx : (⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩ : Fin P.n).rev = ⟨0, P.n_pos⟩ := by
    apply Fin.ext; simp [Fin.rev]; have := P.n_pos; omega
  rw [hrev_idx, hstat.max_atom] at hrev
  exact hrev

lemma iteratedDeriv_even_odd_zero {h : ℝ → ℝ} (heven : ∀ x, h (-x) = h x) :
    ∀ k : ℕ, Odd k → iteratedDeriv k h 0 = 0 := by
  have hsym : ∀ n x, iteratedDeriv n h (-x) = (-1 : ℝ) ^ n * iteratedDeriv n h x := by
    intro n
    induction n with
    | zero => intro x; simp [heven x]
    | succ n ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hcomp : deriv (fun t => iteratedDeriv n h (-t)) x = -deriv (iteratedDeriv n h) (-x) := by
        have := deriv_comp_neg (iteratedDeriv n h) x
        simpa using this
      have hrew : (fun t => iteratedDeriv n h (-t)) = fun t => (-1 : ℝ) ^ n * iteratedDeriv n h t :=
        funext ih
      rw [hrew, deriv_const_mul_field] at hcomp
      rw [pow_succ]; linarith
  intro k ⟨m, hm⟩
  subst hm
  have h0 := hsym (2 * m + 1) 0
  simp only [neg_zero, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_mul] at h0
  linarith

/-- If `h` is smooth, `h c = 0`, `h' c = 0`, and `h'' c > 0`, then `h > 0` on a punctured
    neighborhood of `c`. -/
lemma pos_punctured_nhds_of_deriv2_pos {h : ℝ → ℝ} {c : ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (h0 : h c = 0) (h1 : deriv h c = 0)
    (h2 : 0 < deriv (deriv h) c) :
    ∃ δ > 0, ∀ x, 0 < |x - c| → |x - c| < δ → 0 < h x := by
  have hd2_cont : ContinuousAt (deriv (deriv h)) c :=
    ((hh.continuous_iteratedDeriv 2 (by simp)).congr (fun x => by
      simp [iteratedDeriv_succ, iteratedDeriv_zero])).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hd2_cont (deriv (deriv h) c / 2) (by linarith)
  refine ⟨δ, hδ_pos, fun x hx_ne hx_lt => ?_⟩
  have hpos_d2 : ∀ y ∈ Set.uIcc c x, 0 < deriv (deriv h) y := by
    intro y hy
    have hdist : dist y c < δ := by
      rw [Real.dist_eq]
      rcases le_or_gt c x with hcx | hxc
      · rw [Set.uIcc_of_le hcx] at hy
        rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
        have : x - c = |x - c| := (abs_of_nonneg (sub_nonneg.mpr hcx)).symm
        linarith [hy.2]
      · rw [Set.uIcc_of_ge hxc.le] at hy
        rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
        have : c - x = |x - c| := by rw [abs_of_neg (sub_neg.mpr hxc)]; ring
        linarith [hy.1]
    have hv := hδ hdist
    rw [Real.dist_eq] at hv
    linarith [(abs_lt.mp hv).1]
  have hd1_diff : Differentiable ℝ (deriv h) :=
    fun y => (hh.differentiable_iteratedDeriv 1 (by simp)).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [iteratedDeriv_succ, iteratedDeriv_zero])
  have hh_diff : Differentiable ℝ h := hh.differentiable (by simp)
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hx_ne)) with hlt | hgt
  · -- `x < c`: `deriv h < 0` on `[x, c)`, so `h x > h c = 0`.
    have hd1_neg : ∀ y ∈ Set.Ioo x c, deriv h y < 0 := by
      intro y hy
      obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (deriv h) hy.2
        hd1_diff.continuous.continuousOn hd1_diff.differentiableOn
      rw [h1, zero_sub] at hmv
      have hξ_mem : ξ ∈ Set.uIcc c x := by
        rw [Set.uIcc_of_ge hlt.le]; exact ⟨(lt_trans hy.1 hξ.1).le, hξ.2.le⟩
      have hξ_pos := hpos_d2 ξ hξ_mem
      have hden : 0 < c - y := sub_pos.mpr hy.2
      rw [eq_div_iff hden.ne'] at hmv
      nlinarith
    obtain ⟨η, hη, hmv⟩ := exists_deriv_eq_slope h hlt
      hh_diff.continuous.continuousOn hh_diff.differentiableOn
    rw [h0, zero_sub] at hmv
    have hη_neg := hd1_neg η hη
    have hden : 0 < c - x := sub_pos.mpr hlt
    rw [eq_div_iff hden.ne'] at hmv
    nlinarith
  · -- `c < x`: `deriv h > 0` on `(c, x]`, so `h x > h c = 0`.
    have hd1_pos : ∀ y ∈ Set.Ioo c x, 0 < deriv h y := by
      intro y hy
      obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (deriv h) hy.1
        hd1_diff.continuous.continuousOn hd1_diff.differentiableOn
      rw [h1, sub_zero] at hmv
      have hξ_mem : ξ ∈ Set.uIcc c x := by
        rw [Set.uIcc_of_le hgt.le]; exact ⟨hξ.1.le, (lt_trans hξ.2 hy.2).le⟩
      have hξ_pos := hpos_d2 ξ hξ_mem
      have hden : 0 < y - c := sub_pos.mpr hy.1
      rw [eq_div_iff hden.ne'] at hmv
      nlinarith
    obtain ⟨η, hη, hmv⟩ := exists_deriv_eq_slope h hgt
      hh_diff.continuous.continuousOn hh_diff.differentiableOn
    rw [h0, sub_zero] at hmv
    have hη_pos := hd1_pos η hη
    have hden : 0 < x - c := sub_pos.mpr hgt
    rw [eq_div_iff hden.ne'] at hmv
    nlinarith

lemma neg_punctured_nhds_of_deriv2_neg {h : ℝ → ℝ} {c : ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (h0 : h c = 0) (h1 : deriv h c = 0)
    (h2 : deriv (deriv h) c < 0) :
    ∃ δ > 0, ∀ x, 0 < |x - c| → |x - c| < δ → h x < 0 := by
  have hneg : ContDiff ℝ (⊤ : ℕ∞) (fun x => -h x) := hh.neg
  have h0' : (-h c) = 0 := by simp [h0]
  have h1' : deriv (fun x => -h x) c = 0 := by rw [deriv.fun_neg, h1, neg_zero]
  have h2' : 0 < deriv (deriv (fun x => -h x)) c := by
    have heq : deriv (fun x => -h x) = fun x => -deriv h x := funext fun x => deriv.fun_neg
    rw [heq, deriv.fun_neg]; linarith
  obtain ⟨δ, hδ, hpos⟩ := pos_punctured_nhds_of_deriv2_pos hneg h0' h1' h2'
  exact ⟨δ, hδ, fun x h1 h2 => by linarith [hpos x h1 h2]⟩

lemma contDiff_top_deriv {h : ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv h) := by
  refine contDiff_infty.mpr fun n => ?_
  have h1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) h := by
    refine hh.of_le ?_
    have : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    simpa [Nat.cast_add, Nat.cast_one] using this
  exact (contDiff_succ_iff_deriv.mp h1).2.2

/-- Even fourth-order sign: if `h` is smooth, `h^{(k)}(c) = 0` for `k < 4`, and `h^{(4)}(c) > 0`,
    then `h > 0` on a punctured neighborhood of `c`. -/
lemma pos_punctured_nhds_of_deriv4_pos {h : ℝ → ℝ} {c : ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hvan : VanishesToOrder h c 4)
    (h4 : 0 < iteratedDeriv 4 h c) :
    ∃ δ > 0, ∀ x, 0 < |x - c| → |x - c| < δ → 0 < h x := by
  have hh2 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 h) := by
    have heq : iteratedDeriv 2 h = deriv (deriv h) := by
      ext x; simp [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [heq]
    exact contDiff_top_deriv (contDiff_top_deriv hh)
  have h20 : iteratedDeriv 2 h c = 0 := hvan 2 (by omega)
  have h21 : deriv (iteratedDeriv 2 h) c = 0 := by
    rw [← iteratedDeriv_succ]; exact hvan 3 (by omega)
  have h22 : 0 < deriv (deriv (iteratedDeriv 2 h)) c := by
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]; exact h4
  obtain ⟨δ, hδ, hpos2⟩ := pos_punctured_nhds_of_deriv2_pos hh2 h20 h21 h22
  have h0 : h c = 0 := by simpa using hvan 0 (by omega)
  have h1 : deriv h c = 0 := by simpa [iteratedDeriv_one] using hvan 1 (by omega)
  have hd1_diff : Differentiable ℝ (deriv h) :=
    fun y => (hh.differentiable_iteratedDeriv 1 (by simp)).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [iteratedDeriv_succ, iteratedDeriv_zero])
  have hh_diff : Differentiable ℝ h := hh.differentiable (by simp)
  refine ⟨δ, hδ, fun x hx_ne hx_lt => ?_⟩
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hx_ne)) with hlt | hgt
  · have hd1_neg : ∀ y ∈ Set.Ioo x c, deriv h y < 0 := by
      intro y hy
      obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (deriv h) hy.2
        hd1_diff.continuous.continuousOn hd1_diff.differentiableOn
      rw [h1, zero_sub] at hmv
      have hξ_pos : 0 < deriv (deriv h) ξ := by
        have heq : deriv (deriv h) ξ = iteratedDeriv 2 h ξ := by
          simp [iteratedDeriv_succ, iteratedDeriv_zero]
        rw [heq]
        refine hpos2 ξ (abs_pos.mpr (sub_ne_zero.mpr hξ.2.ne)) ?_
        rw [abs_of_neg (sub_neg.mpr hξ.2)]
        rw [abs_of_neg (sub_neg.mpr hlt)] at hx_lt
        linarith [hy.1, hξ.1]
      have hden : 0 < c - y := sub_pos.mpr hy.2
      rw [eq_div_iff hden.ne'] at hmv
      nlinarith
    obtain ⟨η, hη, hmv⟩ := exists_deriv_eq_slope h hlt
      hh_diff.continuous.continuousOn hh_diff.differentiableOn
    rw [h0, zero_sub] at hmv
    have hden : 0 < c - x := sub_pos.mpr hlt
    rw [eq_div_iff hden.ne'] at hmv
    nlinarith [hd1_neg η hη]
  · have hd1_pos : ∀ y ∈ Set.Ioo c x, 0 < deriv h y := by
      intro y hy
      obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (deriv h) hy.1
        hd1_diff.continuous.continuousOn hd1_diff.differentiableOn
      rw [h1, sub_zero] at hmv
      have hξ_pos : 0 < deriv (deriv h) ξ := by
        have heq : deriv (deriv h) ξ = iteratedDeriv 2 h ξ := by
          simp [iteratedDeriv_succ, iteratedDeriv_zero]
        rw [heq]
        refine hpos2 ξ (abs_pos.mpr (sub_ne_zero.mpr hξ.1.ne')) ?_
        rw [abs_of_pos (sub_pos.mpr hξ.1)]
        rw [abs_of_pos (sub_pos.mpr hgt)] at hx_lt
        linarith [hy.2, hξ.2]
      have hden : 0 < y - c := sub_pos.mpr hy.1
      rw [eq_div_iff hden.ne'] at hmv
      nlinarith
    obtain ⟨η, hη, hmv⟩ := exists_deriv_eq_slope h hgt
      hh_diff.continuous.continuousOn hh_diff.differentiableOn
    rw [h0, sub_zero] at hmv
    have hden : 0 < x - c := sub_pos.mpr hgt
    rw [eq_div_iff hden.ne'] at hmv
    nlinarith [hd1_pos η hη]

/-- If `P` is a symmetric stationary input on `[-A, A]` with `A > 0`, then `G_P'(A) > 0`. -/
lemma deriv_shiftedKKT_pos_at_A {P : DiscreteLaw} {A : ℝ} (hA : 0 < A)
    (hstat : P.IsStationary A) : 0 < deriv (P.shiftedKKT A) A := by
  rw [shiftedKKT_deriv_eq, (P.hasDerivAt_infoDensity A).deriv]
  have hx0 : P.x ⟨0, P.n_pos⟩ = -A := stationary_min_atom hstat
  have hx_le : ∀ i : Fin P.n, P.x i ≤ A := by
    intro i
    have hle : i ≤ ⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩ := by
      simp [Fin.le_def]; omega
    rw [← hstat.max_atom]
    exact hstat.canonical.1.monotone hle
  -- Strictly `P.postMean y < A` for all `y : ℝ`, because `-A < A` carries positive mass `P.w 0 > 0`.
  have hpm_lt : ∀ y : ℝ, P.postMean y < A := by
    intro y
    unfold DiscreteLaw.postMean
    rw [div_lt_iff₀ (P.MFun_pos y)]
    unfold DiscreteLaw.MFunDeriv DiscreteLaw.MFun
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, P.n_pos⟩, Finset.mem_univ _, ?_⟩
    · have h1 := hx_le i
      have h2 : 0 ≤ P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2) :=
        mul_nonneg (P.w_nonneg i) (Real.exp_pos _).le
      calc P.w i * P.x i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)
          = P.x i * (P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)) := by ring
        _ ≤ A * (P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h1 h2
    · rw [hx0]
      have h2 : 0 < P.w ⟨0, P.n_pos⟩ * Real.exp ((-A) * y - (-A) ^ 2 / 2) :=
        mul_pos (hstat.canonical.2 _) (Real.exp_pos _)
      nlinarith
  have hdiff : A - ∫ z : ℝ, stdGauss z * P.postMean (A + z) =
      ∫ z : ℝ, stdGauss z * (A - P.postMean (A + z)) := by
    have h1 : Integrable (fun z : ℝ => A * stdGauss z) volume := integrable_stdGauss.const_mul A
    have h2 := P.integrable_stdGauss_mul_postMean A
    have hrew : (fun z : ℝ => stdGauss z * (A - P.postMean (A + z))) =
        fun z => A * stdGauss z - stdGauss z * P.postMean (A + z) := by ext z; ring
    rw [hrew, integral_sub h1 h2, integral_const_mul, integral_stdGauss, mul_one]
  rw [hdiff]
  have hcont : Continuous (fun z : ℝ => stdGauss z * (A - P.postMean (A + z))) := by
    have hpm : Continuous (fun z : ℝ => P.postMean (A + z)) := by
      unfold DiscreteLaw.postMean
      exact (P.continuous_MFunDeriv.comp (continuous_const.add continuous_id)).div
        (P.continuous_MFun.comp (continuous_const.add continuous_id))
        (fun z => (P.MFun_pos _).ne')
    exact continuous_stdGauss.mul (continuous_const.sub hpm)
  have hint : Integrable (fun z : ℝ => stdGauss z * (A - P.postMean (A + z))) volume := by
    have hrew : (fun z : ℝ => stdGauss z * (A - P.postMean (A + z))) =
        fun z => A * stdGauss z - stdGauss z * P.postMean (A + z) := by ext z; ring
    rw [hrew]
    exact (integrable_stdGauss.const_mul A).sub (P.integrable_stdGauss_mul_postMean A)
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun z => mul_nonneg (stdGauss_nonneg z) (sub_nonneg.mpr (hpm_lt _).le))
    (mul_pos (stdGauss_pos 0) (sub_pos.mpr (hpm_lt (A + 0)))).ne'

/-- Near `A⁻`, `G_P(x) < 0`. -/
lemma shiftedKKT_neg_near_A {P : DiscreteLaw} {A : ℝ} (hA : 0 < A) (hstat : P.IsStationary A) :
    ∃ ε > 0, ε < A ∧ ∀ x ∈ Set.Ioo (A - ε) A, P.shiftedKKT A x < 0 := by
  have hdpos := deriv_shiftedKKT_pos_at_A hA hstat
  have hsmooth := (shiftedKKT_zeros_le hstat.canonical A).1
  have hGA : P.shiftedKKT A A = 0 := by unfold DiscreteLaw.shiftedKKT; ring
  have hd_cont : ContinuousAt (deriv (P.shiftedKKT A)) A :=
    (hsmooth.continuous_deriv (by simp)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hd_cont (deriv (P.shiftedKKT A) A / 2)
    (by linarith)
  refine ⟨min δ (A / 2), lt_min hδ_pos (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    fun x ⟨hx1, hx2⟩ => ?_⟩
  have hh_diff : Differentiable ℝ (P.shiftedKKT A) := hsmooth.differentiable (by simp)
  obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (P.shiftedKKT A) hx2
    hh_diff.continuous.continuousOn hh_diff.differentiableOn
  rw [hGA, zero_sub] at hmv
  have hdist : dist ξ A < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
    have : A - δ ≤ A - min δ (A / 2) := by linarith [min_le_left δ (A / 2)]
    linarith [hξ.1]
  have hv := hδ hdist
  rw [Real.dist_eq] at hv
  have hξ_pos : 0 < deriv (P.shiftedKKT A) ξ := by linarith [(abs_lt.mp hv).1]
  have hden : 0 < A - x := sub_pos.mpr hx2
  rw [eq_div_iff hden.ne'] at hmv
  nlinarith

/-- Base multiplicity assigned to each atom `P.x i`: `1` at `±A` and `2` at interior atoms. -/
def baseAtomMult (P : DiscreteLaw) (i : Fin P.n) : ℕ :=
  if i.1 = 0 ∨ i.1 = P.n - 1 then 1 else 2

lemma sum_baseAtomMult {P : DiscreteLaw} (hn : 2 ≤ P.n) :
    ∑ i : Fin P.n, baseAtomMult P i = 2 * P.n - 2 := by
  have h : ∑ i : Fin P.n, baseAtomMult P i + 2 = ∑ _i : Fin P.n, 2 := by
    have h0 : (⟨0, by omega⟩ : Fin P.n) ≠ ⟨P.n - 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    have hrew : ∑ i : Fin P.n, (2 - baseAtomMult P i) = 2 := by
      have hsupp : ∀ i : Fin P.n, 2 - baseAtomMult P i =
          if i = ⟨0, by omega⟩ ∨ i = ⟨P.n - 1, by omega⟩ then 1 else 0 := by
        intro i
        unfold baseAtomMult
        by_cases h1 : i.1 = 0 ∨ i.1 = P.n - 1
        · have h2 : i = ⟨0, by omega⟩ ∨ i = ⟨P.n - 1, by omega⟩ := by
            rcases h1 with h1 | h1
            · left; exact Fin.ext h1
            · right; exact Fin.ext h1
          simp [h1, h2]
        · have h2 : ¬ (i = ⟨0, by omega⟩ ∨ i = ⟨P.n - 1, by omega⟩) := by
            rintro (rfl | rfl) <;> simp at h1
          simp [h1, h2]
      simp_rw [hsupp]
      have hpair : (Finset.univ.filter (fun i : Fin P.n =>
          i = ⟨0, by omega⟩ ∨ i = ⟨P.n - 1, by omega⟩)) =
          {⟨0, by omega⟩, ⟨P.n - 1, by omega⟩} := by
        ext i; simp
      rw [Finset.sum_boole, hpair, Finset.card_pair h0]
      rfl
    have hle : ∀ i : Fin P.n, baseAtomMult P i ≤ 2 := fun i => by
      unfold baseAtomMult; split_ifs <;> omega
    have hadd : ∑ i : Fin P.n, (baseAtomMult P i + (2 - baseAtomMult P i)) = ∑ _i : Fin P.n, 2 :=
      Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
    rw [Finset.sum_add_distrib, hrew] at hadd
    exact hadd
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at h
  omega

lemma stationary_base_vanishes {P : DiscreteLaw} {A : ℝ} (hA : 0 < A) (hstat : P.IsStationary A)
    (i : Fin P.n) : VanishesToOrder (P.shiftedKKT A) (P.x i) (baseAtomMult P i) := by
  unfold baseAtomMult
  by_cases hbd : i.1 = 0 ∨ i.1 = P.n - 1
  · simp only [hbd, ↓reduceIte]
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simpa using hstat.kkt_eq i
  · simp only [hbd, ↓reduceIte]
    have hlt : |P.x i| < A := by
      have hi0 : (⟨0, P.n_pos⟩ : Fin P.n) < i := by
        simp only [Fin.lt_def]; omega
      have hin : i < ⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩ := by
        simp only [Fin.lt_def]; omega
      have hrev := stationary_min_atom hstat
      have h1 : -A < P.x i := by rw [← hrev]; exact hstat.canonical.1 hi0
      have h2 : P.x i < A := by rw [← hstat.max_atom]; exact hstat.canonical.1 hin
      exact abs_lt.mpr ⟨h1, h2⟩
    intro k hk
    interval_cases k
    · simpa using hstat.kkt_eq i
    · simpa [iteratedDeriv_one] using hstat.kkt_deriv i hlt

/-- **Multiplicity budget**: For any finite set `S ⊆ ℝ` and multiplicity assignment `m : ℝ → ℕ`
    such that `G_P` vanishes to order `m x` at every `x ∈ S`, we have `∑ x ∈ S, m x ≤ 2 * P.n`. -/
lemma sum_mult_le_two_n {P : DiscreteLaw} {A : ℝ} (hstat : P.IsStationary A)
    (S : Finset ℝ) (m : ℝ → ℕ) (hvan : ∀ x ∈ S, VanishesToOrder (P.shiftedKKT A) x (m x)) :
    ∑ x ∈ S, m x ≤ 2 * P.n := by
  classical
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  obtain ⟨s', u', c', hu'_sm, hc'_pos, hrel, hsum_eq⟩ :=
    exists_strictMono_pos_of_nonneg (fun j => (e j).1) (fun j => m (e j).1)
      (fun a b hab => e.strictMono hab)
  have hvan' : ∀ j, VanishesToOrder (P.shiftedKKT A) (u' j) (c' j) := by
    intro j
    obtain ⟨idx, h1, h2⟩ := hrel j
    rw [h1, h2]
    exact hvan (e idx).1 (e idx).2
  have hle := (shiftedKKT_zeros_le hstat.canonical A).2 s' u' c' hu'_sm hc'_pos hvan'
  rw [hsum_eq] at hle
  have hS : ∑ j : Fin S.card, m (e j).1 = ∑ x ∈ S, m x := by
    calc ∑ j : Fin S.card, m (e j).1
        = ∑ x : S, m x.1 := Equiv.sum_comp e.toEquiv (fun x : S => m x.1)
      _ = ∑ x ∈ S, m x := Finset.sum_coe_sort S m
  rwa [hS] at hle

/-- **Extra multiplicity budget**: Let `T` be a finite set of points with extra multiplicity
    `Δ : ℝ → ℕ` such that at each `x ∈ T`, `G_P` vanishes to order `base(x) + Δ x` (where `base(x)`
    is `baseAtomMult P i` if `x = P.x i`, and `0` otherwise). Then `∑ x ∈ T, Δ x ≤ 2`. -/
lemma sum_extra_mult_le_two {P : DiscreteLaw} {A : ℝ} (hA : 0 < A) (hstat : P.IsStationary A)
    (T : Finset ℝ) (Δ : ℝ → ℕ)
    (hΔ_nonatom : ∀ x ∈ T, (∀ i, P.x i ≠ x) → VanishesToOrder (P.shiftedKKT A) x (Δ x))
    (hΔ_atom : ∀ i : Fin P.n, P.x i ∈ T →
      VanishesToOrder (P.shiftedKKT A) (P.x i) (baseAtomMult P i + Δ (P.x i))) :
    ∑ x ∈ T, Δ x ≤ 2 := by
  classical
  let atoms : Finset ℝ := Finset.univ.image P.x
  let S : Finset ℝ := atoms ∪ T
  let base : ℝ → ℕ := fun x =>
    if h : ∃ i : Fin P.n, P.x i = x then baseAtomMult P (Classical.choose h) else 0
  let m : ℝ → ℕ := fun x => base x + (if x ∈ T then Δ x else 0)
  have hbase_atom : ∀ i : Fin P.n, base (P.x i) = baseAtomMult P i := by
    intro i
    have hex : ∃ j : Fin P.n, P.x j = P.x i := ⟨i, rfl⟩
    dsimp only [base]
    rw [dif_pos hex]
    have hch : Classical.choose hex = i := hstat.canonical.1.injective (Classical.choose_spec hex)
    rw [hch]
  have hvan : ∀ x ∈ S, VanishesToOrder (P.shiftedKKT A) x (m x) := by
    intro x hx
    dsimp only [m]
    by_cases hex : ∃ i : Fin P.n, P.x i = x
    · obtain ⟨i, rfl⟩ := hex
      rw [hbase_atom i]
      by_cases hxT : P.x i ∈ T
      · simp only [hxT, ↓reduceIte]
        exact hΔ_atom i hxT
      · simp only [hxT, ↓reduceIte, add_zero]
        exact stationary_base_vanishes hA hstat i
    · have hb0 : base x = 0 := by dsimp only [base]; rw [dif_neg hex]
      rw [hb0, zero_add]
      have hxT : x ∈ T := by
        rcases Finset.mem_union.mp hx with ha | ht
        · exfalso
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
          exact hex ⟨i, hi⟩
        · exact ht
      simp only [hxT, ↓reduceIte]
      exact hΔ_nonatom x hxT (fun i hi => hex ⟨i, hi⟩)
  have hle := sum_mult_le_two_n hstat S m hvan
  have hsum_m : ∑ x ∈ S, m x = (2 * P.n - 2) + ∑ x ∈ T, Δ x := by
    dsimp only [m]
    rw [Finset.sum_add_distrib]
    congr 1
    · calc ∑ x ∈ S, base x
          = ∑ x ∈ atoms, base x := by
            refine (Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_).symm
            dsimp only [base]
            rw [dif_neg]
            rintro ⟨i, rfl⟩
            exact hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        _ = ∑ i : Fin P.n, base (P.x i) :=
            Finset.sum_image (fun a _ b _ hab => hstat.canonical.1.injective hab)
        _ = ∑ i : Fin P.n, baseAtomMult P i := Finset.sum_congr rfl fun i _ => hbase_atom i
        _ = 2 * P.n - 2 := sum_baseAtomMult hstat.n_ge_two
    · rw [← Finset.sum_filter]
      have hfilt : S.filter (fun x => x ∈ T) = T := by
        ext x; simp [S]
      rw [hfilt]
  rw [hsum_m] at hle
  have := hstat.n_ge_two
  omega

/-- Parity characterization of `0 ∈ supp(P)` for a symmetric canonical `P`. -/
lemma zero_mem_atoms_iff_odd {P : DiscreteLaw} {A : ℝ} (hstat : P.IsStationary A) :
    (∃ i : Fin P.n, P.x i = 0) ↔ Odd P.n := by
  constructor
  · rintro ⟨i, hi⟩
    have hrev := (hstat.symm i).1
    rw [hi, neg_zero] at hrev
    have heq : i.rev = i := hstat.canonical.1.injective (hrev.trans hi.symm)
    have hval : P.n - (i.1 + 1) = i.1 := by simpa [Fin.rev] using congrArg Fin.val heq
    exact ⟨i.1, by omega⟩
  · rintro ⟨k, hk⟩
    let mid : Fin P.n := ⟨k, by omega⟩
    have hrev_mid : mid.rev = mid := by
      apply Fin.ext; dsimp [mid, Fin.rev]; omega
    have hsym := (hstat.symm mid).1
    rw [hrev_mid] at hsym
    exact ⟨mid, by linarith⟩

/-- Crossing lemma: if `h` is smooth, `h a < 0 < h b` (or `h a > 0 > h b`) with `a < b`, then
    there exists `c ∈ (a, b)` such that `h c = 0`, and if `h' c = 0` then `h'' c = 0`. -/
lemma exists_crossing_in_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hab : a < b) (hsign : h a * h b < 0) :
    ∃ c ∈ Set.Ioo a b, h c = 0 ∧ (deriv h c = 0 → deriv (deriv h) c = 0) := by
  have hpos_case : ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → f a < 0 → 0 < f b →
      ∃ c ∈ Set.Ioo a b, f c = 0 ∧ (deriv f c = 0 → deriv (deriv f) c = 0) := by
    intro f hf hfa hfb
    let S : Set ℝ := {x : ℝ | x ∈ Set.Icc a b ∧ 0 < f x}
    have hS_ne : S.Nonempty := ⟨b, ⟨hab.le, le_rfl⟩, hfb⟩
    have hS_bdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
    let c : ℝ := sInf S
    have hca : a ≤ c := le_csInf hS_ne fun x hx => hx.1.1
    have hcb : c ≤ b := csInf_le hS_bdd ⟨⟨hab.le, le_rfl⟩, hfb⟩
    have hfc_ge : 0 ≤ f c := by
      by_contra hneg; push Not at hneg
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuous.continuousAt (-f c / 2) (by linarith)
      obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right c hδ)
      have hxge : c ≤ x := csInf_le hS_bdd hxS
      have hdist : dist x c < δ := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxge)]; linarith
      have hv := hball hdist
      rw [Real.dist_eq] at hv
      linarith [(abs_lt.mp hv).2, hxS.2]
    have hfc_le : f c ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hca_lt : a < c := lt_of_le_of_ne hca (fun h => by rw [← h] at hpos; linarith)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuous.continuousAt (f c / 2) (by linarith)
      let x₀ := max a (c - δ / 2)
      have hx₀_lt : x₀ < c := max_lt hca_lt (by linarith)
      have hx₀_ge : a ≤ x₀ := le_max_left _ _
      have hdist : dist x₀ c < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx₀_lt)]
        have : c - δ / 2 ≤ x₀ := le_max_right _ _
        linarith
      have hv := hball hdist
      rw [Real.dist_eq] at hv
      have hfx₀ : 0 < f x₀ := by linarith [(abs_lt.mp hv).1]
      have hle : c ≤ x₀ := csInf_le hS_bdd ⟨⟨hx₀_ge, hx₀_lt.le.trans hcb⟩, hfx₀⟩
      linarith
    have hfc : f c = 0 := le_antisymm hfc_le hfc_ge
    have hca_lt : a < c := lt_of_le_of_ne hca (fun h => by rw [← h] at hfc; linarith)
    have hcb_lt : c < b := lt_of_le_of_ne hcb (fun h => by rw [h] at hfc; linarith)
    refine ⟨c, ⟨hca_lt, hcb_lt⟩, hfc, fun hd1 => ?_⟩
    by_contra hd2
    rcases lt_or_gt_of_ne hd2 with hneg2 | hpos2
    · obtain ⟨δ, hδ, hneg_nhds⟩ := neg_punctured_nhds_of_deriv2_neg hf hfc hd1 hneg2
      obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right c hδ)
      have hxge : c ≤ x := csInf_le hS_bdd hxS
      have hx_ne : x ≠ c := by rintro rfl; linarith [hxS.2]
      have hx_gt : c < x := lt_of_le_of_ne hxge hx_ne.symm
      have hnegx := hneg_nhds x (abs_pos.mpr (sub_ne_zero.mpr hx_ne))
        (by rw [abs_of_pos (sub_pos.mpr hx_gt)]; linarith)
      linarith [hxS.2]
    · obtain ⟨δ, hδ, hpos_nhds⟩ := pos_punctured_nhds_of_deriv2_pos hf hfc hd1 hpos2
      let x₀ := max a (c - δ / 2)
      have hx₀_lt : x₀ < c := max_lt hca_lt (by linarith)
      have hx₀_ge : a ≤ x₀ := le_max_left _ _
      have hdist : |x₀ - c| < δ := by
        rw [abs_of_neg (sub_neg.mpr hx₀_lt)]
        have : c - δ / 2 ≤ x₀ := le_max_right _ _
        linarith
      have hfx₀ := hpos_nhds x₀ (abs_pos.mpr (sub_ne_zero.mpr hx₀_lt.ne)) hdist
      have hle : c ≤ x₀ := csInf_le hS_bdd ⟨⟨hx₀_ge, hx₀_lt.le.trans hcb⟩, hfx₀⟩
      linarith
  rcases mul_neg_iff.mp hsign with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · obtain ⟨c, hc, h0, hd⟩ := hpos_case (fun x => -h x) hh.neg (by linarith) (by linarith)
    refine ⟨c, hc, by linarith, fun hd1 => ?_⟩
    have hd1' : deriv (fun x => -h x) c = 0 := by rw [deriv.fun_neg, hd1, neg_zero]
    have hd2' := hd hd1'
    have heq : deriv (fun x => -h x) = fun x => -deriv h x := funext fun x => deriv.fun_neg
    rw [heq, deriv.fun_neg] at hd2'
    linarith
  · exact hpos_case h hh hneg hpos

/-- Helper: a point `c ∈ (0, A)` with `G_P c = 0` and `(G_P' c = 0 → G_P'' c = 0)` contributes
    at least `+1` extra multiplicity (both at `c` and at `-c`). -/
lemma crossing_extra_vanishes {P : DiscreteLaw} {A : ℝ} (hA : 0 < A) (hstat : P.IsStationary A)
    {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < A)
    (h0 : P.shiftedKKT A c = 0)
    (hd : deriv (P.shiftedKKT A) c = 0 → deriv (deriv (P.shiftedKKT A)) c = 0) :
    (∀ i, P.x i ≠ c → True) ∧
    (∀ i, P.x i = c → VanishesToOrder (P.shiftedKKT A) c (baseAtomMult P i + 1)) := by
  refine ⟨fun _ _ => trivial, fun i hi => ?_⟩
  have hlt : |P.x i| < A := by rw [hi, abs_of_pos hc_pos]; exact hc_lt
  have hnbd : ¬ (i.1 = 0 ∨ i.1 = P.n - 1) := by
    rintro (h0i | hni)
    · have hi0 : i = ⟨0, P.n_pos⟩ := Fin.ext h0i
      rw [hi0, stationary_min_atom hstat] at hi; linarith
    · have hin : i = ⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩ := Fin.ext hni
      rw [hin, hstat.max_atom] at hi; linarith
  have hbm : baseAtomMult P i = 2 := by unfold baseAtomMult; simp [hnbd]
  rw [hbm]
  have hd1 : deriv (P.shiftedKKT A) c = 0 := by rw [← hi]; exact hstat.kkt_deriv i hlt
  have hd2 : deriv (deriv (P.shiftedKKT A)) c = 0 := hd hd1
  intro k hk
  interval_cases k
  · simpa using h0
  · simpa [iteratedDeriv_one] using hd1
  · simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hd2

/-- Symmetry of `VanishesToOrder` for even functions. -/
lemma vanishesToOrder_neg_of_even {h : ℝ → ℝ} (heven : ∀ x, h (-x) = h x) {c : ℝ} {m : ℕ}
    (hvan : VanishesToOrder h c m) : VanishesToOrder h (-c) m := by
  have hsym : ∀ n x, iteratedDeriv n h (-x) = (-1 : ℝ) ^ n * iteratedDeriv n h x := by
    intro n
    induction n with
    | zero => intro x; simp [heven x]
    | succ n ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hcomp : deriv (fun t => iteratedDeriv n h (-t)) x = -deriv (iteratedDeriv n h) (-x) := by
        simpa using deriv_comp_neg (iteratedDeriv n h) x
      have hrew : (fun t => iteratedDeriv n h (-t)) = fun t => (-1 : ℝ) ^ n * iteratedDeriv n h t :=
        funext ih
      rw [hrew, deriv_const_mul_field] at hcomp
      rw [pow_succ]; linarith
  intro k hk
  rw [hsym k c, hvan k hk, mul_zero]

/-! ### Theorem 1 Parts 2, 3, 4, and 1 -/

/-- Theorem 1(2): If `S(P) < 0`, then `G_P(x) < 0` for all `x ∈ [-A, A] \ supp(P)` and
    `G_P''(a) < 0` at every interior atom `a`. -/
theorem origin_criterion_neg {P : DiscreteLaw} {A : ℝ} (hA : 0 < A) (hstat : P.IsStationary A)
    (hS : originFunctional P A < 0) :
    (∀ x ∈ Set.Icc (-A) A, (∀ i, P.x i ≠ x) → P.shiftedKKT A x < 0) ∧
    (∀ i : Fin P.n, |P.x i| < A → deriv (deriv (P.shiftedKKT A)) (P.x i) < 0) := by
  have hsmooth := (shiftedKKT_zeros_le hstat.canonical A).1
  have heven : ∀ x, P.shiftedKKT A (-x) = P.shiftedKKT A x :=
    DiscreteLaw.shiftedKKT_even_of_symm hstat.symm A
  -- Step 1: `G_P < 0` on `(0, δ₁)` for some `δ₁ > 0`.
  have hneg_zero : ∃ δ₁ > 0, δ₁ < A ∧ ∀ x ∈ Set.Ioo 0 δ₁, P.shiftedKKT A x < 0 := by
    unfold originFunctional at hS
    by_cases hpar : Even P.n
    · rw [if_pos hpar] at hS
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hsmooth.continuous.continuousAt
        (-P.shiftedKKT A 0 / 2) (by linarith)
      refine ⟨min δ (A / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
        fun x ⟨hx1, hx2⟩ => ?_⟩
      have hdist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx1]
        exact lt_of_lt_of_le hx2 (min_le_left _ _)
      have hv := hball hdist
      rw [Real.dist_eq] at hv
      linarith [(abs_lt.mp hv).2]
    · rw [if_neg hpar] at hS
      have hodd : Odd P.n := Nat.not_even_iff_odd.mp hpar
      obtain ⟨i₀, hi₀⟩ := (zero_mem_atoms_iff_odd hstat).mpr hodd
      have hG0 : P.shiftedKKT A 0 = 0 := by have h := hstat.kkt_eq i₀; rwa [hi₀] at h
      have hG1 : deriv (P.shiftedKKT A) 0 = 0 := by
        simpa [iteratedDeriv_one] using iteratedDeriv_even_odd_zero heven 1 odd_one
      obtain ⟨δ, hδ, hneg⟩ := neg_punctured_nhds_of_deriv2_neg hsmooth hG0 hG1 hS
      refine ⟨min δ (A / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
        fun x ⟨hx1, hx2⟩ => ?_⟩
      exact hneg x (by rw [sub_zero, abs_of_pos hx1]; exact hx1)
        (by rw [sub_zero, abs_of_pos hx1]; exact lt_of_lt_of_le hx2 (min_le_left _ _))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hneg_0⟩ := hneg_zero
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lt, hneg_A⟩ := shiftedKKT_neg_near_A hA hstat
  -- Step 2: `G_P(x) ≤ 0` on `(0, A)` (else two crossings + reflection give 4 extra multiplicities > 2).
  have hle_pos : ∀ x ∈ Set.Ioo 0 A, P.shiftedKKT A x ≤ 0 := by
    intro x ⟨hx0, hxA⟩
    by_contra hpos; push Not at hpos
    let a₁ := min (δ₁ / 2) (x / 2)
    let b₁ := max (A - δ₂ / 2) ((x + A) / 2)
    have ha₁_lt : a₁ < x := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have ha₁_pos : 0 < a₁ := lt_min (by linarith) (by linarith)
    have hGa₁ : P.shiftedKKT A a₁ < 0 := hneg_0 a₁ ⟨ha₁_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hb₁_gt : x < b₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hb₁_lt : b₁ < A := max_lt (by linarith) (by linarith)
    have hGb₁ : P.shiftedKKT A b₁ < 0 := hneg_A b₁ ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hb₁_lt⟩
    obtain ⟨c₁, ⟨hc₁1, hc₁2⟩, hGc₁, hdc₁⟩ :=
      exists_crossing_in_Ioo hsmooth ha₁_lt (mul_neg_of_neg_of_pos hGa₁ hpos)
    obtain ⟨c₂, ⟨hc₂1, hc₂2⟩, hGc₂, hdc₂⟩ :=
      exists_crossing_in_Ioo hsmooth hb₁_gt (mul_neg_of_pos_of_neg hpos hGb₁)
    have hc₁_pos : 0 < c₁ := lt_trans ha₁_pos hc₁1
    have hc₁_lt_c₂ : c₁ < c₂ := lt_trans hc₁2 hc₂1
    have hc₂_lt_A : c₂ < A := lt_trans hc₂2 hb₁_lt
    -- Four distinct points `{-c₂, -c₁, c₁, c₂}` each give `+1` extra multiplicity -> `4 ≤ 2`, contradiction!
    let T : Finset ℝ := {-c₂, -c₁, c₁, c₂}
    have hcard : T.card = 4 := by
      have h1 : -c₂ ∉ ({-c₁, c₁, c₂} : Finset ℝ) := by simp; constructor <;> [linarith; constructor <;> linarith]
      have h2 : -c₁ ∉ ({c₁, c₂} : Finset ℝ) := by simp; constructor <;> linarith
      have h3 : c₁ ∉ ({c₂} : Finset ℝ) := by simp; linarith
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_singleton]
    have hbud := sum_extra_mult_le_two hA hstat T (fun _ => 1)
      (fun u hu _ => by
        have hGu : P.shiftedKKT A u = 0 := by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · rw [heven]; exact hGc₂
          · rw [heven]; exact hGc₁
          · exact hGc₁
          · exact hGc₂
        intro k hk; have hk0 : k = 0 := by omega
        subst hk0; simpa using hGu)
      (fun i hi => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h | h | h
        · have hrev_bm : baseAtomMult P i = baseAtomMult P i.rev := by
            unfold baseAtomMult
            have h1 : (i.1 = 0 ∨ i.1 = P.n - 1) ↔ (i.rev.1 = 0 ∨ i.rev.1 = P.n - 1) := by
              simp [Fin.rev]; omega
            simp [h1]
          have hri : P.x i.rev = c₂ := by rw [(hstat.symm i).1, h, neg_neg]
          have hv := (crossing_extra_vanishes hA hstat (lt_trans hc₁_pos hc₁_lt_c₂) hc₂_lt_A hGc₂ hdc₂).2 i.rev hri
          rw [h, hrev_bm]; exact vanishesToOrder_neg_of_even heven hv
        · have hrev_bm : baseAtomMult P i = baseAtomMult P i.rev := by
            unfold baseAtomMult
            have h1 : (i.1 = 0 ∨ i.1 = P.n - 1) ↔ (i.rev.1 = 0 ∨ i.rev.1 = P.n - 1) := by
              simp [Fin.rev]; omega
            simp [h1]
          have hri : P.x i.rev = c₁ := by rw [(hstat.symm i).1, h, neg_neg]
          have hv := (crossing_extra_vanishes hA hstat hc₁_pos (lt_trans hc₁_lt_c₂ hc₂_lt_A) hGc₁ hdc₁).2 i.rev hri
          rw [h, hrev_bm]; exact vanishesToOrder_neg_of_even heven hv
        · rw [h]
          exact (crossing_extra_vanishes hA hstat hc₁_pos (lt_trans hc₁_lt_c₂ hc₂_lt_A) hGc₁ hdc₁).2 i h
        · rw [h]
          exact (crossing_extra_vanishes hA hstat (lt_trans hc₁_pos hc₁_lt_c₂) hc₂_lt_A hGc₂ hdc₂).2 i h)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hbud
    omega
  -- Now `G_P ≤ 0` on all of `[-A, A]`.
  have hle_all : ∀ x ∈ Set.Icc (-A) A, P.shiftedKKT A x ≤ 0 := by
    intro x ⟨hx1, hx2⟩
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [← heven x]
      rcases eq_or_lt_of_le hx1 with rfl | hlt'
      · simp [DiscreteLaw.shiftedKKT]
      · exact hle_pos (-x) ⟨by linarith, by linarith⟩
    · by_cases hpar : Even P.n
      · unfold originFunctional at hS; rw [if_pos hpar] at hS; exact hS.le
      · obtain ⟨i₀, hi₀⟩ := (zero_mem_atoms_iff_odd hstat).mpr (Nat.not_even_iff_odd.mp hpar)
        have h := hstat.kkt_eq i₀; rw [hi₀] at h; exact h.le
    · rcases eq_or_lt_of_le hx2 with rfl | hlt'
      · simp [DiscreteLaw.shiftedKKT]
      · exact hle_pos x ⟨hgt, hlt'⟩
  -- Step 3: Strict negativity off `supp(P)` and strict concavity `G_P'' < 0` at every interior atom.
  constructor
  · intro x ⟨hx1, hx2⟩ hna
    have hle := hle_all x ⟨hx1, hx2⟩
    refine lt_of_le_of_ne hle fun hzero => ?_
    -- `x ≠ ±A` since `±A` are atoms.
    have hxA : x ≠ A := by intro h; exact hna ⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩ (by rw [hstat.max_atom, h])
    have hxnegA : x ≠ -A := by
      intro h
      exact hna ⟨0, P.n_pos⟩ ((stationary_min_atom hstat).trans h.symm)
    -- `x ≠ 0`: if `x = 0`, then `Even P.n` (since `0 ∉ supp(P)`), so `S(P) = G_P(0) < 0`, contradicting `hzero`.
    have hx0 : x ≠ 0 := by
      rintro rfl
      have hpar : Even P.n := by
        by_contra hodd
        obtain ⟨i₀, hi₀⟩ := (zero_mem_atoms_iff_odd hstat).mpr (Nat.not_even_iff_odd.mp hodd)
        exact hna i₀ hi₀
      unfold originFunctional at hS; rw [if_pos hpar] at hS; linarith
    -- So `x ∈ (-A, A) \ {0}` is a local max of `G_P`, hence `G_P(x) = G_P'(x) = 0`, and by symmetry
    -- `{-x, x}` adds `2 + 2 = 4 > 2` extra multiplicities!
    have hd1 : deriv (P.shiftedKKT A) x = 0 := by
      have hmax : IsLocalMax (P.shiftedKKT A) x := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds (lt_of_le_of_ne hx1 hxnegA.symm)
          (lt_of_le_of_ne hx2 hxA)) fun y hy => ?_
        rw [hzero]; exact hle_all y ⟨hy.1.le, hy.2.le⟩
      exact hmax.deriv_eq_zero
    have hvan_x : VanishesToOrder (P.shiftedKKT A) x 2 := by
      intro k hk; interval_cases k
      · simpa using hzero
      · simpa [iteratedDeriv_one] using hd1
    let T : Finset ℝ := {-x, x}
    have hne_pair : -x ≠ x := by intro h; apply hx0; linarith
    have hbud := sum_extra_mult_le_two hA hstat T (fun _ => 2)
      (fun u hu _ => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact vanishesToOrder_neg_of_even heven hvan_x
        · exact hvan_x)
      (fun i hi => by
        exfalso
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h
        · exact hna i.rev (by rw [(hstat.symm i).1, h, neg_neg])
        · exact hna i h)
    rw [Finset.sum_const, Finset.card_pair hne_pair] at hbud
    norm_num at hbud
  · intro i hi
    -- At an interior atom `a = P.x i`, `G_P(a) = G_P'(a) = 0` and `G_P ≤ 0` near `a`.
    -- Hence `G_P''(a) ≤ 0`. If `G_P''(a) = 0`, then:
    -- - if `a = 0`, `Odd P.n` so `S(P) = G_P''(0) < 0`, contradiction!
    -- - if `a ≠ 0`, `G_P'''(a) = 0` (since `G_P ≤ 0` near `a`), so `a` and `-a` each add `+2` -> `4 > 2`!
    have hGa : P.shiftedKKT A (P.x i) = 0 := hstat.kkt_eq i
    have hGa1 : deriv (P.shiftedKKT A) (P.x i) = 0 := hstat.kkt_deriv i hi
    have hle2 : deriv (deriv (P.shiftedKKT A)) (P.x i) ≤ 0 := by
      by_contra hpos2; push Not at hpos2
      obtain ⟨δ, hδ, hpos_nhds⟩ := pos_punctured_nhds_of_deriv2_pos hsmooth hGa hGa1 hpos2
      have hxlt : P.x i < A := (abs_lt.mp hi).2
      let y := P.x i + min (δ / 2) ((A - P.x i) / 2)
      have hy_gt : P.x i < y := by dsimp [y]; linarith [lt_min (show 0 < δ / 2 by linarith) (show 0 < (A - P.x i) / 2 by linarith)]
      have hy_ltA : y < A := by dsimp [y]; linarith [min_le_right (δ / 2) ((A - P.x i) / 2)]
      have hy_gtnegA : -A < y := by linarith [(abs_lt.mp hi).1]
      have hy_pos := hpos_nhds y (abs_pos.mpr (sub_ne_zero.mpr hy_gt.ne'))
        (by rw [abs_of_pos (sub_pos.mpr hy_gt)]; dsimp [y]; linarith [min_le_left (δ / 2) ((A - P.x i) / 2)])
      linarith [hle_all y ⟨hy_gtnegA.le, hy_ltA.le⟩]
    refine lt_of_le_of_ne hle2 fun hzero2 => ?_
    by_cases hxi0 : P.x i = 0
    · have hodd : Odd P.n := (zero_mem_atoms_iff_odd hstat).mp ⟨i, hxi0⟩
      unfold originFunctional at hS
      rw [if_neg (Nat.not_even_iff_odd.mpr hodd)] at hS
      rw [hxi0] at hzero2; linarith
    · -- `G_P'''(P.x i) = 0` because `G_P ≤ 0` on a neighborhood of `P.x i`.
      have hzero3 : iteratedDeriv 3 (P.shiftedKKT A) (P.x i) = 0 := by
        by_contra hne3
        -- By 3rd-order Taylor / sign of `deriv (deriv (deriv G_P))` at `P.x i`, `G_P''` changes sign,
        -- hence `G_P` takes a strictly positive value on one side of `P.x i`!
        have hdd_cont : ContinuousAt (iteratedDeriv 3 (P.shiftedKKT A)) (P.x i) :=
          (hsmooth.continuous_iteratedDeriv 3 (by simp)).continuousAt
        have hsign3 : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * iteratedDeriv 3 (P.shiftedKKT A) (P.x i) := by
          rcases lt_or_gt_of_ne hne3 with hlt | hgt
          · exact ⟨-1, Or.inr rfl, by linarith⟩
          · exact ⟨1, Or.inl rfl, by linarith⟩
        obtain ⟨s, hs, hs3⟩ := hsign3
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hdd_cont
          (|iteratedDeriv 3 (P.shiftedKKT A) (P.x i)| / 2) (by positivity)
        let d := min (δ / 2) ((A - |P.x i|) / 2)
        have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
        -- Step in direction `s`: `y = P.x i + s * d` has `G_P y > 0`!
        have hpos_on_seg : ∀ t ∈ Set.Ioo 0 d, 0 < s * iteratedDeriv 3 (P.shiftedKKT A) (P.x i + s * t) := by
          intro t ht
          have hdist : dist (P.x i + s * t) (P.x i) < δ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
            have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
            rw [habs_s, one_mul, abs_of_pos ht.1]
            linarith [ht.2, min_le_left (δ / 2) ((A - |P.x i|) / 2)]
          have hv := hball hdist
          rw [Real.dist_eq] at hv
          rcases hs with rfl | rfl
          · rw [one_mul] at hs3 ⊢
            rw [abs_of_pos hs3] at hv
            linarith [(abs_lt.mp hv).1]
          · rw [neg_one_mul] at hs3 ⊢
            rw [abs_of_neg (by linarith : iteratedDeriv 3 (P.shiftedKKT A) (P.x i) < 0)] at hv
            linarith [(abs_lt.mp hv).2]
        -- Define `g t = G_P (P.x i + s * t)`: `g(0) = g'(0) = g''(0) = 0` and `g'''(t) > 0` on `(0, d)`,
        -- so `g(d / 2) > 0`!
        let g : ℝ → ℝ := fun t => P.shiftedKKT A (P.x i + s * t)
        have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        have hg_d1 : ∀ t, HasDerivAt g (s * deriv (P.shiftedKKT A) (P.x i + s * t)) t := fun t => by
          have h1 : HasDerivAt (fun u => P.x i + s * u) s t := by
            simpa using ((hasDerivAt_id t).const_mul s).const_add (P.x i)
          have h2 := HasDerivAt.comp t (hsmooth.differentiable (by simp) _).hasDerivAt h1
          have h3 : (fun u => P.shiftedKKT A (P.x i + s * u)) = P.shiftedKKT A ∘ (fun u => P.x i + s * u) := rfl
          rw [show g = P.shiftedKKT A ∘ (fun u => P.x i + s * u) from h3, mul_comm]
          exact h2
        have hg_d2 : ∀ t, HasDerivAt (deriv g) (iteratedDeriv 2 (P.shiftedKKT A) (P.x i + s * t)) t := fun t => by
          have heq : deriv g = fun u => s * deriv (P.shiftedKKT A) (P.x i + s * u) :=
            funext fun u => (hg_d1 u).deriv
          rw [heq]
          have h1 : HasDerivAt (fun u => P.x i + s * u) s t := by
            simpa using ((hasDerivAt_id t).const_mul s).const_add (P.x i)
          have hd_diff : HasDerivAt (deriv (P.shiftedKKT A))
              (iteratedDeriv 2 (P.shiftedKKT A) (P.x i + s * t)) (P.x i + s * t) := by
            have := ((contDiff_top_deriv hsmooth).differentiable (by simp) (P.x i + s * t)).hasDerivAt
            rwa [show deriv (deriv (P.shiftedKKT A)) (P.x i + s * t) =
              iteratedDeriv 2 (P.shiftedKKT A) (P.x i + s * t) by
              simp [iteratedDeriv_succ, iteratedDeriv_zero]] at this
          have hcomp := (HasDerivAt.comp t hd_diff h1).const_mul s
          have hval : s * (iteratedDeriv 2 (P.shiftedKKT A) (P.x i + s * t) * s) =
              iteratedDeriv 2 (P.shiftedKKT A) (P.x i + s * t) := by
            calc s * (iteratedDeriv 2 (P.shiftedKKT A) (P.x i + s * t) * s)
                = (s * s) * iteratedDeriv 2 (P.shiftedKKT A) (P.x i + s * t) := by ring
              _ = iteratedDeriv 2 (P.shiftedKKT A) (P.x i + s * t) := by rw [hs_sq, one_mul]
          rw [hval] at hcomp
          exact hcomp
        have hg_d3 : ∀ t, HasDerivAt (deriv (deriv g))
            (s * iteratedDeriv 3 (P.shiftedKKT A) (P.x i + s * t)) t := fun t => by
          have heq : deriv (deriv g) = fun u => iteratedDeriv 2 (P.shiftedKKT A) (P.x i + s * u) :=
            funext fun u => (hg_d2 u).deriv
          rw [heq]
          have h1 : HasDerivAt (fun u => P.x i + s * u) s t := by
            simpa using ((hasDerivAt_id t).const_mul s).const_add (P.x i)
          have hh2 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 (P.shiftedKKT A)) := by
            have : iteratedDeriv 2 (P.shiftedKKT A) = deriv (deriv (P.shiftedKKT A)) := by
              ext z; simp [iteratedDeriv_succ, iteratedDeriv_zero]
            rw [this]; exact contDiff_top_deriv (contDiff_top_deriv hsmooth)
          have hd_diff : HasDerivAt (iteratedDeriv 2 (P.shiftedKKT A))
              (iteratedDeriv 3 (P.shiftedKKT A) (P.x i + s * t)) (P.x i + s * t) := by
            rw [show iteratedDeriv 3 (P.shiftedKKT A) (P.x i + s * t) =
              deriv (iteratedDeriv 2 (P.shiftedKKT A)) (P.x i + s * t) from by
              rw [iteratedDeriv_succ]]
            exact (hh2.differentiable (by simp) (P.x i + s * t)).hasDerivAt
          have hcomp := HasDerivAt.comp t hd_diff h1
          rw [mul_comm]
          exact hcomp
        have hg0 : g 0 = 0 := by simp [g, hGa]
        have hg1 : deriv g 0 = 0 := by rw [(hg_d1 0).deriv]; simp [hGa1]
        have hg2 : deriv (deriv g) 0 = 0 := by
          rw [(hg_d2 0).deriv]; simp [iteratedDeriv_succ, iteratedDeriv_zero, hzero2]
        have hdd_pos : ∀ t ∈ Set.Ioo 0 d, 0 < deriv (deriv g) t := by
          intro t ht
          obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (deriv (deriv g)) ht.1
            (Differentiable.continuous fun u => (hg_d3 u).differentiableAt).continuousOn
            (fun u _ => (hg_d3 u).differentiableAt.differentiableWithinAt)
          rw [hg2, sub_zero, sub_zero, (hg_d3 ξ).deriv, eq_div_iff ht.1.ne'] at hmv
          have hposξ := hpos_on_seg ξ ⟨hξ.1, lt_trans hξ.2 ht.2⟩
          nlinarith [ht.1]
        have hd_pos' : ∀ t ∈ Set.Ioo 0 d, 0 < deriv g t := by
          intro t ht
          obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (deriv g) ht.1
            (Differentiable.continuous fun u => (hg_d2 u).differentiableAt).continuousOn
            (fun u _ => (hg_d2 u).differentiableAt.differentiableWithinAt)
          rw [hg1, sub_zero, sub_zero, eq_div_iff ht.1.ne'] at hmv
          have hposξ := hdd_pos ξ ⟨hξ.1, lt_trans hξ.2 ht.2⟩
          nlinarith [ht.1]
        have hg_pos : 0 < g (d / 2) := by
          obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope g (show 0 < d / 2 by linarith)
            (Differentiable.continuous fun u => (hg_d1 u).differentiableAt).continuousOn
            (fun u _ => (hg_d1 u).differentiableAt.differentiableWithinAt)
          rw [hg0, sub_zero, sub_zero, eq_div_iff (show (d / 2 : ℝ) ≠ 0 by linarith)] at hmv
          have hposξ := hd_pos' ξ ⟨hξ.1, lt_trans hξ.2 (by linarith)⟩
          nlinarith [hd_pos]
        have hin : P.x i + s * (d / 2) ∈ Set.Icc (-A) A := by
          have habs : |P.x i + s * (d / 2)| ≤ A := by
            have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
            have hle_d : d ≤ (A - |P.x i|) / 2 := min_le_right (δ / 2) ((A - |P.x i|) / 2)
            calc |P.x i + s * (d / 2)| ≤ |P.x i| + |s * (d / 2)| := abs_add_le _ _
              _ = |P.x i| + d / 2 := by
                  rw [abs_mul, habs_s, one_mul, abs_of_pos (show 0 < d / 2 by linarith)]
              _ ≤ A := by linarith [abs_nonneg (P.x i)]
          exact abs_le.mp habs
        linarith [hle_all _ hin]
      have hvan4 : VanishesToOrder (P.shiftedKKT A) (P.x i) 4 := by
        intro k hk; interval_cases k
        · simpa using hGa
        · simpa [iteratedDeriv_one] using hGa1
        · simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hzero2
        · exact hzero3
      have hnbd : ¬ (i.1 = 0 ∨ i.1 = P.n - 1) := by
        rintro (h0i | hni)
        · have hi0 : i = ⟨0, P.n_pos⟩ := Fin.ext h0i
          rw [hi0, stationary_min_atom hstat, abs_neg, abs_of_pos hA] at hi; linarith
        · have hin : i = ⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩ := Fin.ext hni
          rw [hin, hstat.max_atom, abs_of_pos hA] at hi; linarith
      have hbm : baseAtomMult P i = 2 := by unfold baseAtomMult; simp [hnbd]
      let T : Finset ℝ := {-P.x i, P.x i}
      have hne_pair : -P.x i ≠ P.x i := by intro h; apply hxi0; linarith
      have hbud := sum_extra_mult_le_two hA hstat T (fun _ => 2)
        (fun u hu hna => by
          exfalso
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact hna i.rev (hstat.symm i).1
          · exact hna i rfl)
        (fun j hj => by
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h
          · have hjeq : j = i.rev := hstat.canonical.1.injective (h.trans (hstat.symm i).1.symm)
            have hbmj : baseAtomMult P j = 2 := by
              rw [hjeq]; unfold baseAtomMult
              have hrev_ne : ¬ (i.rev.1 = 0 ∨ i.rev.1 = P.n - 1) := by
                have hi_lt := i.isLt
                have h1 : i.1 ≠ 0 := fun h => hnbd (Or.inl h)
                have h2 : i.1 ≠ P.n - 1 := fun h => hnbd (Or.inr h)
                simp only [Fin.rev]; omega
              rw [if_neg hrev_ne]
            rw [h, hbmj]; exact vanishesToOrder_neg_of_even heven hvan4
          · have hjeq : j = i := hstat.canonical.1.injective h
            rw [hjeq, hbm]; exact hvan4)
      rw [Finset.sum_const, Finset.card_pair hne_pair] at hbud
      norm_num at hbud

/-- Theorem 1(3): If `S(P) = 0`, then `G_P` vanishes at `0` to exact order `2` (for even `K`,
    with `G_P''(0) < 0`) or exact order `4` (for odd `K`, with `G_P^{(4)}(0) < 0`), `G_P''(a) < 0`
    at every nonzero interior atom, and `G_P(x) < 0` for all `x ∈ (-A, A) \ (supp(P) ∪ {0})`. -/
theorem origin_criterion_zero {P : DiscreteLaw} {A : ℝ} (hA : 0 < A) (hstat : P.IsStationary A)
    (hS : originFunctional P A = 0) :
    (Even P.n → P.shiftedKKT A 0 = 0 ∧ deriv (deriv (P.shiftedKKT A)) 0 < 0) ∧
    (Odd P.n → VanishesToOrder (P.shiftedKKT A) 0 4 ∧ iteratedDeriv 4 (P.shiftedKKT A) 0 < 0) ∧
    (∀ x ∈ Set.Ioo (-A) A, x ≠ 0 → (∀ i, P.x i ≠ x) → P.shiftedKKT A x < 0) ∧
    (∀ i : Fin P.n, |P.x i| < A → P.x i ≠ 0 → deriv (deriv (P.shiftedKKT A)) (P.x i) < 0) := by
  have hsmooth := (shiftedKKT_zeros_le hstat.canonical A).1
  have heven : ∀ x, P.shiftedKKT A (-x) = P.shiftedKKT A x :=
    DiscreteLaw.shiftedKKT_even_of_symm hstat.symm A
  -- Origin already uses ALL 2 units of extra multiplicity!
  have hvan0_even : Even P.n → VanishesToOrder (P.shiftedKKT A) 0 2 := by
    intro hpar
    unfold originFunctional at hS; rw [if_pos hpar] at hS
    intro k hk; interval_cases k
    · simpa using hS
    · exact iteratedDeriv_even_odd_zero heven 1 odd_one
  have hvan0_odd : Odd P.n → VanishesToOrder (P.shiftedKKT A) 0 4 := by
    intro hodd
    unfold originFunctional at hS; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)] at hS
    obtain ⟨i₀, hi₀⟩ := (zero_mem_atoms_iff_odd hstat).mpr hodd
    intro k hk; interval_cases k
    · simpa [← hi₀] using hstat.kkt_eq i₀
    · exact iteratedDeriv_even_odd_zero heven 1 odd_one
    · simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hS
    · exact iteratedDeriv_even_odd_zero heven 3 ⟨1, rfl⟩
  -- Helper: adding ANY extra multiplicity `Δ₀` at `0` plus `Δ_x` at a nonzero point `x` gives `Δ₀ + Δ_x ≤ 2`.
  have h0_exhausts : ∀ (T : Finset ℝ) (Δ : ℝ → ℕ), 0 ∉ T →
      (∀ x ∈ T, (∀ i, P.x i ≠ x) → VanishesToOrder (P.shiftedKKT A) x (Δ x)) →
      (∀ i : Fin P.n, P.x i ∈ T →
        VanishesToOrder (P.shiftedKKT A) (P.x i) (baseAtomMult P i + Δ (P.x i))) →
      ∑ x ∈ T, Δ x = 0 := by
    intro T Δ h0T hna ha
    let T' := insert (0 : ℝ) T
    let Δ' : ℝ → ℕ := fun x => if x = 0 then 2 else Δ x
    have hbud := sum_extra_mult_le_two hA hstat T' Δ'
      (fun x hx hnotatom => by
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp only [Δ', ↓reduceIte]
          have hpar : Even P.n := by
            by_contra hodd
            obtain ⟨i₀, hi₀⟩ := (zero_mem_atoms_iff_odd hstat).mpr (Nat.not_even_iff_odd.mp hodd)
            exact hnotatom i₀ hi₀
          exact hvan0_even hpar
        · have hx0 : x ≠ 0 := fun h => h0T (h ▸ hxT)
          simp only [Δ', hx0, ↓reduceIte]
          exact hna x hxT hnotatom)
      (fun i hi => by
        rcases Finset.mem_insert.mp hi with h0i | hxT
        · simp only [Δ', h0i, ↓reduceIte]
          have hodd : Odd P.n := (zero_mem_atoms_iff_odd hstat).mp ⟨i, h0i⟩
          have hnbd : ¬ (i.1 = 0 ∨ i.1 = P.n - 1) := by
            rintro (h1 | h2)
            · have hi0 : i = ⟨0, P.n_pos⟩ := Fin.ext h1
              rw [hi0, stationary_min_atom hstat] at h0i; linarith
            · have hin : i = ⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩ := Fin.ext h2
              rw [hin, hstat.max_atom] at h0i; linarith
          have hbm : baseAtomMult P i = 2 := by unfold baseAtomMult; simp [hnbd]
          rw [hbm]; exact hvan0_odd hodd
        · have hx0 : P.x i ≠ 0 := fun h => h0T (h ▸ hxT)
          simp only [Δ', hx0, ↓reduceIte]
          exact ha i hxT)
    rw [Finset.sum_insert h0T] at hbud
    simp only [Δ', ↓reduceIte] at hbud
    have hsum_eq : ∑ x ∈ T, (if x = 0 then 2 else Δ x) = ∑ x ∈ T, Δ x :=
      Finset.sum_congr rfl fun x hx => by simp [show x ≠ 0 from fun h => h0T (h ▸ hx)]
    rw [hsum_eq] at hbud
    omega
  -- Consequently:
  -- (a) No non-atom `x ≠ 0` can have `G_P x = 0`!
  have hno_nonatom_zero : ∀ x, x ≠ 0 → (∀ i, P.x i ≠ x) → P.shiftedKKT A x ≠ 0 := by
    intro x hx0 hna hzero
    have h := h0_exhausts {x} (fun _ => 1) (by simp [hx0.symm])
      (fun u hu _ => by
        simp only [Finset.mem_singleton] at hu; subst hu
        intro k hk; have hk0 : k = 0 := by omega
        subst hk0; simpa using hzero)
      (fun i hi => by
        exfalso; simp only [Finset.mem_singleton] at hi; exact hna i hi)
    simp at h
  -- (b) No nonzero interior atom `a = P.x i` can have `G_P''(a) = 0`!
  have hno_atom_d2_zero : ∀ i : Fin P.n, |P.x i| < A → P.x i ≠ 0 →
      deriv (deriv (P.shiftedKKT A)) (P.x i) ≠ 0 := by
    intro i hi hxi0 hzero2
    have hnbd : ¬ (i.1 = 0 ∨ i.1 = P.n - 1) := by
      rintro (h0i | hni)
      · have hi0 : i = ⟨0, P.n_pos⟩ := Fin.ext h0i
        rw [hi0, stationary_min_atom hstat, abs_neg, abs_of_pos hA] at hi; linarith
      · have hin : i = ⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩ := Fin.ext hni
        rw [hin, hstat.max_atom, abs_of_pos hA] at hi; linarith
    have hbm : baseAtomMult P i = 2 := by unfold baseAtomMult; simp [hnbd]
    have h := h0_exhausts {P.x i} (fun _ => 1) (by simp [hxi0.symm])
      (fun u hu hna => by exfalso; simp only [Finset.mem_singleton] at hu; exact hna i hu.symm)
      (fun j hj => by
        simp only [Finset.mem_singleton] at hj
        have hjeq : j = i := hstat.canonical.1.injective hj
        subst hjeq; rw [hbm]
        intro k hk; interval_cases k
        · simpa using hstat.kkt_eq j
        · simpa [iteratedDeriv_one] using hstat.kkt_deriv j hi
        · simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hzero2)
    simp at h
  -- (c) `G_P < 0` on `(0, A) \ supp(P)` (by connectedness from `A⁻`!).
  -- Since `G_P < 0` near `A⁻` and has no sign changes in `(0, A)` (no non-atom zeros and no
  -- interior atom with `G_P'' = 0`), `G_P(x) < 0` for all `x ∈ (0, A) \ supp(P)`!
  obtain ⟨ε, hε_pos, hε_lt, hneg_A⟩ := shiftedKKT_neg_near_A hA hstat
  have hneg_pos : ∀ x ∈ Set.Ioo 0 A, (∀ i, P.x i ≠ x) → P.shiftedKKT A x < 0 := by
    intro x ⟨hx0, hxA⟩ hna
    have hne := hno_nonatom_zero x hx0.ne' hna
    refine lt_of_le_of_ne (le_of_not_gt fun hpos => ?_) hne
    let b := max (A - ε / 2) ((x + A) / 2)
    have hxb : x < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hbA : b < A := max_lt (by linarith) (by linarith)
    have hGb : P.shiftedKKT A b < 0 := hneg_A b ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hbA⟩
    obtain ⟨c, ⟨hc1, hc2⟩, hGc, hdc⟩ :=
      exists_crossing_in_Ioo hsmooth hxb (mul_neg_of_pos_of_neg hpos hGb)
    have hc_pos : 0 < c := lt_trans hx0 hc1
    have hc_ltA : c < A := lt_trans hc2 hbA
    by_cases hat : ∃ i, P.x i = c
    · obtain ⟨i, rfl⟩ := hat
      have hi : |P.x i| < A := by rw [abs_of_pos hc_pos]; exact hc_ltA
      exact hno_atom_d2_zero i hi hc_pos.ne' (hdc (hstat.kkt_deriv i hi))
    · push Not at hat
      exact hno_nonatom_zero c hc_pos.ne' hat hGc
  have hneg_off : ∀ x ∈ Set.Ioo (-A) A, x ≠ 0 → (∀ i, P.x i ≠ x) → P.shiftedKKT A x < 0 := by
    intro x ⟨hx1, hx2⟩ hx0 hna
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · rw [← heven x]
      exact hneg_pos (-x) ⟨by linarith, by linarith⟩ fun i hi =>
        hna i.rev (by rw [(hstat.symm i).1, hi, neg_neg])
    · exact hneg_pos x ⟨hgt, hx2⟩ hna
  -- (d) Now `G_P ≤ 0` on `(-A, A)`, forcing `G_P''(a) < 0` at every nonzero interior atom and
  --     `G_P''(0) < 0` (even `K`) / `G_P^{(4)}(0) < 0` (odd `K`)!
  have hle_Ioo : ∀ x ∈ Set.Ioo (-A) A, P.shiftedKKT A x ≤ 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hpar : Even P.n
      · unfold originFunctional at hS; rw [if_pos hpar] at hS; exact hS.le
      · obtain ⟨i₀, hi₀⟩ := (zero_mem_atoms_iff_odd hstat).mpr (Nat.not_even_iff_odd.mp hpar)
        have h := hstat.kkt_eq i₀; rw [hi₀] at h; exact h.le
    · by_cases hat : ∃ i, P.x i = x
      · obtain ⟨i, rfl⟩ := hat; rw [hstat.kkt_eq i]
      · push Not at hat; exact (hneg_off x hx hx0 hat).le
  refine ⟨?_, ?_, hneg_off, ?_⟩
  · intro hpar
    have hG0 : P.shiftedKKT A 0 = 0 := by unfold originFunctional at hS; rwa [if_pos hpar] at hS
    refine ⟨hG0, ?_⟩
    have hne2 : deriv (deriv (P.shiftedKKT A)) 0 ≠ 0 := by
      intro h02
      have hvan3 : VanishesToOrder (P.shiftedKKT A) 0 3 := by
        intro k hk; interval_cases k
        · simpa using hG0
        · exact iteratedDeriv_even_odd_zero heven 1 odd_one
        · simpa [iteratedDeriv_succ, iteratedDeriv_zero] using h02
      have hbud := sum_extra_mult_le_two hA hstat {0} (fun _ => 3)
        (fun u hu _ => by simp only [Finset.mem_singleton] at hu; subst hu; exact hvan3)
        (fun i hi => by
          exfalso; simp only [Finset.mem_singleton] at hi
          exact (Nat.not_odd_iff_even.mpr hpar) ((zero_mem_atoms_iff_odd hstat).mp ⟨i, hi⟩))
      simp at hbud
    refine lt_of_le_of_ne (le_of_not_gt fun hpos2 => ?_) hne2
    have hG1 : deriv (P.shiftedKKT A) 0 = 0 := by
      simpa [iteratedDeriv_one] using iteratedDeriv_even_odd_zero heven 1 odd_one
    obtain ⟨δ, hδ, hpos_nhds⟩ := pos_punctured_nhds_of_deriv2_pos hsmooth hG0 hG1 hpos2
    let y := min (δ / 2) (A / 2)
    have hy_pos : 0 < y := lt_min (by linarith) (by linarith)
    have hy_lt : y < A := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hGy := hpos_nhds y (by rw [sub_zero, abs_of_pos hy_pos]; exact hy_pos)
      (by rw [sub_zero, abs_of_pos hy_pos]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    linarith [hle_Ioo y ⟨by linarith, hy_lt⟩]
  · intro hodd
    refine ⟨hvan0_odd hodd, ?_⟩
    have hne4 : iteratedDeriv 4 (P.shiftedKKT A) 0 ≠ 0 := by
      intro h04
      obtain ⟨i₀, hi₀⟩ := (zero_mem_atoms_iff_odd hstat).mpr hodd
      have hvan5 : VanishesToOrder (P.shiftedKKT A) 0 5 := by
        intro k hk
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hvan0_odd hodd k hlt
        · exact h04
      have hbud := sum_extra_mult_le_two hA hstat {0} (fun _ => 3)
        (fun u hu hna => by exfalso; simp only [Finset.mem_singleton] at hu; exact hna i₀ (hi₀.trans hu.symm))
        (fun i hi => by
          simp only [Finset.mem_singleton] at hi
          have hnbd : ¬ (i.1 = 0 ∨ i.1 = P.n - 1) := by
            rintro (h1 | h2)
            · have hi0 : i = ⟨0, P.n_pos⟩ := Fin.ext h1
              rw [hi0, stationary_min_atom hstat] at hi; linarith
            · have hin : i = ⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩ := Fin.ext h2
              rw [hin, hstat.max_atom] at hi; linarith
          have hbm : baseAtomMult P i = 2 := by unfold baseAtomMult; simp [hnbd]
          rw [hi, hbm]; exact hvan5)
      simp at hbud
    refine lt_of_le_of_ne (le_of_not_gt fun hpos4 => ?_) hne4
    obtain ⟨δ, hδ, hpos_nhds⟩ := pos_punctured_nhds_of_deriv4_pos hsmooth (hvan0_odd hodd) hpos4
    let y := min (δ / 2) (A / 2)
    have hy_pos : 0 < y := lt_min (by linarith) (by linarith)
    have hy_lt : y < A := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hGy := hpos_nhds y (by rw [sub_zero, abs_of_pos hy_pos]; exact hy_pos)
      (by rw [sub_zero, abs_of_pos hy_pos]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    linarith [hle_Ioo y ⟨by linarith, hy_lt⟩]
  · intro i hi hxi0
    refine lt_of_le_of_ne (le_of_not_gt fun hpos2 => ?_) (hno_atom_d2_zero i hi hxi0)
    obtain ⟨δ, hδ, hpos_nhds⟩ :=
      pos_punctured_nhds_of_deriv2_pos hsmooth (hstat.kkt_eq i) (hstat.kkt_deriv i hi) hpos2
    have hxlt : P.x i < A := (abs_lt.mp hi).2
    let y := P.x i + min (δ / 2) ((A - P.x i) / 2)
    have hy_gt : P.x i < y := by dsimp [y]; linarith [lt_min (show 0 < δ / 2 by linarith) (show 0 < (A - P.x i) / 2 by linarith)]
    have hy_ltA : y < A := by dsimp [y]; linarith [min_le_right (δ / 2) ((A - P.x i) / 2)]
    have hy_gtnegA : -A < y := by linarith [(abs_lt.mp hi).1]
    have hGy := hpos_nhds y (abs_pos.mpr (sub_ne_zero.mpr hy_gt.ne'))
      (by rw [abs_of_pos (sub_pos.mpr hy_gt)]; dsimp [y]; linarith [min_le_left (δ / 2) ((A - P.x i) / 2)])
    linarith [hle_Ioo y ⟨hy_gtnegA, hy_ltA⟩]

/-- Theorem 1(4): If `S(P) > 0`, then `G_P > 0` on `(0, δ₁)`, `G_P < 0` on `(A - δ₂, A)`, and
    there is a unique sign-changing zero `c ∈ (0, A)` (meaning `G_P c = 0`, `G_P ≥ 0` on `(0, c)`,
    and `G_P ≤ 0` on `(c, A)`). -/
theorem origin_criterion_pos {P : DiscreteLaw} {A : ℝ} (hA : 0 < A) (hstat : P.IsStationary A)
    (hS : 0 < originFunctional P A) :
    (∃ δ₁ > 0, ∀ x ∈ Set.Ioo 0 δ₁, 0 < P.shiftedKKT A x) ∧
    (∃ δ₂ > 0, ∀ x ∈ Set.Ioo (A - δ₂) A, P.shiftedKKT A x < 0) ∧
    (∃ c ∈ Set.Ioo 0 A, P.shiftedKKT A c = 0 ∧
      (∀ x ∈ Set.Ioo 0 c, 0 ≤ P.shiftedKKT A x) ∧
      (∀ x ∈ Set.Ioo c A, P.shiftedKKT A x ≤ 0)) := by
  have hsmooth := (shiftedKKT_zeros_le hstat.canonical A).1
  have heven : ∀ x, P.shiftedKKT A (-x) = P.shiftedKKT A x :=
    DiscreteLaw.shiftedKKT_even_of_symm hstat.symm A
  have hpos_zero : ∃ δ₁ > 0, δ₁ < A ∧ ∀ x ∈ Set.Ioo 0 δ₁, 0 < P.shiftedKKT A x := by
    unfold originFunctional at hS
    by_cases hpar : Even P.n
    · rw [if_pos hpar] at hS
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hsmooth.continuous.continuousAt
        (P.shiftedKKT A 0 / 2) (by linarith)
      refine ⟨min δ (A / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
        fun x ⟨hx1, hx2⟩ => ?_⟩
      have hdist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx1]
        exact lt_of_lt_of_le hx2 (min_le_left _ _)
      have hv := hball hdist
      rw [Real.dist_eq] at hv
      linarith [(abs_lt.mp hv).1]
    · rw [if_neg hpar] at hS
      obtain ⟨i₀, hi₀⟩ := (zero_mem_atoms_iff_odd hstat).mpr (Nat.not_even_iff_odd.mp hpar)
      have hG0 : P.shiftedKKT A 0 = 0 := by have h := hstat.kkt_eq i₀; rwa [hi₀] at h
      have hG1 : deriv (P.shiftedKKT A) 0 = 0 := by
        simpa [iteratedDeriv_one] using iteratedDeriv_even_odd_zero heven 1 odd_one
      obtain ⟨δ, hδ, hpos⟩ := pos_punctured_nhds_of_deriv2_pos hsmooth hG0 hG1 hS
      refine ⟨min δ (A / 2), lt_min hδ (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith),
        fun x ⟨hx1, hx2⟩ => ?_⟩
      exact hpos x (by rw [sub_zero, abs_of_pos hx1]; exact hx1)
        (by rw [sub_zero, abs_of_pos hx1]; exact lt_of_lt_of_le hx2 (min_le_left _ _))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hpos_0⟩ := hpos_zero
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lt, hneg_A⟩ := shiftedKKT_neg_near_A hA hstat
  -- No pair `0 < u < v < A` can satisfy `G_P u < 0 < G_P v` (else 3 crossings in `(0, A)` -> 6 > 2).
  have hno_rev : ∀ u v, 0 < u → u < v → v < A → ¬ (P.shiftedKKT A u < 0 ∧ 0 < P.shiftedKKT A v) := by
    intro u v hu0 huv hvA ⟨hGu, hGv⟩
    let a₁ := min (δ₁ / 2) (u / 2)
    let b₁ := max (A - δ₂ / 2) ((v + A) / 2)
    have ha₁_pos : 0 < a₁ := lt_min (by linarith) (by linarith)
    have ha₁_lt : a₁ < u := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hGa₁ : 0 < P.shiftedKKT A a₁ := hpos_0 a₁ ⟨ha₁_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hb₁_gt : v < b₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hb₁_lt : b₁ < A := max_lt (by linarith) (by linarith)
    have hGb₁ : P.shiftedKKT A b₁ < 0 := hneg_A b₁ ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hb₁_lt⟩
    obtain ⟨c₁, ⟨hc₁1, hc₁2⟩, hGc₁, hdc₁⟩ :=
      exists_crossing_in_Ioo hsmooth ha₁_lt (mul_neg_of_pos_of_neg hGa₁ hGu)
    obtain ⟨c₂, ⟨hc₂1, hc₂2⟩, hGc₂, hdc₂⟩ :=
      exists_crossing_in_Ioo hsmooth huv (mul_neg_of_neg_of_pos hGu hGv)
    obtain ⟨c₃, ⟨hc₃1, hc₃2⟩, hGc₃, hdc₃⟩ :=
      exists_crossing_in_Ioo hsmooth hb₁_gt (mul_neg_of_pos_of_neg hGv hGb₁)
    have hlt1 : 0 < c₁ := lt_trans ha₁_pos hc₁1
    have hlt2 : c₁ < c₂ := lt_trans hc₁2 hc₂1
    have hlt3 : c₂ < c₃ := lt_trans hc₂2 hc₃1
    have hlt4 : c₃ < A := lt_trans hc₃2 hb₁_lt
    -- Just `{c₁, c₂, c₃}` already gives 3 > 2 extra multiplicities!
    let T : Finset ℝ := {c₁, c₂, c₃}
    have hcard : T.card = 3 := by
      have h1 : c₁ ∉ ({c₂, c₃} : Finset ℝ) := by simp; constructor <;> linarith
      have h2 : c₂ ∉ ({c₃} : Finset ℝ) := by simp; linarith
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hbud := sum_extra_mult_le_two hA hstat T (fun _ => 1)
      (fun w hw _ => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
        intro k hk; have hk0 : k = 0 := by omega
        subst hk0; rcases hw with rfl | rfl | rfl <;> simpa using ‹_›)
      (fun i hi => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h | h
        · rw [h]; exact (crossing_extra_vanishes hA hstat hlt1 (by linarith) hGc₁ hdc₁).2 i h
        · rw [h]; exact (crossing_extra_vanishes hA hstat (by linarith) (by linarith) hGc₂ hdc₂).2 i h
        · rw [h]; exact (crossing_extra_vanishes hA hstat (by linarith) hlt4 hGc₃ hdc₃).2 i h)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hbud
    omega
  refine ⟨⟨δ₁, hδ₁_pos, hpos_0⟩, ⟨δ₂, hδ₂_pos, hneg_A⟩, ?_⟩
  let S : Set ℝ := {x : ℝ | x ∈ Set.Ioo 0 A ∧ P.shiftedKKT A x < 0}
  have hS_ne : S.Nonempty := ⟨A - δ₂ / 2, ⟨by linarith, by linarith⟩, hneg_A _ ⟨by linarith, by linarith⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.1.le⟩
  let c := sInf S
  have hc_ge : δ₁ ≤ c := le_csInf hS_ne fun x hx => by
    by_contra hlt; push Not at hlt; linarith [hpos_0 x ⟨hx.1.1, hlt⟩, hx.2]
  have hc_le : c ≤ A - δ₂ / 2 := csInf_le hS_bdd ⟨⟨by linarith, by linarith⟩, hneg_A _ ⟨by linarith, by linarith⟩⟩
  have hc_mem : c ∈ Set.Ioo 0 A := ⟨by linarith, by linarith⟩
  have hleft : ∀ x ∈ Set.Ioo 0 c, 0 ≤ P.shiftedKKT A x := fun x hx => by
    by_contra hneg; push Not at hneg
    have := csInf_le hS_bdd ⟨⟨hx.1, lt_trans hx.2 hc_mem.2⟩, hneg⟩
    linarith [hx.2]
  have hright : ∀ x ∈ Set.Ioo c A, P.shiftedKKT A x ≤ 0 := fun x hx => by
    by_contra hpos; push Not at hpos
    obtain ⟨u, huS, hult⟩ := exists_lt_of_csInf_lt hS_ne hx.1
    exact hno_rev u x huS.1.1 hult hx.2 ⟨huS.2, hpos⟩
  have hGc : P.shiftedKKT A c = 0 := by
    have hle0 : P.shiftedKKT A c ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hsmooth.continuous.continuousAt
        (P.shiftedKKT A c / 2) (by linarith)
      obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right c hδ)
      have hxge : c ≤ x := csInf_le hS_bdd hxS
      have hv := hball (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxge)]; linarith)
      rw [Real.dist_eq] at hv; linarith [(abs_lt.mp hv).1, hxS.2]
    have hge0 : 0 ≤ P.shiftedKKT A c := by
      by_contra hneg; push Not at hneg
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hsmooth.continuous.continuousAt
        (-P.shiftedKKT A c / 2) (by linarith)
      let x := max (c / 2) (c - δ / 2)
      have hx_lt : x < c := max_lt (by linarith [hc_mem.1]) (by linarith)
      have hx_pos : 0 < x := lt_of_lt_of_le (by linarith [hc_mem.1]) (le_max_left _ _)
      have hv := hball (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
        linarith [le_max_right (c / 2) (c - δ / 2)])
      rw [Real.dist_eq] at hv
      linarith [(abs_lt.mp hv).2, hleft x ⟨hx_pos, hx_lt⟩]
    exact le_antisymm hle0 hge0
  exact ⟨c, hc_mem, hGc, hleft, hright⟩

/-- Theorem 1(1): Universal Scalar Origin Optimality Criterion.
    A symmetric stationary `K`-point candidate `P` on `[-A, A]` satisfies the global KKT
    optimality condition `G_P(x) ≤ 0` for all `x ∈ [-A, A]` if and only if `S(P) ≤ 0`. -/
theorem origin_criterion_iff {P : DiscreteLaw} {A : ℝ} (hA : 0 < A) (hstat : P.IsStationary A) :
    (∀ x ∈ Set.Icc (-A) A, P.shiftedKKT A x ≤ 0) ↔ originFunctional P A ≤ 0 := by
  constructor
  · intro hkkt
    by_contra hpos; push Not at hpos
    obtain ⟨⟨δ₁, hδ₁, hpos_0⟩, -, -⟩ := origin_criterion_pos hA hstat hpos
    let x := min (δ₁ / 2) (A / 2)
    have hx_pos : 0 < x := lt_min (by linarith) (by linarith)
    have hx_ltA : x ≤ A := (min_le_right _ _).trans (by linarith)
    have hGx := hpos_0 x ⟨hx_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    linarith [hkkt x ⟨by linarith, hx_ltA⟩]
  · intro hS x ⟨hx1, hx2⟩
    rcases lt_or_eq_of_le hS with hlt | heq
    · by_cases hat : ∃ i, P.x i = x
      · obtain ⟨i, rfl⟩ := hat; rw [hstat.kkt_eq i]
      · push Not at hat; exact ((origin_criterion_neg hA hstat hlt).1 x ⟨hx1, hx2⟩ hat).le
    · rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · rw [DiscreteLaw.shiftedKKT_even_of_symm hstat.symm]; simp [DiscreteLaw.shiftedKKT]
      · rcases eq_or_lt_of_le hx2 with rfl | hx2'
        · simp [DiscreteLaw.shiftedKKT]
        · by_cases hx0 : x = 0
          · subst hx0
            by_cases hpar : Even P.n
            · exact ((origin_criterion_zero hA hstat heq).1 hpar).1.le
            · obtain ⟨i₀, hi₀⟩ := (zero_mem_atoms_iff_odd hstat).mpr (Nat.not_even_iff_odd.mp hpar)
              have h := hstat.kkt_eq i₀; rw [hi₀] at h; exact h.le
          · by_cases hat : ∃ i, P.x i = x
            · obtain ⟨i, rfl⟩ := hat; rw [hstat.kkt_eq i]
            · push Not at hat
              exact ((origin_criterion_zero hA hstat heq).2.2.1 x ⟨hx1', hx2'⟩ hx0 hat).le

end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport
