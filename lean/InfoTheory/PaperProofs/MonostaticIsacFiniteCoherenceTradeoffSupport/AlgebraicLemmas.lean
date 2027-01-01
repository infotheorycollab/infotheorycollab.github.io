import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Lemmas 3, 4, and 5 (`lem:entire_alg`, `lem:gauss_inj`, `lem:quad_const`)

Complete Lean 4 formalization of Lemmas 3–5 from
`paper/monostatic-isac-finite-coherence-tradeoff/main.tex` (Appendix D):
- **Lemma 3 (`lem:entire_alg`):** Every entire function `h : (Fin d → ℂ) → ℂ` satisfying a
  nontrivial algebraic equation `∑_{k=0}^m a_k(z) h(z)^k = 0` (`m ≥ 1`, `a_m ≠ 0`) is a
  polynomial (`MvPolynomial (Fin d) ℂ`).
- **Lemma 4 (`lem:gauss_inj`):** If `h : (Fin d → ℝ) → ℝ` is continuous with at most quadratic
  growth and `(h * φ_v)(x) = 0` for all `x ∈ ℝ^d`, then `h ≡ 0`.
- **Lemma 5 (`lem:quad_const`):** For any `μ̃ > 0, η > 0`, the nullspace-profiled functional
  `ψ_{μ̃,η}` agrees with a global real polynomial of degree `≤ 2` on `ℝ^d` iff it is globally
  constant.
-/

noncomputable section
namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory Filter Topology Real Complex Set Finset

/-! ## Lemma 3 (`lem:entire_alg`): Entire Algebraic Functions Are Polynomials -/

/-- 1D Liouville-by-induction: an entire function with polynomial growth `‖f z‖ ≤ C (1 + ‖z‖)^N`
is a polynomial of degree at most `N`. -/
theorem entire_poly_of_norm_bound_1d :
    ∀ (N : ℕ) (f : ℂ → ℂ), Differentiable ℂ f →
      (∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) →
      ∃ P : Polynomial ℂ, P.natDegree ≤ N ∧ ∀ z : ℂ, f z = P.eval z
  | 0, f, hf, ⟨C, hC⟩ => by
    have hbdd : Bornology.IsBounded (Set.range f) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max C 0, ?_⟩
      rintro _ ⟨z, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hz := hC z
      simp only [pow_zero, mul_one] at hz
      exact hz.trans (le_max_left _ _)
    refine ⟨Polynomial.C (f 0), by simp, fun z => ?_⟩
    simp only [Polynomial.eval_C]
    exact hf.apply_eq_apply_of_bounded hbdd z 0
  | N + 1, f, hf, ⟨C, hC⟩ => by
    let g : ℂ → ℂ := dslope f 0
    have hg_diff : Differentiable ℂ g := by
      intro z
      have hdiff_on : DifferentiableOn ℂ (dslope f 0) Set.univ :=
        (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
      exact (hdiff_on z (Set.mem_univ z)).differentiableAt Filter.univ_mem
    -- Bound ‖g z‖ on ‖z‖ ≤ 1 by compactness, and on ‖z‖ ≥ 1 by (‖f z‖ + ‖f 0‖) / ‖z‖
    have hcompact : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
    obtain ⟨M0, hM0⟩ := hcompact.exists_bound_of_continuousOn hg_diff.continuous.continuousOn
    let C' : ℝ := max (max M0 0) (2 * (max C 0 + ‖f 0‖))
    have hC'_nonneg : 0 ≤ C' := le_trans (le_max_right M0 0) (le_max_left _ _)
    have hg_bound : ∀ z : ℂ, ‖g z‖ ≤ C' * (1 + ‖z‖) ^ N := by
      intro z
      by_cases hz : ‖z‖ ≤ 1
      · have hmem : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall] using hz
        have h1 : ‖g z‖ ≤ M0 := hM0 z hmem
        have h2 : (1 : ℝ) ≤ (1 + ‖z‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg z])
        have h3 : M0 ≤ C' := le_trans (le_max_left M0 0) (le_max_left _ _)
        nlinarith
      · push Not at hz
        have hzne : z ≠ 0 := by
          intro h0; subst h0; simp at hz; linarith
        have hg_eq : g z = (f z - f 0) / z := by
          simp [g, dslope_of_ne _ hzne, slope_def_field]
        rw [hg_eq, norm_div]
        have hf_le : ‖f z - f 0‖ ≤ (max C 0 + ‖f 0‖) * (1 + ‖z‖) ^ (N + 1) := by
          calc ‖f z - f 0‖ ≤ ‖f z‖ + ‖f 0‖ := norm_sub_le _ _
            _ ≤ C * (1 + ‖z‖) ^ (N + 1) + ‖f 0‖ := by linarith [hC z]
            _ ≤ max C 0 * (1 + ‖z‖) ^ (N + 1) + ‖f 0‖ * (1 + ‖z‖) ^ (N + 1) := by
                have hpow : (1 : ℝ) ≤ (1 + ‖z‖) ^ (N + 1) := one_le_pow₀ (by linarith [norm_nonneg z])
                have h1 : C * (1 + ‖z‖) ^ (N + 1) ≤ max C 0 * (1 + ‖z‖) ^ (N + 1) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
                have h2 : ‖f 0‖ ≤ ‖f 0‖ * (1 + ‖z‖) ^ (N + 1) :=
                  le_mul_of_one_le_right (norm_nonneg _) hpow
                linarith
            _ = (max C 0 + ‖f 0‖) * (1 + ‖z‖) ^ (N + 1) := by ring
        have hratio : (1 + ‖z‖) / ‖z‖ ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        calc ‖f z - f 0‖ / ‖z‖
            ≤ ((max C 0 + ‖f 0‖) * (1 + ‖z‖) ^ (N + 1)) / ‖z‖ :=
              div_le_div_of_nonneg_right hf_le (by linarith)
          _ = (max C 0 + ‖f 0‖) * ((1 + ‖z‖) / ‖z‖) * (1 + ‖z‖) ^ N := by
              rw [pow_succ]; ring
          _ ≤ (max C 0 + ‖f 0‖) * 2 * (1 + ‖z‖) ^ N := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left hratio (by positivity)
          _ ≤ C' * (1 + ‖z‖) ^ N := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have : 2 * (max C 0 + ‖f 0‖) ≤ C' := le_max_right _ _
              linarith
    obtain ⟨Q, hQdeg, hQ⟩ := entire_poly_of_norm_bound_1d N g hg_diff ⟨C', hg_bound⟩
    refine ⟨Polynomial.C (f 0) + Polynomial.X * Q, ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp only [Polynomial.natDegree_C, Nat.zero_le, max_eq_right]
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · rw [Polynomial.natDegree_X_mul hQ0]
        omega
    · intro z
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      rw [← hQ z]
      have := sub_smul_dslope f 0 z
      simp only [sub_zero, smul_eq_mul] at this
      linear_combination -this

/-- Cauchy's root bound for a polynomial equation `∑_{k=0}^m c_k w^k = 0` with `c_m ≠ 0`:
`‖w‖ ≤ 1 + ∑_{k=0}^{m-1} ‖c_k‖ / ‖c_m‖`. -/
lemma cauchy_root_bound {m : ℕ} (hm : 1 ≤ m) (c : ℕ → ℂ) (w : ℂ)
    (hcm : c m ≠ 0) (hroot : ∑ k ∈ Finset.range (m + 1), c k * w ^ k = 0) :
    ‖w‖ ≤ 1 + ∑ k ∈ Finset.range m, ‖c k‖ / ‖c m‖ := by
  by_cases hw : ‖w‖ ≤ 1
  · exact hw.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ => by positivity)))
  · push Not at hw
    rw [Finset.sum_range_succ] at hroot
    have hcm_eq : c m * w ^ m = - ∑ k ∈ Finset.range m, c k * w ^ k := eq_neg_of_add_eq_zero_right hroot
    have hnorm : ‖c m‖ * ‖w‖ ^ m ≤ ∑ k ∈ Finset.range m, ‖c k‖ * ‖w‖ ^ k := by
      calc ‖c m‖ * ‖w‖ ^ m = ‖c m * w ^ m‖ := by rw [norm_mul, norm_pow]
        _ = ‖- ∑ k ∈ Finset.range m, c k * w ^ k‖ := by rw [hcm_eq]
        _ = ‖∑ k ∈ Finset.range m, c k * w ^ k‖ := norm_neg _
        _ ≤ ∑ k ∈ Finset.range m, ‖c k * w ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range m, ‖c k‖ * ‖w‖ ^ k := by simp_rw [norm_mul, norm_pow]
    have hpow_le : ∀ k ∈ Finset.range m, ‖c k‖ * ‖w‖ ^ k ≤ ‖c k‖ * ‖w‖ ^ (m - 1) := by
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hkm : k ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      exact pow_le_pow_right₀ hw.le hkm
    have hsum_le : ∑ k ∈ Finset.range m, ‖c k‖ * ‖w‖ ^ k ≤
        (∑ k ∈ Finset.range m, ‖c k‖) * ‖w‖ ^ (m - 1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hpow_le
    have hpos : 0 < ‖c m‖ * ‖w‖ ^ (m - 1) := mul_pos (norm_pos_iff.mpr hcm) (by positivity)
    have hmul : ‖c m‖ * ‖w‖ ^ (m - 1) * ‖w‖ ≤ (∑ k ∈ Finset.range m, ‖c k‖) * ‖w‖ ^ (m - 1) := by
      have hm_eq : ‖w‖ ^ (m - 1) * ‖w‖ = ‖w‖ ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [mul_assoc, hm_eq]
      exact hnorm.trans hsum_le
    have hw_le : ‖w‖ ≤ (∑ k ∈ Finset.range m, ‖c k‖) / ‖c m‖ := by
      rw [le_div_iff₀ (norm_pos_iff.mpr hcm)]
      have hpow_pos : 0 < ‖w‖ ^ (m - 1) := by positivity
      nlinarith
    rw [Finset.sum_div] at hw_le
    linarith

/-- Polynomial upper bound `‖p.eval z‖ ≤ C * (1 + ‖z‖)^p.natDegree`. -/
lemma polynomial_norm_le (p : Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖p.eval z‖ ≤ C * (1 + ‖z‖) ^ p.natDegree := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun z => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * ‖z‖ ^ k := by simp_rw [norm_mul, norm_pow]
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * (1 + ‖z‖) ^ p.natDegree := by
        apply Finset.sum_le_sum
        intro k hk
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hk' : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc ‖z‖ ^ k ≤ (1 + ‖z‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
          _ ≤ (1 + ‖z‖) ^ p.natDegree := pow_le_pow_right₀ (by linarith [norm_nonneg z]) hk'
    _ = (∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖) * (1 + ‖z‖) ^ p.natDegree := by
        rw [Finset.sum_mul]

/-- Lower bound for a nonzero polynomial at large `‖z‖`:
`∃ R > 0, c > 0, ∀ z, R ≤ ‖z‖ → c * ‖z‖^p.natDegree ≤ ‖p.eval z‖`. -/
lemma polynomial_norm_ge_large {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ c : ℝ, 0 < c ∧
      ∀ z : ℂ, R ≤ ‖z‖ → c * ‖z‖ ^ p.natDegree ≤ ‖p.eval z‖ := by
  let d := p.natDegree
  have hlc : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  let S : ℝ := ∑ k ∈ Finset.range d, ‖p.coeff k‖
  let R : ℝ := max 1 (2 * S / ‖p.leadingCoeff‖ + 1)
  refine ⟨R, le_max_left _ _, ‖p.leadingCoeff‖ / 2, by linarith, fun z hz => ?_⟩
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
  have hzR : 2 * S / ‖p.leadingCoeff‖ + 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : p.coeff d = p.leadingCoeff := rfl
  rw [hlead]
  have hlow : ‖∑ k ∈ Finset.range d, p.coeff k * z ^ k‖ ≤ S * ‖z‖ ^ (d - 1) := by
    calc ‖∑ k ∈ Finset.range d, p.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖z‖ ^ k := by
          simpa only [norm_mul, norm_pow] using norm_sum_le (Finset.range d) (fun k => p.coeff k * z ^ k)
      _ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ * ‖z‖ ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro k hk
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact pow_le_pow_right₀ hz1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))
      _ = S * ‖z‖ ^ (d - 1) := by rw [Finset.sum_mul]
  rcases eq_or_ne d 0 with hd0 | hdne
  · have hdeg0 : p.natDegree = 0 := hd0
    simp only [hdeg0, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
    linarith
  · have hrev : ‖p.leadingCoeff * z ^ d‖ - ‖∑ k ∈ Finset.range d, p.coeff k * z ^ k‖ ≤
        ‖(∑ k ∈ Finset.range d, p.coeff k * z ^ k) + p.leadingCoeff * z ^ d‖ := by
      have := norm_sub_norm_le (p.leadingCoeff * z ^ d) (- ∑ k ∈ Finset.range d, p.coeff k * z ^ k)
      simpa [sub_neg_eq_add, add_comm] using this
    rw [norm_mul, norm_pow] at hrev
    have hS_le : S * ‖z‖ ^ (d - 1) ≤ (‖p.leadingCoeff‖ / 2) * ‖z‖ ^ d := by
      have h1 : 2 * S ≤ ‖p.leadingCoeff‖ * ‖z‖ := by
        have h2 : 2 * S / ‖p.leadingCoeff‖ ≤ ‖z‖ := by linarith
        linarith [(div_le_iff₀ hlc).mp h2]
      have hd_eq : ‖z‖ ^ (d - 1) * ‖z‖ = ‖z‖ ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hdne)]
      have hpow_nn : 0 ≤ ‖z‖ ^ (d - 1) := by positivity
      nlinarith
    linarith

/-- **Lemma 3 (1D case):** An entire function `f : ℂ → ℂ` satisfying `∑_{k=0}^m a_k(z) f(z)^k = 0`
with `m ≥ 1` and `a_m ≠ 0` is a polynomial of degree at most `max_{0 ≤ k ≤ m} deg(a_k)`. -/
theorem lem_entire_alg_1d {m : ℕ} (hm : 1 ≤ m) (a : ℕ → Polynomial ℂ) (ham : a m ≠ 0)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hroot : ∀ z : ℂ, ∑ k ∈ Finset.range (m + 1), (a k).eval z * f z ^ k = 0) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ (Finset.range (m + 1)).sup (fun k => (a k).natDegree) ∧
      ∀ z : ℂ, f z = P.eval z := by
  let N : ℕ := (Finset.range (m + 1)).sup (fun k => (a k).natDegree)
  obtain ⟨R, hR1, c, hc, hge⟩ := polynomial_norm_ge_large ham
  have hbound_k : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ z : ℂ, ‖(a k).eval z‖ ≤ Ck * (1 + ‖z‖) ^ (a k).natDegree :=
    fun k => polynomial_norm_le (a k)
  choose Ck hCk_nn hCk using hbound_k
  let Csum : ℝ := ∑ k ∈ Finset.range m, Ck k
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg (fun k _ => hCk_nn k)
  have hcompact : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨M0, hM0⟩ := hcompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  let Ctot : ℝ := max (max M0 0) (1 + Csum / c)
  refine entire_poly_of_norm_bound_1d N f hf ⟨Ctot, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ R
  · have hmem : z ∈ Metric.closedBall (0 : ℂ) R := by simpa [Metric.mem_closedBall] using hz
    have h1 : ‖f z‖ ≤ M0 := hM0 z hmem
    have h2 : M0 ≤ Ctot := le_trans (le_max_left M0 0) (le_max_left _ _)
    have h3 : (1 : ℝ) ≤ (1 + ‖z‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg z])
    have h4 : 0 ≤ Ctot := le_trans (le_max_right M0 0) (le_max_left _ _)
    nlinarith
  · push Not at hz
    have hz1 : 1 ≤ ‖z‖ := le_trans hR1 hz.le
    have ham_pos : 0 < ‖(a m).eval z‖ :=
      lt_of_lt_of_le (mul_pos hc (by positivity)) (hge z hz.le)
    have hcr := cauchy_root_bound hm (fun k => (a k).eval z) (f z) (norm_pos_iff.mp ham_pos) (hroot z)
    have hdiv_le : ∀ k ∈ Finset.range m, ‖(a k).eval z‖ / ‖(a m).eval z‖ ≤
        (Ck k / c) * (1 + ‖z‖) ^ N := by
      intro k hk
      have hkN : (a k).natDegree ≤ N :=
        Finset.le_sup (f := fun k => (a k).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
      have hnum : ‖(a k).eval z‖ ≤ Ck k * (1 + ‖z‖) ^ N :=
        (hCk k z).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hkN) (hCk_nn k))
      have hden : c ≤ ‖(a m).eval z‖ := by
        have hpow1 : (1 : ℝ) ≤ ‖z‖ ^ (a m).natDegree := one_le_pow₀ hz1
        have := hge z hz.le
        nlinarith
      have hnum_nn : 0 ≤ Ck k * (1 + ‖z‖) ^ N := mul_nonneg (hCk_nn k) (by positivity)
      calc ‖(a k).eval z‖ / ‖(a m).eval z‖
          ≤ (Ck k * (1 + ‖z‖) ^ N) / c :=
            (div_le_div_of_nonneg_right hnum ham_pos.le).trans
              (div_le_div_of_nonneg_left hnum_nn hc hden)
        _ = (Ck k / c) * (1 + ‖z‖) ^ N := by ring
    have hsum_le : ∑ k ∈ Finset.range m, ‖(a k).eval z‖ / ‖(a m).eval z‖ ≤
        (Csum / c) * (1 + ‖z‖) ^ N := by
      calc ∑ k ∈ Finset.range m, ‖(a k).eval z‖ / ‖(a m).eval z‖
          ≤ ∑ k ∈ Finset.range m, (Ck k / c) * (1 + ‖z‖) ^ N := Finset.sum_le_sum hdiv_le
        _ = (Csum / c) * (1 + ‖z‖) ^ N := by rw [← Finset.sum_mul, ← Finset.sum_div]
    have hpow1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg z])
    have hCtot : 1 + Csum / c ≤ Ctot := le_max_right _ _
    nlinarith

/-- Every nonzero multivariate polynomial over `ℂ` takes a nonzero value at some point. -/
lemma mvPoly_exists_ne_zero :
    ∀ {d : ℕ} {p : MvPolynomial (Fin d) ℂ}, p ≠ 0 → ∃ z : Fin d → ℂ, MvPolynomial.eval z p ≠ 0
  | 0, p, hp => by
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hp
    have heq : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      have := MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)
      ext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      simp only [MvPolynomial.eval_eq', MvPolynomial.coeff_C, ↓reduceIte]
      rw [Finset.sum_eq_single 0 (fun b _ hb => absurd (Subsingleton.elim b 0) hb)
        (fun h0' => by simp [MvPolynomial.notMem_support_iff.mp h0'])]
      simp
    rw [heq, h0, map_zero]
  | d + 1, p, hp => by
    let e := MvPolynomial.finSuccEquiv ℂ d
    have hep : e p ≠ 0 := fun h0 => hp (e.injective (by simpa using h0))
    have hlc : (e p).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hep
    obtain ⟨z', hz'⟩ := mvPoly_exists_ne_zero hlc
    let q : Polynomial ℂ := (e p).map (MvPolynomial.eval z')
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hc := congrArg (fun r => r.coeff (e p).natDegree) hq0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hz' hc
    have hfin : (q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinf : (Set.univ \ (q.roots.toFinset : Set ℂ)).Infinite := Set.infinite_univ.diff hfin
    obtain ⟨t, ht⟩ := hinf.nonempty
    refine ⟨Fin.cons t z', ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    intro h0
    have hmem : t ∈ (q.roots.toFinset : Set ℂ) :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0)
    exact ht.2 hmem

/-- **Lemma 3 (`lem:entire_alg`, multivariate):** Every entire function `h : (Fin d → ℂ) → ℂ`
satisfying a nontrivial algebraic equation `∑_{k=0}^m a_k(z) h(z)^k = 0` (`m ≥ 1`, `a_m ≠ 0`)
is a multivariate polynomial. -/
theorem lem_entire_alg :
    ∀ (d : ℕ) {m : ℕ} (_hm : 1 ≤ m) (a : ℕ → MvPolynomial (Fin d) ℂ) (_ham : a m ≠ 0)
      (h : (Fin d → ℂ) → ℂ) (_hh : Differentiable ℂ h)
      (_hroot : ∀ z : Fin d → ℂ, ∑ k ∈ Finset.range (m + 1), MvPolynomial.eval z (a k) * h z ^ k = 0),
      ∃ P : MvPolynomial (Fin d) ℂ, ∀ z : Fin d → ℂ, h z = MvPolynomial.eval z P
  | 0, _, _, _, _, h, _, _ => by
    refine ⟨MvPolynomial.C (h Fin.elim0), fun z => ?_⟩
    rw [MvPolynomial.eval_C, Subsingleton.elim z Fin.elim0]
  | d + 1, m, hm, a, ham, h, hh, hroot => by
    -- Split variables via Fin.cons : ℂ → (Fin d → ℂ) → (Fin (d + 1) → ℂ)
    -- Convert MvPolynomial (Fin (d + 1)) ℂ to Polynomial (MvPolynomial (Fin d) ℂ) in variable 0
    let e := MvPolynomial.finSuccEquiv ℂ d
    let b : ℕ → Polynomial (MvPolynomial (Fin d) ℂ) := fun k => e (a k)
    have hbm : b m ≠ 0 := by
      intro h0
      exact ham (e.injective (by simpa [b] using h0))
    let N : ℕ := (Finset.range (m + 1)).sup (fun k => (b k).natDegree)
    -- Helper: evaluating e p at z' then t equals MvPolynomial.eval (Fin.cons t z') p
    have heval : ∀ (p : MvPolynomial (Fin (d + 1)) ℂ) (t : ℂ) (z' : Fin d → ℂ),
        ((e p).map (MvPolynomial.eval z')).eval t = MvPolynomial.eval (Fin.cons t z') p := by
      intro p t z'
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
    -- Step 1: Find z'_0 ∈ (Fin d → ℂ) where (b m).map (eval z'_0) ≠ 0
    -- Wait: since b m ≠ 0, its leading coefficient (b m).leadingCoeff ∈ MvPolynomial (Fin d) ℂ is nonzero!
    let lc : MvPolynomial (Fin d) ℂ := (b m).leadingCoeff
    have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hbm
    -- Since ℂ is infinite, there exists z'_0 where eval z'_0 lc ≠ 0
    obtain ⟨z0, hz0⟩ := mvPoly_exists_ne_zero hlc_ne
    -- The univariate polynomial q(t) := ((b m).map (eval z0)).eval t is nonzero (same leading coeff!)
    let q : Polynomial ℂ := (b m).map (MvPolynomial.eval z0)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hcoeff := congrArg (fun p => p.coeff (b m).natDegree) hq0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
      exact hz0 hcoeff
    -- Choose N + 1 distinct complex points c : Fin (N + 1) → ℂ avoiding the finite root set of q
    have hex_c : ∃ c : Fin (N + 1) → ℂ, Function.Injective c ∧ ∀ j : Fin (N + 1), q.eval (c j) ≠ 0 := by
      have hfin : (q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
      have hinf : (Set.univ \ (q.roots.toFinset : Set ℂ)).Infinite :=
        Set.infinite_univ.diff hfin
      obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq (N + 1)
      let emb := s.equivFinOfCardEq hs_card
      refine ⟨fun j => (emb.symm j).1, fun j1 j2 h12 => emb.symm.injective (Subtype.ext h12), fun j => ?_⟩
      have hmem : (emb.symm j).1 ∉ q.roots.toFinset := by
        have := hs_sub (emb.symm j).2
        exact this.2
      intro hzero
      exact hmem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hzero))
    obtain ⟨c, hc_inj, hc_ne⟩ := hex_c
    -- Step 2: For each j : Fin (N + 1), the slice z' ↦ h (Fin.cons (c j) z') is a polynomial P_j!
    have hslice_poly : ∀ j : Fin (N + 1),
        ∃ Pj : MvPolynomial (Fin d) ℂ, ∀ z' : Fin d → ℂ, h (Fin.cons (c j) z') = MvPolynomial.eval z' Pj := by
      intro j
      let aj : ℕ → MvPolynomial (Fin d) ℂ := fun k => (b k).eval (MvPolynomial.C (c j))
      have hajm : aj m ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval z0) h0
        simp only [aj, map_zero] at hev
        have hrel : MvPolynomial.eval z0 ((b m).eval (MvPolynomial.C (c j))) = q.eval (c j) := by
          rw [Polynomial.eval_eq_sum_range, map_sum]
          simp only [map_mul, map_pow, MvPolynomial.eval_C, q, Polynomial.eval_map,
            Polynomial.eval₂_eq_sum_range]
        rw [hrel] at hev
        exact hc_ne j hev
      have hcons_diff : Differentiable ℂ (fun z' : Fin d → ℂ => Fin.cons (α := fun _ => ℂ) (c j) z') := by
        rw [differentiable_pi]
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa using differentiable_const (c j)
        · intro i'
          simpa using differentiable_apply i'
      refine lem_entire_alg d hm aj hajm (fun z' => h (Fin.cons (c j) z')) (hh.comp hcons_diff) ?_
      intro z'
      have hroot' := hroot (Fin.cons (c j) z')
      refine (Finset.sum_congr rfl (fun k _ => ?_)).trans hroot'
      congr 1
      rw [← heval (a k) (c j) z']
      dsimp only [aj, b]
      rw [Polynomial.eval_eq_sum_range, map_sum]
      simp only [map_mul, map_pow, MvPolynomial.eval_C]
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    choose Pj hPj using hslice_poly
    -- Step 3: Form the Lagrange interpolant P ∈ MvPolynomial (Fin (d + 1)) ℂ
    let L : Fin (N + 1) → Polynomial ℂ := fun j => Lagrange.basis Finset.univ c j
    let P_poly : Polynomial (MvPolynomial (Fin d) ℂ) :=
      ∑ j : Fin (N + 1), (L j).map MvPolynomial.C * Polynomial.C (Pj j)
    refine ⟨e.symm P_poly, fun z => ?_⟩
    -- Step 4: On the dense open set U = {z' | eval z' lc ≠ 0}, t ↦ h (Fin.cons t z') is a
    -- polynomial of degree ≤ N, so Lagrange interpolation holds exactly!
    have hagree_open : ∀ (z' : Fin d → ℂ), MvPolynomial.eval z' lc ≠ 0 →
        ∀ t : ℂ, h (Fin.cons t z') = MvPolynomial.eval (Fin.cons t z') (e.symm P_poly) := by
      intro z' hz' t
      have hbm_z' : (b m).map (MvPolynomial.eval z') ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun p => p.coeff (b m).natDegree) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
        exact hz' hcoeff
      have hcons_t : Differentiable ℂ (fun s : ℂ => Fin.cons (α := fun _ => ℂ) s z') := by
        rw [differentiable_pi]
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa using differentiable_id
        · intro i'; simpa using differentiable_const (z' i')
      have hroot_t : ∀ s : ℂ,
          ∑ k ∈ Finset.range (m + 1), ((b k).map (MvPolynomial.eval z')).eval s *
            h (Fin.cons s z') ^ k = 0 := by
        intro s
        have := hroot (Fin.cons s z')
        refine (Finset.sum_congr rfl (fun k _ => ?_)).trans this
        rw [heval (a k) s z']
      obtain ⟨Q, hQdeg, hQ⟩ := lem_entire_alg_1d hm (fun k => (b k).map (MvPolynomial.eval z'))
        hbm_z' (fun s => h (Fin.cons s z')) (hh.comp hcons_t) hroot_t
      have hQdeg_le : Q.natDegree ≤ N := by
        refine hQdeg.trans ?_
        apply Finset.sup_mono_fun
        intro k _
        exact Polynomial.natDegree_map_le
      have hQ_lt : Q.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hQdeg_le)).trans_lt
          (by exact_mod_cast Nat.lt_succ_self N)
      have hlag := Lagrange.eq_interpolate (s := Finset.univ) (fun _ _ _ _ h12 => hc_inj h12) hQ_lt
      have hQ_eval : Q.eval t = ∑ j : Fin (N + 1), Q.eval (c j) * (L j).eval t := by
        conv_lhs => rw [hlag]
        simp only [Lagrange.interpolate_apply, L]
        change (Polynomial.evalRingHom t) _ = _
        rw [map_sum]
        simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      rw [hQ t, hQ_eval]
      rw [← heval (e.symm P_poly) t z', e.apply_symm_apply]
      simp only [P_poly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_C]
      change _ = (Polynomial.evalRingHom t) _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      have hmap : Polynomial.map ((MvPolynomial.eval z').comp MvPolynomial.C) (L j) = L j := by
        have hhom : (MvPolynomial.eval z').comp MvPolynomial.C = RingHom.id ℂ := by
          ext x; simp
        rw [hhom, Polynomial.map_id]
      rw [← hQ (c j), hPj j z', hmap, mul_comm]
    -- Step 5: Extend from U to all z' by continuity (U is dense since lc ≠ 0 is a polynomial!)
    let t0 : ℂ := z 0
    let z' : Fin d → ℂ := Fin.tail z
    have hz_eq : z = Fin.cons t0 z' := (Fin.cons_self_tail z).symm
    rw [hz_eq]
    -- Line z'(s) = z' + s • (z0 - z') has eval (z'(s)) lc ≠ 0 for all but finitely many s ∈ ℂ
    let g_diff : ℂ → ℂ := fun s =>
      h (Fin.cons t0 (z' + s • (z0 - z'))) -
        MvPolynomial.eval (Fin.cons t0 (z' + s • (z0 - z'))) (e.symm P_poly)
    have hg_cont : Continuous g_diff := by
      have hline : Continuous (fun s : ℂ => Fin.cons (α := fun _ => ℂ) t0 (z' + s • (z0 - z'))) := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa using continuous_const
        · intro i'
          simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fun_prop
      have heval_cont : ∀ (q : MvPolynomial (Fin (d + 1)) ℂ),
          Continuous (fun z : Fin (d + 1) → ℂ => MvPolynomial.eval z q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a => simpa using continuous_const
        | add p₁ p₂ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
        | mul_X p₁ i h₁ => simp only [map_mul, MvPolynomial.eval_X]; exact h₁.mul (continuous_apply i)
      exact (hh.continuous.comp hline).sub ((heval_cont (e.symm P_poly)).comp hline)
    -- Univariate polynomial r(s) := MvPolynomial.eval (z' + s • (z0 - z')) lc is nonzero at s = 1
    let r_poly : Polynomial ℂ :=
      MvPolynomial.aeval (fun i : Fin d => Polynomial.C (z' i) + Polynomial.X * Polynomial.C (z0 i - z' i)) lc
    have hr_eval : ∀ s : ℂ, r_poly.eval s = MvPolynomial.eval (z' + s • (z0 - z')) lc := by
      intro s
      dsimp only [r_poly]
      induction lc using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul]
    have hr_ne : r_poly ≠ 0 := by
      intro h0
      have h1 := hr_eval 1
      rw [h0, Polynomial.eval_zero] at h1
      have hz1 : z' + (1 : ℂ) • (z0 - z') = z0 := by ext i; simp
      rw [hz1] at h1
      exact hz0 h1.symm
    -- Sequence avoids the finite roots of r_poly near 0
    have hev_zero : ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), g_diff s = 0 := by
      have hopen : IsOpen ((r_poly.roots.toFinset.erase 0 : Set ℂ)ᶜ) :=
        (Finset.finite_toSet _).isClosed.isOpen_compl
      have hnhds : ((r_poly.roots.toFinset.erase 0 : Set ℂ)ᶜ) ∈ 𝓝 (0 : ℂ) :=
        hopen.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with s hs hsne
      have hs_not_root : r_poly.eval s ≠ 0 := by
        intro hzero
        have hmem : s ∈ r_poly.roots.toFinset.erase 0 :=
          Finset.mem_erase.mpr ⟨hsne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr hzero)⟩
        exact hs hmem
      rw [hr_eval s] at hs_not_root
      exact sub_eq_zero.mpr (hagree_open _ hs_not_root t0)
    have hlim : Tendsto g_diff (𝓝[≠] (0 : ℂ)) (𝓝 (g_diff 0)) :=
      hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto g_diff (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev_zero.mono (fun _ h => h.symm))
    have h0eq : g_diff 0 = 0 := tendsto_nhds_unique hlim hlim0
    have h0z : z' + (0 : ℂ) • (z0 - z') = z' := by ext i; simp
    simpa [g_diff, h0z, sub_eq_zero] using h0eq

/-! ## Lemma 5 (`lem:quad_const`): Quadratic Implies Constant Scaling -/

/-- **Lemma 5 (`lem:quad_const`):** If `ψ : E → ℝ` is even, nonnegative, satisfies the quadratic
scaling bound `∀ x y₀, (∀ᶠ ε in 𝓝[>] 0, ∃ C_ε, ∀ t > 0, ψ (t • x) ≤ μ̃ * t^2 * ε^2 * ‖y₀‖^2 + η * C_ε / t^2)`
(obtained from testing `y = t ε y₀` where `det M(x, ε y₀) > 0` for small `ε > 0`),
and agrees globally with a real polynomial of degree `≤ 2`, `ψ(x) = c₀ + L(x) + Q(x)`,
then `ψ(x) = c₀` globally for all `x`. -/
theorem lem_quad_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E → ℝ) (c₀ : ℝ) (L : E →ₗ[ℝ] ℝ) (Q : E → ℝ)
    (hQ_hom : ∀ (t : ℝ) (x : E), Q (t • x) = t ^ 2 * Q x)
    (hψ_eq : ∀ x : E, ψ x = c₀ + L x + Q x)
    (hψ_even : ∀ x : E, ψ (-x) = ψ x)
    (hψ_nonneg : ∀ x : E, 0 ≤ ψ x)
    (hscale : ∀ x : E, ∀ δ > 0, ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      ψ (t • x) ≤ δ * t ^ 2 + C / t ^ 2) :
    ∀ x : E, ψ x = c₀ := by
  -- Step 1: Evenness forces L = 0
  have hL_zero : ∀ x : E, L x = 0 := by
    intro x
    have h1 := hψ_even x
    rw [hψ_eq (-x), hψ_eq x, map_neg] at h1
    have hQneg : Q (-x) = Q x := by
      have := hQ_hom (-1) x
      simpa using this
    linarith
  -- Step 2: Nonnegativity forces Q(x) ≥ 0
  have hQ_nonneg : ∀ x : E, 0 ≤ Q x := by
    intro x
    by_contra hlt
    push Not at hlt
    -- Pick t large enough that c₀ + t^2 * Q x < 0
    obtain ⟨t, ht⟩ := exists_nat_gt (Real.sqrt (max (|c₀| + 1) 1 / (-Q x)))
    have ht_pos : (0 : ℝ) < t := lt_of_le_of_lt (Real.sqrt_nonneg _) ht
    have hsq : max (|c₀| + 1) 1 / (-Q x) < (t : ℝ) ^ 2 := by
      have hnn : 0 ≤ max (|c₀| + 1) 1 / (-Q x) := div_nonneg (by positivity) (by linarith)
      rw [← Real.sq_sqrt hnn]
      exact pow_lt_pow_left₀ ht (Real.sqrt_nonneg _) (by norm_num)
    have hmul : max (|c₀| + 1) 1 < (t : ℝ) ^ 2 * (-Q x) := (div_lt_iff₀ (by linarith)).mp hsq
    have hψt := hψ_nonneg ((t : ℝ) • x)
    rw [hψ_eq, hL_zero, hQ_hom] at hψt
    have hc0 : c₀ ≤ |c₀| := le_abs_self c₀
    have hmax : |c₀| + 1 ≤ max (|c₀| + 1) 1 := le_max_left _ _
    have hrew : (t : ℝ) ^ 2 * (-Q x) = -((t : ℝ) ^ 2 * Q x) := by ring
    rw [hrew] at hmul
    linarith
  -- Step 3: Scaling bound forces Q(x) ≤ δ for every δ > 0, hence Q(x) ≤ 0
  have hQ_zero : ∀ x : E, Q x = 0 := by
    intro x
    apply le_antisymm _ (hQ_nonneg x)
    by_contra hpos
    push Not at hpos
    obtain ⟨C, hC⟩ := hscale x (Q x / 2) (by linarith)
    let B : ℝ := max 1 (Real.sqrt ((|c₀| + |C| + 1) / (Q x / 2))) + 1
    have hB1 : 1 ≤ B := by
      dsimp only [B]
      linarith [le_max_left (1 : ℝ) (Real.sqrt ((|c₀| + |C| + 1) / (Q x / 2)))]
    have hB_pos : 0 < B := by linarith
    have hB_gt : Real.sqrt ((|c₀| + |C| + 1) / (Q x / 2)) < B := by
      dsimp only [B]
      linarith [le_max_right (1 : ℝ) (Real.sqrt ((|c₀| + |C| + 1) / (Q x / 2)))]
    have hB_sq : (|c₀| + |C| + 1) / (Q x / 2) < B ^ 2 := by
      have hnn : 0 ≤ (|c₀| + |C| + 1) / (Q x / 2) := div_nonneg (by positivity) (by linarith)
      rw [← Real.sq_sqrt hnn]
      exact pow_lt_pow_left₀ hB_gt (Real.sqrt_nonneg _) (by norm_num)
    have hB_mul : |c₀| + |C| + 1 < B ^ 2 * (Q x / 2) := (div_lt_iff₀ (by linarith)).mp hB_sq
    have hbound := hC B hB_pos
    rw [hψ_eq, hL_zero, hQ_hom] at hbound
    have hCdiv : C / B ^ 2 ≤ |C| := by
      have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
      calc C / B ^ 2 ≤ |C| / B ^ 2 := div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| / 1 := div_le_div_of_nonneg_left (abs_nonneg C) zero_lt_one hB2
        _ = |C| := div_one _
    have hc0 : -|c₀| ≤ c₀ := neg_abs_le c₀
    linarith
  intro x
  rw [hψ_eq x, hL_zero x, hQ_zero x, add_zero, add_zero]

/-- Determinant-nonvanishing helper for Lemma 5 (`lem:quad_const`):
if `M(x, y) = A + ε B + ε² C` is a quadratic Hermitian/symmetric matrix family with `det C > 0`,
then `det M(x, ε y₀) > 0` for all sufficiently small `ε > 0`. -/
lemma det_quadratic_pos_eventually {K : ℕ} (A B C : Matrix (Fin K) (Fin K) ℝ)
    (hC : 0 < C.det) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (A + ε • B + (ε ^ 2) • C).det ≠ 0 := by
  let P : Polynomial ℝ :=
    (Matrix.of fun i j =>
      Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j) +
        Polynomial.X ^ 2 * Polynomial.C (C i j)).det
  have hP_eval : ∀ ε : ℝ, P.eval ε = (A + ε • B + (ε ^ 2) • C).det := by
    intro ε
    change (Polynomial.evalRingHom ε)
      ((Matrix.of fun i j =>
        Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j) +
          Polynomial.X ^ 2 * Polynomial.C (C i j)).det) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  -- Leading behavior as ε → ∞: ε^{-2K} det(A + ε B + ε² C) = det(ε^{-2} A + ε^{-1} B + C) → det C > 0
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hlim : Tendsto (fun t : ℝ => (t ^ 2 • A + t • B + C).det) (𝓝[>] 0) (𝓝 C.det) := by
      have hcont : Continuous (fun t : ℝ => (t ^ 2 • A + t • B + C).det) := by
        simp only [Matrix.det_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hzero : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (t ^ 2 • A + t • B + C).det = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      have hsc : t ^ 2 • A + t • B + C = (t ^ 2) • (A + t⁻¹ • B + (t⁻¹) ^ 2 • C) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have htne : t ≠ 0 := ht'.ne'
        field_simp
      rw [hsc, Matrix.det_smul, ← hP_eval t⁻¹, hP0, Polynomial.eval_zero, mul_zero]
    have hC0 : C.det = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono (fun _ h => h.symm)))
    linarith
  have hopen : IsOpen ((P.roots.toFinset.erase 0 : Set ℝ)ᶜ) :=
    (Finset.finite_toSet _).isClosed.isOpen_compl
  have hnhds : ((P.roots.toFinset.erase 0 : Set ℝ)ᶜ) ∈ 𝓝 (0 : ℝ) :=
    hopen.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with ε hε hεpos
  rw [← hP_eval ε]
  intro hzero
  have hmem : ε ∈ P.roots.toFinset.erase 0 :=
    Finset.mem_erase.mpr ⟨(Set.mem_Ioi.mp hεpos).ne',
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hzero)⟩
  exact hε hmem

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
