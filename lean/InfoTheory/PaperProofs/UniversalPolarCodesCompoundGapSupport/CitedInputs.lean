import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.DepthConverse
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Bhattacharyya
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Cited inputs

Published results the paper uses without reproving them. Each is a named
`Prop`, stated in the generality of its source, with a proved instance that
shows the statement is not vacuous. Theorems that use a cited input take it
as an explicit hypothesis; nothing here is an axiom.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap

open InfoTheory.Solutions.PolarCodeScalingExponent
open InfoTheory.Problems.PolarCodeScalingExponent

variable {ℓ : ℕ}

/-- A polarizing kernel: invertible, and no column permutation of it is upper
triangular (Korada, Şaşoğlu and Urbanke, IEEE Trans. Inf. Theory 56(12), 2010,
Lemma 3 and the abstract: such a kernel satisfies their polarizing
condition (5)). Rows index message bits and columns code bits, `x = u G`. -/
def IsPolarizing (ℓ : ℕ) (G : Fin ℓ → Fin ℓ → ZMod 2) : Prop :=
  IsInvertibleKernel ℓ G ∧ ∀ σ : Equiv.Perm (Fin ℓ), ∃ i j : Fin ℓ, j < i ∧ G i (σ j) ≠ 0

open Classical in
/-- Fraction of depth-`n` tree channels whose Bhattacharyya parameter is at
most `2^{-ℓ^{nβ}}`: KSU's `Pr[Z_n ≤ 2^{-ℓ^{nβ}}]` for the uniform branch
process. -/
noncomputable def goodFraction (ℓ : ℕ) (G : Fin ℓ → Fin ℓ → ZMod 2) (W : FiniteBMS) (β : ℝ)
    (n : ℕ) : ℝ :=
  ((Finset.univ.filter fun v : Fin n → Fin ℓ =>
      (descend (FiniteBMS.child G) n W v).bhattacharyya ≤ (2 : ℝ) ^ (-(ℓ : ℝ) ^ ((n : ℝ) * β))).card
    : ℝ) / (ℓ : ℝ) ^ n

/-- **Cited input (KSU, Theorem 9: universal bound on the rate of
polarization).** S. B. Korada, E. Şaşoğlu and R. Urbanke, "Polar codes:
Characterization of exponent, bounds, and constructions," IEEE Trans. Inf.
Theory, vol. 56, no. 12, pp. 6253–6264, Dec. 2010, Theorem 9 (arXiv:0901.0536v2):
for a symmetric binary-input DMC `W`, an `ℓ × ℓ` polarizing matrix `G` and
any `β < log_ℓ 2 / ℓ`, `lim_n Pr[Z_n ≤ 2^{-ℓ^{nβ}}] = I(W)`. Here only
`β > 0` is used, and `I(W) = 1 - H(W)` is the symmetric capacity in bits. -/
def KSUTheorem9 : Prop :=
  ∀ (ℓ : ℕ) (G : Fin ℓ → Fin ℓ → ZMod 2), IsPolarizing ℓ G →
    ∀ (W : FiniteBMS) (β : ℝ), 0 < β → β < Real.logb ℓ 2 / ℓ →
      Tendsto (goodFraction ℓ G W β) atTop (𝓝 (1 - W.entropy))

/-- In every subtree, the tree channels of a perfect channel are perfect. -/
theorem descend_entropy_eq_zero (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (W : FiniteBMS) (hW : W.entropy = 0) (n : ℕ) (v : Fin n → Fin ℓ) :
    (descend (FiniteBMS.child G) n W v).entropy = 0 := by
  have hsum := sum_descend_entropy G hG n W
  rw [hW, mul_zero] at hsum
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
    (FiniteBMS.entropy_mem_Icc (descend (FiniteBMS.child G) n W w)).1).1 hsum v
    (Finset.mem_univ v)
  exact h

/-- In every subtree, the tree channels of a useless channel are useless. -/
theorem descend_entropy_eq_one (G : Fin ℓ → Fin ℓ → ZMod 2) (hG : IsInvertibleKernel ℓ G)
    (W : FiniteBMS) (hW : W.entropy = 1) (n : ℕ) (v : Fin n → Fin ℓ) :
    (descend (FiniteBMS.child G) n W v).entropy = 1 := by
  have hsum := sum_descend_entropy G hG n W
  rw [hW, mul_one] at hsum
  have hsum' : ∑ w : Fin n → Fin ℓ, (1 - (descend (FiniteBMS.child G) n W w).entropy) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp [Fintype.card_pi]
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
    sub_nonneg.mpr (FiniteBMS.entropy_mem_Icc (descend (FiniteBMS.child G) n W w)).2).1 hsum' v
    (Finset.mem_univ v)
  linarith

/-- **Non-vacuity of `KSUTheorem9`.** Its conclusion holds, for every
invertible kernel and every `β`, at the two extreme channels: perfect
(`H = 0`) and useless (`H = 1`). -/
theorem ksuTheorem9_extremal (hℓ : 0 < ℓ) (G : Fin ℓ → Fin ℓ → ZMod 2)
    (hG : IsInvertibleKernel ℓ G) (W : FiniteBMS) (hW : W.entropy = 0 ∨ W.entropy = 1)
    (β : ℝ) : Tendsto (goodFraction ℓ G W β) atTop (𝓝 (1 - W.entropy)) := by
  classical
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rcases hW with h0 | h1
  · have hgood : ∀ n, goodFraction ℓ G W β n = 1 := by
      intro n
      unfold goodFraction
      rw [Finset.filter_true_of_mem]
      · simp [Fintype.card_pi, hℓR.ne']
      · intro v _
        have hz := (descend (FiniteBMS.child G) n W v).bhattacharyya_sq_le_entropy_twice
        rw [descend_entropy_eq_zero G hG W h0 n v, mul_zero] at hz
        have : (descend (FiniteBMS.child G) n W v).bhattacharyya = 0 := by
          nlinarith [(descend (FiniteBMS.child G) n W v).bhattacharyya_nonneg]
        rw [this]
        positivity
    rw [show goodFraction ℓ G W β = fun _ => 1 from funext hgood, h0, sub_zero]
    exact tendsto_const_nhds
  · have hgood : ∀ n, goodFraction ℓ G W β n = 0 := by
      intro n
      unfold goodFraction
      rw [Finset.filter_false_of_mem]
      · simp
      · intro v _ hv
        have hz := (descend (FiniteBMS.child G) n W v).entropy_le_bhattacharyya
        rw [descend_entropy_eq_one G hG W h1 n v] at hz
        have hlt : (2 : ℝ) ^ (-(ℓ : ℝ) ^ ((n : ℝ) * β)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
            (neg_lt_zero.mpr (Real.rpow_pos_of_pos hℓR _))
        linarith
    rw [show goodFraction ℓ G W β = fun _ => 0 from funext hgood, h1, sub_self]
    exact tendsto_const_nhds

/-! ### Efron–Stein -/

/-- **Cited input (Efron–Stein inequality, predictor form).** B. Efron and
C. Stein, "The jackknife estimate of variance," Ann. Statist., vol. 9, no. 3,
pp. 586–596, 1981; S. Boucheron, G. Lugosi and P. Massart, *Concentration
Inequalities: A Nonasymptotic Theory of Independence*, Oxford Univ. Press,
2013, Theorem 3.1 and the remark after it: for independent `Y_1, …, Y_n`, a
square-integrable `f(Y)`, and any `f_j(Y)` that does not depend on `Y_j`,
`Var f(Y) ≤ Σ_j E[(f(Y) - f_j(Y))²]`. Stated on finite product spaces. -/
def EfronStein : Prop :=
  ∀ (n : ℕ) (O : Type) [Fintype O] [DecidableEq O] (p : Fin n → O → ℝ),
    (∀ k o, 0 ≤ p k o) → (∀ k, ∑ o, p k o = 1) →
    ∀ (f : (Fin n → O) → ℝ) (fj : Fin n → (Fin n → O) → ℝ),
      (∀ j ω o, fj j (Function.update ω j o) = fj j ω) →
      ∑ ω, (∏ k, p k (ω k)) * (f ω - ∑ ω', (∏ k, p k (ω' k)) * f ω') ^ 2 ≤
        ∑ j, ∑ ω, (∏ k, p k (ω k)) * (f ω - fj j ω) ^ 2

/-- The variance is the least mean squared deviation from a constant. -/
theorem var_le_dev {Ω : Type} [Fintype Ω] (P f : Ω → ℝ) (hP0 : ∀ ω, 0 ≤ P ω)
    (hP1 : ∑ ω, P ω = 1) (c : ℝ) :
    ∑ ω, P ω * (f ω - ∑ ω', P ω' * f ω') ^ 2 ≤ ∑ ω, P ω * (f ω - c) ^ 2 := by
  set m := ∑ ω', P ω' * f ω'
  have h1 : ∑ ω, P ω * (f ω - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP1, one_mul, m, sub_self]
  have e : ∀ ω, P ω * (f ω - c) ^ 2 =
      P ω * (f ω - m) ^ 2 + 2 * (m - c) * (P ω * (f ω - m)) + (m - c) ^ 2 * P ω := by
    intro ω; ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h1, hP1]
  nlinarith [sq_nonneg (m - c)]

/-- **Non-vacuity of `EfronStein`:** its conclusion holds for one coordinate. -/
theorem efronStein_one (O : Type) [Fintype O] [DecidableEq O] (p : Fin 1 → O → ℝ)
    (hp0 : ∀ k o, 0 ≤ p k o) (hp1 : ∀ k, ∑ o, p k o = 1) (f : (Fin 1 → O) → ℝ)
    (fj : Fin 1 → (Fin 1 → O) → ℝ) (hb : ∀ j ω o, fj j (Function.update ω j o) = fj j ω) :
    ∑ ω, (∏ k, p k (ω k)) * (f ω - ∑ ω', (∏ k, p k (ω' k)) * f ω') ^ 2 ≤
      ∑ j, ∑ ω, (∏ k, p k (ω k)) * (f ω - fj j ω) ^ 2 := by
  rcases isEmpty_or_nonempty (Fin 1 → O) with hE | hne
  · simp
  obtain ⟨ω₀⟩ := hne
  have hconst : ∀ ω, fj 0 ω = fj 0 ω₀ := by
    intro ω
    have : Function.update ω₀ 0 (ω 0) = ω := by
      funext k; rw [Subsingleton.elim k 0]; simp
    rw [← this, hb]
  have hP1 : ∑ ω : Fin 1 → O, ∏ k, p k (ω k) = 1 := by
    rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun k _ => hp1 k
  rw [Fin.sum_univ_one]
  simp_rw [hconst]
  exact var_le_dev _ f (fun ω => Finset.prod_nonneg fun k _ => hp0 k _) hP1 _

/-! ### Weyl's theorem on polynomial sequences -/

/-- **Cited input (Weyl's theorem on polynomial sequences).** H. Weyl, "Über die
Gleichverteilung von Zahlen mod. Eins," Math. Ann., vol. 77, pp. 313–352,
1916; L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*,
Wiley, 1974, Ch. 1, Theorem 3.2: for a real polynomial `P` with at least one
irrational coefficient other than the constant term, `(P(n))` is uniformly
distributed mod 1. Stated in the exponential-sum form given by Weyl's
criterion at the first frequency: `(1/N) Σ_{n<N} e(P(n)) → 0`. -/
def WeylPolynomial : Prop :=
  ∀ P : Polynomial ℝ, (∃ i, 1 ≤ i ∧ Irrational (P.coeff i)) →
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * ((P.eval (n : ℝ) : ℝ) : ℂ))) atTop (𝓝 0)

/-- **Non-vacuity of `WeylPolynomial`:** its conclusion holds for every linear
polynomial `α n + β` with irrational `α` (geometric series). -/
theorem weylPolynomial_linear {α β : ℝ} (hα : Irrational α) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (((Polynomial.C α * Polynomial.X +
        Polynomial.C β).eval (n : ℝ) : ℝ) : ℂ))) atTop (𝓝 0) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) with hζ
  have hζ1 : ζ ≠ 1 := by
    rw [hζ, Ne, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h3 : (α : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2; rw [hn]; ring
    have h4 : α = (n : ℝ) := by exact_mod_cast h3
    exact hα ⟨(n : ℚ), by rw [h4]; simp⟩
  have hζn : ‖ζ‖ = 1 := by
    rw [hζ, show (2 * Real.pi * Complex.I * (α : ℂ)) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  set ω := Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) with hω
  have hωn : ‖ω‖ = 1 := by
    rw [hω, show (2 * Real.pi * Complex.I * (β : ℂ)) = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hterm : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * (((Polynomial.C α * Polynomial.X +
      Polynomial.C β).eval (n : ℝ) : ℝ) : ℂ)) = ω * ζ ^ n := by
    intro n
    rw [hζ, hω, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp
    ring
  have hpos : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hζ1)
  refine squeeze_zero_norm (a := fun N : ℕ => (2 / ‖ζ - 1‖) * (N : ℝ)⁻¹) (fun N => ?_) ?_
  · simp_rw [hterm]
    rw [← Finset.mul_sum, geom_sum_eq hζ1, norm_mul, norm_mul, norm_div, hωn, one_mul, norm_inv,
      Complex.norm_natCast, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine div_le_div_of_nonneg_right ?_ hpos.le
    calc ‖ζ ^ N - 1‖ ≤ ‖ζ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hζn]; norm_num
  · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 / ‖ζ - 1‖)

end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
