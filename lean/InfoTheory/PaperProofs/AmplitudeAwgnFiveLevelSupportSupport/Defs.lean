import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Core Definitions for Amplitude-Constrained AWGN Five-Level Support Paper

Unfolded concrete definitions of finite discrete input distributions on `ℝ`, the unit-noise
Gaussian density `φ`, the tilted moment generating function `M_P`, output density `p_P = φ * P`,
posterior mean `m_P`, posterior variance `v_P`, marginal information density `i_P`, mutual
information `I(P)`, shifted KKT function `G_P`, and foundational analytic identities:
- `infoDensity_eq_kl`: `i_P(x) = ∫ φ(y - x) log (φ(y - x) / p_P(y)) dy`
- `topsoe_le`: `I(P) ≤ ∑ i, P.w i * i_Q(P.x i)`
- `hasDerivAt_infoDensity`: `i_P'(x) = x - ∫ φ(z) m_P(x + z) dz`
- `hasDerivAt_infoDensity_deriv`: `i_P''(x) = 1 - ∫ φ(z) v_P(x + z) dz ≤ 1`
-/

open scoped BigOperators Real
open MeasureTheory Filter

namespace InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport

/-! ### Standard Gaussian density and basic moments -/

/-- Standard unit-variance Gaussian density `φ(y) = (2π)^{-1/2} exp(-y²/2)`. -/
noncomputable def stdGauss (y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2)

lemma stdGauss_eq_gaussianPDFReal (y : ℝ) :
    stdGauss y = ProbabilityTheory.gaussianPDFReal 0 1 y := by
  unfold stdGauss ProbabilityTheory.gaussianPDFReal
  simp [neg_div]

lemma stdGauss_pos (y : ℝ) : 0 < stdGauss y := by
  unfold stdGauss
  positivity

lemma stdGauss_nonneg (y : ℝ) : 0 ≤ stdGauss y := (stdGauss_pos y).le

lemma stdGauss_even (y : ℝ) : stdGauss (-y) = stdGauss y := by
  unfold stdGauss
  ring_nf

lemma continuous_stdGauss : Continuous stdGauss := by
  unfold stdGauss
  fun_prop

lemma hasDerivAt_stdGauss (y : ℝ) : HasDerivAt stdGauss (-y * stdGauss y) y := by
  unfold stdGauss
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-y) y := by
    have := (hasDerivAt_pow 2 y).neg.div_const 2
    convert this using 1
    ring
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert h2 using 1
  ring

lemma integrable_stdGauss : Integrable stdGauss volume := by
  have heq : stdGauss = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext stdGauss_eq_gaussianPDFReal
  rw [heq]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 1

lemma integral_stdGauss : ∫ y : ℝ, stdGauss y = 1 := by
  have heq : stdGauss = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext stdGauss_eq_gaussianPDFReal
  rw [heq]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

lemma integrable_exp_mul_stdGauss (a : ℝ) :
    Integrable (fun y : ℝ => Real.exp (a * y) * stdGauss y) volume := by
  have hrew : (fun y : ℝ => Real.exp (a * y) * stdGauss y) =
      fun y => Real.exp (a ^ 2 / 2) * stdGauss (y - a) := by
    ext y
    unfold stdGauss
    rw [← mul_assoc, mul_comm (Real.exp (a * y)), mul_assoc, ← Real.exp_add,
      mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [hrew]
  exact (integrable_stdGauss.comp_sub_right a).const_mul _

lemma integral_exp_mul_stdGauss (a : ℝ) :
    ∫ y : ℝ, Real.exp (a * y) * stdGauss y = Real.exp (a ^ 2 / 2) := by
  have hrew : (fun y : ℝ => Real.exp (a * y) * stdGauss y) =
      fun y => Real.exp (a ^ 2 / 2) * stdGauss (y - a) := by
    ext y
    unfold stdGauss
    rw [← mul_assoc, mul_comm (Real.exp (a * y)), mul_assoc, ← Real.exp_add,
      mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [hrew, integral_const_mul, integral_sub_right_eq_self, integral_stdGauss, mul_one]

lemma integrable_abs_pow_mul_stdGauss (d : ℕ) :
    Integrable (fun y : ℝ => |y| ^ d * stdGauss y) volume := by
  have hbound : ∀ y : ℝ, |y| ^ d ≤ (Nat.factorial d : ℝ) * (Real.exp y + Real.exp (-y)) := by
    intro y
    have h1 : |y| ^ d / (Nat.factorial d : ℝ) ≤ Real.exp |y| :=
      Real.pow_div_factorial_le_exp |y| (abs_nonneg y) d
    have h2 : |y| ^ d ≤ (Nat.factorial d : ℝ) * Real.exp |y| := by
      have hf : (0 : ℝ) < Nat.factorial d := Nat.cast_pos.mpr (Nat.factorial_pos d)
      rwa [div_le_iff₀ hf, mul_comm] at h1
    have h3 : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-y)]
      · rw [abs_of_neg hy]; linarith [Real.exp_pos y]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
  have hdom : Integrable (fun y : ℝ => (Nat.factorial d : ℝ) *
      (Real.exp (1 * y) * stdGauss y + Real.exp ((-1) * y) * stdGauss y)) volume :=
    ((integrable_exp_mul_stdGauss 1).add (integrable_exp_mul_stdGauss (-1))).const_mul _
  refine hdom.mono' ?_ (ae_of_all _ fun y => ?_)
  · exact (continuous_abs.pow d |>.mul continuous_stdGauss).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg y) d) (stdGauss_nonneg y))]
    have : |y| ^ d * stdGauss y ≤
        (Nat.factorial d : ℝ) * (Real.exp (1 * y) * stdGauss y + Real.exp ((-1) * y) * stdGauss y) := by
      have h4 := mul_le_mul_of_nonneg_right (hbound y) (stdGauss_nonneg y)
      simp only [one_mul, neg_mul]
      linarith
    exact this

lemma integrable_pow_mul_stdGauss (d : ℕ) :
    Integrable (fun y : ℝ => y ^ d * stdGauss y) volume := by
  refine (integrable_abs_pow_mul_stdGauss d).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact ((continuous_id.pow d).mul continuous_stdGauss).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (stdGauss_pos y)]

lemma integrable_mul_stdGauss : Integrable (fun y : ℝ => y * stdGauss y) volume := by
  simpa using integrable_pow_mul_stdGauss 1

lemma integrable_sq_mul_stdGauss : Integrable (fun y : ℝ => y ^ 2 * stdGauss y) volume :=
  integrable_pow_mul_stdGauss 2

lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun y => ∑ i ∈ s, f i y) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ y : ℝ, ∑ i ∈ s, f i y = ∑ i ∈ s, ∫ y : ℝ, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma integral_mul_stdGauss : ∫ y : ℝ, y * stdGauss y = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => y * stdGauss y) (μ := volume)
  have hneg : (fun y : ℝ => (-y) * stdGauss (-y)) = fun y => -(y * stdGauss y) := by
    ext y; rw [stdGauss_even]; ring
  rw [hneg, integral_neg] at h
  linarith

lemma integral_sq_mul_stdGauss : ∫ y : ℝ, y ^ 2 * stdGauss y = 1 := by
  have hvar : ProbabilityTheory.variance (fun t : ℝ => t) (ProbabilityTheory.gaussianReal 0 1) = 1 := by
    simp
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at hvar
  simp only [sub_zero] at hvar
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero] at hvar
  calc ∫ y : ℝ, y ^ 2 * stdGauss y
      = ∫ y : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 y • y ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [stdGauss_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
    _ = 1 := hvar

lemma integrable_exp_abs_mul_stdGauss (a : ℝ) :
    Integrable (fun y : ℝ => Real.exp (a * |y|) * stdGauss y) volume := by
  have hdom : Integrable (fun y : ℝ =>
      Real.exp (a * y) * stdGauss y + Real.exp ((-a) * y) * stdGauss y) volume :=
    (integrable_exp_mul_stdGauss a).add (integrable_exp_mul_stdGauss (-a))
  refine hdom.mono' ?_ (ae_of_all _ fun y => ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      continuous_stdGauss).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stdGauss_nonneg y))]
    have hexp : Real.exp (a * |y|) ≤ Real.exp (a * y) + Real.exp ((-a) * y) := by
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy]; linarith [Real.exp_pos ((-a) * y)]
      · rw [abs_of_neg hy, mul_neg, ← neg_mul]; linarith [Real.exp_pos (a * y)]
    calc Real.exp (a * |y|) * stdGauss y
        ≤ (Real.exp (a * y) + Real.exp ((-a) * y)) * stdGauss y :=
          mul_le_mul_of_nonneg_right hexp (stdGauss_nonneg y)
      _ = Real.exp (a * y) * stdGauss y + Real.exp ((-a) * y) * stdGauss y := by ring

lemma integrable_poly_exp_abs_mul_stdGauss (d : ℕ) (a : ℝ) :
    Integrable (fun y : ℝ => |y| ^ d * Real.exp (a * |y|) * stdGauss y) volume := by
  have hdom : Integrable (fun y : ℝ =>
      (Nat.factorial d : ℝ) * (Real.exp ((a + 1) * |y|) * stdGauss y)) volume :=
    (integrable_exp_abs_mul_stdGauss (a + 1)).const_mul _
  refine hdom.mono' ?_ (ae_of_all _ fun y => ?_)
  · exact (((continuous_abs.pow d).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
      continuous_stdGauss).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg y) d) (Real.exp_pos _).le) (stdGauss_nonneg y))]
    have hf : (0 : ℝ) < Nat.factorial d := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hpow : |y| ^ d ≤ (Nat.factorial d : ℝ) * Real.exp |y| := by
      have := Real.pow_div_factorial_le_exp |y| (abs_nonneg y) d
      rwa [div_le_iff₀ hf, mul_comm] at this
    calc |y| ^ d * Real.exp (a * |y|) * stdGauss y
        ≤ ((Nat.factorial d : ℝ) * Real.exp |y|) * Real.exp (a * |y|) * stdGauss y := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (stdGauss_nonneg y)
      _ = (Nat.factorial d : ℝ) * (Real.exp ((a + 1) * |y|) * stdGauss y) := by
          have hexp : Real.exp |y| * Real.exp (a * |y|) = Real.exp ((a + 1) * |y|) := by
            rw [← Real.exp_add]; congr 1; ring
          calc ((Nat.factorial d : ℝ) * Real.exp |y|) * Real.exp (a * |y|) * stdGauss y
              = (Nat.factorial d : ℝ) * ((Real.exp |y| * Real.exp (a * |y|)) * stdGauss y) := by ring
            _ = (Nat.factorial d : ℝ) * (Real.exp ((a + 1) * |y|) * stdGauss y) := by rw [hexp]

/-! ### Finite discrete input distributions -/

/-- A finitely supported probability distribution on `ℝ`, represented as a weighted list of atoms. -/
structure DiscreteLaw where
  n : ℕ
  x : Fin n → ℝ
  w : Fin n → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  sum_w : ∑ i, w i = 1

namespace DiscreteLaw

lemma n_pos (P : DiscreteLaw) : 0 < P.n := by
  by_contra h
  have hn : P.n = 0 := Nat.eq_zero_of_not_pos h
  have hsum : ∑ i : Fin P.n, P.w i = 0 :=
    Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
  linarith [P.sum_w]

/-- Maximum absolute atom location (0 if empty, though `n > 0`). -/
noncomputable def maxAbs (P : DiscreteLaw) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.n_pos⟩, Finset.mem_univ _⟩ (fun i => |P.x i|)

lemma abs_x_le_maxAbs (P : DiscreteLaw) (i : Fin P.n) : |P.x i| ≤ P.maxAbs :=
  Finset.le_sup' (fun j => |P.x j|) (Finset.mem_univ i)

lemma maxAbs_nonneg (P : DiscreteLaw) : 0 ≤ P.maxAbs :=
  (abs_nonneg _).trans (P.abs_x_le_maxAbs ⟨0, P.n_pos⟩)

/-- Support constraint `|x_i| ≤ A` for every atom with positive weight. -/
def SupportedIn (P : DiscreteLaw) (A : ℝ) : Prop :=
  ∀ i, 0 < P.w i → |P.x i| ≤ A

/-- Canonical representation: strictly ordered atoms with strictly positive weights. -/
def Canonical (P : DiscreteLaw) : Prop :=
  StrictMono P.x ∧ ∀ i, 0 < P.w i

/-- Symmetry around the origin (for canonical representations). -/
def IsSymmetric (P : DiscreteLaw) : Prop :=
  ∀ i : Fin P.n, P.x i.rev = -P.x i ∧ P.w i.rev = P.w i

/-- Support cardinality: number of distinct atoms carrying positive mass. -/
noncomputable def supportCard (P : DiscreteLaw) : ℕ :=
  ((Finset.univ.filter (fun i => 0 < P.w i)).image P.x).card

lemma supportCard_eq_n_of_canonical {P : DiscreteLaw} (h : P.Canonical) :
    P.supportCard = P.n := by
  unfold supportCard
  have hfilt : Finset.univ.filter (fun i => 0 < P.w i) = Finset.univ := by
    ext i; simp [h.2 i]
  rw [hfilt, Finset.card_image_of_injective _ h.1.injective, Finset.card_fin]

/-- Tilted moment generating function `M_P(y) = ∑ w_i exp(x_i y - x_i²/2)`. -/
noncomputable def MFun (P : DiscreteLaw) (y : ℝ) : ℝ :=
  ∑ i, P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)

/-- First derivative `M_P'(y) = ∑ w_i x_i exp(x_i y - x_i²/2)`. -/
noncomputable def MFunDeriv (P : DiscreteLaw) (y : ℝ) : ℝ :=
  ∑ i, P.w i * P.x i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)

/-- Second derivative `M_P''(y) = ∑ w_i x_i² exp(x_i y - x_i²/2)`. -/
noncomputable def MFunDeriv2 (P : DiscreteLaw) (y : ℝ) : ℝ :=
  ∑ i, P.w i * (P.x i) ^ 2 * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)

/-- Output probability density `p_P(y) = φ(y) M_P(y)`. -/
noncomputable def outPdf (P : DiscreteLaw) (y : ℝ) : ℝ :=
  stdGauss y * P.MFun y

/-- Posterior mean `m_P(y) = M_P'(y) / M_P(y)`. -/
noncomputable def postMean (P : DiscreteLaw) (y : ℝ) : ℝ :=
  P.MFunDeriv y / P.MFun y

/-- Posterior variance `v_P(y) = M_P''(y) / M_P(y) - m_P(y)²`. -/
noncomputable def postVar (P : DiscreteLaw) (y : ℝ) : ℝ :=
  P.MFunDeriv2 y / P.MFun y - (P.postMean y) ^ 2

/-- Marginal information density `i_P(x) = x²/2 - E[ln M_P(x + Z)]`. -/
noncomputable def infoDensity (P : DiscreteLaw) (x : ℝ) : ℝ :=
  x ^ 2 / 2 - ∫ z : ℝ, stdGauss z * Real.log (P.MFun (x + z))

/-- Shifted KKT function `G_P(x) = i_P(x) - i_P(A)`. -/
noncomputable def shiftedKKT (P : DiscreteLaw) (A x : ℝ) : ℝ :=
  P.infoDensity x - P.infoDensity A

/-- Mutual information `I(P) = ∑ w_i i_P(x_i)`. -/
noncomputable def mutualInfo (P : DiscreteLaw) : ℝ :=
  ∑ i, P.w i * P.infoDensity (P.x i)

/-- Symmetric antipodal binary law `B_r = ½(δ_{-r} + δ_r)`. -/
noncomputable def binaryLaw (r : ℝ) : DiscreteLaw where
  n := 2
  x := ![-r, r]
  w := ![1 / 2, 1 / 2]
  w_nonneg := fun i => by fin_cases i <;> norm_num
  sum_w := by simp [Fin.sum_univ_two]; norm_num

/-- Symmetric ternary law `P_w = w δ_0 + (1 - w) B_A`. -/
noncomputable def ternaryLaw (A w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : DiscreteLaw where
  n := 3
  x := ![-A, 0, A]
  w := ![(1 - w) / 2, w, (1 - w) / 2]
  w_nonneg := fun i => by fin_cases i <;> dsimp <;> linarith
  sum_w := by simp [Fin.sum_univ_three]; ring

/-- Symmetric four-level law `P_{a, α} = (1 - α) B_A + α B_a`. -/
noncomputable def fourLevelLaw (A a α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : DiscreteLaw where
  n := 4
  x := ![-A, -a, a, A]
  w := ![(1 - α) / 2, α / 2, α / 2, (1 - α) / 2]
  w_nonneg := fun i => by fin_cases i <;> dsimp <;> linarith
  sum_w := by simp [Fin.sum_univ_four]; ring

/-- Scaled discrete law `λ X` for `X ~ P`. -/
def scaleLaw (s : ℝ) (P : DiscreteLaw) : DiscreteLaw where
  n := P.n
  x := fun i => s * P.x i
  w := P.w
  w_nonneg := P.w_nonneg
  sum_w := P.sum_w

/-! ### Basic positivity, bounds, and derivatives of `M_P`, `p_P`, `m_P`, `v_P` -/

lemma MFun_pos (P : DiscreteLaw) (y : ℝ) : 0 < P.MFun y := by
  unfold MFun
  have hex : ∃ i : Fin P.n, 0 < P.w i := by
    by_contra h
    push Not at h
    have hsum : ∑ i, P.w i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    linarith [P.sum_w]
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ => mul_nonneg (P.w_nonneg i) (Real.exp_pos _).le)
    ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (Real.exp_pos _)⟩

lemma outPdf_eq_sum (P : DiscreteLaw) (y : ℝ) :
    P.outPdf y = ∑ i, P.w i * stdGauss (y - P.x i) := by
  unfold outPdf MFun stdGauss
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_assoc, ← Real.exp_add]
  congr 2; congr 1; ring

lemma outPdf_pos (P : DiscreteLaw) (y : ℝ) : 0 < P.outPdf y :=
  mul_pos (stdGauss_pos y) (P.MFun_pos y)

lemma MFun_le_exp (P : DiscreteLaw) (y : ℝ) :
    P.MFun y ≤ Real.exp (P.maxAbs * |y|) := by
  unfold MFun
  calc ∑ i, P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)
      ≤ ∑ i, P.w i * Real.exp (P.maxAbs * |y|) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.w_nonneg i)
        apply Real.exp_le_exp.mpr
        have h1 : P.x i * y ≤ |P.x i| * |y| := by
          calc P.x i * y ≤ |P.x i * y| := le_abs_self _
            _ = |P.x i| * |y| := abs_mul _ _
        have h2 : |P.x i| * |y| ≤ P.maxAbs * |y| :=
          mul_le_mul_of_nonneg_right (P.abs_x_le_maxAbs i) (abs_nonneg y)
        linarith [sq_nonneg (P.x i)]
    _ = Real.exp (P.maxAbs * |y|) := by rw [← Finset.sum_mul, P.sum_w, one_mul]

lemma exp_le_MFun (P : DiscreteLaw) (y : ℝ) :
    Real.exp (-P.maxAbs * |y| - P.maxAbs ^ 2 / 2) ≤ P.MFun y := by
  unfold MFun
  calc Real.exp (-P.maxAbs * |y| - P.maxAbs ^ 2 / 2)
      = ∑ i, P.w i * Real.exp (-P.maxAbs * |y| - P.maxAbs ^ 2 / 2) := by
        rw [← Finset.sum_mul, P.sum_w, one_mul]
    _ ≤ ∑ i, P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (P.w_nonneg i)
        apply Real.exp_le_exp.mpr
        have h1 : -P.maxAbs * |y| ≤ P.x i * y := by
          have h := neg_abs_le (P.x i * y)
          rw [abs_mul] at h
          have h2 : |P.x i| * |y| ≤ P.maxAbs * |y| :=
            mul_le_mul_of_nonneg_right (P.abs_x_le_maxAbs i) (abs_nonneg y)
          linarith
        have h2 : (P.x i) ^ 2 ≤ P.maxAbs ^ 2 := by
          rw [← sq_abs (P.x i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (P.abs_x_le_maxAbs i) 2
        linarith

lemma abs_log_MFun_le (P : DiscreteLaw) (y : ℝ) :
    |Real.log (P.MFun y)| ≤ P.maxAbs * |y| + P.maxAbs ^ 2 / 2 := by
  rw [abs_le]
  constructor
  · have := Real.log_le_log (Real.exp_pos _) (P.exp_le_MFun y)
    rw [Real.log_exp] at this
    linarith
  · have := Real.log_le_log (P.MFun_pos y) (P.MFun_le_exp y)
    rw [Real.log_exp] at this
    linarith [sq_nonneg P.maxAbs]

lemma continuous_MFun (P : DiscreteLaw) : Continuous P.MFun := by
  unfold MFun; fun_prop

lemma continuous_MFunDeriv (P : DiscreteLaw) : Continuous P.MFunDeriv := by
  unfold MFunDeriv; fun_prop

lemma continuous_MFunDeriv2 (P : DiscreteLaw) : Continuous P.MFunDeriv2 := by
  unfold MFunDeriv2; fun_prop

lemma hasDerivAt_MFun (P : DiscreteLaw) (y : ℝ) : HasDerivAt P.MFun (P.MFunDeriv y) y := by
  unfold MFun MFunDeriv
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ?_) using 1
  have h1 : HasDerivAt (fun t : ℝ => P.x i * t - (P.x i) ^ 2 / 2) (P.x i) y := by
    simpa using ((hasDerivAt_id y).const_mul (P.x i)).sub_const ((P.x i) ^ 2 / 2)
  have h2 := (h1.exp).const_mul (P.w i)
  convert h2 using 1
  ring

lemma hasDerivAt_MFunDeriv (P : DiscreteLaw) (y : ℝ) :
    HasDerivAt P.MFunDeriv (P.MFunDeriv2 y) y := by
  unfold MFunDeriv MFunDeriv2
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ?_) using 1
  have h1 : HasDerivAt (fun t : ℝ => P.x i * t - (P.x i) ^ 2 / 2) (P.x i) y := by
    simpa using ((hasDerivAt_id y).const_mul (P.x i)).sub_const ((P.x i) ^ 2 / 2)
  have h2 := (h1.exp).const_mul (P.w i * P.x i)
  convert h2 using 1
  ring

lemma hasDerivAt_log_MFun (P : DiscreteLaw) (y : ℝ) :
    HasDerivAt (fun t => Real.log (P.MFun t)) (P.postMean y) y := by
  unfold postMean
  exact (P.hasDerivAt_MFun y).log (P.MFun_pos y).ne'

lemma hasDerivAt_postMean (P : DiscreteLaw) (y : ℝ) :
    HasDerivAt P.postMean (P.postVar y) y := by
  unfold postMean postVar
  have h := (P.hasDerivAt_MFunDeriv y).div (P.hasDerivAt_MFun y) (P.MFun_pos y).ne'
  convert h using 1
  have hM : P.MFun y ≠ 0 := (P.MFun_pos y).ne'
  unfold postMean
  field_simp [hM]

lemma abs_postMean_le (P : DiscreteLaw) (y : ℝ) : |P.postMean y| ≤ P.maxAbs := by
  unfold postMean
  rw [abs_div, abs_of_pos (P.MFun_pos y), div_le_iff₀ (P.MFun_pos y)]
  unfold MFunDeriv MFun
  calc |∑ i, P.w i * P.x i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)|
      ≤ ∑ i, |P.w i * P.x i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, P.maxAbs * (P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (P.w_nonneg i), abs_of_pos (Real.exp_pos _)]
        have h1 : |P.x i| ≤ P.maxAbs := P.abs_x_le_maxAbs i
        have h2 : 0 ≤ P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2) :=
          mul_nonneg (P.w_nonneg i) (Real.exp_pos _).le
        calc P.w i * |P.x i| * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)
            = |P.x i| * (P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)) := by ring
          _ ≤ P.maxAbs * (P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right h1 h2
    _ = P.maxAbs * ∑ i, P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2) := by
        rw [Finset.mul_sum]

lemma postVar_nonneg (P : DiscreteLaw) (y : ℝ) : 0 ≤ P.postVar y := by
  unfold postVar
  have hM : 0 < P.MFun y := P.MFun_pos y
  have hsum : 0 ≤ ∑ i, P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2) * (P.x i - P.postMean y) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (P.w_nonneg i) (Real.exp_pos _).le) (sq_nonneg _)
  have hexp : ∑ i, P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2) * (P.x i - P.postMean y) ^ 2 =
      P.MFunDeriv2 y - 2 * P.postMean y * P.MFunDeriv y + (P.postMean y) ^ 2 * P.MFun y := by
    unfold MFunDeriv2 MFunDeriv MFun
    simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp] at hsum
  have hdiv : 0 ≤ (P.MFunDeriv2 y - 2 * P.postMean y * P.MFunDeriv y + (P.postMean y) ^ 2 * P.MFun y) / P.MFun y :=
    div_nonneg hsum hM.le
  have hsimp : (P.MFunDeriv2 y - 2 * P.postMean y * P.MFunDeriv y + (P.postMean y) ^ 2 * P.MFun y) / P.MFun y =
      P.MFunDeriv2 y / P.MFun y - (P.postMean y) ^ 2 := by
    unfold postMean
    have hMne : P.MFun y ≠ 0 := hM.ne'
    field_simp [hMne]
    ring
  linarith

lemma postVar_le (P : DiscreteLaw) (y : ℝ) : P.postVar y ≤ P.maxAbs ^ 2 := by
  unfold postVar
  have hM : 0 < P.MFun y := P.MFun_pos y
  have h1 : P.MFunDeriv2 y / P.MFun y ≤ P.maxAbs ^ 2 := by
    rw [div_le_iff₀ hM]
    unfold MFunDeriv2 MFun
    calc ∑ i, P.w i * (P.x i) ^ 2 * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)
        ≤ ∑ i, P.maxAbs ^ 2 * (P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hx : (P.x i) ^ 2 ≤ P.maxAbs ^ 2 := by
            rw [← sq_abs (P.x i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (P.abs_x_le_maxAbs i) 2
          have h2 : 0 ≤ P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2) :=
            mul_nonneg (P.w_nonneg i) (Real.exp_pos _).le
          calc P.w i * (P.x i) ^ 2 * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)
              = (P.x i) ^ 2 * (P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)) := by ring
            _ ≤ P.maxAbs ^ 2 * (P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right hx h2
      _ = P.maxAbs ^ 2 * ∑ i, P.w i * Real.exp (P.x i * y - (P.x i) ^ 2 / 2) := by
          rw [Finset.mul_sum]
  linarith [sq_nonneg (P.postMean y)]

/-! ### Integrability and derivatives of `infoDensity` -/

lemma integrable_stdGauss_mul_log_MFun (P : DiscreteLaw) (x : ℝ) :
    Integrable (fun z : ℝ => stdGauss z * Real.log (P.MFun (x + z))) volume := by
  have hdom : Integrable (fun z : ℝ =>
      (P.maxAbs * |x| + P.maxAbs ^ 2 / 2) * stdGauss z + P.maxAbs * (|z| ^ 1 * stdGauss z)) volume :=
    (integrable_stdGauss.const_mul _).add ((integrable_abs_pow_mul_stdGauss 1).const_mul _)
  refine hdom.mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (continuous_stdGauss.mul
      ((P.continuous_MFun.comp (continuous_const.add continuous_id)).log
        (fun z => (P.MFun_pos (x + z)).ne'))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z)]
    have h1 := P.abs_log_MFun_le (x + z)
    have h2 : |x + z| ≤ |x| + |z| := abs_add_le x z
    have h3 : |Real.log (P.MFun (x + z))| ≤ P.maxAbs * |x| + P.maxAbs ^ 2 / 2 + P.maxAbs * |z| := by
      nlinarith [P.maxAbs_nonneg]
    calc stdGauss z * |Real.log (P.MFun (x + z))|
        ≤ stdGauss z * (P.maxAbs * |x| + P.maxAbs ^ 2 / 2 + P.maxAbs * |z|) :=
          mul_le_mul_of_nonneg_left h3 (stdGauss_nonneg z)
      _ = (P.maxAbs * |x| + P.maxAbs ^ 2 / 2) * stdGauss z + P.maxAbs * (|z| ^ 1 * stdGauss z) := by
          ring

lemma integrable_stdGauss_mul_postMean (P : DiscreteLaw) (x : ℝ) :
    Integrable (fun z : ℝ => stdGauss z * P.postMean (x + z)) volume := by
  refine (integrable_stdGauss.const_mul P.maxAbs).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (continuous_stdGauss.mul
      ((P.continuous_MFunDeriv.comp (continuous_const.add continuous_id)).div
        (P.continuous_MFun.comp (continuous_const.add continuous_id))
        (fun z => (P.MFun_pos (x + z)).ne'))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z)]
    calc stdGauss z * |P.postMean (x + z)|
        ≤ stdGauss z * P.maxAbs := mul_le_mul_of_nonneg_left (P.abs_postMean_le _) (stdGauss_nonneg z)
      _ = P.maxAbs * stdGauss z := mul_comm _ _

lemma integrable_stdGauss_mul_postVar (P : DiscreteLaw) (x : ℝ) :
    Integrable (fun z : ℝ => stdGauss z * P.postVar (x + z)) volume := by
  refine (integrable_stdGauss.const_mul (P.maxAbs ^ 2)).mono' ?_ (ae_of_all _ fun z => ?_)
  · have hcont : Continuous (fun z => P.postVar (x + z)) := by
      unfold postVar postMean
      exact ((P.continuous_MFunDeriv2.comp (continuous_const.add continuous_id)).div
        (P.continuous_MFun.comp (continuous_const.add continuous_id))
        (fun z => (P.MFun_pos _).ne')).sub
        (((P.continuous_MFunDeriv.comp (continuous_const.add continuous_id)).div
          (P.continuous_MFun.comp (continuous_const.add continuous_id))
          (fun z => (P.MFun_pos _).ne')).pow 2)
    exact (continuous_stdGauss.mul hcont).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z) (P.postVar_nonneg _))]
    calc stdGauss z * P.postVar (x + z)
        ≤ stdGauss z * P.maxAbs ^ 2 := mul_le_mul_of_nonneg_left (P.postVar_le _) (stdGauss_nonneg z)
      _ = P.maxAbs ^ 2 * stdGauss z := mul_comm _ _

/-- First derivative of `i_P`: `i_P'(x) = x - ∫ φ(z) m_P(x + z) dz`. -/
theorem hasDerivAt_infoDensity (P : DiscreteLaw) (x : ℝ) :
    HasDerivAt P.infoDensity (x - ∫ z : ℝ, stdGauss z * P.postMean (x + z)) x := by
  unfold infoDensity
  have hx2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1
    ring
  refine hx2.sub ?_
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z => stdGauss z * Real.log (P.MFun (t + z)))
    (F' := fun t z => stdGauss z * P.postMean (t + z))
    (x₀ := x) (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos)
    (bound := fun z => P.maxAbs * stdGauss z)
    (Eventually.of_forall fun t => (P.integrable_stdGauss_mul_log_MFun t).aestronglyMeasurable)
    (P.integrable_stdGauss_mul_log_MFun x)
    (P.integrable_stdGauss_mul_postMean x).aestronglyMeasurable
    (ae_of_all _ fun z t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGauss_pos z)]
      calc stdGauss z * |P.postMean (t + z)|
          ≤ stdGauss z * P.maxAbs := mul_le_mul_of_nonneg_left (P.abs_postMean_le _) (stdGauss_nonneg z)
        _ = P.maxAbs * stdGauss z := mul_comm _ _)
    (integrable_stdGauss.const_mul P.maxAbs)
    (ae_of_all _ fun z t _ => by
      have h1 : HasDerivAt (fun u : ℝ => u + z) 1 t := (hasDerivAt_id t).add_const z
      have h2 := (P.hasDerivAt_log_MFun (t + z)).comp t h1
      simpa using h2.const_mul (stdGauss z))
  exact hdiff.2

/-- Second derivative of `i_P`: `i_P''(x) = 1 - ∫ φ(z) v_P(x + z) dz`. -/
theorem hasDerivAt_deriv_infoDensity (P : DiscreteLaw) (x : ℝ) :
    HasDerivAt (deriv P.infoDensity) (1 - ∫ z : ℝ, stdGauss z * P.postVar (x + z)) x := by
  have heq : deriv P.infoDensity = fun t => t - ∫ z : ℝ, stdGauss z * P.postMean (t + z) :=
    funext fun t => (P.hasDerivAt_infoDensity t).deriv
  rw [heq]
  refine (hasDerivAt_id x).sub ?_
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z => stdGauss z * P.postMean (t + z))
    (F' := fun t z => stdGauss z * P.postVar (t + z))
    (x₀ := x) (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos)
    (bound := fun z => P.maxAbs ^ 2 * stdGauss z)
    (Eventually.of_forall fun t => (P.integrable_stdGauss_mul_postMean t).aestronglyMeasurable)
    (P.integrable_stdGauss_mul_postMean x)
    (P.integrable_stdGauss_mul_postVar x).aestronglyMeasurable
    (ae_of_all _ fun z t _ => by
      rw [Real.norm_of_nonneg (mul_nonneg (stdGauss_nonneg z) (P.postVar_nonneg _))]
      calc stdGauss z * P.postVar (t + z)
          ≤ stdGauss z * P.maxAbs ^ 2 := mul_le_mul_of_nonneg_left (P.postVar_le _) (stdGauss_nonneg z)
        _ = P.maxAbs ^ 2 * stdGauss z := mul_comm _ _)
    (integrable_stdGauss.const_mul (P.maxAbs ^ 2))
    (ae_of_all _ fun z t _ => by
      have h1 : HasDerivAt (fun u : ℝ => u + z) 1 t := (hasDerivAt_id t).add_const z
      have h2 := (P.hasDerivAt_postMean (t + z)).comp t h1
      simpa using h2.const_mul (stdGauss z))
  exact hdiff.2

lemma deriv2_infoDensity_le_one (P : DiscreteLaw) (x : ℝ) :
    deriv (deriv P.infoDensity) x ≤ 1 := by
  rw [(P.hasDerivAt_deriv_infoDensity x).deriv]
  have hnn : 0 ≤ ∫ z : ℝ, stdGauss z * P.postVar (x + z) :=
    integral_nonneg fun z => mul_nonneg (stdGauss_nonneg z) (P.postVar_nonneg _)
  linarith

/-! ### KL representation of `infoDensity` and Topsøe's duality inequality -/

lemma infoDensity_eq_kl (P : DiscreteLaw) (x : ℝ) :
    P.infoDensity x = ∫ y : ℝ, stdGauss (y - x) * Real.log (stdGauss (y - x) / P.outPdf y) := by
  have hlog : ∀ y : ℝ, Real.log (stdGauss (y - x) / P.outPdf y) =
      x * (y - x) + x ^ 2 / 2 - Real.log (P.MFun y) := by
    intro y
    unfold outPdf
    rw [Real.log_div (stdGauss_pos _).ne' (mul_pos (stdGauss_pos y) (P.MFun_pos y)).ne',
      Real.log_mul (stdGauss_pos y).ne' (P.MFun_pos y).ne']
    unfold stdGauss
    have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
    rw [Real.log_mul hsqrt (Real.exp_ne_zero _), Real.log_mul hsqrt (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp]
    ring
  simp_rw [hlog]
  have hsub : ∫ y : ℝ, stdGauss (y - x) * (x * (y - x) + x ^ 2 / 2 - Real.log (P.MFun y)) =
      ∫ z : ℝ, stdGauss z * (x * z + x ^ 2 / 2 - Real.log (P.MFun (x + z))) := by
    have h1 := integral_sub_right_eq_self (μ := volume)
      (fun z : ℝ => stdGauss z * (x * z + x ^ 2 / 2 - Real.log (P.MFun (x + z)))) x
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [add_sub_cancel]
  rw [hsub]
  have h1 : Integrable (fun z : ℝ => x * (z * stdGauss z)) volume :=
    integrable_mul_stdGauss.const_mul x
  have h2 : Integrable (fun z : ℝ => (x ^ 2 / 2) * stdGauss z) volume :=
    integrable_stdGauss.const_mul (x ^ 2 / 2)
  have h12 : Integrable (fun z : ℝ => x * (z * stdGauss z) + (x ^ 2 / 2) * stdGauss z) volume :=
    h1.add h2
  have h3 : Integrable (fun z : ℝ => stdGauss z * Real.log (P.MFun (x + z))) volume :=
    P.integrable_stdGauss_mul_log_MFun x
  have hrew : (fun z : ℝ => stdGauss z * (x * z + x ^ 2 / 2 - Real.log (P.MFun (x + z)))) =
      fun z => (x * (z * stdGauss z) + (x ^ 2 / 2) * stdGauss z) -
        stdGauss z * Real.log (P.MFun (x + z)) := by
    ext z; ring
  rw [hrew, integral_sub h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_mul_stdGauss, integral_stdGauss]
  unfold infoDensity
  ring

lemma integrable_stdGauss_sub_mul_log_MFun (P : DiscreteLaw) (a : ℝ) :
    Integrable (fun y : ℝ => stdGauss (y - a) * Real.log (P.MFun y)) volume := by
  have h := (P.integrable_stdGauss_mul_log_MFun a).comp_sub_right a
  refine h.congr (ae_of_all _ fun y => ?_)
  dsimp only [Function.comp_apply]
  rw [add_sub_cancel]

lemma integrable_outPdf_mul_log_div (P Q : DiscreteLaw) :
    Integrable (fun y : ℝ => P.outPdf y * Real.log (P.outPdf y / Q.outPdf y)) volume := by
  have hlog : ∀ y : ℝ, Real.log (P.outPdf y / Q.outPdf y) =
      Real.log (P.MFun y) - Real.log (Q.MFun y) := by
    intro y
    unfold outPdf
    rw [mul_div_mul_left _ _ (stdGauss_pos y).ne',
      Real.log_div (P.MFun_pos y).ne' (Q.MFun_pos y).ne']
  simp_rw [hlog, outPdf_eq_sum, Finset.sum_mul]
  refine integrable_finset_sum' _ fun i _ => ?_
  have hrew : (fun y : ℝ => P.w i * stdGauss (y - P.x i) * (Real.log (P.MFun y) - Real.log (Q.MFun y))) =
      fun y => P.w i * (stdGauss (y - P.x i) * Real.log (P.MFun y) -
        stdGauss (y - P.x i) * Real.log (Q.MFun y)) := by
    ext y; ring
  rw [hrew]
  exact ((P.integrable_stdGauss_sub_mul_log_MFun (P.x i)).sub
    (Q.integrable_stdGauss_sub_mul_log_MFun (P.x i))).const_mul (P.w i)

/-- Topsøe--Csiszár divergence identity: `∑ w_i i_Q(x_i) = I(P) + D(p_P ‖ p_Q)`. -/
theorem topsoe_identity (P Q : DiscreteLaw) :
    ∑ i, P.w i * Q.infoDensity (P.x i) =
      P.mutualInfo + ∫ y : ℝ, P.outPdf y * Real.log (P.outPdf y / Q.outPdf y) := by
  unfold mutualInfo
  have hdiff : ∑ i, P.w i * Q.infoDensity (P.x i) - ∑ i, P.w i * P.infoDensity (P.x i) =
      ∫ y : ℝ, P.outPdf y * Real.log (P.outPdf y / Q.outPdf y) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin P.n, P.w i * Q.infoDensity (P.x i) - P.w i * P.infoDensity (P.x i) =
        ∫ y : ℝ, P.w i * stdGauss (y - P.x i) * Real.log (P.outPdf y / Q.outPdf y) := by
      intro i
      rw [← mul_sub, Q.infoDensity_eq_kl, P.infoDensity_eq_kl]
      have hintQ : Integrable (fun y : ℝ => stdGauss (y - P.x i) *
          Real.log (stdGauss (y - P.x i) / Q.outPdf y)) volume := by
        have h1 : Integrable (fun z : ℝ => stdGauss z * (P.x i * z + (P.x i) ^ 2 / 2 -
            Real.log (Q.MFun (P.x i + z)))) volume := by
          have hrew : (fun z : ℝ => stdGauss z * (P.x i * z + (P.x i) ^ 2 / 2 -
              Real.log (Q.MFun (P.x i + z)))) = fun z =>
              (P.x i * (z * stdGauss z) + ((P.x i) ^ 2 / 2) * stdGauss z) -
              stdGauss z * Real.log (Q.MFun (P.x i + z)) := by ext z; ring
          rw [hrew]
          exact ((integrable_mul_stdGauss.const_mul _).add (integrable_stdGauss.const_mul _)).sub
            (Q.integrable_stdGauss_mul_log_MFun _)
        have := h1.comp_sub_right (P.x i)
        refine this.congr (ae_of_all _ fun y => ?_)
        dsimp only [Function.comp_apply]
        rw [add_sub_cancel]
        congr 1
        unfold outPdf stdGauss
        have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
        rw [Real.log_div (mul_pos (by positivity) (Real.exp_pos _)).ne'
            (mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (Q.MFun_pos y)).ne',
          Real.log_mul (mul_pos (by positivity) (Real.exp_pos _)).ne' (Q.MFun_pos y).ne',
          Real.log_mul hsqrt (Real.exp_ne_zero _), Real.log_mul hsqrt (Real.exp_ne_zero _),
          Real.log_exp, Real.log_exp]
        ring
      have hintP : Integrable (fun y : ℝ => stdGauss (y - P.x i) *
          Real.log (stdGauss (y - P.x i) / P.outPdf y)) volume := by
        have h1 : Integrable (fun z : ℝ => stdGauss z * (P.x i * z + (P.x i) ^ 2 / 2 -
            Real.log (P.MFun (P.x i + z)))) volume := by
          have hrew : (fun z : ℝ => stdGauss z * (P.x i * z + (P.x i) ^ 2 / 2 -
              Real.log (P.MFun (P.x i + z)))) = fun z =>
              (P.x i * (z * stdGauss z) + ((P.x i) ^ 2 / 2) * stdGauss z) -
              stdGauss z * Real.log (P.MFun (P.x i + z)) := by ext z; ring
          rw [hrew]
          exact ((integrable_mul_stdGauss.const_mul _).add (integrable_stdGauss.const_mul _)).sub
            (P.integrable_stdGauss_mul_log_MFun _)
        have := h1.comp_sub_right (P.x i)
        refine this.congr (ae_of_all _ fun y => ?_)
        dsimp only [Function.comp_apply]
        rw [add_sub_cancel]
        congr 1
        unfold outPdf stdGauss
        have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
        rw [Real.log_div (mul_pos (by positivity) (Real.exp_pos _)).ne'
            (mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (P.MFun_pos y)).ne',
          Real.log_mul (mul_pos (by positivity) (Real.exp_pos _)).ne' (P.MFun_pos y).ne',
          Real.log_mul hsqrt (Real.exp_ne_zero _), Real.log_mul hsqrt (Real.exp_ne_zero _),
          Real.log_exp, Real.log_exp]
        ring
      rw [← integral_sub hintQ hintP, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [← mul_sub, ← Real.log_div (div_pos (stdGauss_pos _) (Q.outPdf_pos y)).ne'
        (div_pos (stdGauss_pos _) (P.outPdf_pos y)).ne']
      have hdiv : stdGauss (y - P.x i) / Q.outPdf y / (stdGauss (y - P.x i) / P.outPdf y) =
          P.outPdf y / Q.outPdf y := by
        have h1 : stdGauss (y - P.x i) ≠ 0 := (stdGauss_pos _).ne'
        have h2 : P.outPdf y ≠ 0 := (P.outPdf_pos y).ne'
        have h3 : Q.outPdf y ≠ 0 := (Q.outPdf_pos y).ne'
        field_simp [h1, h2, h3]
      rw [hdiv, mul_assoc]
    simp_rw [hterm]
    rw [← integral_finset_sum']
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [outPdf_eq_sum, Finset.sum_mul]
    · intro i _
      have hlog : ∀ y : ℝ, Real.log (P.outPdf y / Q.outPdf y) =
          Real.log (P.MFun y) - Real.log (Q.MFun y) := by
        intro y
        unfold outPdf
        rw [mul_div_mul_left _ _ (stdGauss_pos y).ne',
          Real.log_div (P.MFun_pos y).ne' (Q.MFun_pos y).ne']
      simp_rw [hlog]
      have hrew : (fun y : ℝ => P.w i * stdGauss (y - P.x i) *
          (Real.log (P.MFun y) - Real.log (Q.MFun y))) =
          fun y => P.w i * (stdGauss (y - P.x i) * Real.log (P.MFun y) -
            stdGauss (y - P.x i) * Real.log (Q.MFun y)) := by ext y; ring
      rw [hrew]
      exact ((P.integrable_stdGauss_sub_mul_log_MFun (P.x i)).sub
        (Q.integrable_stdGauss_sub_mul_log_MFun (P.x i))).const_mul (P.w i)
  linarith

lemma integrable_outPdf (P : DiscreteLaw) : Integrable P.outPdf volume := by
  have heq : P.outPdf = fun y => ∑ i, P.w i * stdGauss (y - P.x i) := funext P.outPdf_eq_sum
  rw [heq]
  exact integrable_finset_sum' _ fun i _ => (integrable_stdGauss.comp_sub_right (P.x i)).const_mul _

lemma integral_outPdf (P : DiscreteLaw) : ∫ y : ℝ, P.outPdf y = 1 := by
  have heq : P.outPdf = fun y => ∑ i, P.w i * stdGauss (y - P.x i) := funext P.outPdf_eq_sum
  rw [heq, integral_finset_sum' _ fun i _ => (integrable_stdGauss.comp_sub_right (P.x i)).const_mul _]
  simp_rw [integral_const_mul, integral_sub_right_eq_self, integral_stdGauss, mul_one]
  exact P.sum_w

/-- KL divergence between output densities is nonnegative: `D(p_P ‖ p_Q) ≥ 0`. -/
lemma kl_outPdf_nonneg (P Q : DiscreteLaw) :
    0 ≤ ∫ y : ℝ, P.outPdf y * Real.log (P.outPdf y / Q.outPdf y) := by
  have hpt : ∀ y : ℝ, P.outPdf y - Q.outPdf y ≤ P.outPdf y * Real.log (P.outPdf y / Q.outPdf y) := by
    intro y
    have hP := P.outPdf_pos y
    have hQ := Q.outPdf_pos y
    have hkl := InformationTheory.klFun_nonneg (div_nonneg hP.le hQ.le)
    unfold InformationTheory.klFun at hkl
    have hmul := mul_nonneg hQ.le hkl
    have hQne : Q.outPdf y ≠ 0 := hQ.ne'
    have hid : Q.outPdf y * (P.outPdf y / Q.outPdf y * Real.log (P.outPdf y / Q.outPdf y) +
        1 - P.outPdf y / Q.outPdf y) =
        P.outPdf y * Real.log (P.outPdf y / Q.outPdf y) + Q.outPdf y - P.outPdf y := by
      field_simp [hQne]
    rw [hid] at hmul
    linarith
  have hle := integral_mono (P.integrable_outPdf.sub Q.integrable_outPdf)
    (P.integrable_outPdf_mul_log_div Q) hpt
  have hsub : ∫ y : ℝ, (P.outPdf - Q.outPdf) y = 0 := by
    change ∫ y : ℝ, (P.outPdf y - Q.outPdf y) = 0
    rw [integral_sub P.integrable_outPdf Q.integrable_outPdf, P.integral_outPdf, Q.integral_outPdf,
      sub_self]
  linarith

/-- Topsøe duality inequality: `I(P) ≤ ∑ w_i i_Q(x_i)`. -/
theorem topsoe_le (P Q : DiscreteLaw) :
    P.mutualInfo ≤ ∑ i, P.w i * Q.infoDensity (P.x i) := by
  rw [P.topsoe_identity Q]
  linarith [P.kl_outPdf_nonneg Q]

/-! ### Symmetry properties -/

lemma MFun_even_of_symm {P : DiscreteLaw} (hs : P.IsSymmetric) (y : ℝ) :
    P.MFun (-y) = P.MFun y := by
  unfold MFun
  refine Finset.sum_equiv Fin.revPerm (by simp) fun i _ => ?_
  simp only [Fin.revPerm_apply, (hs i).1, (hs i).2]
  congr 2; ring

lemma infoDensity_even_of_symm {P : DiscreteLaw} (hs : P.IsSymmetric) (x : ℝ) :
    P.infoDensity (-x) = P.infoDensity x := by
  unfold infoDensity
  have hsq : (-x) ^ 2 / 2 = x ^ 2 / 2 := by ring
  have hint : ∫ z : ℝ, stdGauss z * Real.log (P.MFun (-x + z)) =
      ∫ z : ℝ, stdGauss z * Real.log (P.MFun (x + z)) := by
    rw [← integral_neg_eq_self (fun z : ℝ => stdGauss z * Real.log (P.MFun (x + z))) volume]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [stdGauss_even]
    have harg : -x + z = -(x + -z) := by ring
    rw [harg, MFun_even_of_symm hs]
  rw [hsq, hint]

lemma shiftedKKT_even_of_symm {P : DiscreteLaw} (hs : P.IsSymmetric) (A x : ℝ) :
    P.shiftedKKT A (-x) = P.shiftedKKT A x := by
  unfold shiftedKKT
  rw [infoDensity_even_of_symm hs]

/-- A symmetric stationary candidate on `[-A, A]` (Definition 1). -/
structure IsStationary (P : DiscreteLaw) (A : ℝ) : Prop where
  canonical : P.Canonical
  symm : P.IsSymmetric
  n_ge_two : 2 ≤ P.n
  max_atom : P.x ⟨P.n - 1, Nat.sub_lt P.n_pos one_pos⟩ = A
  kkt_eq : ∀ i, P.shiftedKKT A (P.x i) = 0
  kkt_deriv : ∀ i, |P.x i| < A → deriv (P.shiftedKKT A) (P.x i) = 0

end DiscreteLaw
end InfoTheory.PaperProofs.AmplitudeAwgnFiveLevelSupport
