import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.QuadraticLimit
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.LevyConvergence

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

noncomputable def imageLaw (p : Bias ι) (f : Outcome ι → EuclideanSpace ℝ J) :
    ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨∑ y, ENNReal.ofReal (weight p y) • Measure.dirac (f y), by
    constructor
    simp only [Measure.finsetSum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => weight_nonneg p y),weight_sum,ENNReal.ofReal_one]⟩

theorem image_char (p : Bias ι) (f : Outcome ι → EuclideanSpace ℝ J) (t : EuclideanSpace ℝ J) :
    charFun (imageLaw p f) t =
      (avg p (fun y => cos ⟪f y,t⟫) : ℂ) + (avg p (fun y => sin ⟪f y,t⟫) : ℂ)*Complex.I := by
  rw [charFun_apply]
  simp only [imageLaw,ProbabilityMeasure.coe_mk]
  rw [integral_finsetSum_measure (fun _ _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,Complex.exp_ofReal_mul_I,
    ENNReal.toReal_ofReal (weight_nonneg _ _),Complex.real_smul,avg,
    Complex.ofReal_sum,Complex.ofReal_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]


theorem joint_limit {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (p : ∀ n, Bias (I n)) (f : ∀ n, Outcome (I n) → EuclideanSpace ℝ J)
    (V : Matrix J J ℝ) (hV : V.IsHermitian) {ρ : ℕ → ℝ}
    (hr : Tendsto ρ atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 ≤ ρ n ∧ ∀ i, |(p n).r i| ≤ ρ n)
    (h : ∀ t : EuclideanSpace ℝ J, ∃ (A : ∀ n, Form (I n)) (R : ℕ → ℝ),
      (∀ n y, ⟪f n y,t⟫ = statistic (A n) (p n) y) ∧
      Tendsto R atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 ≤ R n ∧ ∀ i, ∑ j, |(A n).c i j| ≤ R n) ∧
      Tendsto (fun n => (Fintype.card (I n):ℝ) * (R n*ρ n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => energy (A n)/2) atTop (𝓝 (t ⬝ᵥ V *ᵥ t))) :
    Tendsto (fun n => imageLaw (p n) (f n)) atTop
      (𝓝 (⟨multivariateGaussian 0 V,inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ J))) := by
  have hv : V.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hV
    intro t
    rw [star_trivial]
    obtain ⟨A,_,_,_,_,_,he⟩ := h (WithLp.toLp 2 t)
    exact ge_of_tendsto he (Filter.Eventually.of_forall fun n =>
      div_nonneg (energy_nonneg _) (by norm_num))
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  obtain ⟨A,R,ht,hR,hl,h1,h2⟩ := h t
  have hb : ∀ᶠ n in atTop, 0 ≤ R n ∧ (∀ i, ∑ j, |(A n).c i j| ≤ R n) ∧ 0 ≤ ρ n ∧ (∀ i, |(p n).r i| ≤ ρ n) := (hl.and hp).mono fun n hn => ⟨hn.1.1,hn.1.2,hn.2⟩
  have hc := scalar_limit A p hR hr hb h1 h2 hasDerivAt_cos
    (fun z => (hasDerivAt_sin z).neg) abs_cos_sub_cos_le abs_cos_le_one
  have hs := scalar_limit A p hR hr hb h1 h2 hasDerivAt_sin hasDerivAt_cos
    abs_sin_sub_sin_le abs_sin_le_one
  simp only [image_char,ht,ProbabilityMeasure.coe_mk,
    charFun_multivariateGaussian hv,inner_zero_right]
  have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp hc).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hs).mul_const Complex.I)
  simpa [Function.comp_def, Complex.ofReal_exp, neg_div] using hh

run_cmd do
  for result in #[``image_char, ``joint_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
