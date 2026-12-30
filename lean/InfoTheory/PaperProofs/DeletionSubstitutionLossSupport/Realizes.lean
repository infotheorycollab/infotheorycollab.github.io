import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GaussianTest

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory
variable {ι : Type} [Fintype ι]

open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def Realizes (A : Test ι) (x : ι → E) :=
  ∃ T : A.Space → E, Measurable T ∧ A.base.map T = stdGaussian E ∧
    ∀ i y, A.L i y = likelihood (x i) (T y)

theorem gaussian_realizes (x : ι → E) : Realizes (gaussian x) x :=
  ⟨id,measurable_id,Measure.map_id,fun _ _ => rfl⟩

theorem Realizes.eq_info {A : Test ι} {x : ι → E} (h : Realizes A x) (p : ProbDist ι) :
    info A p = information p x := by
  obtain ⟨T,hT,hm,hl⟩ := h
  rw [← gaussian_info,info,info]
  have he (y : A.Space) : density A p y = density (gaussian x) p (T y) := by
    simp only [density,mass,hl]
    rfl
  have hf : Measurable (density (gaussian x) p) := by
    have hh : Measurable (mass (gaussian x) p) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ((gaussian x).meas i)
    exact (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      (((gaussian x).meas i).mul ((gaussian x).meas i).log)).sub (hh.mul hh.log)
  change _ = ∫ y, density (gaussian x) p y ∂stdGaussian E
  rw [← hm,integral_map hT.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall he)

theorem linear_noise {A B : Test ι} {S : A.Space → E} {T : B.Space → E}
    (hS : Measurable S) (hT : Measurable T)
    (h1 : A.base.map S = stdGaussian E) (h2 : B.base.map T = stdGaussian E)
    {a b : ℝ} (hab : a^2+b^2 = 1) :
    (A.base.prod B.base).map (fun z => a • S z.1 + b • T z.2) = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext t
  have eq (z : A.Space × B.Space) :
      Complex.exp (↑⟪a • S z.1 + b • T z.2,t⟫ * Complex.I) =
      Complex.exp (↑⟪S z.1,a • t⟫ * Complex.I) * Complex.exp (↑⟪T z.2,b • t⟫ * Complex.I) := by
    simp only [inner_add_left,real_inner_smul_left,real_inner_smul_right,
      Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [eq]
  rw [integral_prod_mul (fun z => Complex.exp (↑⟪S z,a • t⟫ * Complex.I))
    (fun z => Complex.exp (↑⟪T z,b • t⟫ * Complex.I))]
  have he {C : Test ι} {U : C.Space → E} (hU : Measurable U) (hu : C.base.map U = stdGaussian E)
      (s : E) : ∫ z, Complex.exp (↑⟪U z,s⟫ * Complex.I) ∂C.base =
        charFun (stdGaussian E) s := by
    rw [← hu,charFun_apply,integral_map hU.aemeasurable (by fun_prop)]
  rw [he hS h1,he hT h2,charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  simp only [norm_smul,Real.norm_eq_abs,← Complex.ofReal_pow,mul_pow,sq_abs]
  have hh : (a:ℂ)^2 + (b:ℂ)^2 = 1 := by exact_mod_cast hab
  push_cast
  linear_combination -(‖t‖:ℂ)^2/2 * hh

run_cmd do
  for result in #[``gaussian_realizes, ``Realizes.eq_info, ``linear_noise] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
