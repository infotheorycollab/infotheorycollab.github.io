import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GaussianShift

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def shifted (a : E) : Measure E :=
  (stdGaussian E).withDensity (fun y => ENNReal.ofReal (likelihood a y))

instance shifted_prob (a : E) : IsProbabilityMeasure (shifted a) := by
  constructor
  rw [shifted, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (likelihood_integrable a)
      (Filter.Eventually.of_forall (fun y => (lik_pos a y).le)), likelihood_total,
    ENNReal.ofReal_one]

theorem shifted_integral (a : E) (g : E → ℝ) :
    ∫ y, g y ∂shifted a = ∫ y, likelihood a y * g y ∂stdGaussian E := by
  unfold shifted
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold likelihood; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (lik_pos a _).le,smul_eq_mul]

theorem shift_mgf (a b : E) (t : ℝ) :
    mgf (fun y => ⟪b,y⟫) (shifted a) t =
      mgf (fun y => ⟪b,a+y⟫) (stdGaussian E) t := by
  unfold mgf
  rw [shifted_integral]
  have hl (y : E) : likelihood a y * exp (t*⟪b,y⟫) =
      exp ⟪a,t • b⟫ * likelihood (a+t • b) y * exp (‖t • b‖^2/2) := by
    rw [← likelihood_prod,mul_assoc]
    unfold likelihood
    rw [← exp_add,← exp_add,← exp_add,real_inner_smul_left]
    congr 1
    ring
  simp_rw [hl,integral_mul_const,integral_const_mul,likelihood_total,mul_one,
    inner_add_right,mul_add,exp_add,integral_const_mul]
  have hm := standard_mgf b t
  unfold mgf at hm
  rw [hm,real_inner_smul_right,real_inner_comm a b,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring_nf

theorem shifted_eq (a : E) : shifted a = (stdGaussian E).map (fun y => a+y) := by
  apply Measure.ext_of_charFun
  funext b
  have hh : mgf (fun y => ⟪b,y⟫) (shifted a) =
      mgf (fun y => ⟪b,a+y⟫) (stdGaussian E) := funext (shift_mgf a b)
  have hu : integrableExpSet (fun y => ⟪b,a+y⟫) (stdGaussian E) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    apply mgf_pos_iff.mp
    unfold mgf
    simp_rw [inner_add_right,mul_add,exp_add,integral_const_mul]
    have hg : 0 < mgf (fun y => ⟪b,y⟫) (stdGaussian E) t := by rw [standard_mgf]; exact exp_pos _
    exact mul_pos (exp_pos _) hg
  have hc := eqOn_complexMGF_of_mgf hh.symm (x := Complex.I) (by simp [hu])
  rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simpa only [complexMGF, real_inner_comm b, mul_comm Complex.I] using hc.symm

run_cmd do
  for result in #[``shifted_prob, ``shifted_integral, ``shift_mgf, ``shifted_eq] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
