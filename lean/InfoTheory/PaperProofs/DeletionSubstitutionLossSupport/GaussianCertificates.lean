import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CutIntegral
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology TopologicalSpace Shift Empirical
open scoped BoundedContinuousFunction
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {R n : ℝ}

variable {A : Type} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
variable {x : A → E}

variable [MetrizableSpace A]

theorem cut_lip (hx : Continuous x) (hr : ∀ a, ‖x a‖ ≤ R) (hn : 0 ≤ n)
    (ν : ProbabilityMeasure A) (y z : E) :
    cutTest hx hr hn (ν,y) - cutTest hx hr hn (ν,z) ≤ R*‖y-z‖ := by
  have hp : 0 ≤ R := (norm_nonneg _).trans (hr (MeasureTheory.nonempty_of_isProbabilityMeasure
    (ν : Measure A)).some)
  have h₀ : -n - -n ≤ R*‖y-z‖ := by rw [sub_self]; positivity
  let d := mixDensity (ν : Measure A) x
  change max (-n) (min n (log (d y))) - max (-n) (min n (log (d z))) ≤ _
  refine (max_sub_max_le_max _ _ _ _).trans (max_le h₀ ?_)
  apply (sub_le_iff_le_add).mpr
  rw [add_min]
  refine le_min ?_ ?_
  · linarith [min_le_left n (log (d y))]
  · exact (min_le_right _ _).trans (sub_le_iff_le_add.mp (log_lip hx.measurable hr y z))

noncomputable def expCut (hx : Continuous x) (hr : ∀ a, ‖x a‖ ≤ R) (hn : 0 ≤ n) :
    ProbabilityMeasure A × E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p => exp (cutTest hx hr hn p), Real.continuous_exp.comp (cutTest hx hr hn).continuous⟩
    (exp n + exp n) (by
      intro p q
      rw [Real.dist_eq]
      have h (u : ProbabilityMeasure A × E) : |exp (cutTest hx hr hn u)| ≤ exp n := by
        rw [abs_exp,exp_le_exp]
        exact (le_abs_self _).trans (cut_abs hn _)
      exact (abs_sub _ _).trans (add_le_add (h p) (h q)))

noncomputable def subCut (hx : Continuous x) (hr : ∀ a, ‖x a‖ ≤ R) (hn : 0 ≤ n) :
    (ProbabilityMeasure A × A) × E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p => cutTest hx hr hn (p.1.1,x p.1.2+p.2),
      (cutTest hx hr hn).continuous.comp (by fun_prop)⟩ (n+n) (by
      intro p q
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (cut_abs hn _) (cut_abs hn _)))

noncomputable def normalLaw (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ProbabilityMeasure E :=
  ⟨stdGaussian E,inferInstance⟩

theorem gaussian_certificates (hx : Continuous x) (hr : ∀ a, ‖x a‖ ≤ R)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℝ, 0 ≤ n ∧ ∃ U ∈ 𝓝 (normalLaw E), ∀ ν : ProbabilityMeasure A,
      ∃ g : E → ℝ, (∀ y, |g y| ≤ n) ∧ (∀ y z, g y - g z ≤ R*‖y-z‖) ∧
        divergence (ν : Measure A) x ≤
          (∫ a, (∫ y, g (x a+y) ∂stdGaussian E) ∂(ν : Measure A)) -
            (∫ y, exp (g y) ∂stdGaussian E) + 1 + ε ∧
        ∀ μ ∈ U, (∫ y, exp (g y) ∂(μ : Measure E)) ≤
          (∫ y, exp (g y) ∂stdGaussian E) + ε ∧
          ∀ a, (∫ y, g (x a+y) ∂stdGaussian E) ≤
            (∫ y, g (x a+y) ∂(μ : Measure E)) + ε := by
  let C := ∫ y : E, exp ((2*R)*‖y‖)+1 ∂stdGaussian E
  have ht : Tendsto (fun n : ℝ => C*exp (-n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds (x := C) |>.mul Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop 0).and (ht.eventually (gt_mem_nhds he))).exists
  have hu := uniform_weak_test (subCut hx hr hn) (normalLaw E) he
  have hv := uniform_weak_test (expCut hx hr hn) (normalLaw E) he
  refine ⟨n,hn,_,(hu.and hv),fun ν => ⟨fun y => cutTest hx hr hn (ν,y),
    fun _ => cut_abs hn _,cut_lip hx hr hn ν,(cut_integral hx hr hn ν).trans
      (add_le_add le_rfl (le_of_lt hn')),?_⟩⟩
  intro μ hμ
  refine ⟨sub_le_iff_le_add'.mp (le_of_lt (abs_lt.mp (hμ.2 ν)).2),fun a => ?_⟩
  have h := (abs_lt.mp (hμ.1 (ν,a))).1
  rw [← neg_lt_neg_iff, neg_neg, neg_sub] at h
  exact sub_le_iff_le_add'.mp h.le

run_cmd do
  for result in #[``cut_lip, ``expCut, ``subCut, ``gaussian_certificates] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
