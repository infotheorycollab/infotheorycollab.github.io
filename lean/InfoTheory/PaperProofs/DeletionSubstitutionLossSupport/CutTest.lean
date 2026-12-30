import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.UniformTest
import Mathlib.MeasureTheory.Measure.Prokhorov
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology TopologicalSpace Shift Empirical
open scoped BoundedContinuousFunction
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {R n : ℝ}
noncomputable def cut (n d : ℝ) := max (-n) (min n (log d))

theorem cut_abs (hn : 0 ≤ n) (d : ℝ) : |cut n d| ≤ n :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hn) (min_le_left _ _)⟩

theorem cut_bound {d : ℝ} (hd : 0 < d) (n : ℝ) :
    phi d ≤ d * cut n d - exp (cut n d) + 1 + (d^2+1)*exp (-n) := by
  have hx : exp (cut n d) ≤ d + exp (-n) := by
    unfold cut
    rcases le_total (-n) (min n (log d)) with h|h
    · rw [max_eq_right h]
      exact (exp_le_exp.mpr (min_le_right _ _)).trans (by rw [exp_log hd]; linarith [exp_pos (-n)])
    rw [max_eq_left h]
    linarith
  have hl : log d - cut n d ≤ d * exp (-n) := by
    have he := Real.add_one_le_exp (log d + -n)
    rw [exp_add,exp_log hd] at he
    have hs := le_max_right (-n) (min n (log d))
    unfold cut
    rcases le_total n (log d) with h|h
    · rw [min_eq_left h] at *
      linarith
    rw [min_eq_right h] at *
    linarith [exp_pos (-n),mul_pos hd (exp_pos (-n))]
  unfold phi Observation.term
  nlinarith [mul_le_mul_of_nonneg_left hl hd.le]

variable {A : Type} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
variable {x : A → E}

theorem continuous_logMix (hx : Continuous x) (hr : ∀ a, ‖x a‖ ≤ R) :
    Continuous (fun p : ProbabilityMeasure A × E =>
      log (mixDensity (p.1 : Measure A) x p.2)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let g : C(A,ℝ) := ⟨fun a => likelihood (x a) p.2, by unfold likelihood; fun_prop⟩
  let f (q : ProbabilityMeasure A × E) := log (mixDensity (q.1 : Measure A) x p.2)
  have hf : Continuous f :=
    ((ProbabilityMeasure.continuous_integral_continuousMap g).comp continuous_fst).log
      (fun q => (density_positive (μ := (q.1 : Measure A)) hx.measurable p.2).ne')
  let r (q : ProbabilityMeasure A × E) := R*‖q.2-p.2‖
  have hc : Continuous r := by unfold r; fun_prop
  have hl : Tendsto (f-r) (𝓝 p) (𝓝 (f p)) := by
    simpa [r] using (hf.sub hc).tendsto p
  have hu : Tendsto (f+r) (𝓝 p) (𝓝 (f p)) := by
    simpa [r] using (hf.add hc).tendsto p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun q => ?_) (fun q => ?_)
  · have hh := log_lip (μ := (q.1 : Measure A)) hx.measurable hr p.2 q.2
    rw [norm_sub_rev] at hh
    exact sub_le_comm.mp hh
  · rw [Pi.add_apply,add_comm,← sub_le_iff_le_add]
    exact log_lip hx.measurable hr q.2 p.2

noncomputable def cutTest (hx : Continuous x) (hr : ∀ a, ‖x a‖ ≤ R) (hn : 0 ≤ n) :
    ProbabilityMeasure A × E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p => cut n (mixDensity (p.1 : Measure A) x p.2),
      continuous_const.max (continuous_const.min (continuous_logMix hx hr))⟩ (n+n) (by
      intro p q
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (add_le_add (cut_abs hn _) (cut_abs hn _)))

run_cmd do
  for result in #[``cut_abs, ``cut_bound, ``continuous_logMix, ``cutTest] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
