import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.Cutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped Topology

open scoped ContDiff RealInnerProductSpace
namespace CR
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable (P : Measure E) [IsProbabilityMeasure P]

variable (L : E →L[ℝ] ℝ) (a w : E)

theorem test_deriv_limit (x : E) :
    ∀ᶠ n : ℕ in atTop, fderiv ℝ (test L a n) x = L := by
  filter_upwards [exact_near L a x] with n hn
  rw [hn.fderiv_eq]
  have hd := L.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)
  exact hd.fderiv

theorem deriv_dom : ∃ M : ℝ, ∀ n x, ‖fderiv ℝ (test L a n) x w‖ ≤ M := by
  obtain ⟨M,hM⟩ := uniform L a
  exact ⟨M*‖w‖,fun n x => ((fderiv ℝ (test L a n) x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hM n x) (norm_nonneg _))⟩

theorem deriv_meas (n : ℕ) : Continuous (fun x => fderiv ℝ (test L a n) x w) :=
  ((test_smooth L a n).continuous_fderiv (by simp)).clm_apply continuous_const

theorem deriv_int (n : ℕ) : Integrable (fun x => fderiv ℝ (test L a n) x w) P := by
  obtain ⟨M,hM⟩ := deriv_dom L a w
  exact (integrable_const M).mono' (deriv_meas L a w n).aestronglyMeasurable
    (Eventually.of_forall (hM n))

theorem deriv_limit :
    Tendsto (fun n => ∫ x, fderiv ℝ (test L a n) x w ∂P) atTop (𝓝 (L w)) := by
  obtain ⟨M,hM⟩ := deriv_dom L a w
  have he : (∫ _ : E, L w ∂P) = L w := by simp
  conv_rhs => rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (deriv_meas L a w n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hM n)) (Eventually.of_forall fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [test_deriv_limit L a x] with n hn using (congrArg (· w) hn).symm

theorem square_dom (n : ℕ) (x : E) :
    ‖test L a n x ^ 2‖ ≤ (L (x-a))^2 := by
  rw [norm_pow,← sq_abs (L (x-a))]
  exact pow_le_pow_left₀ (norm_nonneg _) (bounded L a n x) _

theorem square_int (hl : Integrable (fun x => L (x-a)^2) P) (n : ℕ) :
    Integrable (fun x => test L a n x ^ 2) P :=
  hl.mono' ((test_smooth L a n).continuous.pow 2).aestronglyMeasurable
    (Eventually.of_forall (square_dom L a n))

theorem square_limit (hl : Integrable (fun x => L (x-a)^2) P) :
    Tendsto (fun n => ∫ x, test L a n x ^ 2 ∂P) atTop (𝓝 (∫ x, L (x-a)^2 ∂P)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (square_int P L a hl n).1) hl (fun n => Eventually.of_forall (square_dom L a n))
    (Eventually.of_forall fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [exact_near L a x] with n hn using congrArg (· ^ 2) hn.eq_of_nhds.symm

end CR

open Lean in
run_cmd do
  for n in #[``CR.test_deriv_limit, ``CR.deriv_dom, ``CR.deriv_meas, ``CR.deriv_int, ``CR.deriv_limit, ``CR.square_dom, ``CR.square_int, ``CR.square_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
