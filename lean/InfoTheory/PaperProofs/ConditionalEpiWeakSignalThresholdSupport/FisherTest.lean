import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.CutoffLimit
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.FDeriv.Mul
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

def traceTerm (S : E →L[ℝ] E) (F : E → E) (x : E) :=
  LinearMap.trace ℝ E (S.toLinearMap.comp (fderiv ℝ F x).toLinearMap)

def objective (S : E →L[ℝ] E) (F : E → E) :=
  ∫ x, 2 * traceTerm S F x - ⟪F x, S (F x)⟫ ∂P

def fisher (S : E →L[ℝ] E) : ENNReal :=
  ⨆ (F : E → E) (_ : ContDiff ℝ ∞ F) (_ : HasCompactSupport F),
    ENNReal.ofReal (objective P S F)

variable (S : E →L[ℝ] E) (L : E →L[ℝ] ℝ) (a v : E)

theorem rank_trace {g : E → ℝ} (hg : Differentiable ℝ g) (x : E) :
    traceTerm S (fun y => g y • v) x = fderiv ℝ g x (S v) := by
  unfold traceTerm
  rw [((hg x).hasFDerivAt.smul_const v).fderiv]
  have h : S.toLinearMap.comp ((fderiv ℝ g x).smulRight v).toLinearMap =
      (fderiv ℝ g x).toLinearMap.smulRight (S v) := by
    ext y
    simp
  rw [h,LinearMap.trace_smulRight]
  rfl

theorem rank_energy (c : ℝ) : ⟪c • v, S (c • v)⟫ = c ^ 2 * ⟪v, S v⟫ := by
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem rank_bound (n : ℕ) (hl : Integrable (fun x => L (x-a)^2) P) :
    ENNReal.ofReal (2 * (∫ x, fderiv ℝ (test L a n) x (S v) ∂P) -
      (∫ x, test L a n x ^ 2 ∂P) * ⟪v, S v⟫) ≤ fisher P S := by
  let F (x : E) := test L a n x • v
  have hc : ContDiff ℝ ∞ F := (test_smooth L a n).smul contDiff_const
  have hs : HasCompactSupport F := (test_compact L a n).smul_right
  refine le_iSup_of_le F (le_iSup_of_le hc (le_iSup_of_le hs ?_))
  unfold objective F
  simp_rw [rank_trace S v ((test_smooth L a n).differentiable (by simp)),rank_energy]
  rw [integral_sub ((deriv_int P L a (S v) n).const_mul 2)
    ((square_int P L a hl n).mul_const _),integral_const_mul,integral_mul_const]

theorem affine_bound (hl : Integrable (fun x => L (x-a)^2) P) :
    ENNReal.ofReal (2 * L (S v) - (∫ x, L (x-a)^2 ∂P) * ⟪v, S v⟫) ≤ fisher P S := by
  have h := ((deriv_limit P L a (S v)).const_mul 2).sub
    ((square_limit P L a hl).mul_const ⟪v, S v⟫)
  exact le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp h)
    (Eventually.of_forall fun n => rank_bound P S L a v n hl)

end CR

open Lean in
run_cmd do
  for n in #[``CR.rank_trace, ``CR.rank_energy, ``CR.rank_bound, ``CR.affine_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
