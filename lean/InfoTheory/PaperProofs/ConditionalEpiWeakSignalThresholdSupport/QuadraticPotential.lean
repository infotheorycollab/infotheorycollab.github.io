import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.DensityTest
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

open scoped ContDiff RealInnerProductSpace
namespace Potential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
  {V : E → ℝ} {v : E}

def form (A : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp A

def gaussV (A : E →L[ℝ] E) (c : ℝ) (x : E) := c + (1/2:ℝ) * form A x x

variable {A : E →L[ℝ] E} (c : ℝ) (hs : ∀ v w, form A v w = form A w v)
include hs

theorem gauss_deriv (x : E) : HasFDerivAt (gaussV A c) (form A x) x := by
  have hd := (((form A).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).const_mul
    (1/2:ℝ)).const_add c
  convert hd using 1
  · rfl
  ext y
  simp [hs y x] <;> ring

theorem gauss_upper (hp : ∀ v, 0 ≤ quad A v) : Upper (gaussV A c) A := by
  intro v
  refine ⟨hp v,fun x => ?_⟩
  have he : slope (gaussV A c) v = form A v := by
    ext y
    rw [slope,(gauss_deriv c hs y).fderiv,hs]
  rw [he,slope,(form A v).hasFDerivAt.fderiv]
  exact le_rfl

theorem gauss_admissible (hp : ∀ v, 0 ≤ quad A v) : Admissible A (dens (gaussV A c)) := by
  have hd : ContDiff ℝ 2 (gaussV A c) :=
    contDiff_const.add (contDiff_const.mul ((form A).contDiff.clm_apply contDiff_id))
  exact (curvature_iff hd hp).mp (gauss_upper c hs hp)

theorem gauss_grad : fderiv ℝ (dens (gaussV A c)) =
    fun x => -(dens (gaussV A c) x) • form A x := by
  ext x y
  rw [show dens (gaussV A c) = fun z => exp ((-gaussV A c) z) from rfl,
    (gauss_deriv c hs x).neg.exp.fderiv]
  simp [dens]

end Potential

open Lean in
run_cmd do
  for n in #[``Potential.gauss_deriv, ``Potential.gauss_upper, ``Potential.gauss_admissible, ``Potential.gauss_grad] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
