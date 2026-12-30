import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.WeightedProjection
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.AffineScore
import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.RoundEnergy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

variable [MeasurableSpace E] [BorelSpace E] {P Q : Measure E}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
open Weak Ent


open Potential CR ContinuousLinearMap

theorem round_score {m c : ℝ} (hm : 0 < m) (h : Law (gaussV (roundOp m) c) P) :
    Score P (roundOp m) := by
  have hgrad : gradV (gaussV (roundOp m) c) = (roundOp m : E → E) := by
    funext x
    apply ext_inner_left ℝ
    intro v
    rw [project,Potential.slope,(gauss_deriv c (round_symm m) x).fderiv]
    exact real_inner_comm _ _
  exact hgrad ▸ h.score (gauss_upper c (round_symm m) (fun x => by rw [round_quad];positivity))

theorem gaussian_sum_affine_of_energy {b : E → E} (hb : Score Q b)
    {m c : ℝ} (hm : 0 < m) (hP : Law (gaussV (roundOp m) c) P)
    {V : E → ℝ} {D : E →L[ℝ] E} (hV : Law V (Q ∗ P)) (hD : Upper V D)
    (A B : E →L[ℝ] E) (hAB : A.adjoint+B.adjoint = ContinuousLinearMap.id ℝ E)
    (henergy : (∫ z : E × E, ‖A (b z.1)+B (roundOp m z.2)‖^2 ∂Q.prod P) =
      ∫ z : E × E, ‖gradV V (z.1+z.2)‖^2 ∂Q.prod P) :
    ∃ a : E, ∀ x, gradV V x = (B.comp (roundOp m)) x + a := by
  have hproj := weighted_score_rigidity hb (round_score hm hP) (hV.score hD) A B hAB henergy
  exact affine_on_sum (b := fun x => A (b x)) hV.cont_grad (law_volume_ac hP)
    (B.comp (roundOp m)) (hproj.mono fun z hz => hz.symm)

theorem gaussian_sum_quadratic_of_energy {b : E → E} (hb : Score Q b)
    {m c : ℝ} (hm : 0 < m) (hP : Law (gaussV (roundOp m) c) P)
    {V : E → ℝ} {D : E →L[ℝ] E} (hV : Law V (Q ∗ P)) (hD : Upper V D)
    (A B : E →L[ℝ] E) (hAB : A.adjoint+B.adjoint = ContinuousLinearMap.id ℝ E)
    (hSymm : ∀ x y, form (B.comp (roundOp m)) x y = form (B.comp (roundOp m)) y x)
    (henergy : (∫ z : E × E, ‖A (b z.1)+B (roundOp m z.2)‖^2 ∂Q.prod P) =
      ∫ z : E × E, ‖gradV V (z.1+z.2)‖^2 ∂Q.prod P) :
    ∃ a : E, V = fun x => gaussV (B.comp (roundOp m)) (V 0) x + ⟪a,x⟫ := by
  obtain ⟨a,ha⟩ := gaussian_sum_affine_of_energy hb hm hP hV hD A B hAB henergy
  exact ⟨a,affine_potential hV hSymm ha⟩

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.round_score, ``Reverse.gaussian_sum_affine_of_energy, ``Reverse.gaussian_sum_quadratic_of_energy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
