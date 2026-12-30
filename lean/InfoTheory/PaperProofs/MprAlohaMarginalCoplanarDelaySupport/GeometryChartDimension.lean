import Mathlib
import Lean.Util.CollectAxioms

/-! An open part of a smooth parametrization with a smooth inverse
determines the Hausdorff dimension of the entire parameter image. -/

open Filter MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

theorem chart_dimH_of_leftInvOn {f : E → F} {g : F → E} {s u : Set E}
    (hf : DifferentiableOn ℝ f s) (hg : DifferentiableOn ℝ g (f '' u))
    (hu : IsOpen u) (hne : u.Nonempty) (hus : u ⊆ s) (hleft : LeftInvOn g f u) :
    dimH (f '' s) = Module.finrank ℝ E := by
  refine le_antisymm ?_ ?_
  · exact hf.dimH_image_le.trans ((dimH_mono (subset_univ s)).trans_eq (Real.dimH_univ_eq_finrank E))
  · have hdim := Real.dimH_of_nonempty_interior (s := u) (by simpa only [hu.interior_eq] using hne)
    rw [← hdim, ← hleft.image_image]
    exact hg.dimH_image_le.trans (dimH_mono (image_mono hus))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] in
theorem chart_embedding_of_leftInvOn {f : E → F} {g : F → E} {u : Set E}
    (hf : ContinuousOn f u) (hg : ContinuousOn g (f '' u)) (hleft : LeftInvOn g f u) :
    Topology.IsEmbedding (fun x : u => f x) := by
  let f' : u → f '' u := fun x => ⟨f x, mem_image_of_mem _ x.property⟩
  let g' : f '' u → u := fun y => ⟨g y, by
    obtain ⟨x, hx, hxy⟩ := y.property
    rw [← hxy, hleft hx]
    exact hx⟩
  have hInv : Function.LeftInverse g' f' := fun x => Subtype.ext (hleft x.property)
  have hfc : Continuous f' := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  have hgc : Continuous g' := (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  exact Topology.IsEmbedding.subtypeVal.comp (hInv.isEmbedding hgc hfc)

omit [FiniteDimensional ℝ E] in
theorem chart_derivative_injective {f : E → F} {g : F → E} {u : Set E}
    (hu : IsOpen u) (hleft : LeftInvOn g f u) {x : E} (hx : x ∈ u)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    Function.Injective (fderiv ℝ f x) := by
  have hEq : id =ᶠ[𝓝 x] g ∘ f := by
    filter_upwards [hu.mem_nhds hx] with y hy
    exact (hleft hy).symm
  have hD := ((hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq hEq).fderiv
  have hcomp : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E := by
    simpa only [fderiv_id] using hD.symm
  intro a b hab
  have he := congrArg (fderiv ℝ g (f x)) hab
  change ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) a =
    ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) b at he
  simpa only [hcomp, ContinuousLinearMap.id_apply] using he

open Lean Elab Command in
run_cmd do
  for n in [``chart_dimH_of_leftInvOn, ``chart_embedding_of_leftInvOn, ``chart_derivative_injective] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
