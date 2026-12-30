import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSolve
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]

theorem continuous_super : Continuous (fun z : Op I × ℝ => super z.1 z.2) := by
  apply continuous_matrix
  intro i j
  simp only [super,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    kroneckerMap_apply,kronecker_apply,transpose_apply]
  fun_prop

theorem continuous_quad : Continuous (fun z : Op (I × I) × Op I =>
    (star z.2.vec ⬝ᵥ (z.1 *ᵥ z.2.vec)).re) := by
  have hc : Continuous (fun z : Op (I × I) × Op I => z.2.vec) := by
    apply continuous_pi
    intro i
    change Continuous (fun z : Op (I × I) × Op I => z.2 i.2 i.1)
    fun_prop
  exact Complex.continuous_re.comp (hc.star.dotProduct (continuous_fst.matrix_mulVec hc))

theorem cont_inv {A : Op I} (h : IsUnit A) : ContinuousAt Inv.inv A := by
  refine continuousAt_matrix_inv A ?_
  obtain ⟨u,hu⟩ := (isUnit_iff_isUnit_det _).mp h
  rw [← hu]
  exact NormedRing.inverse_continuousAt u

theorem cont_super_inv {W : Op I} (hw : IsStrictlyPos W)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ContinuousAt (fun z : Op I × ℝ => (super z.1 z.2)⁻¹) (W,s) := by
  let g := fun z : Op I × ℝ => super z.1 z.2
  have h : ContinuousAt Inv.inv (g (W,s)) := cont_inv (invertible hw hs)
  exact h.comp' (show ContinuousAt g (W,s) from continuous_super.continuousAt)

theorem continuous_fisher {W : Op I} (hw : IsStrictlyPos W)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (D : Op I) :
    ContinuousAt (fun z : (Op I × ℝ) × Op I => fisher z.1.1 z.2 z.1.2) ((W,s),D) := by
  have hi := cont_super_inv hw hs
  have hf : ContinuousAt (Prod.fst : (Op I × ℝ) × Op I → _) ((W,s),D) :=
    continuous_fst.continuousAt
  have hg : ContinuousAt (Prod.snd : (Op I × ℝ) × Op I → _) ((W,s),D) :=
    continuous_snd.continuousAt
  have hb := hi.comp' (f := Prod.fst) (x := ((W,s),D)) hf
  exact (continuous_quad (I:=I)).continuousAt.comp₂ hb hg

end Block
open Lean in
run_cmd do
  for n in #[``Block.continuous_super, ``Block.continuous_fisher] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
