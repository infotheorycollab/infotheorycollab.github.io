import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockProject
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
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

theorem conjugate_mul {V : Matrix J I ℂ} (hv : Vᴴ*V = 1) (A B : Op I) :
    V*A*Vᴴ * (V*B*Vᴴ) = V*(A*B)*Vᴴ := by
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul]

theorem conjugate_score {V : Matrix J I ℂ} (hv : Vᴴ*V = 1) (W D G : Op I) :
    score (V*W*Vᴴ) (V*D*Vᴴ) (V*G*Vᴴ) = score W D G := by
  rw [score,score,conjugate_mul hv,conjugate_mul hv,conjugate_mul hv,
    trace_mul_cycle V _ Vᴴ,trace_mul_cycle V _ Vᴴ,hv,Matrix.one_mul,Matrix.one_mul]

theorem iso_bounds {V : Matrix J I ℂ} (hv : Vᴴ*V = 1)
    {W : Op I} (hw : W.PosSemidef) (D : Op I) :
    upperBounds (scores (V*W*Vᴴ) (V*D*Vᴴ)) = upperBounds (scores W D) := by
  ext u
  constructor
  · rintro hu _ ⟨G,hg,rfl⟩
    refine hu ⟨V*G*Vᴴ,?_,conjugate_score hv W D G⟩
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hg.eq,Matrix.mul_assoc]
  · rintro hu _ ⟨G,hg,rfl⟩
    refine (compress_score hv hw D hg).trans (hu ⟨_,?_,rfl⟩)
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hg.eq,Matrix.mul_assoc]

theorem iso_difference {V : Matrix J I ℂ} (hv : Vᴴ*V = 1)
    {W : Op I} (hw : W.PosSemidef) (A : Op I) :
    upperBounds (scores (V*W*Vᴴ) (V*A*Vᴴ - V*W*Vᴴ)) = upperBounds (scores W (A-W)) := by
  rw [← Matrix.sub_mul,← Matrix.mul_sub,iso_bounds hv hw]

end Block
open Lean in
run_cmd do
  for n in #[``Block.conjugate_mul, ``Block.conjugate_score, ``Block.iso_bounds, ``Block.iso_difference] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
