import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.NumericEmbed
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PathRaw
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.NumericMono
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker

lemma packLeft_basis : basisMap packLeft = (basisMap low ⊗ₖ basisMap high) * (1 : Op (Bit × Fin 8)) := by
  ext ⟨i,j⟩ ⟨x,y⟩
  simp [basisMap,packLeft,ite_and] <;> split_ifs <;> rfl

lemma packRight_basis :
    basisMap packRight = (basisMap high ⊗ₖ basisMap low) * basisMap Prod.swap := by
  ext ⟨i,j⟩ ⟨x,y⟩
  rw [basisMap_right]
  simp [basisMap,packRight,ite_and] <;> split_ifs <;> rfl

abbrev SourceFactor := Matrix (Bit × Bit × Fin 8) Bit ℂ

def sideLift (M : SourceFactor) := ((1:Op Bit) ⊗ₖ symmetricEmbed) * M

lemma sideLift_pure {M : SourceFactor} (h : Pure M) : Pure (sideLift M) :=
  h.apply (iso_left Bit symmetricEmbed_iso)

lemma sideLift_symm (M : SourceFactor) : Symmetric (sideLift M) := by
  intro x i j a
  have he (y : Bit × Fin 8) : symmetricEmbed (i,j) y = symmetricEmbed (j,i) y := by
    simp [symmetricEmbed,basisMap,packLeft,packRight,and_comm,add_comm]
  simp only [sideLift,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,he]

lemma sideLift_gap {E : Type} [Fintype E] [DecidableEq E] (N : Chan Bit Bit E) (M : SourceFactor) :
    coh (post N (twinSide 16) (sideLift M)) = gap N M / 2 := by
  rw [sideLift,post_pre,twinSide,Matrix.one_mul,symmetricEmbed,post_scale,coh_scale,
    half_norm,post_add,(post_apart N _ _ M packed_apart).coh_add,
    packLeft_basis,packRight_basis,
    coh_post_map _ _ _ (basisMap_iso low_inj) (basisMap_iso high_inj),
    coh_post_map _ _ _ (basisMap_iso high_inj) (basisMap_iso low_inj),gap]
  ring

open Lean in
run_cmd do
  for n in #[``packLeft_basis, ``packRight_basis, ``SourceFactor, ``sideLift, ``sideLift_pure, ``sideLift_symm, ``sideLift_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
