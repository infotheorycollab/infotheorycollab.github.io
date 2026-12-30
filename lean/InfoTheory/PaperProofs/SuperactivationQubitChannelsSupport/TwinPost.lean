import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.ConditionalDPI
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Partner
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]
variable (N : Chan X B E)
variable {d n : ℕ} (M : Matrix (X × Twin d) (Fin n) ℂ)

def pairedV : Matrix ((Fin d × B) × (Fin d × E)) (Fin n) ℂ :=
  Matrix.of fun i a => ∑ x, N.V (i.1.2,i.2.2) x * M (x,i.1.1,i.2.1) a

def pairSwitch (d : ℕ) (Y : Type) [DecidableEq Y] :=
  basisMap (Prod.swap : Y × Fin d → Fin d × Y)

lemma pair_iso (d : ℕ) (Y : Type) [DecidableEq Y] [Fintype Y] :
    (pairSwitch d Y)ᴴ * pairSwitch d Y = 1 := basisMap_iso Prod.swap_injective

lemma paired_post :
    pairedV N M = (pairSwitch d B ⊗ₖ pairSwitch d E) * post N (twinSide d) M := by
  ext ⟨⟨f,b⟩,g,e⟩ a
  simp [pairedV,pairSwitch,post,sideV,twinSide,Matrix.mul_apply,Matrix.one_apply,
    Fintype.sum_prod_type,basisMap,ite_mul,mul_ite,ite_and,← Finset.ite_sum_zero]

lemma paired_pure (hp : Pure M) : Pure (pairedV N M) := by
  let L : Chan (Twin d) (Fin d) (Fin d) := ⟨1,by simp⟩
  rw [paired_post]
  refine (hp.apply (N.tensor L).iso).apply ?_
  rw [conjTranspose_kronecker,← mul_kronecker_mul,pair_iso,pair_iso,one_kronecker_one]

lemma paired_flip (hs : Symmetric M) : pairedV N.compl M = flipBC (pairedV N M) := by
  ext ⟨⟨f,b⟩,g,e⟩ a
  simp [pairedV,Chan.compl,flipBC]
  exact Finset.sum_congr rfl (fun x _ => congrArg _ (hs x f g a))

def pairedIn : Op (Fin n × (Fin d × X)) :=
  Matrix.of fun i j => ∑ z, M (i.2.2,i.2.1,z) i.1 * conj (M (j.2.2,j.2.1,z) j.1)

lemma paired_joint : jointR (pairedV N M) = extend N.refOut (pairedIn M) := by
  ext ⟨i,f,b⟩ ⟨j,g,c⟩
  simp only [jointR, Matrix.of_apply, Fintype.sum_prod_type,pairedV, Chan.refOut,
    extend,Chan.out,trR,pairedIn]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Matrix.mul_apply, Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,
    map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  simp_rw [mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma paired_value :
    conditional (extend N.refOut (pairedIn M)) = coh (post N (twinSide d) M) := by
  rw [← paired_joint,← coh_local _ (pair_iso d B) (pair_iso d E),← paired_post,coh_jointR]
  rfl


open Lean in
run_cmd do
  for n in #[``pairedV, ``pairSwitch, ``pair_iso, ``paired_post, ``paired_pure, ``paired_flip, ``pairedIn, ``paired_joint, ``paired_value] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
