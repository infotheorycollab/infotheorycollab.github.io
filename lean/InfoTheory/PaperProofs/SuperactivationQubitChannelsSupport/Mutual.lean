import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Side
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B E X Y : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq X] [DecidableEq Y]

def jointR (M : Matrix (B × E) A ℂ) : Op (A × B) :=
  Matrix.of fun i j => ∑ e, M (i.2,e) i.1 * conj (M (j.2,e) j.1)

lemma S_jointR (M : Matrix (B × E) A ℂ) :
    S (jointR M) = S (rhoE M) := by
  let v : (A × B) × E → ℂ := fun i => M (i.1.2,i.2) i.1.1
  have hr : trR (projector v) = jointR M := rfl
  have hl : trL (projector v) = rhoE M := by
    ext i j
    simp only [trL,projector,Matrix.of_apply,v,rhoE,Matrix.mul_apply,Fintype.sum_prod_type,
      Matrix.conjTranspose_apply,Complex.star_def]
    rw [Finset.sum_comm]
  rw [← hr,← hl,pure_entropies]

lemma trL_jointR (M : Matrix (B × E) A ℂ) :
    trL (jointR M) = rhoB M := by
  ext i j
  simp only [trL,jointR,rhoB,trR,Matrix.of_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.star_def]
  rw [Finset.sum_comm]

lemma coh_flip (M : Matrix (B × E) A ℂ) :
    coh (flipBC M) = -coh M := by
  rw [coh,coh,rhoE_flip M,rhoE_flip,neg_sub]
  rfl

lemma coh_jointR (M : Matrix (B × E) A ℂ) :
    coh M = S (trL (jointR M)) - S (jointR M) := by
  rw [trL_jointR,S_jointR,coh]

def conditional (ρ : Op (A × B)) := S (trL ρ) - S ρ

lemma conditional_product {ρ : Op A} {τ : Op B} (h : IsState ρ) (k : IsState τ) :
    conditional (ρ ⊗ₖ τ) = - S ρ := by
  have he : trL (ρ ⊗ₖ τ) = τ := by
    ext i j
    simp only [trL, Matrix.of_apply,kronecker_apply,← Finset.sum_mul]
    change ρ.trace * τ i j = _
    rw [h.2,one_mul]
  rw [conditional,he,S_kron h k]
  ring

lemma trL_map_iso (M : Op (A × B)) {U : Matrix X B ℂ} (h : Uᴴ * U = 1) :
    conditional (((1 : Op A) ⊗ₖ U) * M * ((1 : Op A) ⊗ₖ U)ᴴ) = conditional M := by
  rw [conditional,trL_iso _ _ (by simp), S_iso _ h, S_iso _ (iso_left A h)]
  rfl


open Lean in
run_cmd do
  for n in #[``jointR, ``S_jointR, ``trL_jointR, ``coh_flip, ``coh_jointR, ``conditional, ``conditional_product, ``trL_map_iso] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
