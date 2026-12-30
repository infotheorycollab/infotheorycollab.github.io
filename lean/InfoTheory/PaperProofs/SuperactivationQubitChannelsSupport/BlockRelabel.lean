import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockCarry
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BinaryNat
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

theorem holevo_eq {ρ : Bit → Op I} {τ : Bit → Op J}
    (h : ∀ i, IsState (ρ i)) (k : ∀ i, IsState (τ i))
    (ha : InfoTheory.PaperProofs.SuperactivationQubitChannels.S (binaryAvg ρ) = InfoTheory.PaperProofs.SuperactivationQubitChannels.S (binaryAvg τ)) (he : ∀ i, InfoTheory.PaperProofs.SuperactivationQubitChannels.S (ρ i) = InfoTheory.PaperProofs.SuperactivationQubitChannels.S (τ i)) :
    holevoNat (fun _ : Bit => 1/2) ρ = holevoNat (fun _ : Bit => 1/2) τ := by
  rw [binary_holevo h,binary_holevo k,cq_cond h,cq_cond k,ha]
  simp_rw [he]

theorem holevo_iso {ρ : Bit → Op I} (h : ∀ i, IsState (ρ i))
    {V : Matrix J I ℂ} (hv : Vᴴ*V = 1) :
    holevoNat (fun _ : Bit => 1/2) (fun i => V*ρ i*Vᴴ) =
      holevoNat (fun _ : Bit => 1/2) ρ := by
  apply holevo_eq (fun i => (h i).conj hv) h _ (fun i => S_iso V hv _)
  rw [binaryAvg,binaryAvg,← S_iso V hv (∑ i, (((1/2:ℝ):ℂ)) • ρ i)]
  simp only [Fin.sum_univ_two,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

def assoc (A : Op (R × (X × B))) : Op ((R × X) × B) :=
  A.submatrix (Equiv.prodAssoc R X B) (Equiv.prodAssoc R X B)

theorem assoc_state {A : Op (R × (X × B))} (ha : IsState A) :
    IsState (assoc A) := by
  refine ⟨ha.1.submatrix _,?_⟩
  exact ((Equiv.prodAssoc R X B).sum_comp (fun i => A i i)).trans ha.2

theorem assoc_entropy (A : Op (R × (X × B))) :
    InfoTheory.PaperProofs.SuperactivationQubitChannels.S (assoc A) = InfoTheory.PaperProofs.SuperactivationQubitChannels.S A := by
  have he : (assoc A).charpoly = A.charpoly :=
    charpoly_reindex (Equiv.prodAssoc R X B).symm A
  unfold InfoTheory.PaperProofs.SuperactivationQubitChannels.S; rw [he]

theorem assoc_gap {ρ : Bit → Op (R × (X × B))} (h : ∀ i, IsState (ρ i)) :
    holevoNat (fun _ : Bit => 1/2) (fun i => assoc (ρ i)) =
      holevoNat (fun _ : Bit => 1/2) ρ := by
  apply holevo_eq (fun i => assoc_state (h i)) h _ (fun i => assoc_entropy _)
  have he : binaryAvg (fun i => assoc (ρ i)) = assoc (binaryAvg ρ) := by
    ext i j
    simp [binaryAvg,assoc,Matrix.sum_apply]
  rw [he,assoc_entropy]

end Block
open Lean in
run_cmd do
  for n in #[``Block.holevo_eq, ``Block.holevo_iso, ``Block.assoc, ``Block.assoc_state, ``Block.assoc_entropy, ``Block.assoc_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
