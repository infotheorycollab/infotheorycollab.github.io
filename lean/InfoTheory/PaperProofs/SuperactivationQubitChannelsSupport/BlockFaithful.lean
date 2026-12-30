import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockCarry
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
variable [Nonempty I] [Nonempty J] [Nonempty L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

theorem out_psd (N : Chan X B E) {ρ : Op X} (h : ρ.PosSemidef) :
    (N.out ρ).PosSemidef := by
  have he : N.out ρ = ∑ e : E,
      (N.V*ρ*N.Vᴴ).submatrix (fun b => (b,e)) (fun b => (b,e)) := by
    ext i j
    simp [Chan.out,trR,Matrix.sum_apply]
  rw [he]
  exact posSemidef_sum _ fun _ _ => (h.mul_mul_conjTranspose_same N.V).submatrix _

theorem out_herm (N : Chan X B E) {ρ : Op X} (h : ρ.IsHermitian) :
    (N.out ρ).IsHermitian := by
  have h' : (N.V*ρ*N.Vᴴ).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      h.eq,Matrix.mul_assoc]
  ext i j
  simp only [Chan.out,trR,of_apply,conjTranspose_apply,star_sum]
  exact Finset.sum_congr rfl (fun e _ => congrArg (fun M : Op (B × E) => M (i,e) (j,e)) h'.eq)

theorem out_full [Nonempty X] (N : Chan X B E) (hn : (N.out 1).PosDef)
    {ρ : Op X} (h : IsStrictlyPos ρ) : IsStrictlyPos (N.out ρ) := by
  obtain ⟨r,hr,ht⟩ := faithful_interval h (show (1 : Op X).IsHermitian from isHermitian_one)
  have he := out_psd N (ht (-r) (by simp [abs_of_pos hr])).posSemidef
  rw [out_add,out_smul] at he
  have ha : IsStrictlyPos (N.out 1) := ⟨hn.posSemidef,hn.eigenvalues_pos⟩
  have hl := isStrictlyPos_add_psd_left he (isStrictlyPos_smul ha hr)
  simpa [add_assoc] using hl

def channel [Nonempty X] (N : Chan X B E) (hn : (N.out 1).PosDef) :
    FaithfulChannelMap X B where
  toFun := N.out
  map_add := out_add N
  map_smul := out_smul N
  map_posSemidef := out_psd N
  map_hermitian := out_herm N
  map_trace ρ := by rw [Chan.out,trace_trR,trace_mul_cycle,N.iso,Matrix.one_mul]
  map_strictlyPos := out_full N hn

end Block
open Lean in
run_cmd do
  for n in #[``Block.out_psd, ``Block.out_herm, ``Block.out_full, ``Block.channel] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
