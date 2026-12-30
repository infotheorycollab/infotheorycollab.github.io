import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockGram
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Simulation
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

def rows (M : Matrix (B × E) X ℂ) : Matrix E (B × X) ℂ :=
  Matrix.of fun e i => M (i.1,e) i.2

theorem rows_mul (N : Chan X B E) :
    rows N.V * (rows N.V)ᴴ = N.compl.out 1 := by
  ext e f
  simp [rows,Chan.compl,Chan.out,trR,Matrix.mul_apply,Fintype.sum_prod_type]

theorem rows_entry (M : Matrix (B × E) X ℂ) (b c : B) (x y : X) :
    ((rows M)ᴴ * rows M) (b,x) (c,y) =
      trR (M * outer (1 : Op X) y x * Mᴴ) c b := by
  rw [← outer_mul,Matrix.mul_one]
  simp [outer,rows,Matrix.mul_apply,trR,Complex.star_def,mul_comm]

def stack (M : J → Matrix E X ℂ) : Matrix (J × E) X ℂ :=
  Matrix.of fun i => M i.1 i.2

theorem stack_mul (M : J → Matrix E X ℂ) :
    (stack M)ᴴ * stack M = ∑ j, (M j)ᴴ * M j := by
  ext i k
  simp [stack,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]

def dilation (N : Chan X B E) (K : Op X) (W : Op B) :=
  (W ⊗ₖ (1 : Op E)) * (N.V * K)

theorem dilation_out (N : Chan X B E) (K : Op X) (W : Op B) (ρ : Op X) :
    trR (dilation N K W * ρ * (dilation N K W)ᴴ) =
      W * N.out (K * ρ * Kᴴ) * Wᴴ := by
  rw [Chan.out,← trR_iso W (1 : Op E) (by simp)]
  simp only [dilation,conjTranspose_mul,Matrix.mul_assoc]

theorem factors (P : Chan X B L) (N : Chan X B E) (K : J → Op X) (W : J → Op B)
    (h : BranchRule P N K W) (hp : (P.compl.out 1).PosDef) :
    ∃ U : J → Matrix E L ℂ, (∑ j, (U j)ᴴ * U j) = 1 ∧
      ∀ j, ((1 : Op B) ⊗ₖ U j) * P.V = dilation N (K j) (W j) := by
  let M := fun j => rows (dilation N (K j) (W j))
  have he : (stack M)ᴴ * stack M = (rows P.V)ᴴ * rows P.V := by
    rw [stack_mul]
    ext ⟨b,x⟩ ⟨c,y⟩
    rw [rows_entry]
    change _ = P.out (outer (1 : Op X) y x) c b
    rw [h,Matrix.sum_apply,Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ => (rows_entry _ _ _ _ _).trans
      (congrArg (fun Z => Z c b) (dilation_out N (K j) (W j) _))
  obtain ⟨V,hv,hv'⟩ := gram_factor (by rw [rows_mul]; exact hp.isUnit) he
  let U := fun j => V.submatrix (fun e => (j,e)) id
  refine ⟨U,(stack_mul U).symm.trans hv,?_⟩
  intro j
  ext ⟨b,e⟩ x
  have hh := congrFun (congrFun hv' (j,e)) (b,x)
  simpa [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,
    ← Finset.ite_sum_zero,U,M,rows,stack] using hh
end Block
open Lean in
run_cmd do
  for n in #[``Block.rows, ``Block.rows_mul, ``Block.rows_entry, ``Block.stack, ``Block.stack_mul, ``Block.dilation, ``Block.dilation_out, ``Block.factors] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
