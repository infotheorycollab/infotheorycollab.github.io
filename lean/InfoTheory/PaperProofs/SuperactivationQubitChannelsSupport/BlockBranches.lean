import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockDilation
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

def piece (A : Op (R × X)) (r s : R) : Op X :=
  Matrix.of fun x y => A (r,x) (s,y)

theorem piece_map (A : Op (R × X)) (U : Matrix E X ℂ) (r s : R) :
    piece (((1 : Op R) ⊗ₖ U) * A * ((1 : Op R) ⊗ₖ U)ᴴ) r s =
    U * piece A r s * Uᴴ := by
  ext i j
  simp [piece,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite,
    apply_ite star,Fintype.sum_prod_type,← Finset.ite_sum_zero]

def act (K : Op X) (A : Op (R × X)) :=
  ((1 : Op R) ⊗ₖ K) * A * ((1 : Op R) ⊗ₖ K)ᴴ

variable (P : Chan X B L) (N : Chan X B E) (K : J → Op X) (W : J → Op B)

theorem branches_out (h : BranchRule P N K W) (A : Op (R × X)) :
    P.refOut A = ∑ j, act (W j) (N.refOut (act (K j) A)) := by
  ext ⟨r,b⟩ ⟨s,c⟩
  change P.out (piece A r s) b c = _
  rw [h,Matrix.sum_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = piece (act (W j) (N.refOut (act (K j) A))) r s b c
  rw [act,piece_map]
  change _ = (W j * N.out (piece (act (K j) A) r s) * (W j)ᴴ) b c
  rw [act,piece_map]

theorem environment (U : Matrix E L ℂ) (T : Op X) (Z : Op B)
    (hz : Zᴴ * Z = 1) (hu : ((1 : Op B) ⊗ₖ U) * P.V = dilation N T Z)
    (A : Op X) : U * P.env A * Uᴴ = N.env (T*A*Tᴴ) := by
  rw [Chan.env,← trL_iso (1 : Op B) U (by simp),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.mul_assoc _ P.Vᴴ,
    ← conjTranspose_mul,hu,dilation,Chan.env]
  have hh := trL_iso Z (1 : Op E) hz (N.V * (T*A*Tᴴ) * N.Vᴴ)
  simpa only [conjTranspose_mul,conjTranspose_one,Matrix.one_mul,
    Matrix.mul_one,Matrix.mul_assoc] using hh

theorem branches_env (h : BranchRule P N K W) (hw : ∀ j, (W j)ᴴ * W j = 1)
    (hp : (P.compl.out 1).PosDef) :
    ∃ V : J → Matrix (R × E) (R × L) ℂ, (∑ j, (V j)ᴴ * V j) = 1 ∧
      ∀ j (A : Op (R × X)), V j * P.refEnv A * (V j)ᴴ = N.refEnv (act (K j) A) := by
  obtain ⟨U,hu,hh⟩ := factors P N K W h hp
  refine ⟨fun j => (1 : Op R) ⊗ₖ U j,?_,?_⟩
  · simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
    rw [← one_kronecker_one (m:=R) (n:=L),← hu]
    ext i k
    simp [Matrix.sum_apply,Finset.mul_sum]
  intro j A
  ext ⟨r,e⟩ ⟨s,f⟩
  change piece (((1 : Op R) ⊗ₖ U j) * P.refEnv A * ((1 : Op R) ⊗ₖ U j)ᴴ) r s e f = N.env (piece (act (K j) A) r s) e f
  rw [piece_map,act,piece_map]
  exact congrFun (congrFun (environment P N _ _ _ (hw j) (hh j) (piece A r s)) e) f
end Block
open Lean in
run_cmd do
  for n in #[``Block.piece, ``Block.piece_map, ``Block.act, ``Block.branches_out, ``Block.environment, ``Block.branches_env] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
