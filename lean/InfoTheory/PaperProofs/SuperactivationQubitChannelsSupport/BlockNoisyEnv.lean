import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockDescent
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalExact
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

theorem env_scale (N : Chan X B E) (z : ℂ) (A : Op (R × X)) :
    N.refEnv (z • A) = z • N.refEnv A := by
  rw [← N.refOut_compl,← carry_out,← carry_out,out_smul]

theorem score_scale (W D G : Op I) (t : ℝ) :
    score ((t:ℂ) • W) ((t:ℂ) • D) G = t * score W D G := by
  simp only [score,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem root_act {q : Fin 4 → ℝ} (hq : Weights q) (j : Fin 4) (A : Op (R × Bit)) :
    act (Noise.rootBranch q j) A = (q j:ℂ) • A := by
  ext ⟨r,b⟩ ⟨s,c⟩
  change piece (act (Noise.rootBranch q j) A) r s b c = _
  rw [act,piece_map,Noise.root_scale hq]
  rfl

theorem env_order {P : Chan Bit Bit L} {N : Chan Bit Bit E} {q : Fin 4 → ℝ}
    (hq : Weights q) (h : BranchRule P N (Noise.rootBranch q) σ)
    (hp : (P.compl.out 1).PosDef) {A : Op (R × Bit)} (ha : IsState A)
    (D : Op (R × Bit)) :
    Dominates (P.refEnv A) (P.refEnv D) (N.refEnv A) (N.refEnv D) := by
  rintro u hu _ ⟨G,hg,rfl⟩
  have hh := branch_bounds h (fun i => by rw [sigma_star,sigma_sq]) hp ha D hu
    (fun _ => G) (fun _ => hg)
  simpa only [root_act hq,env_scale,score_scale,← Finset.sum_mul,hq.2,one_mul] using hh
end Block
open Lean in
run_cmd do
  for n in #[``Block.env_scale, ``Block.score_scale, ``Block.root_act, ``Block.env_order] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
