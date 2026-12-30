import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockProducts
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockEdge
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

def curve (a c : Fin d → ℝ) (W D : Op I) (t : ℝ) :=
  (T a ⊗ₖ W) + (t:ℂ) • (S c ⊗ₖ D)

def shift (W : Op I) (d : ℕ) := H d ⊗ₖ W

def residual (a c : Fin d → ℝ) (D : Op I) (s : ℝ) :=
  edge d (weight a c s) (weight a c (1-s)) ⊗ₖ D

def offset (a : Fin d → ℝ) (s : ℝ) := ((H d)ᴴ * Y a s).trace.re

theorem K_tensor (A B : Op (Slot d)) (W : Op I) (s : ℝ) :
    K (A ⊗ₖ W) s (B ⊗ₖ (1 : Op I)) = K A s B ⊗ₖ W := by
  rw [K,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    K,add_kronecker,smul_kronecker,smul_kronecker]

theorem K_add (A B C : Op I) (s : ℝ) (t : ℂ) :
    K (A + t • B) s C = K A s C + t • K B s C := by
  simp only [K,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_comm t]
  abel

theorem curve_solve {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (c : Fin d → ℝ)
    {W : Op I} (hw : IsState W) (D : Op I) (t : ℝ)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let Z := Y a s ⊗ₖ (1 : Op I)
    K (curve a c W D t) s Z = shift W d + (t:ℂ) • residual a c D s ∧
    (Zᴴ * residual a c D s).trace = 0 ∧ ((shift W d)ᴴ * Z).trace.re = offset a s := by
  dsimp only [curve,shift,residual,offset]
  rw [K_add,K_tensor,K_tensor,Y_solve ha hs,residual_identity,
    conjTranspose_kronecker,← mul_kronecker_mul,trace_kronecker,orthogonal,zero_mul,
    conjTranspose_kronecker,← mul_kronecker_mul,trace_kronecker,
    Matrix.mul_one,hw.1.isHermitian.eq,hw.2,mul_one]
  exact ⟨rfl,rfl,rfl⟩

end Block
open Lean in
run_cmd do
  for n in #[``Block.K_tensor, ``Block.K_add, ``Block.curve_solve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
