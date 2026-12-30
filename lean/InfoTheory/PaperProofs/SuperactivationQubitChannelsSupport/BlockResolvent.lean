import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSolve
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

theorem K_self {W : Op I} (hw : W.IsHermitian) (s : ℝ) (Y Z : Op I) :
    ((K W s Y)ᴴ * Z).trace = (Yᴴ * K W s Z).trace := by
  simp only [K,conjTranspose_add,conjTranspose_smul,conjTranspose_mul,hw.eq,
    Complex.star_def,Complex.conj_ofReal,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,trace_add,trace_smul,Matrix.mul_assoc]
  rw [trace_mul_cycle' Yᴴ Z W]

theorem K_sub (W Y Z : Op I) (s : ℝ) (t : ℂ) :
    K W s (Y-t • Z) = K W s Y - t • K W s Z := by
  simp only [K,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub,
    smul_add,smul_comm t]
  abel

/-- Exact resolvent remainder. Continuity at zero suffices for the perturbation. -/
theorem remainder {W X Y R : Op I} {s t : ℝ} (hw : IsStrictlyPos W)
    (hs : s ∈ Icc (0:ℝ) 1) (h : K W s Y = X + (t:ℂ) • R)
    (ho : (Yᴴ * R).trace = 0) :
    fisher W X s = (Xᴴ * Y).trace.re + t^2 * fisher W R s := by
  obtain ⟨Z,hz⟩ := exists_solution hw R hs
  have hy : K W s (Y - (t:ℂ) • Z) = X := by
    rw [K_sub,h,hz,add_sub_cancel_right]
  have hv := K_self hw.isHermitian s Y Z
  rw [h,hz,ho,conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul] at hv
  rw [at_solution (invertible hw hs) hy,at_solution (invertible hw hs) hz,
    Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
    eq_neg_of_add_eq_zero_left hv,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
  ring

end Block
open Lean in
run_cmd do
  for n in #[``Block.K_self, ``Block.K_sub, ``Block.remainder] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
