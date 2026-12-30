import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockIntegral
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

theorem scale_both {W : Op I} (hw : IsStrictlyPos W)
    (D : Op I) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    fisher ((r:ℂ) • W) ((r:ℂ) • D) s = r * fisher W D s := by
  obtain ⟨Z,hz⟩ := exists_solution hw D hs
  have he : K ((r:ℂ) • W) s Z = (r:ℂ) • D := by
    rw [← hz]
    simp only [K,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_comm (r:ℂ)]
  rw [at_solution (invertible (isStrictlyPos_smul hw hr) hs) he,
    at_solution (invertible hw hs) hz,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]

theorem scale_metric {W : Op I} (hw : IsStrictlyPos W)
    (D : Op I) {r : ℝ} (hr : 0 < r) :
    bkmMetric ((r:ℂ) • D) ((r:ℂ) • W) = r * bkmMetric D W := by
  rw [← bkm (isStrictlyPos_smul hw hr),← bkm hw,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ hs => scale_both hw D hr hs

theorem square_scale (W D : Op I) (s r : ℝ) :
    fisher W ((r:ℂ) • D) s = r^2 * fisher W D s := by
  rw [fisher,fisher,vec_smul,mulVec_smul,star_smul,Complex.star_def,Complex.conj_ofReal,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]

end Block
open Lean in
run_cmd do
  for n in #[``Block.scale_both, ``Block.scale_metric, ``Block.square_scale] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
