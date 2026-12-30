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

theorem trace_solve (U D : Op I) (x : I → ℝ) (s : ℝ) :
    (Dᴴ*(U*solve x (Uᴴ*D*U) s*Uᴴ)).trace.re =
    ∑ i, ∑ j, Complex.normSq ((Uᴴ*D*U) i j) / ((1-s)*x i+s*x j) := by
  let B := Uᴴ*D*U
  let Y := solve x B s
  have hh : (Dᴴ*(U*Y*Uᴴ)).trace = (Bᴴ*Y).trace := by
    rw [← Matrix.mul_assoc,trace_mul_cycle]
    simp only [B,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hh,Matrix.trace,Complex.re_sum,Finset.sum_comm (f:=fun i j =>
    Complex.normSq ((Uᴴ*D*U) i j) / ((1-s)*x i+s*x j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply]
  change (star (B i j) * (B i j / (((1-s)*x i+s*x j:ℝ):ℂ))).re = _
  rw [← mul_div_assoc,Complex.star_def,mul_comm (conj (B i j)),Complex.mul_conj,
    Complex.div_ofReal_re,Complex.ofReal_re]

theorem spectral {W : Op I} (hw : IsStrictlyPos W) (D : Op I)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let U : Op I := hw.isHermitian.eigenvectorUnitary
    let x := hw.isHermitian.eigenvalues
    fisher W D s = ∑ i, ∑ j, Complex.normSq ((Uᴴ*D*U) i j) / ((1-s)*x i+s*x j) := by
  intro U x
  rw [← trace_solve]
  apply at_solution (invertible hw hs)
  conv_lhs => arg 1; rw [spectral_decomp_mat hw.isHermitian]
  exact solve_conj (eigenvectorUnitary_mul_left hw.isHermitian)
    (eigenvectorUnitary_mul_right hw.isHermitian) (solve_diag hw.eigenvalues_pos _ hs)

end Block
open Lean in
run_cmd do
  for n in #[``Block.trace_solve, ``Block.spectral] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
