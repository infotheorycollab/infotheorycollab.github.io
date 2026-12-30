import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Model
import Mathlib.LinearAlgebra.Matrix.Vec
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrderEquiv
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

def K (W : Op I) (s : ℝ) (Y : Op I) :=
  ((1-s : ℝ):ℂ) • (W*Y) + (s:ℂ) • (Y*W)

def super (W : Op I) (s : ℝ) : Op (I × I) :=
  ((1-s : ℝ):ℂ) • ((1 : Op I) ⊗ₖ W) + (s:ℂ) • (Wᵀ ⊗ₖ (1 : Op I))

def fisher (W D : Op I) (s : ℝ) : ℝ :=
  (star D.vec ⬝ᵥ ((super W s)⁻¹ *ᵥ D.vec)).re

theorem to_vec (W Y : Op I) (s : ℝ) :
    (super W s) *ᵥ Y.vec = (K W s Y).vec := by
  rw [super,add_mulVec,smul_mulVec,smul_mulVec,kronecker_mulVec_vec,
    kronecker_mulVec_vec,transpose_one,transpose_transpose,Matrix.mul_one,Matrix.one_mul,
    K,vec_add,vec_smul,vec_smul]

theorem at_solution {W D Y : Op I} {s : ℝ} (hu : IsUnit (super W s))
    (hh : K W s Y = D) : fisher W D s = (Dᴴ*Y).trace.re := by
  have hv : (super W s)⁻¹ *ᵥ D.vec = Y.vec := by
    rw [← hh,← to_vec,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),one_mulVec]
  rw [fisher,hv,star_vec_dotProduct_vec]

theorem interpolate_pos {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < (1-s)*x+s*y := by
  rcases hs.1.eq_or_lt with h|h
  · simpa [← h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hx.le) (mul_pos h hy)

end Block
open Lean in
run_cmd do
  for n in #[``Block.to_vec, ``Block.at_solution, ``Block.interpolate_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
