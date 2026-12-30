import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockMidpoint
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

def score (W D G : Op I) := 2 * (D*G).trace.re - (G*W*G).trace.re

theorem quadratic {W : Op I} (hw : W.PosSemidef)
    {G : Op I} (hg : G.IsHermitian) : 0 ≤ (G*W*G).trace.re := by
  have ht := hw.mul_mul_conjTranspose_same G
  rw [hg.eq] at ht
  exact (Complex.nonneg_iff.mp ht.trace_nonneg).1

theorem K_mid (W Y : Op I) :
    K W (1/2) Y = (2:ℂ)⁻¹ • (W*Y+Y*W) := by
  norm_num [K,smul_add,show (1:ℝ)-1/2=1/2 by norm_num]

theorem sld_hermitian {W D Y : Op I} (hw : IsStrictlyPos W)
    (hd : D.IsHermitian) (he : K W (1/2) Y = D) : Y.IsHermitian := by
  have hm : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have h := congrArg Matrix.conjTranspose he
  rw [K_mid,conjTranspose_smul,conjTranspose_add,conjTranspose_mul,
    conjTranspose_mul,hw.isHermitian.eq,hd.eq,add_comm] at h
  have hh : K W (1/2) Yᴴ = D := by rw [K_mid];simpa using h
  apply vec_inj.mp
  apply mulVec_injective_iff_isUnit.mpr (invertible hw hm)
  rw [to_vec,to_vec,hh,he]

theorem sld_cross {W D Y : Op I} (he : K W (1/2) Y = D) (G : Op I) :
    2 * (D*G).trace.re = (G*W*Y).trace.re + (Y*W*G).trace.re := by
  rw [← he,K_mid,Matrix.smul_mul,Matrix.add_mul,trace_smul,trace_add,
    trace_mul_cycle W Y G,smul_eq_mul]
  norm_num [Complex.mul_re]
  <;> ring

theorem complete_square {W D Y : Op I} (he : K W (1/2) Y = D) (G : Op I) :
    score W D G = (D*Y).trace.re - ((G-Y)*W*(G-Y)).trace.re := by
  simp only [score,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  linarith only [sld_cross he G,sld_cross he Y]

end Block
open Lean in
run_cmd do
  for n in #[``Block.quadratic, ``Block.K_mid, ``Block.sld_hermitian, ``Block.sld_cross, ``Block.complete_square] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
