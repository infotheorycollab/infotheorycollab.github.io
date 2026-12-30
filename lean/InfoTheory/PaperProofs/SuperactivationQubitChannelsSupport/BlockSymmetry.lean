import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSpectral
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

theorem symmetric {W D : Op I} (hw : IsStrictlyPos W) (hd : D.IsHermitian)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    fisher W D (1-s) = fisher W D s := by
  have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  let U : Op I := hw.isHermitian.eigenvectorUnitary
  let B := Uᴴ*D*U
  have hh : Bᴴ = B := by
    simp only [B,conjTranspose_mul,conjTranspose_conjTranspose,hd.eq,Matrix.mul_assoc]
  rw [spectral hw D ht,spectral hw D hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : B j i = star (B i j) := congrArg (fun M : Op I => M j i) hh.symm
  have hv : Complex.normSq (B j i) = Complex.normSq (B i j) := by
    rw [he,Complex.star_def,Complex.normSq_conj]
  exact congrArg₂ (· / · : ℝ → ℝ → ℝ) hv (by ring)

end Block
open Lean in
run_cmd do
  for n in #[``Block.symmetric] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
