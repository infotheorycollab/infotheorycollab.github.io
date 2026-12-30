import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockSpectral
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockLog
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

open MeasureTheory intervalIntegral

theorem bkm {W : Op I} (hw : IsStrictlyPos W) (D : Op I) :
    (∫ s in (0:ℝ)..1, fisher W D s) = bkmMetric D W := by
  let U : Op I := hw.isHermitian.eigenvectorUnitary
  let x := hw.isHermitian.eigenvalues
  let f (i j : I) (s : ℝ) :=
    Complex.normSq ((Uᴴ*D*U) i j) / ((1-s)*x i+s*x j)
  have he : EqOn (fisher W D) (fun s => ∑ i, ∑ j, f i j s) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun s hs => spectral hw D hs
  have h (i j) : IntervalIntegrable (f i j) volume 0 1 :=
    scalar_int (hw.eigenvalues_pos i) (hw.eigenvalues_pos j) _
  have hsum (i) : IntervalIntegrable (fun s => ∑ j, f i j s) volume 0 1 := by
    rw [show (fun s => ∑ j, f i j s) = ∑ j, f i j by ext s; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum Finset.univ (f := f i) (fun j _ => h i j)
  rw [integral_congr he,integral_finsetSum (f := fun i s => ∑ j, f i j s) (fun i _ => hsum i),
    bkmMetric,dif_pos hw.isHermitian]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum (f := f i) (fun j _ => h i j)]
  exact Finset.sum_congr rfl fun j _ =>
    scalar_log (hw.eigenvalues_pos i) (hw.eigenvalues_pos j) _

end Block
open Lean in
run_cmd do
  for n in #[``Block.bkm] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
