import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.TightNorm
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.TighteningDistance
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {n : ℕ}

/-- The only cone-preservation hypothesis is the published tightening
theorem. The modular coefficients in the kernel assertion may have either sign. -/
theorem matus_csirmaz (hn : 2 ≤ n) (ht : TightPreservation n)
    (h : EntVec n) (hp : IsPolymatroid n h) :
    IsGreatest {z : ℝ | ∃ v : EntVec n, v ∅ = 0 ∧ ‖v‖ ≤ 1 ∧ ‖tighten n v‖ = z}
      ((2:ℝ)*n-1) ∧
    (∀ c : Fin n → ℝ, tighten n (additiveRank c) = 0) ∧
    coneDist h ≤ ((2:ℝ)*n-1)*coneDist (h + modular n) :=
  ⟨sharp_unit hn,kill_modular,(dist_clGammaStar_shift_bounds hn h hp ht).2⟩

open Lean in
run_cmd do
  for n in #[``matus_csirmaz] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
