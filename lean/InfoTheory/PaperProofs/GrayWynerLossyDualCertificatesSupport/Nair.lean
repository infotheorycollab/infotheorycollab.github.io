import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Placement
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
namespace Binary
/-- The three numerical inequalities are certified separately by rational intervals. -/
theorem placement (hb : 9/20 < binaryEntropy (11/100))
    (hx : 0 < bits (9/20) (11/100) (1/2))
    (hs : bits (9/20) (11/100) (1/2) - bits (9/20) (11/100) (2/5) < 0) :
    let W := bec (9/20) (by norm_num) (by norm_num)
    let V := bsc (11/100) (by norm_num) (by norm_num)
    (∀ P : ProbDist Bool, P.pmf true ∈ Ioo (0:ℝ) 1 → V.mutualInfo P < W.mutualInfo P) ∧
    ¬ lessNoisy W V ∧ ¬ lessNoisy V W :=
  ⟨more_capable (by norm_num) (by norm_num) (by constructor <;> norm_num) (by norm_num) hb,
    incomparable (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx hs⟩

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.placement] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
