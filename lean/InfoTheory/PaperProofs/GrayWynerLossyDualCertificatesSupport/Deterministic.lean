import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SingleDecoder
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SliceEncoders
import InfoTheory.Known.Certificates.RelayChannel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Operational
variable {X Z Y : Type} [Fintype X] [Fintype Z] [Fintype Y] [Nonempty Y]
  (p : ProbDist X) (W : X → ProbDist Z) (d : X → Y → ℝ)
  {m : ℕ} (f : X → Fin m)

def signal : Signal X m := fun x => Known.Operational.diracDist (f x)

theorem rate_bound {s : Coordinates p.pmf m} (h : s.realizes (signal f)) (hm : 0 < m) :
    (Layer.ofChannel W d).common s.split ≤ InfoTheory.log2 m := by
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [← Signal.common_info p W d h]
  simpa using Known.Certificates.RelayChannel.condMutualInfo_le_log2_card
    (Signal.commonLaw p W (signal f))

theorem loss_bound {s : Coordinates p.pmf m} (h : s.realizes (signal f))
    (g : Fin m → Z → Y) :
    s.split.avg (Layer.ofChannel W d).e ≤
      ∑ x, p.pmf x * ∑ z, (W x).pmf z * d x (g (f x) z) := by
  have ha : s.split.avg (Layer.ofChannel W d).e ≤
      ∑ i, s.w i * Posterior.risk W d (s.r i) (g i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Posterior.bayes_le W d _ _) (s.hw.1 i)
  apply ha.trans
  have eq (i : Fin m) : s.w i * Posterior.risk W d (s.r i) (g i) =
      ∑ x, p.pmf x * (signal f x).pmf i * ∑ z, (W x).pmf z * d x (g i z) := by
    unfold Posterior.risk Posterior.loss
    rw [sum_comm]
    simp only [mul_sum,← mul_assoc]
    exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by rw [h x i]
  simp_rw [eq]
  rw [sum_comm]
  simp [signal,Known.Operational.diracDist]

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.rate_bound, ``Operational.loss_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
