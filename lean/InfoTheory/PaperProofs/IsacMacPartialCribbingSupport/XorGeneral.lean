import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.GeneralMac
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorModel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Known.Operational
open scoped Classical

namespace Xor

/-- The binary XOR-AND ISAC MAC (eq. (6)) as a GeneralChannel:
S = (A_1, A_2) ~ Bern(1/2)^2, X_1, X_2 in {0, 1}, Y = X_1 xor X_2,
Z_1 = (A_1, X_2), Z_2 = (A_2, X_1), d_j(s, s_hat) = 1{a_1 a_2 != a_hat_1 a_hat_2}. -/
def general : GeneralChannel where
  S := Bool × Bool
  X₁ := Bool
  X₂ := Bool
  Y := Bool
  Z₁ := Bool × Bool
  Z₂ := Bool × Bool
  S₁ := Bool × Bool
  S₂ := Bool × Bool
  pS := fair.prod fair
  W p := diracDist (output (p.1, p.2.1), (p.2.2.1, p.2.1), (p.2.2.2, p.1))
  d₁ s a := andLoss s.1 s.2 a
  d₂ s b := andLoss s.2 s.1 b
  dmax := 1
  hd₁ s a := by unfold andLoss; split <;> norm_num
  hd₂ s b := by unfold andLoss; split <;> norm_num

end Xor

open Lean in
run_cmd do
  for n in #[``Xor.general] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
