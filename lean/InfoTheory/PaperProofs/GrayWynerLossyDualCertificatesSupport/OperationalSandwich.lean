import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SingleDecoder
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RateMinimum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

def innerRates (D F : ℝ) :=
  Broadcast.rates (Layer.ofChannel W d) (Layer.ofChannel V e) p.pmf D F

/-- Two-decoder coding theorem (Timo–Chan–Grant, Example 2, equation (6)).
All its uses below are explicit hypotheses. -/
def Achievability := ∀ D F, innerRates p W V d e D F ⊆ rates p W V d e D F

/-- Wyner–Ziv single-letter converse in posterior coordinates. -/
def WZConverse :=
  ∀ D R, R ∈ one p W d D → ∃ s : Split p.pmf,
    s.avg (Layer.ofChannel W d).e ≤ D ∧ (Layer.ofChannel W d).common s ≤ R

theorem sandwich (h : Achievability p W V d e) {D F : ℝ}
    (hn : (innerRates p W V d e D F).Nonempty) :
    max (sInf (one p W d D)) (sInf (one p V e F)) ≤ sInf (rates p W V d e D F) ∧
    sInf (rates p W V d e D F) ≤ sInf (innerRates p W V d e D F) := by
  have ha := h D F
  exact ⟨converse p W V d e (hn.mono ha),
    csInf_le ⟨0,fun _ hx => hx.1⟩ (ha (Broadcast.attained _ _ _ hn).1)⟩

theorem exact_point (h : Achievability p W V d e) {D F r : ℝ}
    (hr : r ∈ innerRates p W V d e D F)
    (hl : ∀ R ∈ rates p W V d e D F, r ≤ R) :
    sInf (rates p W V d e D F) = r ∧ sInf (innerRates p W V d e D F) = r := by
  have ha : IsLeast (rates p W V d e D F) r := ⟨h D F hr,fun _ hx => hl _ hx⟩
  have hb : IsLeast (innerRates p W V d e D F) r := ⟨hr,fun _ hx => hl _ (h D F hx)⟩
  exact ⟨ha.csInf_eq,hb.csInf_eq⟩

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.sandwich, ``Operational.exact_point] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
