import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalBounds
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.OrLawPhi
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology


open Parametric EgCurve

theorem phi_inverse (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    phiOne r / 2 ∈ Icc 0 threshold ∧ psi (phiOne r / 2) = r := by
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc' threshold_pos.le psi_cont
    (show r ∈ Icc (psi threshold) (psi 0) by rwa [psi_zero,psi_end])
  have hl : IsLeast {x | ∃ P : ProbDist Triple, P.fst.pmf true = 1/2 ∧
      mutualInfo P.snd ≤ r ∧ x = cost P} (2*d) := by
    constructor
    · obtain ⟨P,hp,hq,hc⟩ := or_phi hd.1 (hd.2.trans threshold_lt.le)
      exact ⟨P,hp,le_of_eq (hq.trans he),hc.symm⟩
    rintro x ⟨P,hp,hq,rfl⟩
    have h := (fair_lower P hp).trans (hq.trans he.ge)
    have k : d ≤ min (cost P/2) threshold := by
      by_contra! hh
      exact (psi_strictAnti (clipped (cost_range P).1) hd hh).not_ge h
    linarith [k.trans (min_le_left _ _)]
  have e : phiOne r = 2*d := hl.csInf_eq
  rw [e,show 2*d/2=d by ring]
  exact ⟨hd,he⟩

open Lean in
run_cmd do
  for n in #[``phi_inverse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
