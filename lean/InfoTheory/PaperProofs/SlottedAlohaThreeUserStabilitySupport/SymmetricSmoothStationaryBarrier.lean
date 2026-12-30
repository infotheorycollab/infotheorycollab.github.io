import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricSmoothBarrierComparison
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PropN3Equiv

/-! The stationary-ratio and service consequences of the oblique comparison. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem aloha_symmetric_barrier_ratio_consequences {P : Params3} (hB : P.Branch1)
    (S : StationaryQuadrants P) (H Ψ : ℂ → ℂ)
    (hH1 : (H 1).re = S.pi10/S.pi00) (hcompare : (H 1).re ≤ (Ψ 1).re) :
    S.pi10/S.pi00 ≤ (Ψ 1).re ∧
      ((Ψ 1).re < P.q2Ind/(P.p2-P.q2Ind) →
        0 < S.covI2I3 ∧ (0 < P.p1 → S.mu1 < P.mu1Ind)) := by
  rw [hH1] at hcompare
  refine ⟨hcompare, fun ht => ?_⟩
  have hcov := (prop1_part3_ratio_iff hB S).2.1.mpr (hcompare.trans_lt ht)
  exact ⟨hcov, fun hp => (prop1_part3_cov_iff_mu1 hp (Or.inl hB) S).1.mpr hcov⟩

open Lean Elab Command in
run_cmd do
  let n := ``aloha_symmetric_barrier_ratio_consequences
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
