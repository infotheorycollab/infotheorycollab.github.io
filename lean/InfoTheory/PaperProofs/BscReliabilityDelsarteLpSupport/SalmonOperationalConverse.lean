import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.AsymptoticConverse
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoConcavity
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxEnergyRealizable
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteEnergyLimit

/-! # The conditional operational reliability converse -/

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

/-- The exact Delsarte limit, the indexed-code comparison, and the sampled
pair-sum converse yield the conditional bound for both reliability branches. -/
theorem reliability_le_of_salmon {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (H : SalmonHypothesisH1) (H₂ : SalmonHypothesisH2 H)
    (potential : ∀ r : ℝ, 0 < r → r < 1 → r ≠ 1 / 2 → SalmonPotentialData r (H.V r))
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hz0 : 0 < W.zCoeff) (hz1 : W.zCoeff < 1) :
    let U := Gz W.zCoeff (max (qParam W.zCoeff) (H.dInv R)) - R
    E_minus W R ≤ max U (W.kappaW * (U + R)) ∧
      E_plus W R ≤ max U (W.kappaW * (U + R)) := by
  obtain ⟨hκ0, hκ1⟩ := kappaW_bounds W hz0 hz1
  have hPair := sampled_pair_sum_asymptotic W hR0 hR1 hz0 hz1 hκ0 hκ1
  have hCodes := code_energy_le_of_Delsarte_limits H hz0 hz1 hR0 hR1
    (fun _ hr0 hr1 => (exact_delsarte_energy_limit H H₂ potential hz0 hz1 hr0 hr1).1)
  have hκ : 0 ≤ W.kappaW := by linarith
  exact ⟨operational_salmon_converse hκ (hCodes.1.trans hCodes.2) hPair.1.2,
    operational_salmon_converse hκ hCodes.2 hPair.2.2⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let extra := (← collectAxioms ``reliability_le_of_salmon).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "reliability_le_of_salmon depends on disallowed axioms: {extra}"
