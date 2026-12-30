import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BoxEnergyDual
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonAnalytic

/-! # Exact conditional Delsarte energy -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter
open scoped Topology

/-- The exact asymptotic Delsarte energy limit under the concentration,
printed half-strip differential and tight hard-distance certificate hypotheses. -/
theorem exact_delsarte_energy_limit (H : SalmonHypothesisH1) (H₂ : SalmonHypothesisH2 H)
    (potential : ∀ r : ℝ, 0 < r → r < 1 → r ≠ 1 / 2 → SalmonPotentialData r (H.V r))
    {z R : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hR0 : 0 < R) (hR1 : R < 1) :
    let value := Gz z (max (qParam z) (H.dInv R)) - R
    Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * log2 (SD n (Mn n R : ℝ) z)) atTop (𝓝 value) ∧
      FD_minus z R = value ∧ FD_plus z R = value :=
  box_energy_limit_of_potential H H₂ hz0 hz1 hR0 hR1
    (fun r _ hr0 hr1 hr hσ => salmon_potential_bound H hr0 hr1 hr hσ (potential r hr0 hr1 hr))

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let axioms ← collectAxioms ``exact_delsarte_energy_limit
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exact_delsarte_energy_limit depends on disallowed axioms: {extra}"
