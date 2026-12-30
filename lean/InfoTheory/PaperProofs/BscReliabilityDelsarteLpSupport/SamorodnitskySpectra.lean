import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.DelsarteHardSpectra
import Lean.Util.CollectAxioms

/-! # The cited Samorodnitsky spectrum and its exact-count rescaling -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

/-- Shape of the primal witness from Lemma 3.1 of Samorodnitsky (2001). -/
def samorodnitskyShell (n d : ℕ) (i : Fin (n + 1)) : ℝ :=
  if i.val < d then 0
  else (if i.val = d then (d : ℝ) + 1 else 1) * (n.choose i.val : ℝ)

/-- The published construction supplies a hard-distance spectrum at every
strictly smaller rate. The weighted-energy consequences are proved separately. -/
structure SamorodnitskySpectrumInput : Prop where
  spectrum {δ R : ℝ} : δ ∈ Ioo (0 : ℝ) (1 / 2) → 0 < R → R < rSamorodnitsky δ →
    ∃ d : ℕ → ℕ, (Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 δ)) ∧
      ∀ᶠ n : ℕ in atTop, 1 ≤ d n ∧ d n ≤ n / 2 ∧
        ∃ (M c : ℝ) (A : Fin (n + 1) → ℝ), (Mn n R : ℝ) ≤ M ∧ 0 < c ∧
          DelsarteFeasible n M A ∧
          ∀ i : Fin (n + 1), 0 < i.val → A i = c * samorodnitskyShell n (d n) i

/-- The hard-distance LP lower exponent follows from the cited spectrum
without an assumption about weighted energy or its asymptotics. -/
theorem samorodnitsky_hard_energy_lower (input : SamorodnitskySpectrumInput)
    {z R δ : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hR₀ : 0 < R) (hR₁ : R ≤ 1) (hRδ : R < rSamorodnitsky δ) :
    bParam z * δ - R ≤ FD_minus z R := by
  obtain ⟨d, hD, hSpecs⟩ := input.spectrum hδ hR₀ hRδ
  refine FD_minus_ge_of_hard_spectra hz₀ hz₁ hR₀ hR₁ d hD ?_
  filter_upwards [hSpecs] with n ⟨_, _, M, c, A, hMass, _, hA, hShape⟩
  refine ⟨M, A, hMass, hA, fun i hi hiD => ?_⟩
  simp [hShape i hi, samorodnitskyShell, hiD]

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let extra := (← collectAxioms ``samorodnitsky_hard_energy_lower).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "samorodnitsky_hard_energy_lower depends on disallowed axioms: {extra}"
