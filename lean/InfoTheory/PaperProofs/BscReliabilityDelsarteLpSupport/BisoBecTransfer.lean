import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BecChannelParameters
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BecThreshold
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoGeneralTransfer
import Lean.Util.CollectAxioms

/-! # Subcritical transfer at the certified binary erasure threshold -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set

/-- Specializing general transfer to the actual erasure channel gives its exact
critical-rate endpoint and uses only the corresponding half-cutoff condition. -/
theorem bec_transfer_from_energy_anchor {z s : ℝ} (hz₀ : 0 < z) (hz₁ : z < 1)
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (hSat : ∀ R, s ≤ R → R < 1 → F_minus z R = aParam z - R ∧ F_plus z R = aParam z - R)
    (hCutoff : s ≤ aParam z / 2) :
    let W := paperBEC z hz₀.le hz₁.le
    let t := (1 - z) / (1 + z)
    s < t ∧
    (∀ R, 0 < R → R ≤ t → E_minus W R = F_minus z R ∧ E_plus W R = F_plus z R) ∧
    (∀ R, s ≤ R → R ≤ t → E_minus W R = aParam z - R ∧ E_plus W R = aParam z - R) ∧
    (∀ R, 0 < R → R ≤ t → ∀ (C : ∀ n : ℕ, Codebook n (Mn n R)),
      (∀ n, Sz z (C n) = SzStar z n (Mn n R)) →
        liminf (fun n : ℕ => -(1 / (n : ℝ)) * log2 (Pe W (C n))) atTop = E_minus W R ∧
        limsup (fun n : ℕ => -(1 / (n : ℝ)) * log2 (Pe W (C n))) atTop = E_plus W R) := by
  dsimp only
  have hCond : s ≤ (1 - (paperBEC z hz₀.le hz₁.le).kappaW) * aParam (paperBEC z hz₀.le hz₁.le).zCoeff := by
    rw [paperBEC_kappa hz₀ hz₁, paperBEC_zCoeff]
    linarith only [hCutoff]
  have h := biso_transfer_from_energy_anchor (paperBEC z hz₀.le hz₁.le)
    (paperBEC_isBISO hz₀.le hz₁.le) (paperBEC_alsan hz₀ hz₁) hs
    (fun R hsR hR => by simpa only [paperBEC_zCoeff] using hSat R hsR hR) hCond
  simpa only [paperBEC_zCoeff, paperBEC_tW hz₀ hz₁] using h

/-- Monotone propagation of the certified gap applies the MRRW anchor to every
BEC in the printed interval, including `z = 9/20`. -/
theorem bec_transfer_of_code_saturation {z : ℝ} (hz₀ : 9 / 20 ≤ z) (hz₁ : z < 1)
    (hSaturation : ∀ {R : ℝ}, R1 z ≤ R → R < 1 →
      F_minus z R = aParam z - R ∧ F_plus z R = aParam z - R) :
    let W := paperBEC z (by linarith) hz₁.le
    let t := (1 - z) / (1 + z)
    R1 z < t ∧
    (∀ R, 0 < R → R ≤ t → E_minus W R = F_minus z R ∧ E_plus W R = F_plus z R) ∧
    (∀ R, R1 z ≤ R → R ≤ t → E_minus W R = aParam z - R ∧ E_plus W R = aParam z - R) ∧
    (∀ R, 0 < R → R ≤ t → ∀ (C : ∀ n : ℕ, Codebook n (Mn n R)),
      (∀ n, Sz z (C n) = SzStar z n (Mn n R)) →
        liminf (fun n : ℕ => -(1 / (n : ℝ)) * log2 (Pe W (C n))) atTop = E_minus W R ∧
        limsup (fun n : ℕ => -(1 / (n : ℝ)) * log2 (Pe W (C n))) atTop = E_plus W R) := by
  have hz : 0 < z := by linarith
  exact bec_transfer_from_energy_anchor hz hz₁ (R1_mem_Ioo hz hz₁)
    (fun _ => hSaturation) (bec_R1_le_half_cutoff hz₀ hz₁)

/-- The unique interior root certified by `bec_transfer_threshold_root`
gives the exact BEC line down to that root. -/
theorem bec_transfer_above_root {ζ z : ℝ} (hζ : ζ ∈ Ioo (0 : ℝ) 1)
    (hRoot : R1 ζ = aParam ζ / 2) (hz : ζ ≤ z) (hz₁ : z < 1)
    (hSaturation : ∀ {R : ℝ}, R1 z ≤ R → R < 1 →
      F_minus z R = aParam z - R ∧ F_plus z R = aParam z - R) :
    let W := paperBEC z (hζ.1.le.trans hz) hz₁.le
    ∀ R, R1 z ≤ R → R ≤ (1 - z) / (1 + z) →
      E_minus W R = aParam z - R ∧ E_plus W R = aParam z - R := by
  have hz₀ : 0 < z := hζ.1.trans_le hz
  have hAnchor := (biso_transfer_monotone_propagation hζ.1 hζ.2 hz₁ hz).2 hRoot.le
  exact (bec_transfer_from_energy_anchor hz₀ hz₁ (R1_mem_Ioo hz₀ hz₁)
    (fun _ => hSaturation) hAnchor).2.2.1

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``bec_transfer_from_energy_anchor, ``bec_transfer_of_code_saturation,
      ``bec_transfer_above_root] do
    let extra := (← collectAxioms decl).filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
