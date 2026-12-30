import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoBecTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoThresholdTransfer
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarbouxCodeSaturation
import Lean.Util.CollectAxioms

/-! The unconditional BISO and BEC transfer ranges in Theorem 5(2). -/

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

/-- The actual Christoffel–Darboux saturation provides the BISO anchor
on the coefficient range certified by check C1. -/
theorem biso_unconditional_transfer {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (alsan : AlsanExtremalityInput W) (hz : 2 / 3 ≤ W.zCoeff)
    (hC1 : R1 (2 / 3) ≤ (1 - kappaBSC (2 / 3)) * aParam (2 / 3)) :
    ∀ R, R1 W.zCoeff ≤ R → R ≤ W.tW →
      E_minus W R = aParam W.zCoeff - R ∧ E_plus W R = aParam W.zCoeff - R :=
  biso_transfer_above_two_thirds W alsan hz hC1
    (fun _ hR hLt => F_christoffelDarboux_saturation alsan.hz0 alsan.hz1 hR hLt)

/-- The actual erasure channel attains the exact line from the MRRW anchor
through its critical rate on the printed closed lower coefficient range. -/
theorem bec_unconditional_transfer {z : ℝ} (hz : 9 / 20 ≤ z) (hz₁ : z < 1) :
    let W := paperBEC z (by linarith) hz₁.le
    ∀ R, R1 z ≤ R → R ≤ (1 - z) / (1 + z) →
      E_minus W R = aParam z - R ∧ E_plus W R = aParam z - R := by
  have hz₀ : 0 < z := (by norm_num : (0 : ℝ) < 9 / 20).trans_le hz
  exact (bec_transfer_of_code_saturation hz hz₁
    (fun hR hLt => F_christoffelDarboux_saturation hz₀ hz₁ hR hLt)).2.2.1

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``biso_unconditional_transfer, ``bec_unconditional_transfer] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
