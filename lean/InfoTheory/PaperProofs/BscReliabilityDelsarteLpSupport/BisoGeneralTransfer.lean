import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.AsymptoticConverse
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoOptimalCodes
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.CodeKernelSpectrum
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.TiltedListAsymptotic
import Lean.Util.CollectAxioms

/-! # Exact subcritical transfer from a Bhattacharyya energy anchor -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set

private theorem energy_exponents_order {z R : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) (hR : 0 < R) :
    F_minus z R ≤ F_plus z R := by
  have hBounds := (eventually_gt_atTop (0 : ℕ)).mono fun _ hn =>
    normalized_SzStar_bounds hz₀ hz₁ hR hn
  exact liminf_le_limsup (isBoundedUnder_of_eventually_le (hBounds.mono fun _ h => h.2))
    (isBoundedUnder_of_eventually_ge (hBounds.mono fun _ h => h.1))

/-- The printed general BISO transfer, including all energy-minimizing encoder
sequences. The published critical-rate extremality is the sole cited input. -/
theorem biso_transfer_from_energy_anchor {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    (hW : W.IsBISO) (alsan : AlsanExtremalityInput W) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1)
    (hSat : ∀ R, s ≤ R → R < 1 →
      F_minus W.zCoeff R = aParam W.zCoeff - R ∧
      F_plus W.zCoeff R = aParam W.zCoeff - R)
    (hCond : s ≤ (1 - W.kappaW) * aParam W.zCoeff) :
    s < W.tW ∧
    (∀ R, 0 < R → R ≤ W.tW →
      E_minus W R = F_minus W.zCoeff R ∧ E_plus W R = F_plus W.zCoeff R) ∧
    (∀ R, s ≤ R → R ≤ W.tW →
      E_minus W R = aParam W.zCoeff - R ∧ E_plus W R = aParam W.zCoeff - R) ∧
    (∀ R, 0 < R → R ≤ W.tW → ∀ (C : ∀ n : ℕ, Codebook n (Mn n R)),
      (∀ n, Sz W.zCoeff (C n) = SzStar W.zCoeff n (Mn n R)) →
        liminf (fun n : ℕ => -(1 / (n : ℝ)) * log2 (Pe W (C n))) atTop = E_minus W R ∧
        limsup (fun n : ℕ => -(1 / (n : ℝ)) * log2 (Pe W (C n))) atTop = E_plus W R) := by
  have hz := alsan.hz0
  have hz₁ := alsan.hz1
  have htW := tilted_tW_lt_one W hW hz
  obtain ⟨hκ₀, hκ₁⟩ := kappaW_bounds W hz hz₁
  have hPair (R : ℝ) (hR : 0 < R) (hRt : R ≤ W.tW) :=
    sampled_pair_sum_asymptotic W hR (hRt.trans_lt htW) hz hz₁ hκ₀ hκ₁
  obtain ⟨hCrit, hEqual, hLine⟩ := biso_transfer_general alsan hs.1 hκ₀ hCond
    (fun _ hR _ => aParam_sub_rate_le_F_minus hz hz₁.le hR)
    (fun _ hR _ => energy_exponents_order hz hz₁.le hR)
    (fun R hsR hRt => (hSat R hsR (hRt.trans_lt htW)).2.le)
    (fun R hR hRt => (hPair R hR hRt).1)
    (fun R hR hRt => (hPair R hR hRt).2)
    (fun _ hR _ => reliability_exponents_order W hR hz hz₁)
    (fun hAnchor _ hsR hRt =>
      tilted_straight_line_from_printed W hW hz hz₁ hs.1 hsR hRt hAnchor)
  refine ⟨hCrit, hEqual, hLine, ?_⟩
  intro R hR hRt C hC
  exact energy_minimizers_attain_reliability W hR hz hz₁ C hC
    (hEqual R hR hRt).1 (hEqual R hR hRt).2

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let extra := (← collectAxioms ``biso_transfer_from_energy_anchor).filter
    fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "biso_transfer_from_energy_anchor depends on disallowed axioms: {extra}"
