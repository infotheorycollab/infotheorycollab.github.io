import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.VectorBound
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.GadgetAchieve
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.TwoSites
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

open scoped ENNReal

theorem nonlinear_separation (i : Fin K) (h : capacity (Exact (Free (N := N))) = 1)
    (hl : capacity (VectorRate (Feasible N)) < 1) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    let c := (capacity (VectorRate (Feasible N))).toReal
    capacity (VectorRate (JoinedLinear N i)) ≤ capacity (VectorRate (HubLinear N)) ∧
    capacity (VectorRate (HubLinear N)) ≤ ENNReal.ofReal (1-(1-c)/(K+1)) ∧
    ENNReal.ofReal (1-(1-c)/(K+1)) < 1 ∧
    RateOne (HubCode N) δ ∧ RateOne (JoinedCode N i) δ := by
  have ht := hl.trans (show (1:ℝ≥0∞) < ⊤ by simp)
  have hc := (ENNReal.toReal_lt_toReal ht.ne (by simp)).mpr hl
  rw [ENNReal.toReal_one] at hc
  exact ⟨joined_le_hub N i,hub_linear_bound ENNReal.toReal_nonneg
    (by rw [ENNReal.ofReal_toReal ht.ne]),strict_linear_bound hc K,gadget_one h i hd hu⟩

open Lean in
run_cmd do
  for n in #[``nonlinear_separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
