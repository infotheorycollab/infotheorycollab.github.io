import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerPruningAsymptotics
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerPrunedExecution
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerRankModel

/-! The constant-rate pruning law for the actual Reed–Muller code and circuit. -/

open Filter Matrix
open scoped Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The code spanned by the columns for retained monomial coordinates. -/
noncomputable def lowerReedMullerCode (m r : ℕ) :
    Submodule (ZMod 2) (Word m → ZMod 2) :=
  LinearMap.range (lowerPolarGenerator (fun w => wordWeight w ≤ r)).mulVecLin

/-- Part (b) of Theorem 6 for the actual encoder, with rate defined as
normalized code dimension and the gates counted by its explicit butterfly. -/
theorem reedMullerPruning_actualCode (r : ℕ → ℕ) {R : ℝ}
    (hR : R ∈ Set.Ioo 0 1) (hr : ∀ m, r m ≤ m)
    (hRate : Tendsto (fun m => (Module.finrank (ZMod 2) (lowerReedMullerCode m (r m)) : ℝ) / 2 ^ m)
      atTop (𝓝 R)) :
    (by
      classical
      exact
        (∃ c : ℝ, Tendsto (fun m => ((r m : ℝ) - (m : ℝ) / 2) / Real.sqrt m) atTop (𝓝 c)) ∧
        (∃ a b : ℝ, 0 < a ∧ ∀ᶠ m : ℕ in atTop,
          a * Real.sqrt m ≤ reedMullerPruningDeficit m (r m) ∧
          reedMullerPruningDeficit m (r m) ≤ b * Real.sqrt m) ∧
        (Tendsto (fun m =>
          ((PrunedCircuit.compile m (reedMullerPruningPredicate (r m : ℤ))).gates : ℝ) /
            ((m : ℝ) * 2 ^ m)) atTop (𝓝 1)) ∧
        ∀ m, let p : Word m → Prop := reedMullerPruningPredicate (r m : ℤ)
          ∃ c : PrunedCircuit m, c.gates = (PrunedCircuit.compile m p).gates ∧
            ∀ x : Word m → ZMod 2, c.eval (x ∘ wordComplement) ∘ wordComplement =
              canonicalProjection (zeta m) p *ᵥ x) := by
  classical
  have hDimension (m : ℕ) :
      Module.finrank (ZMod 2) (lowerReedMullerCode m (r m)) =
        Fintype.card {w : Word m // wordWeight w ≤ r m} := by
    unfold lowerReedMullerCode
    exact lowerPolarGenerator_finrank (fun w : Word m => wordWeight w ≤ r m)
  have hWords : Tendsto (fun m => (Fintype.card {w : Word m // wordWeight w ≤ r m} : ℝ) / 2 ^ m)
      atTop (𝓝 R) :=
    hRate.congr fun m => congrArg (fun d : ℕ => (d : ℝ) / 2 ^ m) (hDimension m)
  obtain ⟨hQuantile, hDeficit, hLeading⟩ := reedMullerPruning_constantRate r hR hr hWords
  exact ⟨hQuantile, hDeficit, hLeading, fun m => reedMullerPruned_execution m (r m)⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
