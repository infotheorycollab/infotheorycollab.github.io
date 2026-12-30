import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrimalDualParity
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorTransposition

/-! The exact hardware identity for a binary code and its orthogonal dual. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Coordinate blocks are ordered as information and parity for the primal.
The hypotheses express that the dual code is the orthogonal graph, and that
neither code contains any word supported on one coordinate. -/
theorem primalDual_exact_hardware_identity {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (P : Matrix O I (ZMod 2)) (Pdual : Matrix I O (ZMod 2))
    (hDual : ∀ (u : I → ZMod 2) (v : O → ZMod 2),
      (∀ x : I → ZMod 2, u ⬝ᵥ x + v ⬝ᵥ (P *ᵥ x) = 0) ↔ u = Pdual *ᵥ v)
    (hPrimalNoSingle : (∀ i : I, (0 : O → ZMod 2) ≠ P *ᵥ Pi.single i 1) ∧
      (∀ j : O, Pi.single j (1 : ZMod 2) ≠ P *ᵥ (0 : I → ZMod 2)))
    (hDualNoSingle : (∀ j : O, ¬∀ x : I → ZMod 2, (0 : I → ZMod 2) ⬝ᵥ x +
        (Pi.single j (1 : ZMod 2)) ⬝ᵥ (P *ᵥ x) = 0) ∧
      (∀ i : I, ¬∀ x : I → ZMod 2, (Pi.single i (1 : ZMod 2)) ⬝ᵥ x +
        (0 : O → ZMod 2) ⬝ᵥ (P *ᵥ x) = 0)) :
    Pdual = Pᵀ ∧
      (xorGateComplexity (fun y => Pdual *ᵥ y) : ℤ) =
        (xorGateComplexity (fun x => P *ᵥ x) : ℤ) + Fintype.card O - Fintype.card I := by
  have hMv (v : O → ZMod 2) : Pdual *ᵥ v = Pᵀ *ᵥ v :=
    (systematicDual_parity_transpose P _ v).mp ((hDual _ v).mpr rfl)
  have hP : Pdual = Pᵀ := by
    ext i j
    have h := congrFun (hMv (Pi.single j 1)) i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h
  refine ⟨hP, ?_⟩
  rw [hP]
  exact xorGateComplexity_transpose_eq P
    ((systematicCode_no_single_iff_no_zero_columns P).mp hPrimalNoSingle)
    ((systematicDual_no_single_iff_no_zero_rows P).mp hDualNoSingle)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
