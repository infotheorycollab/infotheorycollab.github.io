import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPrefixSetup

/-! # Polynomial budgets for the shared Bernstein matrix prefix -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix

open BernsteinTiming (Poly)
open BernsteinMeshRegisters

private noncomputable def heightLift (steps : ℕ) (H : Poly) : Poly :=
  MvPolynomial.C (2 ^ steps) * (H + 1)

private theorem heightLift_eval (inputs : Fin 2 → ℕ) (steps : ℕ) (H : Poly) :
    MvPolynomial.eval inputs (heightLift steps H) = listHeight steps (MvPolynomial.eval inputs H) := by
  simp [heightLift, listHeight]

private noncomputable def literalInputHeight (k l : ℕ) (B : Poly) : Poly :=
  B + MvPolynomial.C (literalHeight k l)

private noncomputable def constantsHeightPolynomial (k l : ℕ) (B S : Poly) : Poly :=
  heightLift 5 (loadedMeshHeightPolynomial (literalInputHeight k l B) S)

private theorem constantsHeightPolynomial_eval (inputs : Fin 2 → ℕ) (k l : ℕ) (B S : Poly) :
    MvPolynomial.eval inputs (constantsHeightPolynomial k l B S) =
      beforeDimensionsHeight k l (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) := by
  simp [constantsHeightPolynomial, beforeDimensionsHeight, LoadedBernsteinMesh.stageHeight, literalInputHeight,
    heightLift_eval, loadedMeshHeightPolynomial_eval]

noncomputable def heightPolynomial (k l : ℕ) (B S : Poly) : Poly :=
  heightLift (BernsteinLPDimensions.code k l).length (constantsHeightPolynomial k l B S)

theorem heightPolynomial_eval (inputs : Fin 2 → ℕ) (k l : ℕ) (B S : Poly) :
    MvPolynomial.eval inputs (heightPolynomial k l B S) =
      height k l (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) := by
  simp [heightPolynomial, height, heightLift_eval, constantsHeightPolynomial_eval]

private theorem literalCount (solver : KhachiyanBinarySolver) (k l B S : ℕ) :
    LoadedBernsteinMesh.budget solver k l B S =
      LoadedBernsteinLiterals.budget 25 B + meshStepBound solver (B + literalHeight k l) S := rfl

private noncomputable def literalTimePolynomial (B : Poly) : Poly :=
  27 * (4 * B + 8) + 1 + 26

private theorem literalTimePolynomial_eval (inputs : Fin 2 → ℕ) (B : Poly) :
    MvPolynomial.eval inputs (literalTimePolynomial B) =
      LoadedBernsteinLiterals.budget 25 (MvPolynomial.eval inputs B) := by
  simp [literalTimePolynomial, LoadedBernsteinLiterals.budget]

/-- The exact certified header budget is polynomial in the input width and in
the common numeric cap on the three meshes at fixed alphabets. -/
noncomputable def streamTimePolynomial (solver : KhachiyanBinarySolver) (k l : ℕ) (B S : Poly) : Poly :=
  let steps := (BernsteinLPDimensions.code k l).length
  let hBefore := constantsHeightPolynomial k l B S
  let hAfter := heightPolynomial k l B S
  (literalTimePolynomial B + loadedMeshTimePolynomial solver (literalInputHeight k l B) S) +
    ((5 * BernsteinTiming.step solver hBefore + 1) + (MvPolynomial.C steps * BernsteinTiming.step solver hAfter + 1)) +
    (16 * hAfter + 48)

theorem streamTimePolynomial_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (k l : ℕ) (B S : Poly) :
    MvPolynomial.eval inputs (streamTimePolynomial solver k l B S) =
      streamBudget solver k l (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) := by
  simp [streamTimePolynomial, streamBudget, budget, literalCount, literalTimePolynomial_eval,
    literalInputHeight, loadedMeshTimePolynomial_eval, constantsHeightPolynomial_eval, heightPolynomial_eval,
    BernsteinTiming.step_eval]

variable {R : Type} {k l : ℕ}

noncomputable def readyTimePolynomial (solver : KhachiyanBinarySolver) (L : Layout k l R) (source : R) (steps : ℕ)
    (B S H : Poly) : Poly :=
  streamTimePolynomial solver k l B S + setupTimePolynomial solver L.core source steps H

theorem readyTimePolynomial_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ) (L : Layout k l R)
    (source : R) (steps : ℕ) (B S H : Poly) :
    MvPolynomial.eval inputs (readyTimePolynomial solver L source steps B S H) =
      streamBudget solver k l (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) +
        setupTime solver L.core source steps (MvPolynomial.eval inputs H) := by
  simp [readyTimePolynomial, streamTimePolynomial_eval, setupTimePolynomial_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix
