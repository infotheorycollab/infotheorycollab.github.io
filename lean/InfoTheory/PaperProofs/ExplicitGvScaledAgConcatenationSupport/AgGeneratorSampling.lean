import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.DualMultiplierFailure

/-! Sampling from the actual rows of a supplied outer generator matrix. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Use exactly `k * K` input bits and one matrix-vector multiplication. -/
def agSampleFromGenerator {F : Type*} [Field F] {k n K : ℕ}
    (iso : F ≃+ (Fin k → ZMod 2)) (generator : Matrix (Fin K) (Fin n) F)
    (bits : Fin K × Fin k → ZMod 2) : Fin n → F :=
  Matrix.vecMul (fun j => iso.symm (fun b => bits (j, b))) generator

/-- The finite seed map for any given basis has the same uniform law, and its
coordinates are computed by the row-matrix product. -/
theorem agSampleFromGenerator_spec {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n K g t : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (C : AbstractAGCode F n K g)
    (basis : Module.Basis (Fin K) F C.code) (ht : t ≤ K - g) :
    ∃ e : ((Fin K × Fin k) → ZMod 2) ≃ C.code,
      ∀ bits,
        (e bits).val = agSampleFromGenerator iso (fun j i => (basis j).val i) bits ∧
        (agCode_tWiseIndep C ht).pmf (e bits).val = ((2 : ℝ) ^ (k * K))⁻¹ := by
  classical
  let e : ((Fin K × Fin k) → ZMod 2) ≃ C.code :=
    (Equiv.curry (Fin K) (Fin k) (ZMod 2)).trans
      ((Equiv.piCongrRight (fun _ : Fin K => iso.toEquiv.symm)).trans basis.equivFun.toEquiv.symm)
  refine ⟨e, fun bits => ⟨?_, ?_⟩⟩
  · let coeff := fun j : Fin K => iso.symm (fun b => bits (j, b))
    change (basis.equivFun.symm coeff).val = _
    rw [basis.equivFun_symm_apply]
    funext i
    simp [agSampleFromGenerator, Matrix.vecMul, dotProduct, coeff]
  · have hQ : Fintype.card F = 2 ^ k := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    change (if (e bits).val ∈ C.code then ((Fintype.card F : ℝ) ^ K)⁻¹ else 0) = _
    rw [if_pos (e bits).property, hQ, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``agSampleFromGenerator_spec
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for agSampleFromGenerator_spec: {axioms}"
