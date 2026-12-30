import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BinaryCircuitFieldExtension
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BinaryMatrixCircuitComposition
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSeparationField
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarPurityFractions
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedSubcode

/-! Exact reduction from the non-systematic polar encoder to the dense batch. -/

open Matrix
open scoped BigOperators Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Irreducible spectralQuadratic) := ⟨spectralQuadratic_irreducible⟩

private def separationColumns {s t : ℕ} (p : Word (s + t) → Prop) :
    {w : Word s // goodPrefix (t := t) p w} × Word t ↪ {v : Word (s + t) // p v} where
  toFun x := ⟨joinWords s t (x.1.val, x.2), x.1.property x.2⟩
  inj' := by
    intro x y h
    have he := (joinWords s t).injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun p : Word s × Word t => p.2) he)

private theorem polarSeparationMask_batchWiring {J : Type*} [Fintype J] [DecidableEq J] (t : ℕ) :
    HasFieldLinearCircuit (fun x =>
      ((1 : Matrix J J SpectralFieldFour) ⊗ₖ binaryWordPower polarSeparationMask t) *ᵥ x) 0 := by
  classical
  let r (j : J × Word t) : J × Word t := (j.1, fun k => !(j.2 k))
  let a (j : J × Word t) : SpectralFieldFour := ∏ k, if j.2 k then spectralRoot else 1
  convert fieldLinearCircuit_wiring a r using 1
  funext x j
  rcases j with ⟨j, w⟩
  have hMask (v : Word t) : binaryWordPower polarSeparationMask t w v =
      if v = (fun k => !(w k)) then ∏ k, if w k then spectralRoot else 1 else 0 :=
    binaryWordPower_flip_mask (fun b => if b then spectralRoot else 1) t w v
  let w' : Word t := fun k => !(w k)
  let a' : SpectralFieldFour := ∏ k, if w k then spectralRoot else 1
  have hInner (j' : J) :
      (∑ v : Word t, (if j = j' then (1 : SpectralFieldFour) else 0) *
        (if v = w' then a' else 0) * x (j', v)) = if j' = j then a' * x (j, w') else 0 := by
    by_cases h : j' = j
    · subst j'
      simp only [one_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp [h, Ne.symm h]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  simp_rw [show ∀ v, binaryWordPower polarSeparationMask t w v = if v = w' then a' else 0 from hMask]
  rw [show (∑ j' : J, ∑ v : Word t, (if j = j' then (1 : SpectralFieldFour) else 0) *
    (if v = w' then a' else 0) * x (j', v)) = ∑ j' : J, if j' = j then a' * x (j, w') else 0 from
    Finset.sum_congr rfl (fun j' _ => hInner j')]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, r, a, w', a']

/-- The dense extension-field batch is realized by two actual XOR circuits
    for the selected non-systematic submatrix and only free intervening wiring. -/
theorem polarNonSystematic_denseBatch_circuit {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred (goodPrefix (s := s) (t := t) p)]
    (upward : ∀ x y : Word (s + t), x ≤ y → p x → p y) :
    let J := {w : Word s // goodPrefix (t := t) p w}
    let k := xorGateComplexity (fun x => polarGenerator p *ᵥ x)
    ∃ n ≤ 2 * k, HasFieldLinearCircuit (fun x =>
      ((1 : Matrix J J SpectralFieldFour) ⊗ₖ binaryWordPower polarSeparationDense t) *ᵥ x) n := by
  classical
  dsimp only
  let J := {w : Word s // goodPrefix (t := t) p w}
  let j (w : J × Word t) := joinWords s t (w.1.val, w.2)
  let c := separationColumns p
  let T := (polarGenerator p).submatrix j c
  let A := (upper s).toBlock (goodPrefix (t := t) p) (goodPrefix (t := t) p)
  have hA : A * A = 1 := selectedBlock_involutive _ _ (upper_involutive s)
    (upper_zero_outside (goodPrefix_upward upward))
  have hLift : A.map polarFieldLift * A.map polarFieldLift = 1 := by
    rw [← Matrix.map_mul, hA, Matrix.map_one _ polarFieldLift.map_zero polarFieldLift.map_one]
  have hT : T = A ⊗ₖ upper t := by
    ext x y
    change (upper (s + t)).submatrix (joinWords s t) (joinWords s t) (x.1.val, x.2) (y.1.val, y.2) = _
    rw [upper_split]
    rfl
  let U := A.map polarFieldLift ⊗ₖ (upper t).map polarFieldLift
  have hTmap : T.map polarFieldLift = U := by
    rw [hT]
    ext x y
    change polarFieldLift (A x.1 y.1 * upper t x.2 y.2) = _
    exact polarFieldLift.map_mul _ _
  let Q := (1 : Matrix J J SpectralFieldFour) ⊗ₖ binaryWordPower polarSeparationMask t
  let n := xorGateComplexity (fun x => T *ᵥ x)
  obtain ⟨S, hS⟩ := binaryMatrix_optimalCircuit T
  have hU := S.hasFieldLinearCircuit_matrixMap T hS polarFieldLift
  rw [hTmap] at hU
  have hQ : HasFieldLinearCircuit (fun x => Q *ᵥ x) 0 := polarSeparationMask_batchWiring t
  have hTwo := (hU.comp hQ).comp hU
  have hEval : (fun x => U *ᵥ x) ∘ ((fun x => Q *ᵥ x) ∘ (fun x => U *ᵥ x)) =
      fun x => (U * Q * U) *ᵥ x := by
    funext x
    simp only [Function.comp_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hConj := polarSeparation_batch_conjugation _ hLift t
  change U * Q * U = _ at hConj
  rw [hEval, hConj] at hTwo
  have hBound : n ≤ xorGateComplexity (fun x => polarGenerator p *ᵥ x) :=
    binaryMatrix_xorGateComplexity_submatrix_le (polarGenerator p) j c
  refine ⟨n + 0 + n, by omega, hTwo⟩

/-- The cited batch bound implies the finite non-systematic lower bound,
    in terms of the actual number of pure Rate-1 prefixes. -/
theorem polarNonSystematic_denseBatch_lower {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred (goodPrefix (s := s) (t := t) p)] (c : ℝ)
    (upward : ∀ x y : Word (s + t), x ≤ y → p x → p y)
    (hBatch : ∀ n : ℕ, HasFieldLinearCircuit (fun x =>
        ((1 : Matrix {w : Word s // goodPrefix (t := t) p w}
          {w : Word s // goodPrefix (t := t) p w} SpectralFieldFour) ⊗ₖ
          binaryWordPower polarSeparationDense t) *ᵥ x) n →
      c * (Nat.card {w : Word s // goodPrefix (t := t) p w} : ℝ) * 2 ^ t * Real.sqrt t ≤ n) :
    (c / 2) * purePrefixFraction (s := s) (t := t) p * 2 ^ (s + t) * Real.sqrt t ≤
      (xorGateComplexity (fun x => polarGenerator p *ᵥ x) : ℝ) := by
  obtain ⟨n, hn, hCircuit⟩ := polarNonSystematic_denseBatch_circuit p upward
  have hBound := hBatch n hCircuit
  have hnR : (n : ℝ) ≤ 2 * (xorGateComplexity (fun x => polarGenerator p *ᵥ x) : ℝ) := by
    exact_mod_cast hn
  have hCount := hBound.trans hnR
  rw [purePrefixFraction, pow_add]
  have hPow : (2 : ℝ) ^ s ≠ 0 := by positivity
  have hScale : c / 2 * ((Nat.card {w : Word s // goodPrefix (t := t) p w} : ℝ) / 2 ^ s) *
      (2 ^ s * 2 ^ t) * Real.sqrt t =
      (c * (Nat.card {w : Word s // goodPrefix (t := t) p w} : ℝ) * 2 ^ t * Real.sqrt t) / 2 := by
    field_simp [hPow]
  rw [hScale, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith only [hCount]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
