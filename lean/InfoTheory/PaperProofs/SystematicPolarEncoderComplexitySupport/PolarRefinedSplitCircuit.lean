import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BinaryMatrixCircuitBlocks
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MixedDepthCost
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarAffineComplexity

/-! The actual circuit composition behind the conditional refined upper bound. -/

open Matrix
open scoped BigOperators Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem maskedUpper_xorGateComplexity_le {t : ℕ} (p : Word t → Prop) [DecidablePred p] :
    xorGateComplexity (fun x => maskedUpper p *ᵥ x) ≤ (PrunedCircuit.compile t p).gates := by
  rw [show (fun x => maskedUpper p *ᵥ x) = (PrunedCircuit.compile t p).eval by
    funext x
    exact (PrunedCircuit.eval_compile t p x).symm]
  exact xorGateComplexity_pruned_eval_le (PrunedCircuit.compile t p) (fun w x => x w)
    (fun w => Set.mem_insert_of_mem _ ⟨w, rfl⟩) id

private theorem maskedUpper_suffix_sum_le {s t : ℕ} (p : Word (s + t) → Prop) [DecidablePred p] :
    (∑ w : Word s, xorGateComplexity (fun x => maskedUpper (suffixSlice p w) *ᵥ x)) ≤
      mixedCount p s * (t * 2 ^ t) := by
  classical
  let S := Finset.univ.filter (MixedPrefix p (Nat.le_add_right s t))
  calc
    _ ≤ ∑ w : Word s, if MixedPrefix p (Nat.le_add_right s t) w then t * 2 ^ t else 0 := by
      apply Finset.sum_le_sum
      intro w _
      apply (maskedUpper_xorGateComplexity_le (suffixSlice p w)).trans
      by_cases hw : MixedPrefix p (Nat.le_add_right s t) w
      · rw [ite_eq_left hw]
        simpa using PrunedCircuit.gates_compile_le_at_depth (suffixSlice p w) t le_rfl
      · rw [ite_eq_right hw]
        by_cases hp : ∀ v, suffixSlice p w v
        · simpa [mixedCount_all _ hp] using
            PrunedCircuit.gates_compile_le_at_depth (suffixSlice p w) 0 (Nat.zero_le t)
        · have hn (v : Word t) : ¬suffixSlice p w v := by
            intro hv
            obtain ⟨a, ha⟩ := not_forall.mp hp
            exact hw ((mixedPrefix_suffix w p).mpr ⟨⟨v, hv⟩, ⟨a, ha⟩⟩)
          simpa [mixedCount_none _ hn] using
            PrunedCircuit.gates_compile_le_at_depth (suffixSlice p w) 0 (Nat.zero_le t)
    _ = ∑ _w ∈ S, t * 2 ^ t := (Finset.sum_filter ..).symm
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      rw [← mixedCount_card p (Nat.le_add_right s t)]
      norm_num

/-- Two batches of the actual prefix transform and one copy of the pruned
    suffix circuit in each mixed fiber realize the canonical parity map. -/
theorem polarCanonical_refined_split_bound {s t : ℕ} (p : Word (s + t) → Prop) [DecidablePred p]
    (upward : ∀ x y : Word (s + t), x ≤ y → p x → p y) :
    xorGateComplexity (parityCoordinateMap (LinearMap.range (polarGenerator p).mulVecLin) p
      (polarCanonical_information_bijective p upward)) ≤
      2 * 2 ^ t * xorGateComplexity (fun x => upper s *ᵥ x) + mixedCount p s * (t * 2 ^ t) := by
  classical
  let P := canonicalProjection (upper (s + t)) p
  let X := upper s ⊗ₖ (1 : Matrix (Word t) (Word t) (ZMod 2))
  let D := prefixDiagonal (fun w => maskedUpper (suffixSlice p w))
  have hSplit : P.submatrix (joinWords s t) (joinWords s t) = X * D * X :=
    canonicalProjection_prefix_split p upward
  let b : {w // p w} ↪ Word (s + t) := ⟨Subtype.val, Subtype.val_injective⟩
  have hBlock : P.submatrix (fun j : {w // ¬p w} => j.val) b = parityMap (upper (s + t)) p := by
    ext i k
    simp [P, b, canonicalProjection, systematicGenerator, parityMap, Matrix.toBlock, k.property,
      Matrix.mul_apply, Matrix.submatrix_apply]
  have hParity : parityCoordinateMap (LinearMap.range (polarGenerator p).mulVecLin) p
      (polarCanonical_information_bijective p upward) =
      (fun x => P.submatrix (fun j : {w // ¬p w} => j.val) b *ᵥ x) := by
    funext x j
    unfold parityCoordinateMap
    rw [polarCanonical_projection_eq p upward]
    rw [hBlock, ← canonicalProjection_parity_output]
    apply congrArg (fun y => (canonicalProjection (upper (s + t)) p *ᵥ y) j.val)
    funext i
    by_cases hi : p i <;> simp [extendInformation, hi]
  rw [hParity]
  apply (binaryMatrix_xorGateComplexity_submatrix_le P (fun j : {w // ¬p w} => j.val) b).trans
  rw [← binaryMatrix_xorGateComplexity_reindex P (joinWords s t) (joinWords s t), hSplit]
  have hInner := (binaryMatrix_xorGateComplexity_prefixDiagonal (fun w => maskedUpper (suffixSlice p w))).trans
    (maskedUpper_suffix_sum_le p)
  have hOuter : xorGateComplexity (fun x => X *ᵥ x) ≤
      2 ^ t * xorGateComplexity (fun x => upper s *ᵥ x) := by
    simpa [X] using binaryMatrix_xorGateComplexity_tensorIdentity (B := Word t) (upper s)
  have hFirst := binaryMatrix_xorGateComplexity_mul_le D X
  have hLast := binaryMatrix_xorGateComplexity_mul_le X (X * D)
  change xorGateComplexity (fun x => D *ᵥ x) ≤ _ at hInner
  rw [show 2 * 2 ^ t * xorGateComplexity (fun x => upper s *ᵥ x) =
      2 * (2 ^ t * xorGateComplexity (fun x => upper s *ᵥ x)) by ring]
  omega

/-- Take a chosen cut in the actual word tree, with the complementary
    suffix depth computed by natural subtraction. -/
theorem polarCanonical_refined_bound_at_depth {m : ℕ} (s : ℕ) (hs : s ≤ m)
    (p : Word m → Prop) [DecidablePred p] (upward : ∀ x y : Word m, x ≤ y → p x → p y) :
    xorGateComplexity (parityCoordinateMap (LinearMap.range (polarGenerator p).mulVecLin) p
      (polarCanonical_information_bijective p upward)) ≤
      2 * 2 ^ (m - s) * xorGateComplexity (fun x => upper s *ᵥ x) +
        mixedCount p s * ((m - s) * 2 ^ (m - s)) := by
  let t := m - s
  have hBound {n : ℕ} (hn : s + t = n) (q : Word n → Prop) [DecidablePred q]
      (hUp : ∀ x y : Word n, x ≤ y → q x → q y) :
      xorGateComplexity (parityCoordinateMap (LinearMap.range (polarGenerator q).mulVecLin) q
        (polarCanonical_information_bijective q hUp)) ≤
        2 * 2 ^ t * xorGateComplexity (fun x => upper s *ᵥ x) + mixedCount q s * (t * 2 ^ t) := by
    subst n
    exact polarCanonical_refined_split_bound q hUp
  exact hBound (by dsimp [t]; omega) p upward

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
