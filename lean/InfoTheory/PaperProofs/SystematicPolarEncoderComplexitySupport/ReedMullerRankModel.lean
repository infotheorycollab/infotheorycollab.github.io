import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerParityRank
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedSubcode

/-! The parity rank formula in terms of the actual lower-order Reed--Muller generator. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Selected monomial columns of the lower Reed--Muller transform. -/
noncomputable def lowerPolarGenerator {m : ℕ} (p : Word m → Prop) :
    Matrix (Word m) {w // p w} (ZMod 2) := (zeta m).submatrix id Subtype.val

/-- Complementing rows and columns identifies the selected lower-generator
column space with its upper-generator counterpart. -/
theorem lowerPolarGenerator_finrank {m : ℕ} (p : Word m → Prop) [DecidablePred p] :
    Module.finrank (ZMod 2) (LinearMap.range (lowerPolarGenerator p).mulVecLin) =
      Fintype.card {w // p w} := by
  classical
  let q : Word m → Prop := fun w => p (wordComplement w)
  let e : {w // q w} ≃ {w // p w} :=
    (wordComplementEquiv m).subtypeEquiv (fun _ => Iff.rfl)
  have hG : (lowerPolarGenerator p).submatrix (wordComplementEquiv m) e = polarGenerator q := by
    ext x y
    change zeta m (wordComplement x) (wordComplement y.val) = upper m x y.val
    simp only [zeta_entry, upper_entry, wordComplement_order]
  have hrank := Matrix.rank_submatrix (lowerPolarGenerator p) (wordComplementEquiv m) e
  rw [hG] at hrank
  change Module.finrank (ZMod 2) (LinearMap.range (polarGenerator q).mulVecLin) =
    Module.finrank (ZMod 2) (LinearMap.range (lowerPolarGenerator p).mulVecLin) at hrank
  rw [polarGenerator_finrank] at hrank
  exact hrank.symm.trans (Fintype.card_congr e)

/-- Use the predicate `weight + 1 ≤ r` for the degree-`r - 1` code, so
the order-minus-one code is the zero code. -/
noncomputable def reedMullerOrderBelow (m r : ℕ) : Submodule (ZMod 2) (Word m → ZMod 2) :=
  LinearMap.range (lowerPolarGenerator (fun w => wordWeight w + 1 ≤ r)).mulVecLin

/-- The rank of the complemented parity matrix plus the identity equals
the dimension of the actual lower-order Reed--Muller code. -/
theorem complementedParity_rank_add_one_dimension (r : ℕ) :
    ((complementedParity r) + 1).rank = Module.finrank (ZMod 2) (reedMullerOrderBelow (2 * r) r) := by
  rw [complementedParity_rank_add_one_eq_oneHead, reedMullerOrderBelow, lowerPolarGenerator_finrank]


/-- The disjointness transform is obtained by complementing the zeta transform's rows. -/
noncomputable def reedMullerDisjointTransform (m : ℕ) : Matrix (Word m) (Word m) (ZMod 2) :=
  (zeta m).submatrix (wordComplementEquiv m) id

/-- The disjointness transform is the Kronecker product of the printed
two-coordinate kernel, expressed by its tensor-product entries. -/
theorem reedMullerDisjointTransform_entry_prod {m : ℕ} (u v : Word m) :
    reedMullerDisjointTransform m u v =
      ∏ i, (if v i ≤ !u i then (1 : ZMod 2) else 0) := by
  change zeta m (wordComplement u) v = _
  exact zeta_entry_prod (wordComplement u) v

/-- The bit-complemented systematic parity map is the product of the two
displayed principal blocks. -/
theorem complementedParity_eq_disjoint_mul_zeta (r : ℕ) :
    let p : Word (2 * r + 1) → Prop := fun w => wordWeight w ≤ r
    complementedParity r = (reedMullerDisjointTransform (2 * r + 1)).toBlock p p *
      (zeta (2 * r + 1)).toBlock p p := by
  classical
  let p : Word (2 * r + 1) → Prop := fun w => wordWeight w ≤ r
  let Z := zeta (2 * r + 1)
  have hzero := zeta_zero_outside (p := p) (fun x y hxy hx => (wordWeight_mono hxy).trans hx)
  have hP := (parityMap_eq_products Z p (zeta_involutive _) hzero).1
  ext u v
  unfold complementedParity
  change parityMap Z p _ v = _
  rw [hP]
  rfl


/-- The permutation matrix of bitwise complement. -/
noncomputable def wordComplementMatrix (m : ℕ) : Matrix (Word m) (Word m) (ZMod 2) := by
  classical
  exact fun u v => if v = wordComplement u then 1 else 0

theorem reedMullerDisjointTransform_eq_complement_mul (m : ℕ) :
    reedMullerDisjointTransform m = wordComplementMatrix m * zeta m := by
  classical
  ext u v
  simp [reedMullerDisjointTransform, wordComplementMatrix, Matrix.mul_apply, ite_mul, wordComplementEquiv]

/-- Restricting the complement permutation to the two complementary
coordinate sets gives exactly the row permutation in the printed parity map. -/
theorem complementedParity_eq_complement_mul_parity (r : ℕ) :
    let p : Word (2 * r + 1) → Prop := fun w => wordWeight w ≤ r
    complementedParity r = (wordComplementMatrix (2 * r + 1)).toBlock p (fun w => ¬p w) *
      parityMap (zeta (2 * r + 1)) p := by
  classical
  let p : Word (2 * r + 1) → Prop := fun w => wordWeight w ≤ r
  let P := parityMap (zeta (2 * r + 1)) p
  ext u v
  rw [Matrix.mul_apply]
  change P (complementaryRow u) v =
    ∑ w : {w // ¬p w}, (if w.val = wordComplement u.val then (1 : ZMod 2) else 0) * P w v
  rw [Finset.sum_eq_single (complementaryRow u)]
  · simp [complementaryRow]
  · intro w _ hw
    have hval : w.val ≠ wordComplement u.val := fun h => hw (Subtype.ext h)
    simp [hval]
  · simp


end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
