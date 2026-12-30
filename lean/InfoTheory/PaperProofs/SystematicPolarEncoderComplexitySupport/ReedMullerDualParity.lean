import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerParitySymmetry

/-! Primal and dual Reed–Muller parity maps in complementary coordinates. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem dualOrder_complement {m r : ℕ} (hr : r < m) (w : Word m) :
    wordWeight (wordComplement w) ≤ m - 1 - r ↔ ¬wordWeight w ≤ r := by
  have h := wordWeight_complement_add w
  omega

/-- Bitwise complement transports the omitted monomials to the retained dual monomials. -/
def reedMuller_dual_info_equiv {m r : ℕ} (hr : r < m) :
    {w : Word m // ¬wordWeight w ≤ r} ≃ {w : Word m // wordWeight w ≤ m - 1 - r} where
  toFun w := ⟨wordComplement w.val, (dualOrder_complement hr w.val).mpr w.property⟩
  invFun w := ⟨wordComplement w.val, (dualOrder_complement hr (wordComplement w.val)).mp
    (by simpa only [wordComplement_involutive] using w.property)⟩
  left_inv w := Subtype.ext (wordComplement_involutive w.val)
  right_inv w := Subtype.ext (wordComplement_involutive w.val)

/-- The retained monomials correspond to the omitted dual monomials. -/
def reedMuller_dual_parity_equiv {m r : ℕ} (hr : r < m) :
    {w : Word m // wordWeight w ≤ r} ≃ {w : Word m // ¬wordWeight w ≤ m - 1 - r} where
  toFun w := ⟨wordComplement w.val, fun h => (dualOrder_complement hr w.val).mp h w.property⟩
  invFun w := ⟨wordComplement w.val, by
    by_contra h
    apply w.property
    simpa only [wordComplement_involutive] using (dualOrder_complement hr (wordComplement w.val)).mpr h⟩
  left_inv w := Subtype.ext (wordComplement_involutive w.val)
  right_inv w := Subtype.ext (wordComplement_involutive w.val)

/-- Exact transpose of the two Reed–Muller parity maps after the printed row
and column relabelings. -/
theorem reedMuller_dual_parity_entry {m r : ℕ} (hr : r < m)
    (x : {w : Word m // ¬wordWeight w ≤ r}) (y : {w : Word m // wordWeight w ≤ r}) :
    parityMap (zeta m) (fun w => wordWeight w ≤ m - 1 - r)
        (reedMuller_dual_parity_equiv hr y) (reedMuller_dual_info_equiv hr x) =
      parityMap (zeta m) (fun w => wordWeight w ≤ r) x y := by
  classical
  let p (w : Word m) := wordWeight w ≤ r
  let H (w : Word m) : ZMod 2 := if ¬p w ∧ y.val ≤ w ∧ w ≤ x.val then 1 else 0
  let L (w : Word m) : ZMod 2 := if p w ∧ y.val ≤ w ∧ w ≤ x.val then 1 else 0
  have hPrimal : parityMap (zeta m) p x y = ∑ w, L w := reedMullerParity_sum x y
  have hDual : parityMap (zeta m) (fun w => wordWeight w ≤ m - 1 - r)
        (reedMuller_dual_parity_equiv hr y) (reedMuller_dual_info_equiv hr x) = ∑ w, H w := by
    rw [reedMullerParity_sum, ← (wordComplementEquiv m).sum_comp]
    apply Finset.sum_congr rfl
    intro w _
    change (if wordWeight (wordComplement w) ≤ m - 1 - r ∧
      wordComplement x.val ≤ wordComplement w ∧ wordComplement w ≤ wordComplement y.val
      then (1 : ZMod 2) else 0) = H w
    simp only [dualOrder_complement hr w, wordComplement_order, H, p, and_left_comm, and_comm, and_assoc]
  rw [hDual, hPrimal]
  apply CharTwo.add_eq_zero.mp
  rw [← Finset.sum_add_distrib]
  have hxy : x.val ≠ y.val := fun h => x.property (h.symm ▸ y.property)
  have hZero := congrFun (congrFun (zeta_involutive m) x.val) y.val
  rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right hxy] at hZero
  rw [← hZero]
  apply Finset.sum_congr rfl
  intro w _
  rw [zeta_entry, zeta_entry]
  by_cases hp : p w <;> by_cases h₁ : y.val ≤ w <;> by_cases h₂ : w ≤ x.val <;>
    simp [L, H, hp, h₁, h₂]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
