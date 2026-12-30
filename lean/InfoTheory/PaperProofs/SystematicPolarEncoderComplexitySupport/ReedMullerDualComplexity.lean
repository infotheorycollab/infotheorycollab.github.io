import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerDualParity
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorTransposition
import Mathlib.Logic.Equiv.Sum

/-! The exact primal–dual gate count for complementary Reed–Muller orders. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private def supportBits {m : ℕ} (w : Word m) : Finset (Fin m) := Finset.univ.filter (fun j => w j)

private theorem supportBits_card {m : ℕ} (w : Word m) : (supportBits w).card = wordWeight w := by
  rw [supportBits, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

private theorem supportBits_subset_iff {m : ℕ} (v w : Word m) :
    supportBits v ⊆ supportBits w ↔ v ≤ w := by
  simp only [Finset.subset_iff, supportBits, Finset.mem_filter, Finset.mem_univ, true_and, Pi.le_def]
  constructor
  · intro h i
    exact Bool.le_iff_imp.mpr (fun hi => h hi)
  · intro h i hi
    exact Bool.le_iff_imp.mp (h i) hi

/-- Every omitted monomial row has a unit parity entry at a retained
submonomial of the largest permitted degree. -/
theorem reedMuller_parity_row_has_one {m r : ℕ} (x : {w : Word m // ¬wordWeight w ≤ r}) :
    ∃ y : {w : Word m // wordWeight w ≤ r},
      parityMap (zeta m) (fun w => wordWeight w ≤ r) x y = 1 := by
  classical
  have hx : r ≤ (supportBits x.val).card := by rw [supportBits_card]; exact (Nat.lt_of_not_ge x.property).le
  obtain ⟨A,hA,hCard⟩ := Finset.exists_subset_card_eq hx
  let y : Word m := fun i => decide (i ∈ A)
  have hY : supportBits y = A := by ext i; simp [supportBits, y]
  have hy : wordWeight y = r := by rw [← supportBits_card, hY, hCard]
  have hyx : y ≤ x.val := (supportBits_subset_iff y x.val).mp (hY.symm ▸ hA)
  refine ⟨⟨y,hy.le⟩, ?_⟩
  rw [reedMullerParity_sum]
  have hunique (w : Word m) :
      wordWeight w ≤ r ∧ y ≤ w ∧ w ≤ x.val ↔ w = y := by
    constructor
    · rintro ⟨hlo, hyw, _⟩
      have hsub := (supportBits_subset_iff y w).mpr hyw
      have heq : supportBits y = supportBits w := Finset.eq_of_subset_of_card_le hsub (by
        rw [supportBits_card, supportBits_card, hy]
        exact hlo)
      have hReverse : supportBits w ⊆ supportBits y := by simp [heq]
      exact le_antisymm ((supportBits_subset_iff w y).mp hReverse) hyw
    · rintro rfl
      exact ⟨hy.le, le_rfl, hyx⟩
  simp only [hunique, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The exact complexity identity for the two systematic Reed–Muller encoders. -/
theorem reedMuller_dual_xorGateComplexity_eq {m r : ℕ} (hr : r < m) :
    let p : Word m → Prop := fun w => wordWeight w ≤ r
    let q : Word m → Prop := fun w => wordWeight w ≤ m - 1 - r
    let P := parityMap (zeta m) p
    let Q := parityMap (zeta m) q
    (xorGateComplexity (fun y => Q *ᵥ y) : ℤ) =
      (xorGateComplexity (fun x => P *ᵥ x) : ℤ) + (2 : ℤ)^m - 2 * Fintype.card {w // p w} := by
  classical
  dsimp only
  let p : Word m → Prop := fun w => wordWeight w ≤ r
  let q : Word m → Prop := fun w => wordWeight w ≤ m - 1 - r
  let P := parityMap (zeta m) p
  let Q := parityMap (zeta m) q
  let e := reedMuller_dual_info_equiv hr
  let f := reedMuller_dual_parity_equiv hr
  have hMatrix : Q.submatrix f e = Pᵀ := by
    ext y x
    exact reedMuller_dual_parity_entry hr x y
  have hRows (x : {w // ¬p w}) : ∃ y : {w // p w}, P x y ≠ 0 := by
    obtain ⟨y,hy⟩ := reedMuller_parity_row_has_one x
    exact ⟨y, by rw [show P x y = 1 from hy]; exact one_ne_zero⟩
  have hCols (y : {w // p w}) : ∃ x : {w // ¬p w}, P x y ≠ 0 := by
    obtain ⟨z,hz⟩ := reedMuller_parity_row_has_one (f y)
    refine ⟨e.symm z, ?_⟩
    have he := reedMuller_dual_parity_entry hr (e.symm z) y
    change Q (f y) (e (e.symm z)) = P (e.symm z) y at he
    change Q (f y) z = 1 at hz
    rw [Equiv.apply_symm_apply, hz] at he
    rw [← he]
    exact one_ne_zero
  have hCir := xorGateComplexity_transpose_eq P hCols hRows
  have hRe := xorGateComplexity_reindex (fun y => Q *ᵥ y) e f
  have he : (fun y j => (Q *ᵥ (y ∘ e.symm)) (f j)) = fun y => Pᵀ *ᵥ y := by
    funext y
    rw [← hMatrix, Matrix.submatrix_mulVec_equiv]
    rfl
  rw [he] at hRe
  have hSizes := Fintype.card_congr (Equiv.sumCompl p)
  simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hSizes
  have hSizes' : (Fintype.card {w // p w} : ℤ) + Fintype.card {w // ¬p w} = (2 : ℤ) ^ m :=
    by exact_mod_cast hSizes
  change (xorGateComplexity (fun y => Q *ᵥ y) : ℤ) =
    (xorGateComplexity (fun x => P *ᵥ x) : ℤ) + (2 : ℤ)^m - 2 * Fintype.card {w // p w}
  rw [← hRe, hCir, ← hSizes']
  ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
