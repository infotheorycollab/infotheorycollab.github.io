import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Roots

/-!
# Attainment in Theorem 1 and Corollary 1

The configuration `{(±a ± √2 u_j)/√3}` is a `[-1,-1/3] ∪ {1/3}`-code of size `4(n-1)` in `ℝ^n`;
together with Theorem 1 this gives `N(n; [-1,-1/3] ∪ {1/3}) = 4(n-1)` for `n ≥ 15`.
(For `7 ≤ n ≤ 14` the value `56` is attained by the projected `E₈` shell, a finite computation
certified by the exact-arithmetic script.)
-/

open scoped RealInnerProductSpace
open Finset Module

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rescaling a code satisfying (V-hyp) by `1/√3` gives a unit `[-1,-1/3] ∪ {1/3}`-code. -/
theorem unit_of_localCode [DecidableEq E] {V : Finset E} (hV : IsLocalCode V) :
    IsSphCode L13 (V.image (fun v => (Real.sqrt 3)⁻¹ • v)) ∧
      (V.image (fun v => (Real.sqrt 3)⁻¹ • v)).card = V.card := by
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, sqrt3_mul]; norm_num
  have hip : ∀ v w : E, ⟪(Real.sqrt 3)⁻¹ • v, (Real.sqrt 3)⁻¹ • w⟫ = ⟪v, w⟫ / 3 := by
    intro v w
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, h3]; ring
  refine ⟨⟨?_, ?_⟩,
    Finset.card_image_of_injective _ (smul_right_injective E (inv_ne_zero sqrt3_ne))⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    apply norm_eq_one_of_ip
    rw [hip, hV.1 v hv]; norm_num
  · intro u hu u' hu' hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu'
    have hvw : v ≠ w := fun h => hne (by rw [h])
    rw [hip]
    unfold L13
    rcases hV.2 v hv w hw hvw with ⟨h1, h2⟩ | h
    · left; constructor <;> linarith
    · right; rw [Set.mem_singleton_iff.1 h]; norm_num

/-- Axis data with `n - 1` axes exists in `ℝ^n` for `n ≥ 1`. -/
theorem exists_axis (n : ℕ) (hn : 1 ≤ n) :
    ∃ (a : EuclideanSpace ℝ (Fin n)) (Y : Finset (EuclideanSpace ℝ (Fin n))),
      IsAxisData a Y ∧ Y.card = n - 1 := by
  classical
  set e := EuclideanSpace.basisFun (Fin n) ℝ
  let i0 : Fin n := ⟨0, hn⟩
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨e i0, (Finset.univ.filter (· ≠ i0)).image (fun i => Real.sqrt 2 • e i),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ob_inner, if_pos rfl]
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    have hi' : i ≠ i0 := (Finset.mem_filter.1 hi).2
    constructor
    · rw [real_inner_smul_left, real_inner_smul_right, ob_inner, if_pos rfl, mul_one, h2]
    · rw [real_inner_smul_left, ob_inner, if_neg hi', mul_zero]
  · intro y hy y' hy' hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy'
    have hij : i ≠ j := fun h => hne (by rw [h])
    rw [real_inner_smul_left, real_inner_smul_right, ob_inner, if_neg hij]; ring
  · rw [Finset.card_image_of_injective, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    intro i j h
    have h' : e i = e j :=
      smul_right_injective _ (by positivity : Real.sqrt 2 ≠ 0) h
    exact e.orthonormal.linearIndependent.injective h'

/-- **Theorem 1, attainment.** For every `n ≥ 1` there is a `[-1,-1/3] ∪ {1/3}`-code of size
`4(n-1)` in `ℝ^n`. -/
theorem local_attain (n : ℕ) (hn : 1 ≤ n) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode L13 U ∧ U.card = 4 * (n - 1) := by
  classical
  obtain ⟨a, Y, hY, hYc⟩ := exists_axis n hn
  obtain ⟨h1, h2⟩ := unit_of_localCode (localExt_isLocalCode hY)
  exact ⟨_, h1, by rw [h2, card_localExt hY, hYc]⟩

/-- **Corollary 1 (exact value for `n ≥ 15`).** `N(n; [-1,-1/3] ∪ {1/3}) = 4(n-1)` for `n ≥ 15`. -/
theorem local_exact (n : ℕ) (hn : 15 ≤ n) :
    (∀ U : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode L13 U → U.card ≤ 4 * (n - 1)) ∧
      ∃ U : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode L13 U ∧ U.card = 4 * (n - 1) := by
  classical
  refine ⟨fun U hU => ?_, local_attain n (by omega)⟩
  have h := local_bound hU
  rw [finrank_euclideanSpace_fin, max_eq_right (by omega)] at h
  exact h

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
