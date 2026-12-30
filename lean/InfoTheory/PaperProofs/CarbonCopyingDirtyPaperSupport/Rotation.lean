import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# An orthogonal matrix whose first row is `𝟙/√K`

`exists_onb_first` provides an orthonormal basis `b` of `ℝ^K` with `b 0 = 𝟙/√K`. Writing
`b j k` for the coordinates, the rows and the columns are orthonormal (`onb_rows`, `onb_cols`),
and every row other than the first sums to zero (`onb_row_sum`).
-/

open scoped InnerProductSpace

noncomputable section

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

/-- An orthonormal basis of `ℝ^K` whose first vector is `𝟙/√K`. -/
theorem exists_onb_first (K' : ℕ) :
    ∃ b : OrthonormalBasis (Fin (K' + 1)) ℝ (EuclideanSpace ℝ (Fin (K' + 1))),
      b 0 = WithLp.toLp 2 (fun _ => 1 / Real.sqrt (K' + 1)) := by
  classical
  set u : EuclideanSpace ℝ (Fin (K' + 1)) := WithLp.toLp 2 (fun _ => 1 / Real.sqrt (K' + 1))
  have hK : (0 : ℝ) < K' + 1 := by positivity
  have hu : ⟪u, u⟫_ℝ = 1 := by
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hK.le]
    push_cast
    field_simp
  have hv : Orthonormal ℝ (({0} : Set (Fin (K' + 1))).restrict (fun _ => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [if_pos (Subsingleton.elim i j)]
    exact hu
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  exact ⟨b, hb 0 rfl⟩

variable {K' : ℕ} (b : OrthonormalBasis (Fin (K' + 1)) ℝ (EuclideanSpace ℝ (Fin (K' + 1))))

/-- Orthonormal rows. -/
theorem onb_rows (j j' : Fin (K' + 1)) :
    ∑ k, b j k * b j' k = if j = j' then 1 else 0 := by
  classical
  have h := orthonormal_iff_ite.mp b.orthonormal j j'
  rw [PiLp.inner_apply] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

/-- Orthonormal columns. -/
theorem onb_cols (k k' : Fin (K' + 1)) :
    ∑ j, b j k * b j k' = if k = k' then 1 else 0 := by
  classical
  have h := b.sum_inner_mul_inner (EuclideanSpace.single k 1) (EuclideanSpace.single k' 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul, conj_trivial] at h
  rw [h]
  by_cases hkk : k = k'
  · subst hkk; simp [EuclideanSpace.single, PiLp.single_apply]
  · have hkk' : k' ≠ k := fun h => hkk h.symm
    simp [EuclideanSpace.single, PiLp.single_apply, hkk, hkk']

/-- The first row is `𝟙/√K`. -/
theorem onb_first (hb : b 0 = WithLp.toLp 2 (fun _ => 1 / Real.sqrt (K' + 1))) (k : Fin (K' + 1)) :
    b 0 k = 1 / Real.sqrt (K' + 1) := by
  rw [hb]

/-- Row sums: `∑ₖ b j k = √K · [j = 0]`. -/
theorem onb_row_sum (hb : b 0 = WithLp.toLp 2 (fun _ => 1 / Real.sqrt (K' + 1)))
    (j : Fin (K' + 1)) :
    ∑ k, b j k = Real.sqrt (K' + 1) * (if j = 0 then 1 else 0) := by
  have hK : (0 : ℝ) < Real.sqrt (K' + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [← onb_rows b j 0, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [onb_first b hb k]
  field_simp

open Lean in
run_cmd do
  for decl in #[``exists_onb_first, ``onb_rows, ``onb_cols, ``onb_first, ``onb_row_sum] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
