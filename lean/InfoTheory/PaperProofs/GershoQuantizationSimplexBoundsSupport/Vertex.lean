import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed vertex terms in the three-dimensional Conway–Sloane argument. -/
namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sum over all six edges less the three edges incident to the omitted site.
The double sum counts each unoriented edge twice. -/
noncomputable def faceParameter (p : Fin 4 → E) (i : Fin 4) : ℝ :=
  ((∑ j, ∑ k, ‖p j - p k‖ ^ 2) / 2 - ∑ k, ‖p i - p k‖ ^ 2) / 9

theorem face_formula (p : Fin 4 → E) (w : ℝ) (hp : ∀ i, ‖p i‖ ^ 2 = w)
    (i : Fin 4) :
    faceParameter p i =
      (8*w - ‖∑ j, p j‖ ^ 2 + 2 * ⟪p i, ∑ j, p j⟫) / 9 := by
  have row (j : Fin 4) :
      ∑ k, ‖p j - p k‖ ^ 2 = 8*w - 2 * ⟪p j, ∑ k, p k⟫ := by
    simp only [norm_sub_sq_real, hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, inner_sum]
    norm_num
    ring
  unfold faceParameter
  simp only [row, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  norm_num
  ring

/-- Equation (bary-ti), with no sign condition on the barycentric coordinates. -/
theorem bary_face (p : Fin 4 → E) (w : ℝ) (hp : ∀ i, ‖p i‖ ^ 2 = w)
    (l : Fin 4 → ℝ) (hl : ∑ i, l i = 1) (hc : ∑ i, l i • p i = 0) :
    9 * ∑ i, l i * faceParameter p i = 8*w - ‖∑ j, p j‖ ^ 2 := by
  have hz := congrArg (fun x : E => ⟪x, ∑ j, p j⟫) hc
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at hz
  have eq (i : Fin 4) : l i * faceParameter p i =
      l i * ((8*w - ‖∑ j, p j‖ ^ 2) / 9) + (2/9) * (l i * ⟪p i, ∑ j, p j⟫) := by
    rw [face_formula p w hp]
    ring
  simp only [eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hl, hz]
  ring

/-- The plane has signed offset -z from the origin along its inward normal. -/
theorem bary_height (p : Fin 4 → E) (l : Fin 4 → ℝ)
    (hl : ∑ i, l i = 1) (hc : ∑ i, l i • p i = 0)
    (i : Fin 4) (n : E) (z h K T : ℝ)
    (plane : ∀ j, ⟪p j, n⟫ = (if j = i then h else 0) - z)
    (volume : K*h = 3*T) : K*z = 3*T*l i := by
  have hz := congrArg (fun x : E => ⟪x, n⟫) hc
  simp only [sum_inner, real_inner_smul_left, inner_zero_left, plane, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hl, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul] at hz
  rw [← volume, ← sub_eq_zero.mp hz]
  ring

/-- Affine primitive with H and its u derivative evaluated at (w,U). -/
noncomputable def primitive (H Hu U t : ℝ) := H + (t-U)*Hu

/-- Exact signed boundary sum (vertex-sum). -/
theorem vertex_sum (p : Fin 4 → E) (w : ℝ) (hp : ∀ i, ‖p i‖ ^ 2 = w)
    (l : Fin 4 → ℝ) (hl : ∑ i, l i = 1) (hc : ∑ i, l i • p i = 0)
    (K z : Fin 4 → ℝ) (T β H Hu U : ℝ) (hz : ∀ i, K i * z i = 3*T*l i) :
    ∑ i, β*K i*z i*primitive H Hu U (faceParameter p i) =
      3*β*T*(primitive H Hu U (8*w/9) - ‖∑ j, p j‖ ^ 2 * Hu / 9) := by
  have step (i : Fin 4) :
      β*K i*z i*primitive H Hu U (faceParameter p i) =
      3*β*T*((H-U*Hu)*l i + Hu*(l i * faceParameter p i)) := by
    rw [mul_assoc β, hz]
    unfold primitive
    ring
  simp only [step, ← Finset.mul_sum, Finset.sum_add_distrib, hl]
  unfold primitive
  linear_combination (β*T*Hu/3) * bary_face p w hp l hl hc

omit [InnerProductSpace ℝ E] in
/-- Both nonnegativity and rigidity of the signed vertex contribution. -/
theorem vertex_rigidity (s : E) (a Hu T β : ℝ)
    (ha : 0 ≤ a) (hu : Hu < 0) (ht : 0 < T) (hb : 0 < β) :
    0 ≤ 3*β*T*(a - ‖s‖ ^ 2 * Hu / 9) ∧
    (3*β*T*(a - ‖s‖ ^ 2 * Hu / 9) = 0 ↔ a = 0 ∧ s = 0) := by
  have pos : 0 < 3*β*T := mul_pos (mul_pos (by norm_num) hb) ht
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖s‖) hu.le
  refine ⟨mul_nonneg pos.le (by linarith), ?_⟩
  rw [mul_eq_zero, or_iff_right pos.ne']
  constructor
  · intro eq
    have hh : ‖s‖ ^ 2 * Hu = 0 := by linarith
    have hs := (mul_eq_zero.mp hh).resolve_right hu.ne
    exact ⟨by linarith, norm_eq_zero.mp (sq_eq_zero_iff.mp hs)⟩
  · rintro ⟨rfl, rfl⟩
    simp

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
