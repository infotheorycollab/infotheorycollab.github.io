import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith

/-! The dihedral obstruction in the strictness argument. -/
namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

open Real

theorem dihedral_interval :
    π/3 < arccos (1/3) ∧ arccos (1/3) < 2*π/5 := by
  have h := cos_arccos (x := 1/3) (by norm_num) (by norm_num)
  have hπ := pi_pos
  constructor
  · by_contra! hle
    have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith) hle
    rw [h, cos_pi_div_three] at this
    norm_num at this
  · by_contra! hle
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith) (arccos_le_pi _) hle
    rw [h, show 2*π/5 = 2*(π/5) by ring, cos_two_mul, cos_pi_div_five] at this
    have hs : √5 < 7/3 := by
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

/-- No finite star with these interior angles can fill a transverse disk. -/
theorem dihedral_obstruction {ι : Type*} (star : Finset ι) (angle : ι → ℝ)
    (h : ∀ i ∈ star, angle i = arccos (1/3)) :
    ∑ i ∈ star, angle i ≠ 2*π := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨ha, hb⟩ := dihedral_interval
  have hp := arccos_nonneg (1/3)
  rcases le_or_gt star.card 5 with h5 | h6
  · have h5' : (star.card : ℝ) ≤ 5 := by exact_mod_cast h5
    exact ne_of_lt (by nlinarith)
  · have h6' : (6 : ℝ) ≤ star.card := by exact_mod_cast Nat.succ_le_of_lt h6
    exact ne_of_gt (by nlinarith)

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Put the edge midpoint at zero, so its ends are ±e. The opposite
vertices lie in the perpendicular section and span the interior angle. -/
theorem regular_section (e c d : E) (he : 0 < ‖e‖)
    (hc₁ : ‖c-e‖ = 2*‖e‖) (hc₂ : ‖c+e‖ = 2*‖e‖)
    (hd₁ : ‖d-e‖ = 2*‖e‖) (hd₂ : ‖d+e‖ = 2*‖e‖)
    (hcd : ‖c-d‖ = 2*‖e‖) :
    ⟪c,e⟫ = 0 ∧ ⟪d,e⟫ = 0 ∧ InnerProductGeometry.angle c d = arccos (1/3) := by
  have section_data (v : E) (h₁ : ‖v-e‖ = 2*‖e‖) (h₂ : ‖v+e‖ = 2*‖e‖) :
      ⟪v,e⟫ = 0 ∧ ‖v‖ ^ 2 = 3*‖e‖ ^ 2 := by
    have hm := norm_sub_sq_real v e
    have hp := norm_add_sq_real v e
    rw [h₁] at hm
    rw [h₂] at hp
    constructor <;> linarith
  obtain ⟨hc, hcs⟩ := section_data c hc₁ hc₂
  obtain ⟨hd, hds⟩ := section_data d hd₁ hd₂
  refine ⟨hc, hd, ?_⟩
  have h := norm_sub_sq_real c d
  rw [hcd] at h
  have eq : ‖c‖ = ‖d‖ := by nlinarith [norm_nonneg c, norm_nonneg d]
  have hpos : 0 < ‖c‖ * ‖d‖ := by
    rw [eq, ← sq]
    nlinarith [sq_pos_of_pos he]
  unfold InnerProductGeometry.angle
  congr 1
  rw [div_eq_iff hpos.ne', eq, ← sq]
  linarith

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
