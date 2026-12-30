import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Vertex

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds

/-- Exact algebraic edge-excess identity from the two primitive identities.
Here M is H_wu and the primitive has derivative Hw + (t-U) M in w. -/
theorem edge_excess (w u t U H Hw Hu M f fu : ℝ)
    (hf : f = H + 2*(w-U)*Hw)
    (hfu : fu = Hu - 2*Hw + 2*(w-U)*M) :
    f + (3*t - 2*u - U)*fu -
      (primitive H Hu U t + 2*(w-u)*(Hw + (t-U)*M)) =
    2*(u-U)^2*M + 2*(u-t)*((Hw - fu - (w-U)*M) + (w-u)*M) := by
  rw [hf, hfu]
  unfold primitive
  ring

/-- The edge remainder dominates two separate defects, even at the equator w=u. -/
theorem edge_rigidity (w u t U M C : ℝ)
    (hw : u ≤ w) (ht : t ≤ u) (hm : 0 < M) (hc : 0 < C) :
    let excess := 2*(u-U)^2*M + 2*(u-t)*(C + (w-u)*M)
    2*(u-U)^2*M + 2*(u-t)*C ≤ excess ∧ 0 ≤ excess ∧
    (excess = 0 ↔ u = U ∧ t = U) := by
  dsimp only
  have pos := add_pos_of_pos_of_nonneg hc (mul_nonneg (sub_nonneg.mpr hw) hm.le)
  have a := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    (sq_nonneg (u-U))) hm.le
  have b := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (sub_nonneg.mpr ht)
  have d := mul_nonneg b pos.le
  refine ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hw) hm.le)) b),
    add_nonneg a d, ?_⟩
  constructor
  · intro h
    have ha : 2*(u-U)^2*M = 0 := by linarith
    have hb : 2*(u-t)*(C + (w-u)*M) = 0 := by linarith
    have hu : u = U := by simpa [hm.ne', sub_eq_zero] using ha
    have eq : u = t := by simpa [pos.ne', sub_eq_zero] using hb
    exact ⟨hu, eq.symm.trans hu⟩
  · rintro ⟨rfl, rfl⟩
    simp

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
