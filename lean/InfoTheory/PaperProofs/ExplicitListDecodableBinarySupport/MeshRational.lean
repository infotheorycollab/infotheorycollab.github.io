import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshPlan
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Barrier

/-! Rational approximation from below without a joint-continuity premise.
Decreasing the rate buys a proportional decrease in the right endpoint. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set

variable {p b b' e e' r R z : ℝ}

lemma shrink (h : Window r b e) (hr : 0 < R) (hs : R ≤ r)
    (hb : b' ≤ b) (he : R*(e-b) ≤ r*(e'-b)) :
    Q r b e ≤ Q R b' e' := by
  refine intervalIntegral.integral_mono_on (by norm_num)
    (level_int h.pos _ _ _ _) (level_int hr _ _ _ _) ?_
  intro t _
  unfold level
  by_cases ht : c t ≤ e'
  · rw [min_eq_left ht]
    exact (gain_anti hr hs _).trans (gain_mono hr (sub_le_sub (min_le_left _ _) hb))
  rw [min_eq_right (le_of_not_ge ht)]
  refine le_trans (gain_mono h.pos (sub_le_sub_right (min_le_right _ _) _)) ?_
  unfold gain
  rw [max_eq_right h.width.le]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (hr.trans_le (le_max_left _ _)) (h.pos.trans h.width)]
  exact he.trans (mul_le_mul_of_nonneg_left
    ((sub_le_sub_left hb e').trans (le_max_right _ _)) h.pos.le)

lemma rational_piece (h : Window r b e) (hp : p < Q r b e) (hz : z < r) :
    ∃ x y : ℚ, z < (y:ℝ) ∧ (x:ℝ) < e ∧ ∀ b' ∈ Icc (0:ℝ) b,
      Window y b' x ∧ p < Q y b' x := by
  obtain ⟨y,hy,hy'⟩ := exists_rat_btwn (max_lt hz h.pos)
  have hy0 : 0 < (y:ℝ) := (le_max_right _ _).trans_lt hy
  have ht : b+(y:ℝ)*(e-b)/r < e := by
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ h.pos,mul_comm (e-b)]
    exact mul_lt_mul_of_pos_right hy' (h.pos.trans h.width)
  obtain ⟨x,hx,hx'⟩ := exists_rat_btwn ht
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ h.pos,mul_comm _ r] at hx
  have hw : (y:ℝ) < x-b := by
    apply lt_of_mul_lt_mul_left _ h.pos.le
    exact (by rw [mul_comm];exact (mul_lt_mul_of_pos_left h.width hy0).trans hx)
  refine ⟨x,y,(le_max_left _ _).trans_lt hy,hx',?_⟩
  intro b' hb
  exact ⟨⟨hb.1,hx'.le.trans h.right,hy0,by linarith [hb.2]⟩,
    hp.trans_le (shrink h hy0 hy'.le hb.2 hx.le)⟩

open Lean in
run_cmd do
  for n in #[``shrink, ``rational_piece] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
