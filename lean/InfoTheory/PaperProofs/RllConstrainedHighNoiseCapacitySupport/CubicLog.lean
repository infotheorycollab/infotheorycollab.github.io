import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BlockLoss
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Lemma 3(d). On the lower half, factor the target polynomial as
(1+x)(x-x²/2), so only a first derivative inequality is needed. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Set
noncomputable section

lemma cubic_log_left {x : ℝ} (hx : -1 < x) (h : x ≤ 0) :
    Real.log (1+x) ≤ x-x^2/2 := by
  let f := fun y : ℝ => Real.log (1+y)-y+y^2/2
  have hd : ∀ y ∈ Icc x 0, HasDerivAt f (y^2/(1+y)) y := by
    intro y hy
    have hp : 0 < 1+y := by linarith [hy.1]
    have he := (hasDerivAt_id' y).const_add (1:ℝ)
    convert ((he.log hp.ne').sub (hasDerivAt_id' y)).add
      (((hasDerivAt_id' y).pow 2).div_const 2) using 1
    <;> norm_num <;> field_simp <;> ring
  have hm : MonotoneOn f (Icc x 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => y^2/(1+y)) (convex_Icc x 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    exact div_nonneg (sq_nonneg _) (by linarith [(interior_subset hy : y ∈ Icc x 0).1])
  have hu := hm ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  simp [f] at hu
  linarith

lemma cubic_log_right {x : ℝ} (hx : 0 ≤ x) :
    (1+x)*Real.log (1+x) ≤ x+x^2/2 := by
  let f := fun y : ℝ => (1+y)*Real.log (1+y)-y-y^2/2
  have hd : ∀ y ∈ Icc 0 x, HasDerivAt f (Real.log (1+y)-y) y := by
    intro y hy
    have hp : 0 < 1+y := by linarith [hy.1]
    have he := (hasDerivAt_id' y).const_add (1:ℝ)
    convert ((he.mul (he.log hp.ne')).sub (hasDerivAt_id' y)).sub
      (((hasDerivAt_id' y).pow 2).div_const 2) using 1
    <;> norm_num <;> field_simp <;> ring
  have hm : AntitoneOn f (Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => Real.log (1+y)-y) (convex_Icc 0 x)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hp : 0 < 1+y := by linarith [(interior_subset hy : y ∈ Icc 0 x).1]
    linarith [Real.log_le_sub_one_of_pos hp]
  have hu := hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simp [f] at hu
  linarith

theorem cubic_log {x : ℝ} (hx : -1 ≤ x) :
    (1+x)*Real.log (1+x) ≤ x+x^2/2+|x|^3/2 := by
  rcases hx.eq_or_lt with he|he
  · subst x; norm_num
  rcases le_total 0 x with h|h
  · exact (cubic_log_right h).trans (le_add_of_nonneg_right (by positivity))
  rw [abs_of_nonpos h]
  exact (mul_le_mul_of_nonneg_left (cubic_log_left he h) (by linarith : 0 ≤ 1+x)).trans_eq
    (by ring)

end
run_cmd do
  for result in #[``cubic_log_left, ``cubic_log_right, ``cubic_log] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
