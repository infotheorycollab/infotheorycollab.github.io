import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BscWeights

/-! Deficit estimates for one or two BEC reveals. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Set
noncomputable section

lemma deficit_linear {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : deficit x ≤ x := by
  have h := Real.strictConcave_binEntropy.concaveOn.2
    (show (2:ℝ)⁻¹ ∈ Icc 0 1 by norm_num) (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    (sub_nonneg.mpr hu) hx (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.binEntropy_zero,
    Real.binEntropy_two_inv,← div_eq_mul_inv] at h
  unfold deficit
  linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hx]

lemma deficit_deriv {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    HasDerivAt deficit (1/2 * Real.log ((1+x)/(1-x))) x := by
  have h := ((hasDerivAt_id' x).const_sub (1:ℝ)).div_const 2
  have hb := Real.hasDerivAt_binEntropy (p := (1-x)/2) (by linarith) (by linarith)
  convert (hb.comp x h).const_sub (Real.log 2) using 1
  · rfl
  rw [show 1-(1-x)/2 = (1+x)/2 by ring,
    Real.log_div (by linarith : 1+x ≠ 0) (by linarith : 1-x ≠ 0),
    Real.log_div (by linarith : 1+x ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_div (by linarith : 1-x ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
  ring

lemma deficit_quartic {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    deficit x ≤ x^2/2 + x^4 := by
  let f := fun y : ℝ => deficit y - (y^2/2 + y^4)
  let g := fun y : ℝ => 1/2 * Real.log ((1+y)/(1-y)) - (y+4*y^3)
  have hd : ∀ y ∈ Icc 0 x, HasDerivAt f (g y) y := by
    intro y hy
    have hd' := deficit_deriv hy.1 (by linarith [hy.2])
    convert hd'.sub (((hasDerivAt_pow 2 y).div_const 2).add (hasDerivAt_pow 4 y)) using 1
    unfold g; norm_num
  have hm : AntitoneOn f (Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc 0 x)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    obtain ⟨h0,h1⟩ := (interior_subset hy : y ∈ Icc 0 x)
    have he := Real.log_div_le_sum_range_add h0 (by linarith) 1
    norm_num at he
    have hp : y^2 ≤ 1/4 := by nlinarith
    have hb : y^3/(1-y^2) ≤ 4*y^3 := by
      rw [div_le_iff₀ (by linarith : 0 < 1-y^2)]
      nlinarith [mul_nonneg (pow_nonneg h0 3) (show 0 ≤ 1/4-y^2 by linarith)]
    unfold g
    linarith
  have h := hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
  simpa [f,profile_bec.zero] using h

end
run_cmd do
  for result in #[``deficit_linear, ``deficit_deriv, ``deficit_quartic] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
