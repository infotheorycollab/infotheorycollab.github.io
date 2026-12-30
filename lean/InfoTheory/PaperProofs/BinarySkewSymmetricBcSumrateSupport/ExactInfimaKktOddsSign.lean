import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktTwoContacts
import Mathlib.Analysis.Convex.Mul

/-! # The asymmetric scalar KKT curvature sign pattern -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

private noncomputable def oddsLeft (t : ℝ) : ℝ := t⁻¹ - 1
private noncomputable def oddsRight (t : ℝ) : ℝ := (1 - t)⁻¹ - 1

/-- The quartic numerator divided by `t² (1 - t)²`, expressed in the two odds. -/
noncomputable def kktOddsNumerator (c₀ c₁ c₂ c₃ c₄ t : ℝ) : ℝ :=
  c₀ * oddsLeft t ^ 2 + c₁ * oddsLeft t + c₂ + c₃ * oddsRight t + c₄ * oddsRight t ^ 2

theorem kktOddsNumerator_mul (c₀ c₁ c₂ c₃ c₄ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    kktOddsNumerator c₀ c₁ c₂ c₃ c₄ t * (t ^ 2 * (1 - t) ^ 2) =
      c₀ * (1 - t) ^ 4 + c₁ * t * (1 - t) ^ 3 + c₂ * t ^ 2 * (1 - t) ^ 2 +
        c₃ * t ^ 3 * (1 - t) + c₄ * t ^ 4 := by
  unfold kktOddsNumerator oddsLeft oddsRight
  field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']
  ring

private theorem oddsLeft_nonneg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ oddsLeft t :=
  sub_nonneg.mpr ((one_le_inv₀ ht.1).mpr ht.2.le)

private theorem oddsRight_nonneg {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ oddsRight t :=
  sub_nonneg.mpr ((one_le_inv₀ (sub_pos.mpr ht.2)).mpr (sub_le_self _ ht.1.le))

private theorem inv_convex_positive : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => t⁻¹) := by
  simpa only [zpow_neg, zpow_one] using (convexOn_zpow (𝕜 := ℝ) (-1))

private theorem oddsLeft_convex : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) oddsLeft := by
  have hSub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ ht => ht.1
  have h := (inv_convex_positive.subset hSub (convex_Ioo (0 : ℝ) 1)).add_const (-1)
  refine h.congr fun t _ => ?_
  change t⁻¹ + -1 = t⁻¹ - 1
  rw [sub_eq_add_neg]

private theorem oddsRight_convex : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) oddsRight := by
  have hFlip : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun t : ℝ => (1 - t)⁻¹) := by
    refine ⟨convex_Ioo _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := inv_convex_positive.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rw [show 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) by linarith only [hab]]
    exact h
  refine (hFlip.add_const (-1)).congr fun t _ => ?_
  change (1 - t)⁻¹ + -1 = (1 - t)⁻¹ - 1
  exact (sub_eq_add_neg _ _).symm

/-- The normalized two-auxiliary curvature numerator is convex when each of
its four nonconstant coefficients is nonnegative. -/
theorem kktOddsNumerator_convex {c₀ c₁ c₂ c₃ c₄ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)
    (h₃ : 0 ≤ c₃) (h₄ : 0 ≤ c₄) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (kktOddsNumerator c₀ c₁ c₂ c₃ c₄) := by
  have hLeftSq := oddsLeft_convex.pow (fun _ ht => oddsLeft_nonneg ht) 2
  have hRightSq := oddsRight_convex.pow (fun _ ht => oddsRight_nonneg ht) 2
  have hL := (hLeftSq.smul h₀).add (oddsLeft_convex.smul h₁)
  have hR := ((hL.add_const c₂).add (oddsRight_convex.smul h₃)).add (hRightSq.smul h₄)
  refine hR.congr fun t _ => ?_
  simp [kktOddsNumerator, Pi.pow_apply, smul_eq_mul]

/-- The two positive quarter-point signs and the negative midpoint sign
certify the entire curvature sign profile. -/
theorem kktOddsNumerator_sign_switches {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₃ : 0 ≤ c₃) (h₄ : 0 ≤ c₄)
    (hL : 0 < kktOddsNumerator c₀ c₁ c₂ c₃ c₄ (1 / 4))
    (hM : kktOddsNumerator c₀ c₁ c₂ c₃ c₄ (1 / 2) < 0)
    (hR : 0 < kktOddsNumerator c₀ c₁ c₂ c₃ c₄ (3 / 4)) :
    ∃ a ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), ∃ b ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4),
      (∀ t ∈ Set.Ioo (0 : ℝ) a, 0 < kktOddsNumerator c₀ c₁ c₂ c₃ c₄ t) ∧
      (∀ t ∈ Set.Ioo a b, kktOddsNumerator c₀ c₁ c₂ c₃ c₄ t ≤ 0) ∧
      (∀ t ∈ Set.Ioo b 1, 0 < kktOddsNumerator c₀ c₁ c₂ c₃ c₄ t) := by
  have hCL : ContinuousOn oddsLeft (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro t ht
    have h : t ≠ 0 := by linarith [ht.1]
    exact ((continuousAt_id.inv₀ h).sub continuousAt_const).continuousWithinAt
  have hCR : ContinuousOn oddsRight (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro t ht
    have h : 1 - t ≠ 0 := by linarith [ht.2]
    have hFlip : ContinuousAt (fun x : ℝ => 1 - x) t := continuousAt_const.sub continuousAt_id
    exact ((hFlip.inv₀ h).sub continuousAt_const).continuousWithinAt
  have hC₀ : ContinuousOn (fun t => c₀ * oddsLeft t ^ 2 + c₁ * oddsLeft t + c₂)
      (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
    ((continuousOn_const.mul (hCL.pow 2)).add (continuousOn_const.mul hCL)).add continuousOn_const
  have hCont : ContinuousOn (kktOddsNumerator c₀ c₁ c₂ c₃ c₄) (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
    (hC₀.add (continuousOn_const.mul hCR)).add (continuousOn_const.mul (hCR.pow 2))
  exact convex_scalar_two_switches _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (kktOddsNumerator_convex h₀ h₁ h₃ h₄) hCont hL hM hR

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kktOddsNumerator_mul,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kktOddsNumerator_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kktOddsNumerator_sign_switches] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
