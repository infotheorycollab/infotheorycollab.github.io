import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SwitchingCommon
import Mathlib.Analysis.Convex.StdSimplex

/-! The noisy switching ray maximum is attained, including on the coordinate axes. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-- The ray coordinate of a rectangle's boundary. A zero ray coordinate removes
the corresponding rectangle constraint. -/
noncomputable def rayRectangleRate (α β a h : ℝ) : ℝ :=
  if α = 0 then h / β else if β = 0 then a / α else min (a / α) (h / β)

private theorem le_rayRectangleRate_iff {α β a h t : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    t ≤ rayRectangleRate α β a h ↔ t * α ≤ a ∧ t * β ≤ h := by
  by_cases hα0 : α = 0
  · have hβpos : 0 < β := by linarith
    simp [rayRectangleRate, hα0, ha, le_div_iff₀ hβpos]
  · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    by_cases hβ0 : β = 0
    · simp [rayRectangleRate, hα0, hβ0, hh, le_div_iff₀ hαpos]
    · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
      simp [rayRectangleRate, hα0, hβ0, le_min_iff, le_div_iff₀ hαpos, le_div_iff₀ hβpos]

private theorem continuous_entropyTerm : Continuous negPLogP := by
  have h : negPLogP = fun x : ℝ => -((max x 0 * Real.log (max x 0)) / Real.log 2) := by
    funext x
    unfold negPLogP
    by_cases hx : x ≤ 0
    · simp [hx]
    · simp [hx, max_eq_left (le_of_not_ge hx), log2, mul_div_assoc]
  rw [h]
  exact (((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).div_const
    (Real.log 2)).neg)

/-- A continuous switching-ray objective attains its maximum on the controller simplex. -/
theorem switchingRay_maximum {S : Type*} [Fintype S] [Nonempty S]
    (c : S → ℝ) (hc : ∀ s, 0 ≤ c s) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) :
    ∃ Q₀ : ProbDist S,
      sSup {t : ℝ | 0 ≤ t ∧ ∃ Q : ProbDist S,
        t * α ≤ expectedRate c Q ∧ t * β ≤ shannonEntropy Q} =
          rayRectangleRate α β (expectedRate c Q₀) (shannonEntropy Q₀) ∧
      ∀ Q : ProbDist S, rayRectangleRate α β (expectedRate c Q) (shannonEntropy Q) ≤
        rayRectangleRate α β (expectedRate c Q₀) (shannonEntropy Q₀) := by
  classical
  let A : (S → ℝ) → ℝ := fun q => ∑ s, q s * c s
  let Hq : (S → ℝ) → ℝ := fun q => ∑ s, negPLogP (q s)
  let f : (S → ℝ) → ℝ := fun q => rayRectangleRate α β (A q) (Hq q)
  have hA : Continuous A := continuous_finsetSum _ fun s _ =>
    (continuous_apply s).mul continuous_const
  have hH : Continuous Hq := continuous_finsetSum _ fun s _ =>
    continuous_entropyTerm.comp (continuous_apply s)
  have hf : Continuous f := by
    unfold f rayRectangleRate
    split_ifs
    · exact hH.div_const _
    · exact hA.div_const _
    · exact (hA.div_const _).min (hH.div_const _)
  have hsimplex : (stdSimplex ℝ S).Nonempty :=
    ⟨(ProbDist.uniform : ProbDist S).pmf, ProbDist.uniform.nonneg, ProbDist.uniform.sum_one⟩
  obtain ⟨q₀, hq₀, hmax⟩ := (isCompact_stdSimplex ℝ S).exists_isMaxOn hsimplex hf.continuousOn
  let Q₀ : ProbDist S := ⟨q₀, hq₀.1, hq₀.2⟩
  have hcompare (Q : ProbDist S) :
      rayRectangleRate α β (expectedRate c Q) (shannonEntropy Q) ≤
      rayRectangleRate α β (expectedRate c Q₀) (shannonEntropy Q₀) :=
    isMaxOn_iff.mp hmax Q.pmf (show Q.pmf ∈ stdSimplex ℝ S from ⟨Q.nonneg, Q.sum_one⟩)
  have hrate (Q : ProbDist S) : 0 ≤ expectedRate c Q :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Q.nonneg s) (hc s)
  have hrect (Q : ProbDist S) (t : ℝ) :
      t ≤ rayRectangleRate α β (expectedRate c Q) (shannonEntropy Q) ↔
        t * α ≤ expectedRate c Q ∧ t * β ≤ shannonEntropy Q :=
    le_rayRectangleRate_iff hα hβ hsum (hrate Q) (shannonEntropy_nonneg Q)
  let r := rayRectangleRate α β (expectedRate c Q₀) (shannonEntropy Q₀)
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ Q : ProbDist S,
    t * α ≤ expectedRate c Q ∧ t * β ≤ shannonEntropy Q}
  have hr : r ∈ T := by
    refine ⟨(hrect Q₀ 0).2 ?_, Q₀, (hrect Q₀ r).1 le_rfl⟩
    simpa using And.intro (hrate Q₀) (shannonEntropy_nonneg Q₀)
  have hupper : ∀ t ∈ T, t ≤ r := by
    rintro t ⟨_, Q, h1, h2⟩
    exact ((hrect Q t).2 ⟨h1, h2⟩).trans (hcompare Q)
  have hbdd : BddAbove T := ⟨r, fun _ ht => hupper _ ht⟩
  exact ⟨Q₀, le_antisymm (csSup_le ⟨r, hr⟩ hupper) (le_csSup hbdd hr), hcompare⟩

run_cmd do
  for result in #[``switchingRay_maximum] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacMaxErrorSwitching
