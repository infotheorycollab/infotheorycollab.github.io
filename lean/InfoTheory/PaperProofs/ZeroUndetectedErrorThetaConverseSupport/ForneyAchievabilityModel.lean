import InfoTheory.Bridge.ChannelAchievability
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ForneyAchievability

/-! Compatibility probabilities for the product ensemble in Forney achievability. -/

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

open InfoTheory.Bridge
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The probability that an independent input draw can produce the given output. -/
noncomputable def compatibilityMass (W : DMC X Y) (P : ProbDist X) (y : Y) : ℝ :=
  ∑ x, if 0 < W.trans x y then P.pmf x else 0

theorem compatibilityMass_nonneg (W : DMC X Y) (P : ProbDist X) (y : Y) :
    0 ≤ compatibilityMass W P y :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> first | apply P.nonneg | exact le_rfl

/-- An output with zero compatibility mass also has zero output probability. -/
theorem output_eq_zero_of_compatibilityMass_eq_zero (W : DMC X Y) (P : ProbDist X) (y : Y)
    (hzero : compatibilityMass W P y = 0) :
    (W.joint P).snd.pmf y = 0 := by
  change (∑ x, P.pmf x * W.trans x y) = 0
  apply Finset.sum_eq_zero
  intro x hx
  by_cases h : 0 < W.trans x y
  · have hb : P.pmf x ≤ compatibilityMass W P y := by
      simpa [h, compatibilityMass] using
        (Finset.single_le_sum
          (f := fun z => if 0 < W.trans z y then P.pmf z else 0)
          (fun z _ => by split_ifs <;> first | exact P.nonneg z | exact le_rfl) hx)
    rw [hzero] at hb
    rw [le_antisymm hb (P.nonneg x), zero_mul]
  · rw [le_antisymm (le_of_not_gt h) (W.nonneg x y), mul_zero]

/-- Compatibility of a memoryless word factors across the coordinates. -/
theorem compatibilityMass_power (W : DMC X Y) (P : ProbDist X) (n : ℕ)
    (y : Fin n → Y) :
    compatibilityMass (W.power n) (iidDist P n) y =
      ∏ i : Fin n, compatibilityMass W P (y i) := by
  unfold compatibilityMass
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i, 0 < W.trans (x i) (y i)
  · rw [if_pos (show 0 < (W.power n).trans x y from
      Finset.prod_pos (s := Finset.univ) fun i _ => h i)]
    simp [iidDist, h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hw : W.trans (x i) (y i) = 0 :=
      le_antisymm hi (W.nonneg (x i) (y i))
    have hj : (W.power n).trans x y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hw
    rw [hj, if_neg (lt_irrefl 0)]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_lt.mpr hi))

/-- The output law under independent input draws is the product of the
one-letter output laws. -/
theorem forney_output_power (W : DMC X Y) (P : ProbDist X) (n : ℕ)
    (y : Fin n → Y) :
    ((W.power n).joint (iidDist P n)).snd.pmf y =
      ∏ i : Fin n, (W.joint P).snd.pmf (y i) := by
  change (∑ x : Fin n → X, (∏ i, P.pmf (x i)) * ∏ i, W.trans (x i) (y i)) =
    ∏ i : Fin n, ∑ a : X, P.pmf a * W.trans a (y i)
  simp_rw [← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

/-- The one-letter Forney rate induced by an arbitrary finite input law. -/
noncomputable def forneyRate (W : DMC X Y) (P : ProbDist X) : ℝ :=
  -(∑ y, (W.joint P).snd.pmf y * Real.log (compatibilityMass W P y)) / Real.log 2

/-- Below the one-letter Forney rate, a fractional moment of the
compatibility mass gives an exponentially decreasing coding bound. -/
theorem exists_forney_fractional_moment (W : DMC X Y) (P : ProbDist X) {R : ℝ}
    (hR : R < forneyRate W P) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      (2 : ℝ) ^ (R * ρ) *
        (∑ y, (W.joint P).snd.pmf y * compatibilityMass W P y ^ ρ) < 1 := by
  let Q := (W.joint P).snd
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hR' : R * Real.log 2 < -(∑ y, Q.pmf y * Real.log (compatibilityMass W P y)) :=
    (lt_div_iff₀ hlog).mp hR
  have hmean : (∑ y, Q.pmf y * (R * Real.log 2 + Real.log (compatibilityMass W P y))) < 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Q.sum_one, one_mul]
    linarith only [hR']
  obtain ⟨ρ, hρ, hρ₁, hmoment⟩ :=
    exists_fractional_exponential_moment_lt_one Q.pmf _ Q.sum_one hmean
  refine ⟨ρ, hρ, hρ₁, ?_⟩
  rw [Finset.mul_sum]
  refine lt_of_eq_of_lt (Finset.sum_congr rfl fun y _ => ?_) hmoment
  change (2 : ℝ) ^ (R * ρ) * (Q.pmf y * compatibilityMass W P y ^ ρ) =
    Q.pmf y * Real.exp (ρ * (R * Real.log 2 + Real.log (compatibilityMass W P y)))
  by_cases hpos : 0 < compatibilityMass W P y
  · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hpos,
      show ρ * (R * Real.log 2 + Real.log (compatibilityMass W P y)) =
          Real.log 2 * (R * ρ) + Real.log (compatibilityMass W P y) * ρ by ring,
      Real.exp_add]
    ring
  · have hz := le_antisymm (le_of_not_gt hpos) (compatibilityMass_nonneg W P y)
    have hq : Q.pmf y = 0 := output_eq_zero_of_compatibilityMass_eq_zero W P y hz
    simp [hq]

run_cmd do
  for name in [``compatibilityMass_power, ``forney_output_power, ``exists_forney_fractional_moment] do
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
