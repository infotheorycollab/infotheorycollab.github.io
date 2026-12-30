import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Gaussian surplus in the strengthened relay cutset bound. -/

noncomputable section

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- The weighted surplus for the Gaussian auxiliary of Lemma 1. -/
def gaussianSurplus (a F α x u r : ℝ) : ℝ :=
  let w := Real.sqrt (α * F)
  r ^ 2 * Real.log x +
    (1 - r ^ 2) * (Real.log (1 + w ^ 2) - Real.log (1 + (a * w + u) ^ 2 / x))

private theorem log_increment_le_increment {v w : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) :
    Real.log (1 + v) - Real.log (1 + w) ≤ v - w := by
  have hv₁ : 0 < 1 + v := by linarith
  have hw₁ : 0 < 1 + w := by linarith
  rw [← Real.log_div hv₁.ne' hw₁.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hv₁ hw₁)).trans ?_
  rw [div_sub_one hw₁.ne', show (1 + v) - (1 + w) = v - w by ring]
  exact div_le_self (sub_nonneg.mpr hwv) (by linarith)

/-- Gaussian Surplus Bound (Lemma 1). The last implication gives the
nonpositive surplus on the admissible interval of Lagrangian weights. -/
theorem gaussian_surplus_bound {a F α x u r : ℝ} (_ha : 0 < a) (hF : 0 ≤ F)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (hu : u ^ 2 ≤ (1 - α) * (1 - x)) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    let μ := 1 - r ^ 2
    let y := 1 - μ * α
    y ∈ Set.Icc (r ^ 2) 1 ∧
      gaussianSurplus a F α x u r ≤ F * max 0 ((1 - y) * (1 - a ^ 2 * r ^ 2 / y)) ∧
      (1 ≤ a ^ 2 * r ^ 2 → gaussianSurplus a F α x u r ≤ 0) := by
  intro μ y
  let w := Real.sqrt (α * F)
  have hw₂ : w ^ 2 = α * F := Real.sq_sqrt (mul_nonneg hα.1 hF)
  have hr₂ : 0 < r ^ 2 := pow_pos hr.1 2
  have hμ : 0 ≤ μ := sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2)
  have hy_eq : y = μ * (1 - α) + r ^ 2 := by dsimp [y, μ]; ring
  have hy_range : y ∈ Set.Icc (r ^ 2) 1 := by
    constructor
    · rw [hy_eq]
      linarith only [mul_nonneg hμ (sub_nonneg.mpr hα.2)]
    · exact sub_le_self _ (mul_nonneg hμ hα.1)
  have hy : 0 < y := hr₂.trans_le hy_range.1
  have hv : 0 ≤ (a * w + u) ^ 2 / x := div_nonneg (sq_nonneg _) hx.1.le
  have hlogx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx.1
  have hbound :
      gaussianSurplus a F α x u r ≤ F * max 0 ((1 - y) * (1 - a ^ 2 * r ^ 2 / y)) := by
    change r ^ 2 * Real.log x +
      μ * (Real.log (1 + w ^ 2) - Real.log (1 + (a * w + u) ^ 2 / x)) ≤ _
    by_cases hCmp : w ^ 2 ≤ (a * w + u) ^ 2 / x
    · have hLogCmp : Real.log (1 + w ^ 2) ≤ Real.log (1 + (a * w + u) ^ 2 / x) :=
        Real.log_le_log (by positivity) (add_le_add_right hCmp 1)
      exact le_trans
        (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr₂.le (Real.log_nonpos hx.1.le hx.2))
          (mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hLogCmp)))
        (mul_nonneg hF (le_max_left _ _))
    · have hSq : (a * w + u) ^ 2 ≤ (a * w + u) ^ 2 / x :=
        (le_div_iff₀ hx.1).mpr (mul_le_of_le_one_right (sq_nonneg _) hx.2)
      have hLogCmp := (log_increment_le_increment hv (le_of_not_ge hCmp)).trans
        (sub_le_sub_left hSq (w ^ 2))
      have hLinear : r ^ 2 * Real.log x +
          μ * (Real.log (1 + w ^ 2) - Real.log (1 + (a * w + u) ^ 2 / x)) ≤
          r ^ 2 * (x - 1) + μ * (w ^ 2 - (a * w + u) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hlogx hr₂.le) (mul_le_mul_of_nonneg_left hLogCmp hμ)
      apply hLinear.trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right 0 _) hF)
      by_cases hα₁ : α = 1
      · have hu₀ : u = 0 := by
          rw [hα₁, sub_self, zero_mul] at hu
          nlinarith only [hu]
        have hwF : w ^ 2 = F := by simpa only [hα₁, one_mul] using hw₂
        have hy₁ : y = r ^ 2 := by dsimp [y, μ]; rw [hα₁, mul_one]; ring
        rw [hu₀, add_zero, mul_pow, hwF, hy₁, mul_div_cancel_right₀ _ hr₂.ne']
        change r ^ 2 * (x - 1) + (1 - r ^ 2) * (F - a ^ 2 * F) ≤
          F * ((1 - r ^ 2) * (1 - a ^ 2))
        have hFirst := mul_nonpos_of_nonneg_of_nonpos hr₂.le (sub_nonpos.mpr hx.2)
        nlinarith only [hFirst]
      · have hαp : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα.2 hα₁)
        let k := y / (1 - α)
        let q := μ * a * w
        have hk : 0 < k := div_pos hy hαp
        have hk_eq : k = μ + r ^ 2 / (1 - α) := by
          dsimp [k]
          rw [hy_eq, add_div, mul_div_cancel_right₀ _ hαp.ne']
        have hxBound : x - 1 ≤ -(u ^ 2 / (1 - α)) := by
          have h : u ^ 2 / (1 - α) ≤ 1 - x :=
            (div_le_iff₀ hαp).mpr (by rwa [mul_comm])
          linarith only [h]
        have hComplete : -2 * q * u - k * u ^ 2 ≤ q ^ 2 / k := by
          apply (le_div_iff₀ hk).mpr
          nlinarith only [sq_nonneg (k * u + q)]
        calc
          _ ≤ r ^ 2 * (-(u ^ 2 / (1 - α))) + μ * (w ^ 2 - (a * w + u) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hxBound hr₂.le) le_rfl
          _ = μ * (1 - a ^ 2) * w ^ 2 + (-2 * q * u - k * u ^ 2) := by
            rw [hk_eq]
            dsimp [q]
            ring
          _ ≤ μ * (1 - a ^ 2) * w ^ 2 + q ^ 2 / k := add_le_add le_rfl hComplete
          _ = _ := by
            dsimp only [k, q]
            rw [div_div_eq_mul_div, mul_pow, mul_pow, hw₂]
            field_simp [hy.ne']
            dsimp [y, μ]
            ring
  refine ⟨hy_range, hbound, ?_⟩
  intro hLimit
  have hFraction : 1 ≤ a ^ 2 * r ^ 2 / y :=
    (le_div_iff₀ hy).mpr (by simpa only [one_mul] using hy_range.2.trans hLimit)
  have hterm : (1 - y) * (1 - a ^ 2 * r ^ 2 / y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy_range.2) (sub_nonpos.mpr hFraction)
  simpa only [max_eq_left hterm, mul_zero] using hbound

/-- The concluding implication of Lemma 1 in terms of the admissible weight `μ`. -/
theorem gaussian_surplus_nonpos_of_admissible {a F α x u r : ℝ} (ha : 1 < a) (hF : 0 ≤ F)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (hu : u ^ 2 ≤ (1 - α) * (1 - x)) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hμ : 1 - r ^ 2 ∈ Set.Icc (0 : ℝ) (1 - 1 / a ^ 2)) :
    gaussianSurplus a F α x u r ≤ 0 := by
  have ha₀ : 0 < a := by linarith
  have hA : 0 < a ^ 2 := pow_pos ha₀ _
  have hUpper : 1 - r ^ 2 ≤ 1 - 1 / a ^ 2 := hμ.2
  have h := (div_le_iff₀ hA).mp (show 1 / a ^ 2 ≤ r ^ 2 by linarith)
  exact (gaussian_surplus_bound ha₀ hF hα hx hu hr).2.2 (by simpa only [mul_comm] using h)

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
