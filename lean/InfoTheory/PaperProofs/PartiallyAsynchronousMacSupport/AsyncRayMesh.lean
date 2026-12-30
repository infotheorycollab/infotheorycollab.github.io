import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.AsyncRayFormula
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileSimplexGrid
import Mathlib.Analysis.Complex.ExponentialBounds

/-! An executable mesh size and quantitative uniform error for the asynchronous ray. -/

open InfoTheory InfoTheory.Bridge Set

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- Denominator of both simplex meshes at accuracy index `n`. -/
def asyncRayGridDen (k₁ k₂ n : ℕ) : ℕ := 4 * (max k₁ k₂ + 1) * n ^ 2

/-- Numerator of the uniform information error bound at accuracy index `n`. -/
def asyncRayGridError (k₁ k₂ kY : ℕ) : ℕ := 24 + 8 * (k₁ * k₂ * kY)

private theorem binaryEntropy_le_sqrt_bound {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    binaryEntropy x ≤ 4 * Real.sqrt x + 2 * x := by
  have hlogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hf : negPLogP x ≤ 4 * Real.sqrt x := by
    rcases hx₀.eq_or_lt with hx | hx
    · simp [← hx, negPLogP]
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have hlog := Real.neg_inv_le_log hs.le
    have hmul := mul_le_mul_of_nonneg_left hlog hx₀
    rw [Real.log_sqrt hx₀] at hmul
    have hcancel : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
      calc
        x * (Real.sqrt x)⁻¹ = (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
          rw [Real.mul_self_sqrt hx₀]
        _ = Real.sqrt x := by rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    have hpoly : -x * Real.log x ≤ 2 * Real.sqrt x := by
      nlinarith only [hmul, hcancel]
    rw [negPLogP, if_neg hx.not_ge, log2, ← mul_div_assoc, div_le_iff₀ hlogTwoPos]
    exact hpoly.trans (by nlinarith only [mul_le_mul_of_nonneg_right hlogTwo hs.le])
  have hg : negPLogP (1 - x) ≤ 2 * x := by
    rcases eq_or_lt_of_le hx₁ with rfl | hx
    · norm_num [negPLogP]
    have hz : 0 < 1 - x := sub_pos.mpr hx
    have hreal := Real.negMulLog_le_one_sub_self hz.le
    rw [Real.negMulLog] at hreal
    rw [negPLogP, if_neg hz.not_ge, log2, ← mul_div_assoc, div_le_iff₀ hlogTwoPos]
    nlinarith only [hreal, mul_le_mul_of_nonneg_right hlogTwo hx₀]
  exact add_le_add hf hg

private theorem log2_le_twice {x : ℝ} (hx : 0 ≤ x) : log2 x ≤ 2 * x := by
  unfold log2
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  have hlogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact (Real.log_le_self hx).trans (by nlinarith only [mul_le_mul_of_nonneg_right hlogTwo hx])

/-- A perturbation of each pentagon facet by at most `e` moves the ray minimum
    by at most `e / min w₁ w₂`. -/
theorem asyncRayMinimum_error {f g : SubsetId → ℝ} {w₁ w₂ e : ℝ}
    (h₁ : 0 < w₁) (h₂ : 0 < w₂) (he : ∀ S, |f S - g S| ≤ e) :
    |asyncRayMinimum f w₁ w₂ - asyncRayMinimum g w₁ w₂| ≤ e / min w₁ w₂ := by
  have hmin : 0 < min w₁ w₂ := lt_min h₁ h₂
  have he₀ := (abs_nonneg (f .s1 - g .s1)).trans (he .s1)
  have hratio (S : SubsetId) :
      |f S / weightSum S w₁ w₂ - g S / weightSum S w₁ w₂| ≤ e / min w₁ w₂ := by
    have hμ : min w₁ w₂ ≤ weightSum S w₁ w₂ := by
      cases S
      · exact min_le_left _ _
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (le_add_of_nonneg_right h₂.le)
    have hW := hmin.trans_le hμ
    rw [← sub_div, abs_div, abs_of_pos hW]
    exact (div_le_div_of_nonneg_right (he S) hW.le).trans (div_le_div_of_nonneg_left he₀ hmin hμ)
  unfold asyncRayMinimum
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hratio .s1) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hratio .s2) (hratio .s12))

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [DecidableEq X₁] [DecidableEq X₂] [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The mesh denominator is positive at every positive accuracy index. -/
theorem asyncRayGridDen_pos (k₁ k₂ : ℕ) {n : ℕ} (hn : 0 < n) :
    0 < asyncRayGridDen k₁ k₂ n := by
  unfold asyncRayGridDen
  positivity

/-- Simultaneous grid rounding changes every MAC facet by at most the explicit
    computable error `asyncRayGridError k₁ k₂ kY / n`. -/
theorem asyncRay_macF_grid_error (W : MACChannel X₁ X₂ Y)
    (p : ProbDist X₁) (q : ProbDist X₂) (x₁ : X₁) (x₂ : X₂) {n : ℕ} (hn : 0 < n) :
    let t := asyncRayGridDen (Fintype.card X₁) (Fintype.card X₂) n
    let ht : 0 < t := asyncRayGridDen_pos _ _ hn
    ∀ S, |macF_S W S p q - macF_S W S
      ((simplexRound x₁ p t).toProbDist ht) ((simplexRound x₂ q t).toProbDist ht)| ≤
      (asyncRayGridError (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y) : ℝ) / n := by
  dsimp only
  intro S
  let M := max (Fintype.card X₁) (Fintype.card X₂) + 1
  let N := Fintype.card X₁ * Fintype.card X₂ * Fintype.card Y
  let t := asyncRayGridDen (Fintype.card X₁) (Fintype.card X₂) n
  have ht : 0 < t := asyncRayGridDen_pos _ _ hn
  let δ := (M : ℝ) / (t : ℝ)
  have hM : (0 : ℝ) < M := by unfold M; positivity
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := (simplexRound_tvDistance x₁ p ht).trans
    (show (Fintype.card X₁ : ℝ) / t ≤ δ from
      div_le_div_of_nonneg_right (by exact_mod_cast ((le_max_left _ _).trans (Nat.le_succ _)))
        (Nat.cast_nonneg _))
  have hq := (simplexRound_tvDistance x₂ q ht).trans
    (show (Fintype.card X₂ : ℝ) / t ≤ δ from
      div_le_div_of_nonneg_right (by exact_mod_cast ((le_max_right _ _).trans (Nat.le_succ _)))
        (Nat.cast_nonneg _))
  have hδ : 2 * δ = 1 / (2 * (n : ℝ) ^ 2) := by
    have htcast : (t : ℝ) = 4 * (M : ℝ) * (n : ℝ) ^ 2 := by
      exact_mod_cast (show t = 4 * M * n ^ 2 from rfl)
    unfold δ
    rw [htcast]
    field_simp [hM.ne', hn'.ne'] <;> ring
  have hx₀ : 0 ≤ 2 * δ := by rw [hδ]; positivity
  have hnSq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn₁, sq_nonneg ((n : ℝ) - 1)]
  have hxhalf : 2 * δ ≤ 1 / 2 := by
    rw [hδ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hxSq : 2 * δ ≤ (1 / (n : ℝ)) ^ 2 := by
    rw [hδ, div_pow, one_pow]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hn') (by nlinarith only [sq_nonneg (n : ℝ)])
  have hroot : Real.sqrt (2 * δ) ≤ 1 / (n : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, hxSq⟩
  have hx : 2 * δ ≤ 1 / (n : ℝ) := by
    rw [hδ]
    exact one_div_le_one_div_of_le hn' (by nlinarith only [hn₁, sq_nonneg ((n : ℝ) - 1)])
  have hAz := macF_S_continuity_audenaert W S p _ q _ hp hq hxhalf
  have hlog : log2 (N : ℝ) ≤ 2 * (N : ℝ) := log2_le_twice (by positivity)
  have hprod : 2 * δ * log2 (N : ℝ) ≤ (2 * (N : ℝ)) * (1 / (n : ℝ)) := by
    calc
      _ ≤ 2 * δ * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hlog hx₀
      _ ≤ _ := by
        rw [mul_comm (2 * δ)]
        exact mul_le_mul_of_nonneg_left hx (by positivity)
  refine hAz.trans ?_
  change (4 * (binaryEntropy (2 * δ) + 2 * δ * log2 (N : ℝ))) ≤ _
  have hent := binaryEntropy_le_sqrt_bound hx₀ (hxhalf.trans (by norm_num))
  change _ ≤ ((24 + 8 * N : ℕ) : ℝ) / n
  push_cast
  rw [div_eq_mul_one_div]
  nlinarith only [hent, hprod, hroot, hx]

open Lean in
run_cmd do
  for decl in [``asyncRayMinimum_error, ``asyncRayGridDen_pos, ``asyncRay_macF_grid_error] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
