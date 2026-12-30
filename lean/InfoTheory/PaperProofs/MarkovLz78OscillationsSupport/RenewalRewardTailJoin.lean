import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CitedInputs
import Mathlib.Topology.Order.Compact

/-! Join the two reward-tail estimates across a compact interval. -/

noncomputable section

open Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- A left bound proportional to \(e^x\) and a right bound proportional to
\(e^{-x/2}\), together with continuity, give the centered reward envelope
needed by the renewal theorem. -/
theorem isExpDecayReward_of_dst_tails {s : ℕ} (M : PosMarkov s) (f : Fin s → ℝ → ℝ)
    (hcont : ∀ i, Continuous (f i))
    {r L R : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hleft : ∀ i x, x ≤ 0 → |f i x| ≤ L * Real.exp x)
    (hright : ∀ i x, r ≤ x → |f i x| ≤ R * Real.exp (-x / 2)) :
    IsExpDecayReward f := by
  let vals := ⋃ i : Fin s, (fun x => |f i x|) '' Icc 0 r
  have hcomp : IsCompact vals :=
    isCompact_iUnion fun i => isCompact_Icc.image ((hcont i).abs)
  have hmem (i : Fin s) {x : ℝ} (hx : x ∈ Icc 0 r) : |f i x| ∈ vals :=
    mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  let i₀ : Fin s := ⟨0, M.s_pos⟩
  obtain ⟨K, _, hmax⟩ := hcomp.exists_isMaxOn
    ⟨|f i₀ 0|, hmem i₀ ⟨le_rfl, hr⟩⟩ continuous_id.continuousOn
  have hK : 0 ≤ K := (abs_nonneg _).trans (hmax (hmem i₀ ⟨le_rfl, hr⟩))
  let C := L + R + K * Real.exp (r / 2)
  have hterm : 0 ≤ K * Real.exp (r / 2) := mul_nonneg hK (Real.exp_pos _).le
  have hCL : L ≤ C := by dsimp [C]; linarith only [hR, hterm]
  have hCR : R ≤ C := by dsimp [C]; linarith only [hL, hterm]
  have hCK : K * Real.exp (r / 2) ≤ C := by dsimp [C]; linarith only [hL, hR]
  refine ⟨hcont, C, 1 / 2, hL.trans hCL, by norm_num, fun i x => ?_⟩
  by_cases hx : x ≤ 0
  · refine (hleft i x hx).trans ?_
    have hExp : Real.exp x ≤ Real.exp (-(1 / 2) * |x|) := by
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonpos hx]
      linarith
    exact mul_le_mul hCL hExp (Real.exp_pos x).le (hL.trans hCL)
  · have hx0 := (lt_of_not_ge hx).le
    rw [abs_of_nonneg hx0, show -(1 / 2 : ℝ) * x = -x / 2 by ring]
    by_cases hxR : r ≤ x
    · exact (hright i x hxR).trans (mul_le_mul_of_nonneg_right hCR (Real.exp_pos _).le)
    · have hxR' := (lt_of_not_ge hxR).le
      have hmid : |f i x| ≤ K := hmax (hmem i ⟨hx0, hxR'⟩)
      calc
        _ ≤ K := hmid
        _ ≤ K * Real.exp (r / 2 + -x / 2) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith)) hK
        _ = (K * Real.exp (r / 2)) * Real.exp (-x / 2) := by rw [Real.exp_add, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le

end InfoTheory.PaperProofs.MarkovLz78Oscillations
