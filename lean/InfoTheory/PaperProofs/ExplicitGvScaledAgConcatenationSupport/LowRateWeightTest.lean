import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! The inner-code expurgation test uses only integer arithmetic. -/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Test the strict lower weight threshold without approximating a square root. -/
def lowRateBadWeight (k m w : ℕ) : Bool :=
  decide (2 * w < m ∧ 4 * k * m < (m - 2 * w) ^ 2)

/-- The integer test is equivalent to the threshold used by the low-rate
conditional-expectation potential. -/
theorem lowRateBadWeight_iff {k m w : ℕ} (hm : 0 < m) :
    lowRateBadWeight k m w = true ↔
      (w : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) := by
  let margin := (m : ℝ) * Real.sqrt ((k : ℝ) / (m : ℝ))
  let gap := (m : ℝ) - 2 * (w : ℝ)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hMargin : 0 ≤ 2 * margin := by dsimp only [margin]; positivity
  have hSq : margin ^ 2 = (k : ℝ) * (m : ℝ) := by
    calc
      margin ^ 2 = (m : ℝ) ^ 2 * (Real.sqrt ((k : ℝ) / (m : ℝ))) ^ 2 := by
        dsimp only [margin]
        ring
      _ = (m : ℝ) ^ 2 * ((k : ℝ) / (m : ℝ)) := by rw [Real.sq_sqrt (by positivity)]
      _ = _ := by field_simp [hmR.ne'] <;> ring
  have hScaledSq : (2 * margin) ^ 2 = 4 * (k : ℝ) * (m : ℝ) := by
    nlinarith only [hSq]
  have hEquiv : (w : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) ↔
      2 * margin < gap := by
    dsimp only [margin, gap]
    constructor <;> intro h <;> linarith only [h]
  have hCast (h : 2 * w < m) : ((m - 2 * w : ℕ) : ℝ) = gap := by
    rw [Nat.cast_sub h.le, Nat.cast_mul, Nat.cast_ofNat]
  simp only [lowRateBadWeight, decide_eq_true_eq, hEquiv]
  constructor
  · rintro ⟨h, hSqNat⟩
    have hGap0 : 0 ≤ gap := by rw [← hCast h]; positivity
    apply (sq_lt_sq₀ hMargin hGap0).mp
    rw [hScaledSq, ← hCast h]
    exact_mod_cast hSqNat
  · intro h
    have hGap : 0 < gap := hMargin.trans_lt h
    have hmW : 2 * w < m := by
      exact_mod_cast (sub_pos.mp hGap)
    refine ⟨hmW, ?_⟩
    have hSqReal := (sq_lt_sq₀ hMargin hGap.le).mpr h
    rw [hScaledSq, ← hCast hmW] at hSqReal
    exact_mod_cast hSqReal

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``lowRateBadWeight, ``lowRateBadWeight_iff] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
