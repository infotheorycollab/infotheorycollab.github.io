import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileGridDelays
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact finite sums for the bin averages in the phase-profile upper approximation. -/

open MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

private theorem gridCellBinAvg {m : ℕ} (hm : 0 < m)
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂) (s : ℤ) :
    binAvg W S (stepPhaseProfile hm p) (stepPhaseProfile hm q) ((s : ℝ) / m) (((s + 1 : ℤ) : ℝ) / m) =
      (1 / (2 * (m : ℝ))) * (profileGridDelay hm W S p q s + profileGridDelay hm W S p q (s + 1)) := by
  let c₀ := profileGridDelay hm W S p q s
  let c₁ := profileGridDelay hm W S p q (s + 1)
  let a := (s : ℝ) / m
  let b := ((s + 1 : ℤ) : ℝ) / m
  let θ := fun x : ℝ => x * (m : ℝ) - (s : ℝ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hab : a ≤ b := div_le_div_of_nonneg_right (by push_cast; linarith) hm'.le
  have hθ : ∀ x ∈ Set.uIcc a b, 0 ≤ θ x ∧ θ x ≤ 1 := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hlo := (div_le_iff₀ hm').mp hx.1
    have hhi := (le_div_iff₀ hm').mp hx.2
    push_cast at hhi
    dsimp [θ]
    constructor <;> linarith
  have heq : Set.EqOn (profileIntegral W S (stepPhaseProfile hm p) (stepPhaseProfile hm q))
      (fun x => c₀ + (c₁ - c₀) * θ x) (Set.uIcc a b) := by
    intro x hx
    have hxeq : x = ((s : ℝ) + θ x) / m := by
      apply (eq_div_iff hm'.ne').2
      dsimp [θ]
      ring
    conv_lhs => rw [hxeq, stepPhaseProfile_integral_affine W S hm p q s (hθ x hx).1 (hθ x hx).2]
    simp only [c₀, c₁, profileGridDelay, profileGridShift, add_assoc]
    ring
  have hθc : Continuous θ := (continuous_id.mul continuous_const).sub continuous_const
  have hint_mul : IntervalIntegrable (fun x : ℝ => x * (m : ℝ)) volume a b :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hint_θ : ∫ x in a..b, θ x = 1 / (2 * (m : ℝ)) := by
    dsimp only [θ]
    rw [intervalIntegral.integral_sub hint_mul intervalIntegrable_const,
      intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [a, b]
    push_cast
    field_simp
    ring
  change (∫ x in a..b, profileIntegral W S (stepPhaseProfile hm p) (stepPhaseProfile hm q) x) = _
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_add intervalIntegrable_const
    (hθc.intervalIntegrable a b |>.const_mul (c₁ - c₀)),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hint_θ]
  dsimp only [a, b]
  change _ = (1 / (2 * (m : ℝ))) * (c₀ + c₁)
  push_cast
  field_simp
  ring

variable [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

theorem profileGridBin_sum {m : ℕ} (hm : 0 < m)
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : Fin m → ProbDist X₁) (q : Fin m → ProbDist X₂) (l : ℤ) (k : ℕ) :
    binAvg W S (stepPhaseProfile hm p) (stepPhaseProfile hm q) ((l : ℝ) / m)
      (((l + (k : ℤ) : ℤ) : ℝ) / m) =
      (1 / (2 * (m : ℝ))) * ∑ s ∈ Finset.Ico l (l + (k : ℤ)),
        (profileGridDelay hm W S p q s + profileGridDelay hm W S p q (s + 1)) := by
  have hc := continuous_profileIntegral W S (stepPhaseProfile hm p) (stepPhaseProfile hm q)
  induction k with
  | zero => simp [binAvg]
  | succ k ih =>
    have hcast : l + (↑(k + 1) : ℤ) = l + (k : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    have hIco : Finset.Ico l (l + (k : ℤ) + 1) =
        insert (l + (k : ℤ)) (Finset.Ico l (l + (k : ℤ))) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hsplit : binAvg W S (stepPhaseProfile hm p) (stepPhaseProfile hm q) ((l : ℝ) / m)
        ((((l + (k : ℤ)) + 1 : ℤ) : ℝ) / m) =
        binAvg W S (stepPhaseProfile hm p) (stepPhaseProfile hm q) ((l : ℝ) / m)
          (((l + (k : ℤ) : ℤ) : ℝ) / m) +
        binAvg W S (stepPhaseProfile hm p) (stepPhaseProfile hm q) (((l + (k : ℤ) : ℤ) : ℝ) / m)
          ((((l + (k : ℤ)) + 1 : ℤ) : ℝ) / m) := by
      unfold binAvg
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
    rw [hsplit, ih, gridCellBinAvg, hIco, Finset.sum_insert (by simp), mul_add]
    ring

lemma profileGridBin_card (j : ℤ) (t : ℕ) :
    (Finset.Ico (j * (t : ℤ)) ((j + 1) * (t : ℤ))).card = t := by
  rw [Int.card_Ico, show (j + 1) * (t : ℤ) - j * t = t by ring]
  simp

/-- The normalized average in one bin of width `1/t`, as an exact rationally weighted sum. -/
noncomputable def profileGridBin {t : ℕ} (ht : 0 < t)
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : Fin (t * t) → ProbDist X₁) (q : Fin (t * t) → ProbDist X₂) (j : ℤ) : ℝ :=
  let hm := Nat.mul_pos ht ht
  (1 / (2 * (t : ℝ))) * ∑ s ∈ Finset.Ico (j * (t : ℤ)) ((j + 1) * (t : ℤ)),
    (profileGridDelay hm W S p q s + profileGridDelay hm W S p q (s + 1))

theorem profileGridBin_eq {t : ℕ} (ht : 0 < t)
    (W : MACChannel X₁ X₂ Y) (S : SubsetId)
    (p : Fin (t * t) → ProbDist X₁) (q : Fin (t * t) → ProbDist X₂) (j : ℤ) :
    profileGridBin ht W S p q j =
      (t : ℝ) * binAvg W S (stepPhaseProfile (Nat.mul_pos ht ht) p)
        (stepPhaseProfile (Nat.mul_pos ht ht) q) ((j : ℝ) / t) (((j + 1 : ℤ) : ℝ) / t) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hends (i : ℤ) : ((i * (t : ℤ) : ℤ) : ℝ) / ((t * t : ℕ) : ℝ) = (i : ℝ) / t := by
    push_cast
    field_simp
  have htop : (j + 1) * (t : ℤ) = j * t + t := by ring
  rw [← hends j, ← hends (j + 1), htop, profileGridBin_sum]
  simp only [profileGridBin, htop, Nat.cast_mul]
  field_simp

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileGridBin_sum,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileGridBin_eq,
      ``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileGridBin_card] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
