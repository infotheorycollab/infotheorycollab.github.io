import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

/-! The rate projection in Theorem 1. A and B are the two individual
cuts, T is the larger of the two sum cuts. -/
namespace RateLP

def feasible (A B T x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ A ≤ x+y ∧ B ≤ x+z ∧ T ≤ x+y+z

def common (c u v : ℝ) := min c (min u c + min v c)
def left (c u v : ℝ) := common c u v - min v c
def right (c u v : ℝ) := common c u v - min u c
def overlap (c u v : ℝ) := min u c + min v c - common c u v
def value (c u v A B T : ℝ) :=
  left c u v * A + right c u v * B + overlap c u v * T

variable {c u v A B T x y z : ℝ}

theorem multipliers (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ left c u v ∧ 0 ≤ right c u v ∧ 0 ≤ overlap c u v := by
  have h₁ := le_min hu hc
  have h₂ := le_min hv hc
  unfold left right overlap common
  exact ⟨sub_nonneg.mpr (le_min (min_le_right _ _) (le_add_of_nonneg_left h₁)),
    sub_nonneg.mpr (le_min (min_le_right _ _) (le_add_of_nonneg_right h₂)),
    sub_nonneg.mpr (min_le_right _ _)⟩

theorem lower (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : feasible A B T x y z) : value c u v A B T ≤ c*x + u*y + v*z := by
  obtain ⟨hx,hy,hz,hA,hB,hT⟩ := h
  obtain ⟨hl,hr,ho⟩ := multipliers hc hu hv
  calc
    _ ≤ value c u v (x+y) (x+z) (x+y+z) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA hl)
        (mul_le_mul_of_nonneg_left hB hr)) (mul_le_mul_of_nonneg_left hT ho)
    _ = common c u v*x + min u c*y + min v c*z := by
      unfold value left right overlap
      ring
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hx)
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hy))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hz)

theorem attain (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : A ≤ T) (hb : B ≤ T) (ht : T ≤ A+B) :
    ∃ x y z, feasible A B T x y z ∧ c*x + u*y + v*z = value c u v A B T := by
  unfold value left right overlap common
  rcases le_total (u+v) c with h|h
  · refine ⟨0,A,B,?_,?_⟩
    · unfold feasible
      exact ⟨le_rfl,hA,hB,by linarith,by linarith,by linarith⟩
    · rw [min_eq_left (show u ≤ c by linarith), min_eq_left (show v ≤ c by linarith),
        min_eq_right h]
      ring
  rcases le_total c u with h₁|h₁ <;> rcases le_total c v with h₂|h₂
  · refine ⟨T,0,0,?_,?_⟩
    · unfold feasible
      exact ⟨hA.trans ha,le_rfl,le_rfl,by linarith,by linarith,by linarith⟩
    · rw [min_eq_right h₁,min_eq_right h₂,min_eq_left (show c ≤ c+c by linarith)]
      ring
  · refine ⟨A,0,T-A,?_,?_⟩
    · unfold feasible
      exact ⟨hA,le_rfl,sub_nonneg.mpr ha,by linarith,by linarith,by linarith⟩
    · rw [min_eq_right h₁,min_eq_left h₂,min_eq_left (show c ≤ c+v by linarith)]
      ring
  · refine ⟨B,T-B,0,?_,?_⟩
    · unfold feasible
      exact ⟨hB,sub_nonneg.mpr hb,le_rfl,by linarith,by linarith,by linarith⟩
    · rw [min_eq_left h₁,min_eq_right h₂,min_eq_left (show c ≤ u+c by linarith)]
      ring
  · refine ⟨A+B-T,T-B,T-A,?_,?_⟩
    · unfold feasible
      exact ⟨sub_nonneg.mpr ht,sub_nonneg.mpr hb,sub_nonneg.mpr ha,
        by linarith,by linarith,by linarith⟩
    · rw [min_eq_left h₁,min_eq_left h₂,min_eq_left h]
      ring

end RateLP

open Lean in
run_cmd do
  for n in #[``RateLP.multipliers, ``RateLP.lower, ``RateLP.attain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
