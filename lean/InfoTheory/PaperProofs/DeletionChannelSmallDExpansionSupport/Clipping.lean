import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Appendix A. Use half-open, zero-based intervals. When the second
difference vanishes above scale R, adding a right endpoint to a window
of length ≥ R costs exactly as much as adding it to the full prefix. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {n R : ℕ} {F : ℕ → ℕ → ℝ}

def LocalIncrements (n R : ℕ) (F : ℕ → ℕ → ℝ) : Prop :=
  ∀ a b, a + R ≤ b → b < n →
    F a (b+1) - F a b - F (a+1) (b+1) + F (a+1) b = 0

theorem prefix_increment (h : LocalIncrements n R F) (a b : ℕ)
    (hab : a + R ≤ b) (hb : b < n) :
    F a (b+1) - F a b = F 0 (b+1) - F 0 b := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have ha : a + R ≤ b := by omega
    linarith [ih ha, h a b ha hb]

/-- The translate t starts at position t - 2R before clipping. -/
def window (F : ℕ → ℕ → ℝ) (n R t w : ℕ) :=
  F (t - 2*R) (min n (t + w - 2*R))

theorem window_step (h : LocalIncrements n R F) (t w : ℕ) (hw : R ≤ w) :
    window F n R t (w+1) - window F n R t w =
    F 0 (min n (t+1+w-2*R)) - F 0 (min n (t+w-2*R)) := by
  unfold window
  rw [show t + (w+1) = t+1+w by omega]
  by_cases ht : t ≤ 2*R
  · rw [Nat.sub_eq_zero_of_le ht]
  by_cases hb : t + w - 2*R < n
  · rw [min_eq_right (by omega : t+1+w-2*R ≤ n), min_eq_right hb.le,
      show t+1+w-2*R = t+w-2*R+1 by omega]
    exact prefix_increment h _ _ (by omega) hb
  rw [min_eq_left (by omega : n ≤ t+1+w-2*R), min_eq_left (by omega : n ≤ t+w-2*R)]
  simp

theorem window_sum_step (h : LocalIncrements n R F) (hz : F 0 0 = 0)
    (w : ℕ) (hw : R ≤ w) (hw' : w ≤ 2*R) :
    (∑ t ∈ range (n+2*R), window F n R t (w+1)) -
      (∑ t ∈ range (n+2*R), window F n R t w) = F 0 n := by
  rw [← sum_sub_distrib]
  simp_rw [window_step h _ _ hw]
  rw [sum_range_sub (fun t => F 0 (min n (t+w-2*R)))]
  rw [min_eq_left (by omega : n ≤ n+2*R+w-2*R), show 0+w-2*R = 0 by omega]
  simp [hz]

theorem clipped_telescoping (h : LocalIncrements n R F) (hz : F 0 0 = 0) (hr : 0 < R) :
    (∑ t ∈ range (n+2*R), (window F n R t (2*R) - window F n R t R)) / R = F 0 n := by
  let g := fun k => ∑ t ∈ range (n+2*R), window F n R t (R+k)
  have hg : (∑ k ∈ range R, (g (k+1) - g k)) = ∑ _k ∈ range R, F 0 n := by
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    exact window_sum_step h hz (R+k) (by omega) (by omega)
  rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul] at hg
  rw [sum_sub_distrib, div_eq_iff (by positivity : (R : ℝ) ≠ 0), mul_comm (F 0 n)]
  simpa only [g, two_mul, Nat.add_zero] using hg

open Lean in
run_cmd do
  for nm in #[``prefix_increment, ``window_step, ``window_sum_step, ``clipped_telescoping] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
