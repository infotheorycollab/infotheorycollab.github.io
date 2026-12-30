import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveAffineInput
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDualGrid

/-! # Bit bounds for the rational data of each envelope LP -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset
open scoped BigOperators

theorem rationalAffineComplete_height {m B : ℕ} {u : Fin (m - 1) → ℚ}
    (h : ∀ i, BernsteinRatHeight (u i) B) (j : Fin m) :
    BernsteinRatHeight (rationalAffineComplete u j) ((m + 1) * (B + 1)) := by
  unfold rationalAffineComplete
  split_ifs with hj
  · exact (h _).mono (by nlinarith)
  · have hsum := BernsteinRatHeight.sum univ u (fun i _ => h i)
    refine (BernsteinRatHeight.one.sub hsum).mono ?_
    simp only [card_univ, Fintype.card_fin, zero_add]
    have hs := Nat.mul_le_mul_right (B + 1) (Nat.sub_le m 1)
    rw [Nat.add_mul]
    omega

theorem bernsteinSimplexPoint_height {k l N H : ℕ}
    (hN : N ≤ 2 ^ H) (m : BernsteinSimplexNumerators k l N)
    (i : Fin ((k - 1) + (l - 1))) :
    BernsteinRatHeight (bernsteinSimplexPoint m i) (2 * H) := by
  unfold bernsteinSimplexPoint
  rw [two_mul]
  exact (BernsteinRatHeight.natCast ((Nat.le_of_lt_succ (m.val i).isLt).trans hN)).div
    (BernsteinRatHeight.natCast hN)

theorem rationalAffineLikelihood_height {k l N H B : ℕ}
    {p : Fin k × Fin l → ℚ} (hp : ∀ xy, BernsteinRatHeight (p xy) B)
    (hN : N ≤ 2 ^ H) (m : BernsteinSimplexNumerators k l N) (x : Fin k) (y : Fin l) :
    BernsteinRatHeight (rationalAffineLikelihood p (bernsteinSimplexPoint m) x y)
      (B + (k + 1) * (2 * H + 1) + (l + 1) * (2 * H + 1)) := by
  unfold rationalAffineLikelihood
  exact ((hp (x, y)).mul
    (rationalAffineComplete_height (fun i => bernsteinSimplexPoint_height hN m _) x)).mul
    (rationalAffineComplete_height (fun i => bernsteinSimplexPoint_height hN m _) y)

theorem rationalDualGrid_height {M D' Dmax γ g : ℚ} {B H : ℕ}
    (hM : BernsteinRatHeight M B) (hD : BernsteinRatHeight D' B)
    (hsub : rationalDualSubdivisions M D' Dmax γ ≤ 2 ^ H)
    (hg : g ∈ rationalDualGrid M D' Dmax γ) :
    BernsteinRatHeight g (2 * H + 2 * B) := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
  have hi' : i ≤ rationalDualSubdivisions M D' Dmax γ :=
    Nat.le_of_lt_succ (mem_range.mp hi)
  unfold rationalDualPoint
  rw [two_mul, two_mul]
  exact ((BernsteinRatHeight.natCast (hi'.trans hsub)).div (BernsteinRatHeight.natCast hsub)).mul (hM.div hD)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
