import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPIntermediateHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveInputBitBounds

/-! # Intermediate widths in the affine likelihood calculation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticHeightTrace

def simplexCoordinate {k l N : ℕ} (m : BernsteinSimplexNumerators k l N)
    (i : Fin ((k - 1) + (l - 1))) : ArithmeticHeightTrace ℚ :=
  binary id (· / ·) (rational ((m.val i).val : ℚ)) (rational N)

@[simp] theorem simplexCoordinate_result {k l N : ℕ} (m : BernsteinSimplexNumerators k l N)
    (i : Fin ((k - 1) + (l - 1))) :
    (simplexCoordinate m i).result = bernsteinSimplexPoint m i := rfl

private theorem simplexCoordinate_mem {k l N : ℕ} (m : BernsteinSimplexNumerators k l N)
    (i : Fin ((k - 1) + (l - 1))) :
    (simplexCoordinate m i).result ∈ (simplexCoordinate m i).registers := Set.mem_insert _ _

theorem simplexCoordinate_bounded {k l N H : ℕ} (hN : N ≤ 2 ^ H)
    (m : BernsteinSimplexNumerators k l N) (i : Fin ((k - 1) + (l - 1))) :
    (simplexCoordinate m i).bounded (2 * H) := by
  have hm := BernsteinRatHeight.natCast ((Nat.le_of_lt_succ (m.val i).isLt).trans hN)
  have hN' := BernsteinRatHeight.natCast hN
  rw [two_mul]
  exact binary_bounded ((rational_bounded hm).mono (Nat.le_add_right _ _))
    ((rational_bounded hN').mono (Nat.le_add_left _ _)) (hm.div hN')

def affineComplete {m : ℕ} (u : Fin (m - 1) → ArithmeticHeightTrace ℚ) (j : Fin m) :
    ArithmeticHeightTrace ℚ :=
  if hj : j.val < m - 1 then u ⟨j.val, hj⟩ else sub (rational 1) (sum u)

@[simp] theorem affineComplete_result {m : ℕ} (u : Fin (m - 1) → ArithmeticHeightTrace ℚ)
    (j : Fin m) :
    (affineComplete u j).result = rationalAffineComplete (fun i => (u i).result) j := by
  unfold affineComplete rationalAffineComplete
  split_ifs <;> rfl

private theorem affineComplete_mem {m : ℕ} (u : Fin (m - 1) → ArithmeticHeightTrace ℚ)
    (hu : ∀ i, (u i).result ∈ (u i).registers) (j : Fin m) :
    (affineComplete u j).result ∈ (affineComplete u j).registers := by
  unfold affineComplete
  split
  · exact hu _
  · exact sub_mem _ _

theorem affineComplete_bounded {m H : ℕ} (u : Fin (m - 1) → ArithmeticHeightTrace ℚ)
    (hu : ∀ i, (u i).bounded H) (hm : ∀ i, (u i).result ∈ (u i).registers) (j : Fin m) :
    (affineComplete u j).bounded ((m + 1) * (H + 1)) := by
  unfold affineComplete
  split
  · exact (hu _).mono
      ((Nat.le_succ H).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)))
  · have hs : (sum u).bounded ((m - 1) * (H + 1)) := by
      simpa only [Fintype.card_fin] using sum_bounded hu hm
    apply ((sub_bounded (rational_bounded BernsteinRatHeight.one) hs (rational_mem _) (sum_mem _))).mono
    have hmul := Nat.mul_le_mul_right (H + 1) (Nat.sub_le m 1)
    rw [Nat.succ_mul]
    omega

def affineLikelihood {k l N : ℕ} (p : Fin k × Fin l → ℚ) (m : BernsteinSimplexNumerators k l N)
    (x : Fin k) (y : Fin l) : ArithmeticHeightTrace ℚ :=
  mul (mul (rational (p (x, y)))
    (affineComplete (fun i => simplexCoordinate m (Fin.castAdd (l - 1) i)) x))
    (affineComplete (fun i => simplexCoordinate m (Fin.natAdd (k - 1) i)) y)

@[simp] theorem affineLikelihood_result {k l N : ℕ} (p : Fin k × Fin l → ℚ)
    (m : BernsteinSimplexNumerators k l N) (x : Fin k) (y : Fin l) :
    (affineLikelihood p m x y).result = rationalAffineLikelihood p (bernsteinSimplexPoint m) x y := by
  simp [affineLikelihood, rationalAffineLikelihood, mul, binary, rational, exact]

theorem affineLikelihood_bounded {k l N H B : ℕ} (hN : N ≤ 2 ^ H)
    (p : Fin k × Fin l → ℚ) (hp : ∀ z, BernsteinRatHeight (p z) B)
    (m : BernsteinSimplexNumerators k l N) (x : Fin k) (y : Fin l) :
    (affineLikelihood p m x y).bounded
      (B + (k + 1) * (2 * H + 1) + (l + 1) * (2 * H + 1)) := by
  have hx := affineComplete_bounded (fun i => simplexCoordinate m (Fin.castAdd (l - 1) i))
    (fun _ => simplexCoordinate_bounded hN m _) (fun _ => simplexCoordinate_mem m _) x
  have hy := affineComplete_bounded (fun i => simplexCoordinate m (Fin.natAdd (k - 1) i))
    (fun _ => simplexCoordinate_bounded hN m _) (fun _ => simplexCoordinate_mem m _) y
  exact mul_bounded (mul_bounded (rational_bounded (hp (x, y))) hx (rational_mem _)
    (affineComplete_mem _ (fun _ => simplexCoordinate_mem m _) x)) hy
    (mul_mem _ _) (affineComplete_mem _ (fun _ => simplexCoordinate_mem m _) y)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticHeightTrace
