import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinWork
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPParameters

/-! # Counted evaluation of the rational Bernstein mesh parameters -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
namespace ArithmeticWork

private def onPower (x : ArithmeticWork ℚ) (n : ℕ) : ArithmeticWork ℚ :=
  ⟨(power x.result n).result, x.steps + (power x.result n).steps⟩

/-- Evaluate the exact mesh formulas, with casts, ceilings and comparisons as primitive
operations. The constants involving alphabet sizes are fixed before this routine. -/
def chooseMeshes (k l : ℕ) (A M ε : ℚ) : ArithmeticWork RationalBernsteinMeshes :=
  let d : ℚ := ((k - 1) + (l - 1) : ℕ)
  let eta := binary min (exact (1 / 4 : ℚ)) (binary (· / ·) (power ε 2)
    (binary (· * ·) (exact (1024 * ((k + l : ℕ) : ℚ)))
      (onPower (binary (· + ·) (exact A) (exact 8)) 2)))
  let α := binary (· / ·) (exact ε) (exact (16 * (d + 1)))
  let ρ := binary (· / ·) eta (exact (4 * (d + 1) ^ 2))
  let B0 := binary (· * ·) (binary (· * ·) (exact M) (exact ((46 : ℚ) ^ 3)))
    (unary Inv.inv (onPower ρ 3))
  let τ := binary min (binary (· / ·) (exact ε) (exact 16))
    (binary (· / ·) α (exact (2 * d)))
  let n := binary max (exact (2 : ℕ)) (unary Nat.ceil (onPower (binary (· / ·)
    (binary (· * ·) (binary (· * ·) (exact 3) B0) (exact (d + 1))) τ) 2))
  let U := binary (· + ·) (exact M) (exact 1)
  let nQ := unary (fun x : ℕ => (x : ℚ)) n
  let common := binary (· * ·) (exact (32 : ℚ)) U
  let N1 := unary Nat.ceil (binary (· / ·)
    (binary (· * ·) (binary (· * ·) common nQ) (exact d)) (exact ε))
  let N2 := unary Nat.ceil (binary (· / ·) (exact 1) (binary (· * ·) (exact 2) eta))
  let N3 := unary Nat.ceil (binary (· / ·)
    (binary (· * ·) (binary (· * ·) common (onPower nQ 3)) (exact (d ^ 3))) α)
  let J := binary max (exact (1 : ℕ)) (unary Nat.ceil (binary (· / ·)
    (binary (· * ·) (binary (· * ·) common (onPower nQ 2)) (exact (d ^ 2))) α))
  let N := binary max (exact (1 : ℕ)) (binary max N1 (binary max N2 N3))
  ⟨⟨eta.result, n.result, N.result, J.result⟩, eta.steps + n.steps + N.steps + J.steps⟩

@[simp] theorem chooseMeshes_result (k l : ℕ) (A M ε : ℚ) :
    (chooseMeshes k l A M ε).result = rationalBernsteinMeshes k l A M ε := by
  simp [chooseMeshes, rationalBernsteinMeshes, onPower, binary, unary, exact, zpow_neg, inv_pow]

theorem chooseMeshes_steps (k l : ℕ) (A M ε : ℚ) :
    (chooseMeshes k l A M ε).steps ≤ 180 := by
  norm_num [chooseMeshes, onPower, binary, unary, exact]

end ArithmeticWork
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
