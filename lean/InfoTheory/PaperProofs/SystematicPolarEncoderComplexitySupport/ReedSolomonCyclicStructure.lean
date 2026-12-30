import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonCyclicShift
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonCauchyMinors

/-! The exact finite-field structure of the actual systematic parity map. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The two Cauchy formulas, cyclic square, full-rank square minors, and
rank-one displacement all use the same even-to-odd systematic map. -/
theorem reedSolomon_cyclic_structure {F : Type*} [Field F] {k : ℕ} {ξ : F}
    (hk : 0 < k) (hξ : IsPrimitiveRoot ξ (2 * k)) (hChar : ((2 * k : ℕ) : F) ≠ 0) :
    let T := reedSolomonCyclicMap k ξ
    let ω := ξ ^ 2
    let Ω := Matrix.diagonal (fun b : Fin k => ω ^ b.val)
    (∀ a b : Fin k,
      T a b = (-2 : F) / ((k : F) * (ξ ^ (2 * ((a.val : ℤ) - b.val) + 1) - 1)) ∧
      T a b = (-2 : F) * ω ^ b.val / ((k : F) * (ξ * ω ^ a.val - ω ^ b.val))) ∧
    T * T = reedSolomonCyclicShift hk ∧
    (∀ l : ℕ, ∀ a b : Fin l ↪ Fin k, (T.submatrix a b).det ≠ 0) ∧
    (ξ • (Ω * T) - T * Ω = fun _ b => ((-2 : F) / (k : F)) * ω ^ b.val) ∧
    (ξ • (Ω * T) - T * Ω).rank = 1 := by
  have hK : (k : F) ≠ 0 := by
    intro hz
    apply hChar
    rw [Nat.cast_mul, hz, mul_zero]
  exact ⟨fun a b => ⟨reedSolomon_cyclic_cauchy_circulant hk hξ hChar a b,
    reedSolomon_cyclic_cauchy_entry hk hξ hChar a b⟩,
    reedSolomon_cyclic_square_shift hk hξ hK,
    fun _ => reedSolomon_cyclic_square_minor_ne_zero hk hξ hChar,
    reedSolomon_cyclic_displacement hk hξ hChar,
    reedSolomon_cyclic_displacement_rank hk hξ hChar⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
