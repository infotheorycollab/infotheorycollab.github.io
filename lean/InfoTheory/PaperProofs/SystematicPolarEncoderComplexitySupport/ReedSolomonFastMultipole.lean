import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedSolomonMultipoleCircuit
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleSizeBound

/-! The complex Reed–Solomon fast-multipole approximation and its two norm bounds. -/

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem reedSolomon_hierarchical_circuit_error {k B D m p : ℕ}
    (hK : k = dyadicLevelBoxes D * B) (hp : 1 ≤ p) (hLo : p ≤ B) (hHi : B ≤ 2 * p)
    (hDepth : D + 1 ≤ m) :
    ∃ A : Matrix (Fin k) (Fin k) ℂ, ∃ n ≤ 27 * k * p,
      HasMultiplyAddCircuit (fun v => A *ᵥ v) n ∧
        ‖reedSolomonCyclicMap k (reedSolomonCircleRoot k) - A‖ ≤ 3 * (m : ℝ) * (3 / 5 : ℝ) ^ p := by
  subst k
  let hB : 0 < B := (lt_of_lt_of_le Nat.zero_lt_one hp).trans_le hLo
  obtain ⟨n,hn,hC⟩ := reedSolomonDyadic_has_circuit (D := D) hp hLo hHi
  exact ⟨reedSolomonDyadicApproximation (D := D) p hB,n,hn,hC,
    reedSolomonDyadicApproximation_operator_error p m hB hDepth⟩

private theorem reedSolomon_order_circuit {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    let k := 2 ^ m
    let T := reedSolomonCyclicMap k (reedSolomonCircleRoot k)
    let p := multipoleOrder m ε
    ∃ A : Matrix (Fin k) (Fin k) ℂ, ∃ n ≤ 27 * k * p,
      HasMultiplyAddCircuit (fun v => A *ᵥ v) n ∧ ‖T - A‖ ≤ ε := by
  dsimp only
  let k := 2 ^ m
  let T := reedSolomonCyclicMap k (reedSolomonCircleRoot k)
  let p := multipoleOrder m ε
  let l := max 2 (Nat.clog 2 p)
  let B := 2 ^ l
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hErr := multipoleOrder_error_le (show 0 < m by omega) hε.1
  change 3 * (m : ℝ) * (3 / 5 : ℝ) ^ p ≤ ε at hErr
  have hp : 2 ≤ p := by
    by_contra! h
    have he : p = 0 ∨ p = 1 := by omega
    rcases he with he | he <;> rw [he] at hErr <;> norm_num at hErr <;> linarith only [hErr, hε.2, hmR]
  have ⟨hLo,hHi⟩ := multipole_leaf_size_bounds hp
  change p ≤ B at hLo
  change B ≤ 2 * p at hHi
  by_cases hDeep : l + 3 ≤ m
  · let D := m - (l + 3)
    have hSize : k = dyadicLevelBoxes D * B := by
      have he : (3 + D) + l = m := by dsimp [D]; omega
      change (2 : ℕ) ^ m = ((2 : ℕ) ^ 3 * 2 ^ D) * 2 ^ l
      rw [← pow_add, ← pow_add, he]
    have hDepth : D + 1 ≤ m := by dsimp [D]; omega
    obtain ⟨A,n,hn,hA,hApprox⟩ := reedSolomon_hierarchical_circuit_error hSize
      (show 1 ≤ p by omega) hLo hHi hDepth
    exact ⟨A,n,hn,hA,hApprox.trans hErr⟩
  · have hSmall : k < 8 * B := by
      change 2 ^ m < 8 * 2 ^ l
      rw [show 8 = 2 ^ 3 by decide, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    refine ⟨T,k ^ 2,?_ ,?_ ,?_⟩
    · calc
        _ ≤ 16 * k * p := multipole_direct_budget_le hSmall hHi
        _ = 16 * (k * p) := by ring
        _ ≤ 27 * (k * p) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    · simpa only [Fintype.card_fin, pow_two] using matrix_hasMultiplyAddCircuit_direct T
    · change ‖T - T‖ ≤ ε
      simp [hε.1.le]

/-- The actual systematic complex Reed–Solomon map is unitary and has an
    explicit linear circuit approximation with both prescribed tolerances. -/
theorem reedSolomon_cyclic_fastMultipole {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    let k := 2 ^ m
    let T := reedSolomonCyclicMap k (reedSolomonCircleRoot k)
    Tᴴ * T = 1 ∧ ‖T‖ = 1 ∧ Real.sqrt (∑ a, ∑ b, ‖T a b‖ ^ 2) = Real.sqrt k ∧
      ∃ A : Matrix (Fin k) (Fin k) ℂ, ∃ n : ℕ,
        (n : ℝ) ≤ reedSolomonMultipoleGateConstant * (k : ℝ) *
          (Real.log (1 / ε) + Real.log (Real.log (k : ℝ))) ∧
        HasMultiplyAddCircuit (fun v => A *ᵥ v) n ∧
        ‖T - A‖ ≤ ε ∧
        Real.sqrt (∑ a, ∑ b, ‖(T - A) a b‖ ^ 2) / Real.sqrt (∑ a, ∑ b, ‖T a b‖ ^ 2) ≤ ε := by
  dsimp only
  let k := (2 : ℕ) ^ m
  let T := reedSolomonCyclicMap k (reedSolomonCircleRoot k)
  have hk : 0 < k := by dsimp [k]; positivity
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hξ := reedSolomonCircleRoot_primitive hk
  refine ⟨reedSolomon_cyclic_conjTranspose_mul_self hk hξ, reedSolomon_cyclic_l2_norm hk hξ, ?_, ?_⟩
  · rw [reedSolomon_cyclic_frobenius_energy hk hξ]
  · obtain ⟨A,n,hn,hCircuit,hErr⟩ := reedSolomon_order_circuit hm hε
    refine ⟨A,n,?_,hCircuit,hErr,?_⟩
    · simpa only [Nat.cast_pow, Nat.cast_ofNat] using reedSolomon_multipole_size_bound hm hε hn
    · rw [reedSolomon_cyclic_frobenius_energy hk hξ]
      exact (by simpa only [Fintype.card_fin] using complexMatrix_relative_frobenius_le (T - A) :
        Real.sqrt (∑ a, ∑ b, ‖(T - A) a b‖ ^ 2) / Real.sqrt k ≤ ‖T - A‖).trans hErr

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
