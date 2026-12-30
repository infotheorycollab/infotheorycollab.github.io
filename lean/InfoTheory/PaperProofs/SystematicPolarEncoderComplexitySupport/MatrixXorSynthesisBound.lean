import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PaddedXorSynthesis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A uniform exact circuit bound for the binary matrices in the polar fiber decomposition. -/

open Matrix

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem square_le_two_pow {s : ℕ} (hs : 4 ≤ s) : (s : ℝ) ^ 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have hs' : (4 : ℝ) ≤ s := by exact_mod_cast hs
    have hstep : ((s : ℝ) + 1) ^ 2 ≤ 2 * (s : ℝ) ^ 2 := by
      nlinarith only [hs', sq_nonneg ((s : ℝ) - 4)]
    rw [Nat.cast_succ]
    calc
      _ ≤ 2 * (s : ℝ) ^ 2 := hstep
      _ ≤ 2 * (2 : ℝ) ^ s := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ, mul_comm]

/-- For row and column counts totaling (2^s), the block-table construction
achieves the printed asymptotic coefficient with an explicit finite cutoff. -/
theorem matrix_xorGateComplexity_le_fiber {s p q : ℕ} (hs : 12 ≤ s) (hpq : p + q = 2 ^ s)
    (A : Matrix (Fin p) (Fin q) (ZMod 2)) :
    (xorGateComplexity (fun x => A *ᵥ x) : ℝ) ≤ ((2 : ℝ) ^ s) ^ 2 / (s : ℝ) := by
  let k := s / 2
  let b := q / k + 1
  have hk₀ : 0 < k := by dsimp [k]; omega
  have hk₁ : s ≤ 3 * k := by dsimp [k]; omega
  have hk₂ : k + k ≤ s := by dsimp [k]; omega
  have hcover : q ≤ b * k := by
    calc
      q = k * (q / k) + q % k := (Nat.div_add_mod q k).symm
      _ ≤ k * (q / k) + k := Nat.add_le_add_left (Nat.mod_lt _ hk₀).le _
      _ = b * k := by dsimp [b]; ring
  obtain ⟨c, hc⟩ := matrix_circuit_of_padded_blocks A hcover
  have hCost : xorGateComplexity (fun x => A *ᵥ x) ≤ b * (2 ^ k - 1) + p * b :=
    Nat.sInf_le ⟨c,hc⟩
  let N : ℝ := 2 ^ s
  let U := Real.sqrt N
  have hN : 0 < N := by dsimp [N]; positivity
  have hU : 0 ≤ U := Real.sqrt_nonneg N
  have hU₂ : U ^ 2 = N := Real.sq_sqrt hN.le
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hPq : (p : ℝ) + (q : ℝ) = N := by dsimp [N]; exact_mod_cast hpq
  have hP : (p : ℝ) ≤ N := by linarith only [hPq, Nat.cast_nonneg (α := ℝ) q]
  have hQ : (q : ℝ) ≤ N := by linarith only [hPq, Nat.cast_nonneg (α := ℝ) p]
  have hPQ : 4 * (p : ℝ) * (q : ℝ) ≤ N ^ 2 := by
    rw [← hPq]
    nlinarith only [sq_nonneg ((p : ℝ) - (q : ℝ))]
  have hPow : (2 : ℝ) ^ k ≤ U := by
    apply Real.le_sqrt_of_sq_le
    rw [pow_two, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hk₂
  have hSqrtS : (s : ℝ) ≤ U := Real.le_sqrt_of_sq_le (square_le_two_pow (by omega))
  have hUbig : (20 : ℝ) ≤ U := by
    apply Real.le_sqrt_of_sq_le
    calc
      (20 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 12 := by norm_num
      _ ≤ N := pow_le_pow_right₀ (by norm_num) hs
  have hB : (b : ℝ) ≤ 3 * (q : ℝ) / s + 1 := by
    have hCast : (s : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hk₁
    have hDiv : ((q / k : ℕ) : ℝ) * k ≤ q := by exact_mod_cast Nat.div_mul_le_self q k
    have hbdiv : ((q / k : ℕ) : ℝ) ≤ 3 * (q : ℝ) / s := by
      apply (le_div_iff₀ hs₀).mpr
      calc
        _ ≤ ((q / k : ℕ) : ℝ) * (3 * (k : ℝ)) := mul_le_mul_of_nonneg_left hCast (by positivity)
        _ ≤ _ := by linarith only [hDiv]
    simpa only [b, Nat.cast_add, Nat.cast_one] using add_le_add hbdiv (le_rfl : (1 : ℝ) ≤ 1)
  have hGateCast : (xorGateComplexity (fun x => A *ᵥ x) : ℝ) ≤
      (b : ℝ) * ((2 : ℝ) ^ k + (p : ℝ)) := by
    have hNat := hCost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left b (Nat.sub_le (2 ^ k) 1)) (p * b))
    have hReal : (xorGateComplexity (fun x => A *ᵥ x) : ℝ) ≤
        (b : ℝ) * (2 : ℝ) ^ k + (p : ℝ) * b := by exact_mod_cast hNat
    linarith only [hReal, show (b : ℝ) * ((2 : ℝ) ^ k + (p : ℝ)) =
      (b : ℝ) * (2 : ℝ) ^ k + (p : ℝ) * b by ring]
  have hUscaled : U ≤ N / 20 := by
    have hu := mul_le_mul_of_nonneg_right hUbig hU
    nlinarith only [hu, hU₂]
  have hExtra : (3 * (q : ℝ) + (s : ℝ)) * U + (s : ℝ) * (p : ℝ) ≤ N ^ 2 / 4 := by
    calc
      _ ≤ (3 * N + U) * U + U * N := by gcongr
      _ = 4 * N * U + N := by nlinarith only [hU₂]
      _ ≤ 5 * N * U := by
        have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ U by linarith) hN.le
        linarith only [hm]
      _ ≤ 5 * N * (N / 20) := mul_le_mul_of_nonneg_left hUscaled (by positivity)
      _ = _ := by ring
  have hFinal : (3 * (q : ℝ) / s + 1) * (U + p) ≤ N ^ 2 / s := by
    apply (le_div_iff₀ hs₀).mpr
    have ht : (3 * (q : ℝ) / s + 1) * (U + p) * s =
        3 * (q : ℝ) * p + ((3 * (q : ℝ) + s) * U + (s : ℝ) * p) := by
      field_simp
      ring
    rw [ht]
    linarith only [hPQ, hExtra, mul_comm (q : ℝ) p]
  calc
    _ ≤ (b : ℝ) * ((2 : ℝ) ^ k + (p : ℝ)) := hGateCast
    _ ≤ (3 * (q : ℝ) / s + 1) * (U + p) :=
      mul_le_mul hB (add_le_add hPow le_rfl) (by positivity) (by positivity)
    _ ≤ _ := hFinal

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
