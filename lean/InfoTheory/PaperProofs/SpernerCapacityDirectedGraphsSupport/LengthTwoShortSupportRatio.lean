import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPoissonMean

/-! Compare the involution counts on a short-cycle support and the full support. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private def involutionDivisor (m : ℕ) : ℝ := (2 : ℝ) ^ (m / 2) * ((m / 2).factorial : ℝ)

private theorem involutionDivisor_pos (m : ℕ) : 0 < involutionDivisor m :=
  mul_pos (pow_pos (by norm_num) _) (by exact_mod_cast Nat.factorial_pos (m / 2))

/-- The exact number of involutions after the support has been chosen. -/
theorem lengthTwoCandidates_card_eq_falling (n m : ℕ) :
    ((lengthTwoCandidates n m).card : ℝ) = (n.descFactorial m : ℝ) / involutionDivisor m := by
  apply (eq_div_iff (involutionDivisor_pos m).ne').mpr
  rw [lengthTwoCandidates, Finset.card_product, Finset.card_attach, lengthTwoSupports,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.cast_mul, mul_assoc]
  have hCount : ((lengthTwoInvolutionCandidates (Fin m) m).card : ℝ) * involutionDivisor m = (m.factorial : ℝ) := by
    unfold involutionDivisor
    exact_mod_cast lengthTwoInvolutionCandidates_count (Fintype.card_fin m)
  rw [hCount, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]

/-- Extending the short support from `d` to `m` vertices contributes the
same falling-factorial growth at every permitted size. -/
theorem lengthTwoCandidates_short_support_ratio {n m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ m) (hn : 2 * m ≤ n) :
    ((lengthTwoCandidates n d).card : ℝ) * ((n : ℝ) / 2) ^ (m - d) ≤
      ((lengthTwoCandidates n m).card : ℝ) * (2 * (m : ℝ)) ^ (m - d) := by
  let t := m - d
  let q := m / 2 - d / 2
  let A := involutionDivisor d
  let B := involutionDivisor m
  have hA : 0 < A := involutionDivisor_pos d
  have hB : 0 < B := involutionDivisor_pos m
  have hq : q ≤ t := by unfold q t; omega
  have hFact : (m / 2).factorial = (d / 2).factorial * (m / 2).descFactorial q := by
    have he : m / 2 - q = d / 2 := by unfold q; omega
    rw [← he, Nat.factorial_mul_descFactorial (by unfold q; omega : q ≤ m / 2)]
  have hD : B ≤ A * (2 * (m : ℝ)) ^ t := by
    have hPow : m / 2 = d / 2 + q := by unfold q; omega
    have hF : ((m / 2).descFactorial q : ℝ) ≤ (m : ℝ) ^ q := by
      exact_mod_cast ((Nat.descFactorial_le_pow (m / 2) q).trans
        (Nat.pow_le_pow_left (Nat.div_le_self m 2) q))
    have hBexp : B = A * ((2 : ℝ) ^ q * ((m / 2).descFactorial q : ℝ)) := by
      unfold A B involutionDivisor
      rw [hFact, Nat.cast_mul, show (2 : ℝ) ^ (m / 2) = (2 : ℝ) ^ (d / 2) * (2 : ℝ) ^ q by rw [← pow_add, ← hPow]]
      ring
    calc
      _ = _ := hBexp
      _ ≤ A * ((2 : ℝ) ^ q * (m : ℝ) ^ q) := by gcongr
      _ = A * (2 * (m : ℝ)) ^ q := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by
        have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith) hq) hA.le
  have hTail : ((n : ℝ) / 2) ^ t ≤ ((n - d).descFactorial t : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc
      _ = ∏ _i ∈ Finset.range t, ((n : ℝ) / 2) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have h : n ≤ 2 * ((n - d) - i) := by unfold t at hi'; omega
        have h' : (n : ℝ) ≤ 2 * (((n - d) - i : ℕ) : ℝ) := by exact_mod_cast h
        linarith only [h']
  have hSplit : ((n - d).descFactorial t : ℝ) * (n.descFactorial d : ℝ) = (n.descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_mul_descFactorial (n := n) hd
  rw [lengthTwoCandidates_card_eq_falling, lengthTwoCandidates_card_eq_falling]
  change ((n.descFactorial d : ℝ) / A) * ((n : ℝ) / 2) ^ t ≤ ((n.descFactorial m : ℝ) / B) * (2 * (m : ℝ)) ^ t
  calc
    _ ≤ ((n.descFactorial d : ℝ) / A) * ((n - d).descFactorial t : ℝ) :=
      mul_le_mul_of_nonneg_left hTail (by positivity)
    _ = ((n.descFactorial m : ℝ) / B) * (B / A) := by rw [← hSplit]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hA).mpr (by simpa only [mul_comm] using hD)) (by positivity)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
