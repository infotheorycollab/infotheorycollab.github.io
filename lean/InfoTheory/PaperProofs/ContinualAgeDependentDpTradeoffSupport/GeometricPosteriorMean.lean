import InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoffSupport.Proposition1_GeneralM

/-!
# Distinct posterior-mean release labels

For adjacent geometric labels the posterior change reweights the upper and lower count
ranges by two ordered factors. A strictly positive prior makes the mean strictly increase,
so the previous geometric label can be recovered from its released posterior mean.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff

/-- The posterior mean associated with a clipped geometric release label. -/
noncomputable def geomPosteriorMean (m : ℕ) (E : ℝ)
    (p : Fin (m + 1) → ℝ) (y : Fin (m + 1)) : ℝ :=
  (∑ q, (q.val : ℝ) * (p q * kGeo m E q y)) / (∑ q, p q * kGeo m E q y)

private noncomputable def geomColScale (m : ℕ) (E : ℝ) (y : Fin (m + 1)) : ℝ :=
  if y.val = 0 ∨ y.val = m then E / (E + 1) else (E - 1) / (E + 1)

private lemma geomColScale_pos {m : ℕ} {E : ℝ} (hE : 1 < E) (y : Fin (m + 1)) :
    0 < geomColScale m E y := by
  unfold geomColScale
  have hE0 : 0 < E := by linarith
  have hE1 : 0 < E - 1 := by linarith
  split_ifs <;> positivity

private lemma kGeo_eq_scaled_kms {m : ℕ} (E : ℝ) (q y : Fin (m + 1)) :
    kGeo m E q y = geomColScale m E y * kmsMatrix m E q y := by
  unfold kGeo geomColScale kmsMatrix
  simp only [Matrix.of_apply]
  by_cases hy0 : y.val = 0
  · simp only [hy0, true_or, ite_true, Nat.cast_zero, sub_zero, Int.natAbs_natCast]
  · by_cases hym : y.val = m
    · have hm0 : m ≠ 0 := fun hm => hy0 (hym.trans hm)
      have hq : Int.natAbs ((q.val : ℤ) - (m : ℤ)) = m - q.val := by omega
      simp [hym, hm0, hq]
    · simp [hy0, hym]

private lemma mean_eq_unscaled {m : ℕ} {E : ℝ} (hE : 1 < E)
    (p : Fin (m + 1) → ℝ) (y : Fin (m + 1)) :
    geomPosteriorMean m E p y =
      (∑ q, (q.val : ℝ) * (p q * kmsMatrix m E q y)) / (∑ q, p q * kmsMatrix m E q y) := by
  unfold geomPosteriorMean
  simp_rw [kGeo_eq_scaled_kms]
  have hnum (q : Fin (m + 1)) :
      (q.val : ℝ) * (p q * (geomColScale m E y * kmsMatrix m E q y)) =
        geomColScale m E y * ((q.val : ℝ) * (p q * kmsMatrix m E q y)) := by ring
  have hden (q : Fin (m + 1)) :
      p q * (geomColScale m E y * kmsMatrix m E q y) =
        geomColScale m E y * (p q * kmsMatrix m E q y) := by ring
  simp_rw [hnum, hden, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (geomColScale_pos hE y).ne'

private lemma kms_adjacent_col {m : ℕ} {E : ℝ} (hE : 1 < E) (q : Fin (m + 1)) (y : Fin m) :
    kmsMatrix m E q y.succ =
      (if q.val ≤ y.val then E⁻¹ else E) * kmsMatrix m E q y.castSucc := by
  have hE0 : E ≠ 0 := by linarith
  simp only [kmsMatrix, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
  split_ifs with hy
  · have hz :
        -((Int.natAbs ((q.val : ℤ) - ((y.val + 1 : ℕ) : ℤ)) : ℕ) : ℤ) =
          -1 - (Int.natAbs ((q.val : ℤ) - (y.val : ℤ)) : ℤ) := by omega
    rw [hz, sub_eq_add_neg, zpow_add₀ hE0, zpow_neg_one]
  · have hz :
        -((Int.natAbs ((q.val : ℤ) - ((y.val + 1 : ℕ) : ℤ)) : ℕ) : ℤ) =
          1 - (Int.natAbs ((q.val : ℤ) - (y.val : ℤ)) : ℤ) := by omega
    rw [hz, sub_eq_add_neg, zpow_add₀ hE0, zpow_one]

/-- The posterior-mean output identifies the original geometric label, for any strictly
positive prior on the whole count alphabet. -/
theorem geomPosteriorMean_strictMono {m : ℕ} {E : ℝ} (hE : 1 < E)
    (p : Fin (m + 1) → ℝ) (hp : ∀ q, 0 < p q) : StrictMono (geomPosteriorMean m E p) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro y
  rw [mean_eq_unscaled hE, mean_eq_unscaled hE]
  let w (q : Fin (m + 1)) := p q * kmsMatrix m E q y.castSucc
  let w' (q : Fin (m + 1)) := p q * kmsMatrix m E q y.succ
  let lo := (Finset.univ : Finset (Fin (m + 1))).filter fun q => q.val ≤ y.val
  let hi := (Finset.univ : Finset (Fin (m + 1))).filter fun q => ¬q.val ≤ y.val
  let l := ∑ q ∈ lo, w q
  let h := ∑ q ∈ hi, w q
  let a := ∑ q ∈ lo, (q.val : ℝ) * w q
  let b := ∑ q ∈ hi, (q.val : ℝ) * w q
  have hwp (q : Fin (m + 1)) : 0 < w q :=
    mul_pos (hp q) (zpow_pos (by linarith : 0 < E) _)
  have hpos (s : Finset (Fin (m + 1))) (hs : s.Nonempty) : 0 < ∑ q ∈ s, w q :=
    Finset.sum_pos (fun q _ => hwp q) hs
  have hl : 0 < l := hpos lo ⟨y.castSucc, by simp [lo]⟩
  have hh : 0 < h := hpos hi ⟨y.succ, by simp [hi]⟩
  have ha : a ≤ (y.val : ℝ) * l := by
    dsimp only [a, l]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ (hwp _).le
    exact_mod_cast (Finset.mem_filter.mp hq).2
  have hb : ((y.val : ℝ) + 1) * h ≤ b := by
    dsimp only [b, h]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ (hwp _).le
    have hq' : y.val + 1 ≤ q.val := Nat.succ_le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hq).2)
    exact_mod_cast hq'
  have hsum (f : Fin (m + 1) → ℝ) : ∑ q, f q = (∑ q ∈ lo, f q) + ∑ q ∈ hi, f q :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hw_eq (q : Fin (m + 1)) :
      w' q = (if q.val ≤ y.val then E⁻¹ else E) * w q := by
    dsimp [w', w]
    rw [kms_adjacent_col hE]
    ring
  have hw_num (g : Fin (m + 1) → ℝ) :
      ∑ q, g q * w' q = E⁻¹ * (∑ q ∈ lo, g q * w q) + E * (∑ q ∈ hi, g q * w q) := by
    rw [hsum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [hw_eq, ite_eq_left (Finset.mem_filter.mp hq).2]
      ring
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [hw_eq, ite_eq_right (Finset.mem_filter.mp hq).2]
      ring
  have hnum : ∑ q, (q.val : ℝ) * w q = a + b := hsum _
  have hden : ∑ q, w q = l + h := hsum _
  have hnum' : ∑ q, (q.val : ℝ) * w' q = E⁻¹ * a + E * b := hw_num _
  have hden' : ∑ q, w' q = E⁻¹ * l + E * h := by simpa only [one_mul] using hw_num (fun _ => 1)
  change (∑ q, (q.val : ℝ) * w q) / (∑ q, w q) <
    (∑ q, (q.val : ℝ) * w' q) / (∑ q, w' q)
  rw [hnum, hden, hnum', hden', div_lt_div_iff₀ (by linarith) (by positivity)]
  have hcross : 0 < b * l - a * h := by
    have hla := mul_le_mul_of_nonneg_right ha hh.le
    have hhb := mul_le_mul_of_nonneg_right hb hl.le
    nlinarith [mul_pos hl hh]
  have he : E⁻¹ < E := (inv_lt_one_of_one_lt₀ hE).trans hE
  have hstrict := mul_pos (sub_pos.mpr he) hcross
  nlinarith only [hstrict]

end InfoTheory.PaperProofs.ContinualAgeDependentDpTradeoff
