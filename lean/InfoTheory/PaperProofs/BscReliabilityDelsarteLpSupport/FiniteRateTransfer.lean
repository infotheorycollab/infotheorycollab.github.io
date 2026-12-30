import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EqualWeightPruning
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EnergyPuncturing

/-! # Finite transfer to the optimal indexed-codebook error -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

theorem PeStar_le_SzStar {Y : Type*} [Fintype Y] (W : BinaryDMC Y) {n M : ℕ} :
    PeStar W n M ≤ SzStar W.zCoeff n M := by
  obtain ⟨C, hC⟩ := SzStar_attained W.zCoeff n M
  have hNonneg : ∀ D : Codebook n M, 0 ≤ Pe W D := by
    intro D
    by_cases hM : M = 0
    · simp [Pe, hM]
    · unfold Pe
      rw [dite_eq_right hM]
      apply mul_nonneg (by positivity)
      refine Finset.sum_nonneg fun y _ => ?_
      apply sub_nonneg.mpr
      apply Finset.sup'_le _ _
      intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      apply Finset.single_le_sum _ hi
      intro j _
      change 0 ≤ W.prodTrans (D j) y
      unfold BinaryDMC.prodTrans
      exact Finset.prod_nonneg fun t _ => by
        unfold BinaryDMC.trans
        split_ifs <;> first | exact W.P0_nonneg _ | exact W.P1_nonneg _
  have hBdd : BddBelow (Set.range (fun D : Codebook n M => Pe W D)) :=
    ⟨0, by rintro _ ⟨D, rfl⟩; exact hNonneg D⟩
  rw [hC]
  exact (csInf_le hBdd ⟨C, rfl⟩).trans (Pe_le_Sz W C)

/-- The pair-energy optimum at a size allowed by weight-class extraction
controls the ML error optimum at the original size. -/
theorem PeStar_lower_of_pruned_size {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M L : ℕ} (hM : 0 < M) (hL : 2 ≤ L)
    (hSize : (L : ℝ) ≤ (M : ℝ) / (2 * ((n : ℝ) + 1)))
    (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hκ₀ : (1 / 2 : ℝ) ≤ W.kappaW) (hκ₁ : W.kappaW ≤ 1) :
    (1 / (4 * (1 + ((n / 2 : ℕ) : ℝ)) ^ (2 * (Fintype.card Y - 1)))) *
      min (SzStar W.zCoeff n L) ((SzStar W.zCoeff n L / (L : ℝ)) ^ W.kappaW) ≤ PeStar W n M := by
  obtain ⟨C, hC⟩ := PeStar_attained W n M
  obtain ⟨e, hWeight, hError⟩ := exists_equal_weight_subcode_Pe_le W C hM (by omega) hSize
  let C' : Codebook n L := fun i => C (e i)
  let S := SzStar W.zCoeff n L
  let t := (1 + ((n / 2 : ℕ) : ℝ)) ^ (2 * (Fintype.card Y - 1))
  have ht : 0 < t := by unfold t; positivity
  have hFinite := (finite_sampled_pair_sum_converse W C' hL hz hz₁ hκ₀ hκ₁ hWeight).1
  have hEnergyNonneg (D : Codebook n L) : 0 ≤ Sz W.zCoeff D := by unfold Sz; positivity
  have hBdd : BddBelow (Set.range (fun D : Codebook n L => Sz W.zCoeff D)) :=
    ⟨0, by rintro _ ⟨D, rfl⟩; exact hEnergyNonneg D⟩
  have hE : S ≤ Sz W.zCoeff C' := csInf_le hBdd ⟨C', rfl⟩
  have hInf : 0 ≤ S := by
    obtain ⟨D, hD⟩ := SzStar_attained W.zCoeff n L
    unfold S
    rw [hD]
    exact hEnergyNonneg D
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hPow := Real.rpow_le_rpow (div_nonneg hInf hL₀.le) (div_le_div_of_nonneg_right hE hL₀.le)
    (show 0 ≤ W.kappaW by linarith)
  have hMain : (1 / (2 * t)) * min S ((S / (L : ℝ)) ^ W.kappaW) ≤ 2 * Pe W C :=
    (mul_le_mul_of_nonneg_left (min_le_min hE hPow) (by positivity)).trans (hFinite.trans hError)
  rw [hC]
  calc
    _ = (1 / 2 : ℝ) * ((1 / (2 * t)) * min S ((S / (L : ℝ)) ^ W.kappaW)) := by
      change (1 / (4 * t)) * min S ((S / (L : ℝ)) ^ W.kappaW) = _
      field_simp
      ring
    _ ≤ (1 / 2 : ℝ) * (2 * Pe W C) := mul_le_mul_of_nonneg_left hMain (by norm_num)
    _ = _ := by ring

theorem log2_rate_bound_of_error_lower {S M P d m κ : ℝ}
    (hS : 0 < S) (hM : 0 < M) (hd : 0 < d) (hm : 0 < m)
    (h : min S ((S / M) ^ κ) / d ≤ P) :
    -(1 / m) * log2 P ≤ log2 d / m +
      max (-(1 / m) * log2 S) (κ * (-(1 / m) * log2 S + log2 M / m)) := by
  let Q := (S / M) ^ κ
  have hQ : 0 < Q := Real.rpow_pos_of_pos (div_pos hS hM) _
  have hMin : 0 < min S Q := lt_min hS hQ
  have hLog := log2_le_log2 (div_pos hMin hd) h
  rw [log2_div hMin.ne' hd.ne'] at hLog
  rcases le_total S Q with hSQ | hQS
  · rw [min_eq_left hSQ] at hLog
    have hScaled := mul_le_mul_of_nonneg_left hLog (one_div_pos.mpr hm).le
    calc
      _ ≤ log2 d / m + -(1 / m) * log2 S := by
        simp only [div_eq_mul_inv, one_mul] at hScaled ⊢
        nlinarith only [hScaled]
      _ ≤ _ := add_le_add le_rfl (le_max_left _ _)
  · rw [min_eq_right hQS] at hLog
    unfold Q at hLog
    rw [log2_rpow (div_pos hS hM), log2_div hS.ne' hM.ne'] at hLog
    have hScaled := mul_le_mul_of_nonneg_left hLog (one_div_pos.mpr hm).le
    calc
      _ ≤ log2 d / m + κ * (-(1 / m) * log2 S + log2 M / m) := by
        simp only [div_eq_mul_inv, one_mul] at hScaled ⊢
        nlinarith only [hScaled]
      _ ≤ _ := add_le_add le_rfl (le_max_right _ _)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
