import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDualGrid

/-! # Product-grid size and penalty slope in distortion-ratio parameters -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private theorem axisRatio_le {D : ℚ × ℚ} {Dmax : ℚ} (hmax : 0 ≤ Dmax)
    (hD1 : 0 < D.1) (hD2 : 0 < D.2) :
    (Dmax : ℝ) / (D.1 : ℝ) ≤ (Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ) ∧
      (Dmax : ℝ) / (D.2 : ℝ) ≤ (Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ) := by
  have hm : (0 : ℝ) < min (D.1 : ℝ) (D.2 : ℝ) :=
    lt_min (Rat.cast_pos.mpr hD1) (Rat.cast_pos.mpr hD2)
  exact ⟨div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hmax) hm (min_le_left _ _),
    div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr hmax) hm (min_le_right _ _)⟩

theorem rationalDualProductGrid_card_bound {M Dmax γ : ℚ} {D : ℚ × ℚ}
    (hM : 0 ≤ M) (hD1 : 0 < D.1) (hD2 : 0 < D.2) (hmax : 0 ≤ Dmax) (hγ : 0 < γ) :
    let R := (Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ)
    (((rationalDualGrid M D.1 Dmax γ ×ˢ rationalDualGrid M D.2 Dmax γ).card : ℕ) : ℝ) ≤
      (2 + 16 * (M : ℝ) * (1 + R) / (γ : ℝ)) ^ 2 := by
  let R := (Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ)
  let S := 2 + 16 * (M : ℝ) * (1 + R) / (γ : ℝ)
  have hMr : (0 : ℝ) ≤ (M : ℝ) := Rat.cast_nonneg.mpr hM
  have hγr : (0 : ℝ) < (γ : ℝ) := Rat.cast_pos.mpr hγ
  have hmono {u v : ℝ} (h : u ≤ v) :
      2 + 16 * (M : ℝ) * (1 + u) / (γ : ℝ) ≤ 2 + 16 * (M : ℝ) * (1 + v) / (γ : ℝ) := by
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (mul_nonneg (by norm_num) hMr)) hγr.le
  obtain ⟨h₁, h₂⟩ := axisRatio_le hmax hD1 hD2
  have hs1 : ((rationalDualGrid M D.1 Dmax γ).card : ℝ) ≤ S :=
    (rationalDualGrid_card_bound hM hD1 hmax hγ).trans (hmono h₁)
  have hs2 : ((rationalDualGrid M D.2 Dmax γ).card : ℝ) ≤ S :=
    (rationalDualGrid_card_bound hM hD2 hmax hγ).trans (hmono h₂)
  change (_ : ℝ) ≤ S ^ 2
  rw [Finset.card_product, Nat.cast_mul, pow_two]
  exact mul_le_mul hs1 hs2 (by positivity) ((by positivity : (0 : ℝ) ≤
    ((rationalDualGrid M D.1 Dmax γ).card : ℝ)).trans hs1)

theorem rationalDualGrid_le {M D' Dmax γ q : ℚ} (hM : 0 ≤ M) (hD : 0 < D')
    (hq : q ∈ rationalDualGrid M D' Dmax γ) : (q : ℝ) ≤ (M : ℝ) / (D' : ℝ) := by
  apply dualGrid1D_le (M0 := (M : ℝ)) (D' := (D' : ℝ)) (Dmax := (Dmax : ℝ)) (γ := (γ : ℝ))
    (Rat.cast_nonneg.mpr hM) (Rat.cast_pos.mpr hD)
  rw [← rationalDualGrid_cast]
  exact Finset.mem_image.mpr ⟨q, hq, rfl⟩

theorem rationalDualSlope_le {M Dmax γ : ℚ} {D : ℚ × ℚ} (hM : 0 ≤ M)
    (hD1 : 0 < D.1) (hD2 : 0 < D.2) (hmax : 0 ≤ Dmax) {g : ℚ × ℚ}
    (hg : g ∈ rationalDualGrid M D.1 Dmax γ ×ˢ rationalDualGrid M D.2 Dmax γ) :
    (M : ℝ) + (g.1 : ℝ) * (Dmax : ℝ) + (g.2 : ℝ) * (Dmax : ℝ) ≤
      (M : ℝ) * (1 + 2 * ((Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ))) := by
  have hMr : (0 : ℝ) ≤ (M : ℝ) := Rat.cast_nonneg.mpr hM
  have hmaxr : (0 : ℝ) ≤ (Dmax : ℝ) := Rat.cast_nonneg.mpr hmax
  let R := (Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ)
  obtain ⟨h₁, h₂⟩ := axisRatio_le hmax hD1 hD2
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.mp hg
  have ha (x d : ℝ) (hx : x ≤ (M : ℝ) / d) (hd : (Dmax : ℝ) / d ≤ R) :
      x * (Dmax : ℝ) ≤ (M : ℝ) * R := by
    calc x * (Dmax : ℝ) ≤ (M : ℝ) / d * (Dmax : ℝ) := mul_le_mul_of_nonneg_right hx hmaxr
      _ = (M : ℝ) * ((Dmax : ℝ) / d) := by ring
      _ ≤ (M : ℝ) * R := mul_le_mul_of_nonneg_left hd hMr
  have hs1 := ha (g.1 : ℝ) (D.1 : ℝ) (rationalDualGrid_le hM hD1 hg1) h₁
  have hs2 := ha (g.2 : ℝ) (D.2 : ℝ) (rationalDualGrid_le hM hD2 hg2) h₂
  change _ ≤ (M : ℝ) * (1 + 2 * R)
  nlinarith only [hs1, hs2]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
