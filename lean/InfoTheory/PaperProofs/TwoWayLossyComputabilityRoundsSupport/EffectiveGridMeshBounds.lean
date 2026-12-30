import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPParameters
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPSize
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveGridComplexity

/-! # Uniform polynomial bounds on the rational meshes across the dual grid -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

set_option maxRecDepth 1600 in
/-- A single polynomial scale controls all mesh sizes at all rational dual grid points. -/
theorem rationalDualGrid_mesh_bound {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hd : 1 ≤ (k - 1) + (l - 1)) (M : ℚ) (hM : 0 < M) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {D : ℚ × ℚ} {Dmax γ : ℚ} (hD1 : 0 < D.1) (hD2 : 0 < D.2)
        (hmax : 0 ≤ Dmax) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {g : ℚ × ℚ},
        g ∈ rationalDualGrid M D.1 Dmax γ ×ˢ rationalDualGrid M D.2 Dmax γ →
        let K : ℚ := (k * l : ℕ)
        let ε := γ / (8 * K)
        let A := M + g.1 * Dmax + g.2 * Dmax
        let R := (Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ)
        let S := C * ((M * (1 + 2 * R) + 8) / (ε : ℝ)) ^ 43
        let m := rationalBernsteinMeshes k l A M ε
        (m.n : ℝ) + 1 ≤ S ∧ (m.N : ℝ) + 1 ≤ S ∧ 2 * (m.J : ℝ) + 1 ≤ S := by
  have hMr : (0 : ℝ) < (M : ℝ) := Rat.cast_pos.mpr hM
  obtain ⟨C, hC, hsize⟩ := mkBernsteinLPParams_size_bound hk hl hd (M : ℝ) hMr
  refine ⟨C, hC, ?_⟩
  intro D Dmax γ hD1 hD2 hmax hγ hγ1 g hg
  dsimp only
  let ε : ℚ := γ / (8 * ((k * l : ℕ) : ℚ))
  let A : ℚ := M + g.1 * Dmax + g.2 * Dmax
  have hK : (1 : ℝ) ≤ ((k * l : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hl
  have hε : (0 : ℝ) < (ε : ℝ) := by
    unfold ε
    push_cast
    positivity
  have hε1 : (ε : ℝ) ≤ 1 := by
    unfold ε
    push_cast
    rw [div_le_one (by positivity)]
    have hγ1' : (γ : ℝ) ≤ 1 := by exact_mod_cast hγ1
    simp only [Nat.cast_mul] at hK
    linarith
  obtain ⟨hg1, hg2⟩ := Finset.mem_product.mp hg
  have hA : (0 : ℝ) ≤ (A : ℝ) := by
    simp only [A, Rat.cast_add, Rat.cast_mul]
    exact add_nonneg
      (add_nonneg hMr.le (mul_nonneg (rationalDualGrid_nonneg hM.le hD1 hg1) (Rat.cast_nonneg.mpr hmax)))
      (mul_nonneg (rationalDualGrid_nonneg hM.le hD2 hg2) (Rat.cast_nonneg.mpr hmax))
  have hAup := rationalDualSlope_le hM.le hD1 hD2 hmax hg
  have hm := rationalBernsteinMeshes_eq hk hl hd hA hMr hε hε1
  obtain ⟨hn, hN, hJ, _, _⟩ := hsize hA hε hε1
  have hbound : C * (((A : ℝ) + 8) / (ε : ℝ)) ^ 43 ≤
      C * (((M : ℝ) * (1 + 2 * ((Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ))) + 8) / (ε : ℝ)) ^ 43 := by
    have hA' : (A : ℝ) ≤ (M : ℝ) * (1 + 2 * ((Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ))) := by
      simpa only [A, Rat.cast_add, Rat.cast_mul] using hAup
    have hq : 0 ≤ ((A : ℝ) + 8) / (ε : ℝ) := div_nonneg (by linarith only [hA]) hε.le
    have hle := div_le_div_of_nonneg_right (add_le_add hA' (le_refl (8 : ℝ))) hε.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hle 43) (zero_le_one.trans hC)
  have hn' := hn.trans hbound
  have hN' := hN.trans hbound
  have hJ' := hJ.trans hbound
  exact ⟨hm.2.1 ▸ hn', hm.2.2.1 ▸ hN', hm.2.2.2 ▸ hJ'⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
