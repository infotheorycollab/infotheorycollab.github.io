import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateProgramBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveGridMeshBounds

/-! # One scale for the fixed-alphabet grid and LP dimensions -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
namespace RationalTwoWayInput

/-- A common integer upper bound on the grid subdivisions and the three mesh sizes. -/
structure GridMeshBound (I : RationalTwoWayInput) (S : ℕ) : Prop where
  axis₁ : rationalDualSubdivisions I.penaltyCutoff I.interiorBudget.1 I.Dmax I.tolerance + 1 ≤ S
  axis₂ : rationalDualSubdivisions I.penaltyCutoff I.interiorBudget.2 I.Dmax I.tolerance + 1 ≤ S
  mesh : ∀ g ∈ I.penaltyGrid, (I.meshesAt g).n + 1 ≤ S ∧
    (I.meshesAt g).N + 1 ≤ S ∧ 2 * (I.meshesAt g).J + 1 ≤ S

/-- Both subdivision counts are bounded by a single distortion-ratio expression. -/
theorem gridSubdivision_bounds (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) :
    let M := I.penaltyCutoff
    let D := I.interiorBudget
    let R := (I.Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ)
    let Q := 2 + 16 * (M : ℝ) * (1 + R) / (I.tolerance : ℝ)
    (rationalDualSubdivisions M D.1 I.Dmax I.tolerance : ℝ) + 1 ≤ Q ∧
      (rationalDualSubdivisions M D.2 I.Dmax I.tolerance : ℝ) + 1 ≤ Q := by
  let D := I.interiorBudget
  let M := I.penaltyCutoff
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  obtain ⟨hD1, hD2⟩ := I.interiorBudget_pos hk hl hD hγ
  have hd1 : (0 : ℝ) < (D.1 : ℝ) := Rat.cast_pos.mpr hD1
  have hd2 : (0 : ℝ) < (D.2 : ℝ) := Rat.cast_pos.mpr hD2
  have hγr : (0 : ℝ) ≤ (I.tolerance : ℝ) := Rat.cast_nonneg.mpr hγ.le
  have hMr : (0 : ℝ) ≤ (M : ℝ) := Rat.cast_nonneg.mpr hM
  have hmax : (0 : ℝ) ≤ (I.Dmax : ℝ) := Rat.cast_nonneg.mpr I.Dmax_nonneg
  have hm := lt_min hd1 hd2
  have hbound {q : ℚ} (hq : 0 < q)
      (hle : min (D.1 : ℝ) (D.2 : ℝ) ≤ (q : ℝ)) :
      (rationalDualSubdivisions M q I.Dmax I.tolerance : ℝ) + 1 ≤
        2 + 16 * (M : ℝ) * (1 + (I.Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ)) /
          (I.tolerance : ℝ) := by
    apply (rationalDualSubdivisions_bound hM hq I.Dmax_nonneg hγ).trans
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ hγr
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hMr)
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hmax hm hle)
  exact ⟨hbound hD1 (min_le_left _ _), hbound hD2 (min_le_right _ _)⟩

theorem GridMeshBound.grid_card {I : RationalTwoWayInput} {S : ℕ} (h : I.GridMeshBound S) :
    I.penaltyGrid.card ≤ S ^ 2 := by
  have haxis (D : ℚ) :
      (rationalDualGrid I.penaltyCutoff D I.Dmax I.tolerance).card ≤
        rationalDualSubdivisions I.penaltyCutoff D I.Dmax I.tolerance + 1 := by
    unfold rationalDualGrid
    exact Finset.card_image_le.trans (by simp)
  unfold penaltyGrid
  rw [Finset.card_product, pow_two]
  exact Nat.mul_le_mul ((haxis _).trans h.axis₁) ((haxis _).trans h.axis₂)


/-- The common integer scale is polynomial in the inverse tolerance and in the ratio
of maximum distortion to the smaller positive budget, with constants fixed by the alphabets. -/
theorem fixedAlphabet_gridMeshBound {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hd : 1 ≤ (k - 1) + (l - 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : RationalTwoWayInput), I.k = k → I.l = l →
      0 ≤ I.D → 0 < I.tolerance → I.tolerance ≤ 1 →
      let M := I.penaltyCutoff
      let D := I.interiorBudget
      let R := (I.Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ)
      let Q := 2 + 16 * (M : ℝ) * (1 + R) / (I.tolerance : ℝ)
      let P := C * (((M : ℝ) * (1 + 2 * R) + 8) / (I.envelopeTolerance : ℝ)) ^ 43
      I.GridMeshBound (Nat.ceil (Q + P)) := by
  have hM : 0 < rationalDualCutoff k l := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C, hC, hmesh⟩ := rationalDualGrid_mesh_bound hk hl hd (rationalDualCutoff k l) hM
  refine ⟨C, hC, ?_⟩
  intro I hkI hlI hD hγ hγ1
  let M := I.penaltyCutoff
  let D := I.interiorBudget
  let R := (I.Dmax : ℝ) / min (D.1 : ℝ) (D.2 : ℝ)
  let Q := 2 + 16 * (M : ℝ) * (1 + R) / (I.tolerance : ℝ)
  let P := C * (((M : ℝ) * (1 + 2 * R) + 8) / (I.envelopeTolerance : ℝ)) ^ 43
  let S := Nat.ceil (Q + P)
  have hsame : M = rationalDualCutoff k l := by simp [M, penaltyCutoff, hkI, hlI]
  have hM' : 0 < M := hsame ▸ hM
  have hki : 0 < I.k := hkI ▸ hk
  have hli : 0 < I.l := hlI ▸ hl
  obtain ⟨hD1, hD2⟩ := I.interiorBudget_pos hki hli hD hγ
  have hR : 0 ≤ R := div_nonneg (Rat.cast_nonneg.mpr I.Dmax_nonneg)
    (le_of_lt (lt_min (Rat.cast_pos.mpr hD1) (Rat.cast_pos.mpr hD2)))
  have hMr : (0 : ℝ) < (M : ℝ) := Rat.cast_pos.mpr hM'
  have hγr : (0 : ℝ) < (I.tolerance : ℝ) := Rat.cast_pos.mpr hγ
  have hε : (0 : ℝ) < (I.envelopeTolerance : ℝ) := by
    have hε' : 0 < I.envelopeTolerance := by unfold envelopeTolerance; positivity
    exact Rat.cast_pos.mpr hε'
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hP : 0 ≤ P := by
    unfold P
    exact mul_nonneg (zero_le_one.trans hC) (pow_nonneg (by positivity) _)
  have hS := Nat.le_ceil (Q + P)
  have hQS : Q ≤ (S : ℝ) := (le_add_of_nonneg_right hP).trans hS
  have hPS : P ≤ (S : ℝ) := (le_add_of_nonneg_left hQ).trans hS
  obtain ⟨h₁, h₂⟩ := I.gridSubdivision_bounds hki hli hD hγ
  change I.GridMeshBound S
  refine ⟨by exact_mod_cast h₁.trans hQS, by exact_mod_cast h₂.trans hQS, fun g hg => ?_⟩
  have hg' : g ∈ rationalDualGrid (rationalDualCutoff k l) D.1 I.Dmax I.tolerance ×ˢ
      rationalDualGrid (rationalDualCutoff k l) D.2 I.Dmax I.tolerance := by
    rw [← hsame]
    exact hg
  obtain ⟨hn, hN, hJ⟩ := hmesh hD1 hD2 I.Dmax_nonneg hγ hγ1 hg'
  rw [← hsame, ← hkI, ← hlI] at hn hN hJ
  change ((I.meshesAt g).n : ℝ) + 1 ≤ P at hn
  change ((I.meshesAt g).N : ℝ) + 1 ≤ P at hN
  change 2 * ((I.meshesAt g).J : ℝ) + 1 ≤ P at hJ
  exact ⟨by exact_mod_cast hn.trans hPS, by exact_mod_cast hN.trans hPS, by exact_mod_cast hJ.trans hPS⟩

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
