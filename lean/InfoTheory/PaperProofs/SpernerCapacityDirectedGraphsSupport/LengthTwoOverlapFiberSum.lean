import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoOverlapScale

/-! Sum high-agreement fibers with at most `t+1` possible overlap deficits. -/

noncomputable section

open scoped BigOperators

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem lengthTwo_overlap_fiber_sum_le (I : Finset ℕ) (F : ℕ → Finset ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) (hI : ∀ t ∈ I, 1 ≤ t)
    (hF : ∀ t ∈ I, ∀ h ∈ F t, h ≤ t) :
    ∑ t ∈ I, ∑ _h ∈ F t, 2 * r ^ t ≤ 8 * r := by
  have hCard (t : ℕ) (ht : t ∈ I) : (F t).card ≤ t + 1 := by
    have h := Finset.card_le_card (t := Finset.range (t + 1)) (s := F t)
      (fun h hh => Finset.mem_range.mpr (Nat.lt_succ_of_le (hF t ht h hh)))
    simpa only [Finset.card_range] using h
  let s := 2 * r
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hs' : s ≤ 1 / 2 := by dsimp [s]; linarith only [hr']
  have hMul (t : ℕ) (ht : t ∈ I) : (∑ _h ∈ F t, 2 * r ^ t) ≤ 2 * s ^ t := by
    have hCount : ((F t).card : ℝ) ≤ (2 : ℝ) ^ t := by
      exact_mod_cast ((hCard t ht).trans (Nat.succ_le_of_lt t.lt_two_pow_self))
    rw [Finset.sum_const, nsmul_eq_mul, show s = 2 * r from rfl, mul_pow]
    calc
      _ ≤ (2 : ℝ) ^ t * (2 * r ^ t) := mul_le_mul_of_nonneg_right hCount (by positivity)
      _ = _ := by ring
  let offset (t : ℕ) := t - 1
  have hInj : Set.InjOn offset (I : Set ℕ) := by
    intro a ha b hb h
    have ha' := hI a ha
    have hb' := hI b hb
    change a - 1 = b - 1 at h
    omega
  have hConverge : s < 1 := by linarith only [hs']
  have hSeries : ∑ t ∈ I.image offset, s ^ t ≤ (1 - s)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hs hConverge]
    exact (summable_geometric_of_lt_one hs hConverge).sum_le_tsum _ (fun _ _ => pow_nonneg hs _)
  have hGeom : (1 - s)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (sub_pos.mpr hConverge)]
    linarith only [hs']
  calc
    _ ≤ ∑ t ∈ I, 2 * s ^ t := Finset.sum_le_sum hMul
    _ = ∑ t ∈ I, (2 * s) * s ^ offset t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (hI t ht)]
    _ = (2 * s) * (∑ t ∈ I.image offset, s ^ t) := by rw [Finset.mul_sum, Finset.sum_image hInj]
    _ ≤ (2 * s) * 2 := mul_le_mul_of_nonneg_left (hSeries.trans hGeom) (by positivity)
    _ = _ := by unfold s; ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
