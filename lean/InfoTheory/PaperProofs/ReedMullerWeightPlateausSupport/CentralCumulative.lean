import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.DominantShell

/-! Matching cumulative and list-size exponents at central fixed radii. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology Classical
open CssStabilizerGvBarriers

private theorem shell_le_cumulative {n j w : ℕ} (C : BitSubspace n) (hj : j ≤ w) :
    weightCount C j ≤ listCount C 0 w := by
  unfold weightCount listCount
  refine Finset.card_le_card ?_
  intro c hc
  have he := (Finset.mem_filter.1 hc).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [he] using hj⟩

private theorem origin_list_le_maximum {n w : ℕ} (C : BitSubspace n) :
    listCount C 0 w ≤ maximalListCount C w := by
  unfold maximalListCount
  exact Finset.le_sup' (fun y => listCount C y w) (Finset.mem_univ (0 : BitVector n))

theorem central_cumulative_and_list_limit
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {N : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)} {R x : ℝ}
    (hR : R ∈ Ioo 0 1) (hN : Tendsto N atTop atTop)
    (hRate : Tendsto (fun m => codeRate (C m)) atTop (𝓝 R))
    (hDT : ∀ m, DoublyTransitive (C m)) (hx : x ∈ Ioc (contactWeight R) (1/2)) :
    Tendsto (fun m => binaryLog (listCount (C m) 0 ⌊x*N m⌋₊) / N m) atTop (𝓝 (spectrumProfile R x)) ∧
    Tendsto (fun m => binaryLog (maximalListCount (C m) ⌊x*N m⌋₊) / N m) atTop (𝓝 (spectrumProfile R x)) := by
  obtain ⟨ε,hε,hu⟩ := doubly_transitive_uniform_spectrum hQ2 hPublished hR hN hRate hDT
  let A (m : ℕ) := binaryLog (listCount (C m) 0 ⌊x*N m⌋₊) / N m
  let B (m : ℕ) := binaryLog (maximalListCount (C m) ⌊x*N m⌋₊) / N m
  have ha := contactWeight_range hR
  have hx₀ : 0 ≤ x := (ha.1.trans hx.1).le
  have hAB : ∀ m, A m ≤ B m := by
    intro m
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact binaryLog_mono (by exact_mod_cast listCount_zero_pos (C m) ⌊x*N m⌋₊)
      (by exact_mod_cast origin_list_le_maximum (w := ⌊x*N m⌋₊) (C m))
  have hUpper : ∀ᶠ m in atTop, B m ≤ spectrumProfile R x + ε m := by
    filter_upwards [hN.eventually_ge_atTop 1] with m hm
    have hp : 0 < (N m:ℝ) := by exact_mod_cast hm
    apply (div_le_iff₀ hp).2
    have hb := binaryLog_mono (by exact_mod_cast maximalListCount_pos (C m) ⌊x*N m⌋₊)
      ((hu m).2 x ⟨hx₀,hx.2⟩)
    simpa only [binaryLog_rpow_two, mul_comm (N m : ℝ)] using hb
  have hLower (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ m in atTop, spectrumProfile R x - δ < A m := by
    have hc : ContinuousAt (spectrumProfile R) x := (spectrumProfile_continuous R).continuousAt
    obtain ⟨η,hη,hcont⟩ := Metric.continuousAt_iff.1 hc (δ/2) (half_pos hδ)
    let p := x - min (η/2) ((x-contactWeight R)/2)
    have hpdist : 0 < x-p := sub_pos.2 (sub_lt_self _ (lt_min (half_pos hη) (half_pos (sub_pos.2 hx.1))))
    have hpx : p < x := sub_pos.1 hpdist
    have hp : p ∈ Ioo (contactWeight R) (1/2) := by
      refine ⟨?_, hpx.trans_le hx.2⟩
      have hmin : min (η/2) ((x-contactWeight R)/2) ≤ (x-contactWeight R)/2 := min_le_right _ _
      dsimp [p]
      linarith [hx.1]
    have hpc : dist p x < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hpx)]
      have hmin : min (η/2) ((x-contactWeight R)/2) ≤ η/2 := min_le_left _ _
      dsimp [p]
      linarith
    have hf := hcont hpc
    rw [Real.dist_eq, abs_lt] at hf
    have hp₀ : 0 < p := ha.1.trans hp.1
    have hp₁ : 0 < 1-p := by linarith [hp.2]
    have hz : p/(1-p) ∈ Ioc (0:ℝ) 1 := ⟨div_pos hp₀ hp₁, (div_le_one hp₁).2 (by linarith [hp.2])⟩
    have hzt : criticalTilt R < p/(1-p) := by
      rw [← contact_tilt hR]
      apply (div_lt_div_iff₀ (by linarith [ha.2]) hp₁).2
      nlinarith [hp.1]
    have hpos : 0 ≤ R-1+binaryLog (1+p/(1-p)) := by
      have h := binaryLog_mono (show 0 < 1+criticalTilt R by linarith [(criticalTilt_range hR).1])
        (show 1+criticalTilt R ≤ 1+p/(1-p) by linarith)
      rw [binaryLog_one_add_criticalTilt] at h
      linarith
    have hzlim := (doubly_transitive_partition_bounds hQ2 hPublished hR hN hRate hDT).1 _ hz
    rw [limitingFreeEnergy, max_eq_right hpos] at hzlim
    obtain ⟨j,hj,hjlim,hcLim⟩ := exists_central_weight_shell hR hp hN hzlim hε
      (fun m j h => (hu m).1 j h)
    filter_upwards [hN.eventually_ge_atTop 1, hjlim.eventually (eventually_lt_nhds hpx),
      hcLim.eventually (eventually_gt_nhds (sub_lt_self _ (half_pos hδ)))] with m hm hjm hcm
    have hpN : 0 < (N m:ℝ) := by exact_mod_cast hm
    have hjw : j m ≤ ⌊x*N m⌋₊ := (Nat.le_floor_iff (mul_nonneg hx₀ (Nat.cast_nonneg _))).2
      ((div_lt_iff₀ hpN).1 hjm).le
    have hmA : binaryLog (weightCount (C m) (j m))/N m ≤ A m := by
      apply div_le_div_of_nonneg_right _ hpN.le
      exact binaryLog_mono (by exact_mod_cast (hj m).2)
        (by exact_mod_cast shell_le_cumulative (C m) hjw)
    linarith [hf.1]
  have ht (f : ℕ → ℝ) (h₁ : ∀ m, A m ≤ f m) (h₂ : ∀ m, f m ≤ B m) :
      Tendsto f atTop (𝓝 (spectrumProfile R x)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [hLower δ hδ,hUpper,hε.eventually (eventually_lt_nhds hδ)] with m hml hmu hme
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [h₁ m], by linarith [h₂ m]⟩
  exact ⟨ht A (fun _ => le_rfl) hAB, ht B hAB (fun _ => le_rfl)⟩

open Lean in
run_cmd do
  for ax in ← collectAxioms ``central_cumulative_and_list_limit do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
