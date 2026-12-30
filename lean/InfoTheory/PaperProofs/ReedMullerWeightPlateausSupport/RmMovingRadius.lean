import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.RmCumulative

/-! Cumulative and list counts at positive moving relative radii. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set CssStabilizerGvBarriers ReedMullerGeneralDmc InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open scoped Topology

private theorem lowWeightCount_monotone (m r : ℕ) : Monotone (rmLowWeightCount m r) := by
  intro w w' hw
  unfold rmLowWeightCount
  let inc : {c : reedMullerCode m r // rmWordWeight c.val ≤ w} →
      {c : reedMullerCode m r // rmWordWeight c.val ≤ w'} := fun c => ⟨c.val, c.property.trans hw⟩
  exact Nat.card_le_card_of_injective inc (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

private theorem maximalListCount_monotone {n : ℕ} (C : BitSubspace n) :
    Monotone (maximalListCount C) := by
  intro w w' hw
  unfold maximalListCount
  apply Finset.sup'_mono_fun
  intro y _
  unfold listCount
  apply Finset.card_le_card
  intro c hc
  have h := Finset.mem_filter.1 hc
  exact Finset.mem_filter.2 ⟨h.1, h.2.trans hw⟩

private theorem moving_radius_limit {f : ℕ → ℕ → ℝ} {P : ℝ → ℝ} {w : ℕ → ℕ} {x : ℝ}
    (hf : ∀ m, Monotone (f m)) (hx : x ∈ Ioo 0 (1/2)) (hP : ContinuousAt P x)
    (hfixed : ∀ p ∈ Ioc 0 (1/2),
      Tendsto (fun m => f m ⌊p*(2:ℝ)^m⌋₊) atTop (𝓝 (P p)))
    (hw : Tendsto (fun m => (w m:ℝ)/(2:ℝ)^m) atTop (𝓝 x)) :
    Tendsto (fun m => f m (w m)) atTop (𝓝 (P x)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨η,hη,hcont⟩ := Metric.continuousAt_iff.1 hP (ε/2) (half_pos hε)
  let d := min (η/2) (min (x/2) ((1/2-x)/2))
  let p := x-d
  let q := x+d
  have hd : 0 < d := lt_min (half_pos hη) (lt_min (half_pos hx.1) (half_pos (sub_pos.2 hx.2)))
  have hdη : d ≤ η/2 := min_le_left _ _
  have hdx : d ≤ x/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdy : d ≤ (1/2-x)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hpx : p < x := by dsimp [p]; linarith
  have hxq : x < q := by dsimp [q]; linarith
  have hp : p ∈ Ioc 0 (1/2) := ⟨by dsimp [p]; linarith [hx.1],hpx.le.trans hx.2.le⟩
  have hq : q ∈ Ioc 0 (1/2) := ⟨hx.1.trans hxq,by dsimp [q]; linarith [hx.2]⟩
  have hpd : dist p x < η := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hpx)]
    dsimp [p]
    linarith
  have hqd : dist q x < η := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hxq)]
    dsimp [q]
    linarith
  have hlo := hcont hpd
  have hhi := hcont hqd
  rw [Real.dist_eq, abs_lt] at hlo hhi
  have hPl : P x - ε < P p := by linarith [hlo.1]
  have hPu : P q < P x + ε := by linarith [hhi.2]
  filter_upwards [(hfixed p hp).eventually (eventually_gt_nhds hPl),
    (hfixed q hq).eventually (eventually_lt_nhds hPu),
    hw.eventually (eventually_gt_nhds hpx), hw.eventually (eventually_lt_nhds hxq)]
    with m hfl hfu hwl hwu
  have hN : 0 < (2:ℝ)^m := by positivity
  have hleft : ⌊p*(2:ℝ)^m⌋₊ ≤ w m := by
    have h := (Nat.floor_le (mul_nonneg hp.1.le hN.le)).trans ((lt_div_iff₀ hN).1 hwl).le
    exact_mod_cast h
  have hright : w m ≤ ⌊q*(2:ℝ)^m⌋₊ :=
    (Nat.le_floor_iff (mul_nonneg hq.1.le hN.le)).2 ((div_lt_iff₀ hN).1 hwu).le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hf m hleft, hf m hright]

/-- A moving positive relative radius strictly below one half has the
same normalized cumulative and list-size limits as its limiting radius. -/
theorem reedMuller_moving_cumulative_and_list_limit
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r w : ℕ → ℕ} {R x : ℝ} (hR : R ∈ Ioo 0 1) (hx : x ∈ Ioo 0 (1/2))
    (hr : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hw : Tendsto (fun m => (w m:ℝ)/(2:ℝ)^m) atTop (𝓝 x)) :
    Tendsto (fun m => binaryLog (rmLowWeightCount m (r m) (w m))/(2:ℝ)^m)
      atTop (𝓝 (spectrumProfile R x)) ∧
    Tendsto (fun m => binaryLog (maximalListCount (indexedReedMuller m (r m)) (w m))/(2:ℝ)^m)
      atTop (𝓝 (spectrumProfile R x)) := by
  let C (m : ℕ) := indexedReedMuller m (r m)
  have hP := (spectrumProfile_continuous R).continuousAt (x := x)
  have hfixed (p : ℝ) (hp : p ∈ Ioc (0:ℝ) (1/2)) :=
    reedMuller_full_cumulative_and_list_limit hQ2 hPublished hR hr hp
  constructor
  · refine moving_radius_limit (f := fun m k => binaryLog (rmLowWeightCount m (r m) k)/(2:ℝ)^m)
      ?_ hx hP (fun p hp => (hfixed p hp).1) hw
    intro m a b hab
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact binaryLog_mono (by exact_mod_cast rmLowWeightCount_pos m (r m) a)
      (by exact_mod_cast lowWeightCount_monotone m (r m) hab)
  · refine moving_radius_limit (f := fun m k => binaryLog (maximalListCount (C m) k)/(2:ℝ)^m)
      ?_ hx hP (fun p hp => (hfixed p hp).2) hw
    intro m a b hab
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact binaryLog_mono (by exact_mod_cast maximalListCount_pos (C m) a)
      (by exact_mod_cast maximalListCount_monotone (C m) hab)

open Lean in
run_cmd do
  for ax in ← collectAxioms ``reedMuller_moving_cumulative_and_list_limit do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
