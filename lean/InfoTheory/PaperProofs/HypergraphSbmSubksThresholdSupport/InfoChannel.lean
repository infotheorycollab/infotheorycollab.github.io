import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Coupling

/-! Mutual information of a finite channel, as a function of the prior: data processing at the
output, concavity in the prior, and pushforward of the prior. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {S S' B B' : Type*} [Fintype S] [Fintype S']

/-- Mutual information (nats) between an input with law `u` and the output in `T` of the
channel `W`, written as output entropy minus conditional output entropy. -/
noncomputable def chanInfo (T : Finset B) (u : S → ℝ) (W : S → B → ℝ) : ℝ :=
  ∑ g ∈ T, (Real.negMulLog (∑ s, u s * W s g) - ∑ s, u s * Real.negMulLog (W s g))

theorem weightEntropy_eq_sub (x : S → ℝ) :
    weightEntropy x = ∑ s, Real.negMulLog (x s) - Real.negMulLog (∑ s, x s) := rfl

/-- `I = H(input) - H(input | output)`. -/
theorem chanInfo_eq {T : Finset B} {u : S → ℝ} {W : S → B → ℝ} (h1 : ∀ s, ∑ g ∈ T, W s g = 1) :
    chanInfo T u W = ∑ s, Real.negMulLog (u s) - ∑ g ∈ T, weightEntropy (fun s => u s * W s g) := by
  unfold chanInfo
  simp only [weightEntropy_eq_sub, Real.negMulLog_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have : ∑ g ∈ T, ∑ s, W s g * Real.negMulLog (u s) = ∑ s, Real.negMulLog (u s) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_mul, h1, one_mul]
  rw [this]; ring

/-- **Data processing at the output.** -/
theorem chanInfo_channel_le {T : Finset B} {T' : Finset B'} {u : S → ℝ} (hu : ∀ s, 0 ≤ u s)
    {W : S → B → ℝ} (hW : ∀ s, ∀ g ∈ T, 0 ≤ W s g) (h1 : ∀ s, ∑ g ∈ T, W s g = 1)
    {K : B → B' → ℝ} (hK : ∀ g ∈ T, ∀ g' ∈ T', 0 ≤ K g g') (hK1 : ∀ g ∈ T, ∑ g' ∈ T', K g g' = 1)
    {W' : S → B' → ℝ} (hW' : ∀ s, ∀ g' ∈ T', W' s g' = ∑ g ∈ T, K g g' * W s g) :
    chanInfo T' u W' ≤ chanInfo T u W := by
  have h1' (s : S) : ∑ g' ∈ T', W' s g' = 1 := by
    rw [Finset.sum_congr rfl fun g' hg' => hW' s g' hg', Finset.sum_comm, ← h1 s]
    exact Finset.sum_congr rfl fun g hg => by rw [← Finset.sum_mul, hK1 g hg, one_mul]
  rw [chanInfo_eq h1, chanInfo_eq h1']
  refine sub_le_sub_left ?_ _
  have key : ∀ g' ∈ T', ∑ g ∈ T, K g g' * weightEntropy (fun s => u s * W s g) ≤
      weightEntropy (fun s => u s * W' s g') := by
    intro g' hg'
    have h2 := sum_weightEntropy_le (S := S) (T.attach)
      (x := fun g s => K g.1 g' * (u s * W s g.1))
      (fun g s => mul_nonneg (hK g.1 g.2 g' hg') (mul_nonneg (hu s) (hW s g.1 g.2)))
    simp only [weightEntropy_smul] at h2
    rw [Finset.sum_attach T (fun g => K g g' * weightEntropy (fun s => u s * W s g))] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    funext s
    rw [Finset.sum_attach T (fun g => K g g' * (u s * W s g)), hW' s g' hg', Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  calc ∑ g ∈ T, weightEntropy (fun s => u s * W s g)
      = ∑ g' ∈ T', ∑ g ∈ T, K g g' * weightEntropy (fun s => u s * W s g) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g hg => by rw [← Finset.sum_mul, hK1 g hg, one_mul]
    _ ≤ _ := Finset.sum_le_sum key

/-- **Concavity in the prior.** -/
theorem chanInfo_concave {ι : Type*} (I : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (hw1 : ∑ i ∈ I, w i = 1) {v : ι → S → ℝ} (hv : ∀ i ∈ I, ∀ s, 0 ≤ v i s) (T : Finset B)
    {W : S → B → ℝ} (hW : ∀ s, ∀ g ∈ T, 0 ≤ W s g) :
    ∑ i ∈ I, w i * chanInfo T (v i) W ≤ chanInfo T (fun s => ∑ i ∈ I, w i * v i s) W := by
  unfold chanInfo
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g hg => ?_
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := I) (w := w)
    (p := fun i => ∑ s, v i s * W s g) hw hw1
    (fun i hi => Set.mem_Ici.mpr (Finset.sum_nonneg fun s _ => mul_nonneg (hv i hi s) (hW s g hg)))
  simp only [smul_eq_mul] at hj
  have e1 : ∑ i ∈ I, w i * ∑ s, v i s * W s g = ∑ s, (∑ i ∈ I, w i * v i s) * W s g := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ I, w i * ∑ s, v i s * Real.negMulLog (W s g) =
      ∑ s, (∑ i ∈ I, w i * v i s) * Real.negMulLog (W s g) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at hj
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [e2]
  linarith

/-- The channel only sees a function of the input. -/
theorem chanInfo_comp [DecidableEq S'] (T : Finset B) (u : S → ℝ) (h : S → S')
    (V : S' → B → ℝ) :
    chanInfo T u (fun s => V (h s)) = chanInfo T (fun s' => ∑ s with h s = s', u s) V := by
  have key (F : S' → ℝ) : ∑ s, u s * F (h s) = ∑ s', (∑ s with h s = s', u s) * F s' := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset S')) (g := h) fun s _ => mem_univ _]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2]
  unfold chanInfo
  exact Finset.sum_congr rfl fun g _ => by
    rw [key (fun s' => V s' g), key (fun s' => Real.negMulLog (V s' g))]

theorem chanInfo_nonneg {T : Finset B} {u : S → ℝ} (hu : ∀ s, 0 ≤ u s) (hu1 : ∑ s, u s = 1)
    {W : S → B → ℝ} (hW : ∀ s, ∀ g ∈ T, 0 ≤ W s g) : 0 ≤ chanInfo T u W := by
  refine Finset.sum_nonneg fun g hg => sub_nonneg.mpr ?_
  have hj := Real.concaveOn_negMulLog.le_map_sum (t := (univ : Finset S)) (w := u)
    (p := fun s => W s g) (fun s _ => hu s) hu1 (fun s _ => Set.mem_Ici.mpr (hW s g hg))
  simpa only [smul_eq_mul] using hj

theorem chanInfo_congr {T : Finset B} {u : S → ℝ} {W W' : S → B → ℝ}
    (h : ∀ s, ∀ g ∈ T, W s g = W' s g) : chanInfo T u W = chanInfo T u W' := by
  unfold chanInfo
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [h _ g hg]

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
