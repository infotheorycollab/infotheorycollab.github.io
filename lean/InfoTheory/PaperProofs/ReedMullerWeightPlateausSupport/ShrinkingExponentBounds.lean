import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ShrinkingLowerLimit
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ShrinkingUpperLimit

/-! Upper and lower exponents in the shrinking and critical regimes. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

noncomputable def reedMullerCumulativeExponent (m r w : ℕ) : ℝ :=
  binaryLog (rmLowWeightCount m r w)/(w:ℝ)

noncomputable def reedMullerExactExponent (m r w : ℕ) : ℝ :=
  binaryLog (weightCount (indexedReedMuller m r) w)/(w:ℝ)

/-- Every strict lower or upper bound for the corresponding endpoint
eventually bounds the sequence. -/
def EventualExponentBounds (f : ℕ → ℝ) (lo hi : ℝ) : Prop :=
  (∀ b < lo, ∀ᶠ i in atTop, b < f i) ∧
  (∀ b > hi, ∀ᶠ i in atTop, f i < b)

theorem EventualExponentBounds.limit_point {f : ℕ → ℝ} {lo hi x : ℝ}
    (h : EventualExponentBounds f lo hi) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hx : Tendsto (f ∘ φ) atTop (𝓝 x)) : x ∈ Icc lo hi := by
  constructor
  · by_contra! hLo
    obtain ⟨b,hxb,hbLo⟩ := exists_between hLo
    obtain ⟨i,hi,hi'⟩ := ((hφ.tendsto_atTop.eventually (h.1 b hbLo)).and
      (hx.eventually (eventually_lt_nhds hxb))).exists
    exact (not_lt_of_ge hi.le) hi'
  · by_contra! hHi
    obtain ⟨b,hHib,hbx⟩ := exists_between hHi
    obtain ⟨i,hi,hi'⟩ := ((hφ.tendsto_atTop.eventually (h.2 b hHib)).and
      (hx.eventually (eventually_gt_nhds hbx))).exists
    exact (not_lt_of_ge hi.le) hi'

/-- At a vanishing relative radius with finite square-root scale,
the shifted rate bounds the exponent from below and the outer rate
bounds it from above. -/
theorem reedMuller_shrinking_exponent_bounds
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {Φ : ℝ → ℝ} (hΦ : StrictMono Φ) {d r w : ℕ → ℕ} {q c : ℝ}
    (hCLT : ∀ a, Tendsto (fun m => standardizedBinomialCdf m a) atTop (𝓝 (Φ a)))
    (hcdf : ContinuousAt Φ (q-c)) (hR : Φ q ∈ Ioo 0 1) (hRc : Φ (q-c) ∈ Ioo 0 1)
    (hd : Tendsto d atTop atTop) (hr : ∀ᶠ i in atTop, r i ≤ d i)
    (hRate : Tendsto (fun i => binomialRate (d i) (r i)) atTop (𝓝 (Φ q)))
    (hw : ∀ i, 0 < w i) (hsmall : Tendsto (fun i => (w i:ℝ)/(2:ℝ)^(d i)) atTop (𝓝 0))
    (hscale : Tendsto (fun i => binaryLog ((2:ℝ)^(d i)/w i)/Real.sqrt (d i)) atTop (𝓝 c)) :
    EventualExponentBounds (fun i => reedMullerCumulativeExponent (d i) (r i) (w i))
      (lowerSpectrumSlope (Φ (q-c))) (lowerSpectrumSlope (Φ q)) ∧
    EventualExponentBounds (fun i => sublinearListExponent (indexedReedMuller (d i) (r i)) (w i))
      (lowerSpectrumSlope (Φ (q-c))) (lowerSpectrumSlope (Φ q)) ∧
    ((∀ᶠ i in atTop, reedMullerLatticeStep (d i) (r i) ∣ w i) →
      EventualExponentBounds (fun i => reedMullerExactExponent (d i) (r i) (w i))
        (lowerSpectrumSlope (Φ (q-c))) (lowerSpectrumSlope (Φ q))) := by
  have hLower (b : ℝ) (hb : b < lowerSpectrumSlope (Φ (q-c))) :=
    reedMuller_shrinking_exponent_lower hQ2 hPublished hΦ hCLT hcdf hR hRc hd hr hRate hw hsmall hscale hb
  have hUpper (b : ℝ) (hb : lowerSpectrumSlope (Φ q) < b) :=
    reedMuller_shrinking_list_upper hQ2 hPublished hR hd hRate hw hscale hb
  have hCL (i : ℕ) : reedMullerCumulativeExponent (d i) (r i) (w i) ≤
      sublinearListExponent (indexedReedMuller (d i) (r i)) (w i) :=
    div_le_div_of_nonneg_right (binaryLog_mono_natCount (lowWeightCount_le_maximalListCount (d i) (r i) (w i)))
      (Nat.cast_nonneg _)
  have hEC (i : ℕ) : reedMullerExactExponent (d i) (r i) (w i) ≤
      reedMullerCumulativeExponent (d i) (r i) (w i) :=
    div_le_div_of_nonneg_right (binaryLog_mono_natCount
      (indexedReedMuller_weightCount_le_lowWeightCount le_rfl)) (Nat.cast_nonneg _)
  exact ⟨⟨fun b hb => (hLower b hb).1.mono fun _ hi => hi.1,
      fun b hb => (hUpper b hb).mono fun i hi => (hCL i).trans_lt hi⟩,
    ⟨fun b hb => (hLower b hb).1.mono fun _ hi => hi.2,hUpper⟩,
    fun hD => ⟨fun b hb => (hLower b hb).2 hD,
      fun b hb => (hUpper b hb).mono fun i hi => ((hEC i).trans (hCL i)).trans_lt hi⟩⟩

/-- Critical square-root scaling. All subsequential limits of the
cumulative and maximal-list exponents lie between the slopes at the
shifted and outer rates. The same holds for lattice-admissible layers. -/
theorem reedMuller_critical_exponent_bounds
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {Φ : ℝ → ℝ} (hΦ : StrictMono Φ) {d r w : ℕ → ℕ} {q c : ℝ}
    (hCLT : ∀ a, Tendsto (fun m => standardizedBinomialCdf m a) atTop (𝓝 (Φ a)))
    (hcdf : ContinuousAt Φ (q-c)) (hR : Φ q ∈ Ioo 0 1) (hRc : Φ (q-c) ∈ Ioo 0 1)
    (hd : Tendsto d atTop atTop) (hr : ∀ᶠ i in atTop, r i ≤ d i)
    (hRate : Tendsto (fun i => binomialRate (d i) (r i)) atTop (𝓝 (Φ q)))
    (hw : ∀ i, 0 < w i) (hc : 0 < c)
    (hscale : Tendsto (fun i => binaryLog ((2:ℝ)^(d i)/w i)/Real.sqrt (d i)) atTop (𝓝 c)) :
    let I := Icc (lowerSpectrumSlope (Φ (q-c))) (lowerSpectrumSlope (Φ q))
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
      Tendsto (fun i => reedMullerCumulativeExponent (d (φ i)) (r (φ i)) (w (φ i))) atTop (𝓝 x) →
        x ∈ I) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
      Tendsto (fun i => sublinearListExponent (indexedReedMuller (d (φ i)) (r (φ i))) (w (φ i)))
        atTop (𝓝 x) → x ∈ I) ∧
    ((∀ᶠ i in atTop, reedMullerLatticeStep (d i) (r i) ∣ w i) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
        Tendsto (fun i => reedMullerExactExponent (d (φ i)) (r (φ i)) (w (φ i))) atTop (𝓝 x) →
          x ∈ I) := by
  obtain ⟨hA,hB,hC⟩ := reedMuller_shrinking_exponent_bounds hQ2 hPublished hΦ hCLT hcdf hR hRc
    hd hr hRate hw (radius_tendsto_zero_of_positive_sqrt_scale hd hw hc hscale) hscale
  exact ⟨fun _ hφ _ h => hA.limit_point hφ h,fun _ hφ _ h => hB.limit_point hφ h,
    fun hD _ hφ _ h => (hC hD).limit_point hφ h⟩

open Lean in
run_cmd do
  for name in #[``EventualExponentBounds.limit_point, ``reedMuller_shrinking_exponent_bounds,
      ``reedMuller_critical_exponent_bounds] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
