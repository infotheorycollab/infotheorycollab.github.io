import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ShrinkingExponentBounds

/-! Uniform linear-branch exponents across vanishing and positive relative weights. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set Asymptotics ReedMullerGeneralDmc
open scoped Topology Asymptotics

private theorem normalize_at_positive_relative_weight {d w : ℕ → ℕ} {A : ℕ → ℝ} {x y : ℝ}
    (hw : ∀ i, 0 < w i) (hx : 0 < x)
    (hWeight : Tendsto (fun i => (w i:ℝ)/(2:ℝ)^(d i)) atTop (𝓝 x))
    (hA : Tendsto (fun i => A i/(2:ℝ)^(d i)) atTop (𝓝 y)) :
    Tendsto (fun i => A i/(w i:ℝ)) atTop (𝓝 (y/x)) := by
  refine (hA.div hWeight hx.ne').congr' (Eventually.of_forall fun i => ?_)
  have hw₀ : 0 < (w i:ℝ) := by exact_mod_cast hw i
  dsimp only [Pi.div_apply]
  field_simp [hw₀.ne',show (2:ℝ)^(d i) ≠ 0 by positivity]

/-- With log inverse radius little-o of the square root of the
dimension, the normalized cumulative and list exponents converge to
the outer slope throughout the linear branch. The exact-layer
exponent shares the limit on the divisibility lattice. -/
theorem reedMuller_unified_linear_exponents
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {Φ : ℝ → ℝ} (hΦ : StrictMono Φ) {d r w : ℕ → ℕ} {q : ℝ}
    (hCLT : ∀ a, Tendsto (fun m => standardizedBinomialCdf m a) atTop (𝓝 (Φ a)))
    (hCont : ContinuousAt Φ q) (hR : Φ q ∈ Ioo 0 1)
    (hd : Tendsto d atTop atTop) (hr : ∀ᶠ i in atTop, r i ≤ d i)
    (hRate : Tendsto (fun i => binomialRate (d i) (r i)) atTop (𝓝 (Φ q)))
    (hw : ∀ i, 0 < w i)
    (hwCap : ∀ᶠ i in atTop, (w i:ℝ) ≤ contactWeight (Φ q)*(2:ℝ)^(d i))
    (hscale : (fun i => binaryLog ((2:ℝ)^(d i)/w i)) =o[atTop]
      (fun i => Real.sqrt (d i:ℝ))) :
    Tendsto (fun i => reedMullerCumulativeExponent (d i) (r i) (w i))
      atTop (𝓝 (lowerSpectrumSlope (Φ q))) ∧
    Tendsto (fun i => sublinearListExponent (indexedReedMuller (d i) (r i)) (w i))
      atTop (𝓝 (lowerSpectrumSlope (Φ q))) ∧
    ((∀ᶠ i in atTop, reedMullerLatticeStep (d i) (r i) ∣ w i) →
      Tendsto (fun i => reedMullerExactExponent (d i) (r i) (w i))
        atTop (𝓝 (lowerSpectrumSlope (Φ q)))) := by
  let a := contactWeight (Φ q)
  let L := 𝓝 (lowerSpectrumSlope (Φ q))
  let A (i : ℕ) := reedMullerCumulativeExponent (d i) (r i) (w i)
  let B (i : ℕ) := sublinearListExponent (indexedReedMuller (d i) (r i)) (w i)
  let C (i : ℕ) := reedMullerExactExponent (d i) (r i) (w i)
  let X (i : ℕ) := (w i:ℝ)/(2:ℝ)^(d i)
  have ha := contactWeight_range hR
  have hWin : ∀ᶠ i in atTop, X i ∈ Icc 0 a := by
    filter_upwards [hwCap] with i hi
    exact ⟨by dsimp [X]; positivity,(div_le_iff₀ (by positivity : 0 < (2:ℝ)^(d i))).2 hi⟩
  have hScale := hscale.tendsto_div_nhds_zero
  have hSeq (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
      ∃ φ : ℕ → ℕ,
        Tendsto (fun i => A (ψ (φ i))) atTop L ∧
        Tendsto (fun i => B (ψ (φ i))) atTop L ∧
        ((∀ᶠ i in atTop, reedMullerLatticeStep (d i) (r i) ∣ w i) →
          Tendsto (fun i => C (ψ (φ i))) atTop L) := by
    obtain ⟨x,hx,φ,hφ,hX⟩ := isCompact_Icc.tendsto_subseq' (hψ.eventually hWin).frequently
    let j (i : ℕ) := ψ (φ i)
    have hj : Tendsto j atTop atTop := hψ.comp hφ.tendsto_atTop
    have hdj := hd.comp hj
    have hrj := hj.eventually hr
    have hRatej := hRate.comp hj
    have hwj (i : ℕ) : 0 < w (j i) := hw (j i)
    have hScalej := hScale.comp hj
    by_cases hZero : x = 0
    · have hSmall : Tendsto (fun i => (w (j i):ℝ)/(2:ℝ)^(d (j i))) atTop (𝓝 0) :=
        hZero ▸ hX
      obtain ⟨hA,hB,hC⟩ := reedMuller_shrinking_exponent_bounds hQ2 hPublished hΦ hCLT
        (by simpa only [sub_zero] using hCont) hR (by simpa only [sub_zero] using hR)
        hdj hrj hRatej hwj hSmall hScalej
      rw [sub_zero] at hA hB hC
      refine ⟨φ,tendsto_order.2 hA,tendsto_order.2 hB,?_⟩
      exact fun hD => tendsto_order.2 (hC (hj.eventually hD))
    · have hx₀ : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hZero)
      have hx₁ : x < 1/2 := hx.2.trans_lt ha.2
      have hx₁' : x < 1 := hx₁.trans (by norm_num)
      have hWeight : Tendsto (fun i => (w (j i):ℝ)/(2:ℝ)^(d (j i))) atTop (𝓝 x) := hX
      obtain ⟨hA,hB⟩ := reedMuller_cumulative_and_list_limit_along_dimensions hQ2 hPublished hR
        ⟨hx₀,hx₁⟩ hdj hRatej hWeight
      have hValue : spectrumProfile (Φ q) x/x = lowerSpectrumSlope (Φ q) := by
        rw [spectrumProfile_eq_left hR hx.2,mul_div_cancel_right₀ _ hx₀.ne']
      have hNormA := normalize_at_positive_relative_weight hwj hx₀ hWeight hA
      have hNormB := normalize_at_positive_relative_weight hwj hx₀ hWeight hB
      rw [hValue] at hNormA hNormB
      refine ⟨φ,hNormA,hNormB,?_⟩
      intro hD
      have hC := reedMuller_exact_shell_limit_along_dimensions hQ2 hPublished hR
        ⟨hx₀,hx₁'⟩ hdj hRatej hWeight (hj.eventually hD)
      have hNormC := normalize_at_positive_relative_weight hwj hx₀ hWeight hC
      rwa [hValue] at hNormC
  refine ⟨tendsto_of_subseq_tendsto ?_,tendsto_of_subseq_tendsto ?_,fun hD => tendsto_of_subseq_tendsto ?_⟩
  · intro ψ hψ
    obtain ⟨φ,hA,_,_⟩ := hSeq ψ hψ
    exact ⟨φ,hA⟩
  · intro ψ hψ
    obtain ⟨φ,_,hB,_⟩ := hSeq ψ hψ
    exact ⟨φ,hB⟩
  · intro ψ hψ
    obtain ⟨φ,_,_,hC⟩ := hSeq ψ hψ
    exact ⟨φ,hC hD⟩

open Lean in
run_cmd do
  for ax in ← collectAxioms ``reedMuller_unified_linear_exponents do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in unified linear exponents"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
