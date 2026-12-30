import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.RmLimitAlongDimensions
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ShrinkingInnerShell
import Mathlib.Topology.Sequences

/-! Lower bounds from the exact layers on shrinking prefix subcubes. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

theorem lowWeightCount_le_maximalListCount (m r w : ℕ) :
    rmLowWeightCount m r w ≤ maximalListCount (indexedReedMuller m r) w := by
  rw [← indexedReedMuller_origin_count]
  unfold maximalListCount
  exact Finset.le_sup' (fun y => listCount (indexedReedMuller m r) y w) (Finset.mem_univ 0)

private theorem inner_shell_exponent_at_contact_interval
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {n t v : ℕ → ℕ} {R : ℝ} (hR : R ∈ Ioo 0 1)
    (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun i => binomialRate (n i) (t i)) atTop (𝓝 R))
    (hD : ∀ᶠ i in atTop, reedMullerLatticeStep (n i) (t i) ∣ v i)
    (hWin : ∀ᶠ i in atTop, (v i:ℝ)/(2:ℝ)^(n i) ∈ Icc (contactWeight R/4) (contactWeight R)) :
    Tendsto (fun i => binaryLog (weightCount (indexedReedMuller (n i) (t i)) (v i))/(v i:ℝ))
      atTop (𝓝 (lowerSpectrumSlope R)) := by
  let a := contactWeight R
  have ha := contactWeight_range hR
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨x,hx,φ,hφ,hLimit⟩ := isCompact_Icc.tendsto_subseq' (hψ.eventually hWin).frequently
  let i (k : ℕ) := ψ (φ k)
  have hi : Tendsto i atTop atTop := hψ.comp hφ.tendsto_atTop
  have hx₀ : 0 < x := (div_pos ha.1 (by norm_num)).trans_le hx.1
  have hx₁ : x < 1 := hx.2.trans_lt (ha.2.trans (by norm_num))
  have hLayer := reedMuller_exact_shell_limit_along_dimensions hQ2 hPublished hR ⟨hx₀,hx₁⟩
    (hn.comp hi) (ht.comp hi) hLimit (hi.eventually hD)
  have h := hLayer.div hLimit hx₀.ne'
  have hValue : spectrumProfile R x/x = lowerSpectrumSlope R := by
    rw [spectrumProfile_eq_left hR hx.2,mul_div_cancel_right₀ _ hx₀.ne']
  rw [hValue] at h
  refine ⟨φ,h.congr' ?_⟩
  filter_upwards [hLimit.eventually (eventually_gt_nhds hx₀)] with k hk
  have hNV : 0 < (2:ℝ)^(n (i k)) := by positivity
  have hv : 0 < (v (i k):ℝ) := (div_pos_iff_of_pos_right hNV).1 hk
  change (binaryLog (weightCount (indexedReedMuller (n (i k)) (t (i k))) (v (i k))) /
    (2:ℝ)^(n (i k)))/((v (i k):ℝ)/(2:ℝ)^(n (i k))) =
      binaryLog (weightCount (indexedReedMuller (n (i k)) (t (i k))) (v (i k)))/(v (i k):ℝ)
  field_simp [hNV.ne',hv.ne']

/-- The normalized count at a shrinking radius eventually exceeds
every strict lower bound for the slope at the shifted rate. The same
lower bound applies to the maximal list and, for eventually admissible
lattice weights, the exact layer. -/
theorem reedMuller_shrinking_exponent_lower
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {Φ : ℝ → ℝ} (hΦ : StrictMono Φ) {d r w : ℕ → ℕ} {q c : ℝ}
    (hCLT : ∀ a, Tendsto (fun m => standardizedBinomialCdf m a) atTop (𝓝 (Φ a)))
    (hcdf : ContinuousAt Φ (q-c)) (hR : Φ q ∈ Ioo 0 1) (hRc : Φ (q-c) ∈ Ioo 0 1)
    (hd : Tendsto d atTop atTop) (hr : ∀ᶠ i in atTop, r i ≤ d i)
    (hRate : Tendsto (fun i => binomialRate (d i) (r i)) atTop (𝓝 (Φ q)))
    (hw : ∀ i, 0 < w i) (hsmall : Tendsto (fun i => (w i:ℝ)/(2:ℝ)^(d i)) atTop (𝓝 0))
    (hscale : Tendsto (fun i => binaryLog ((2:ℝ)^(d i)/w i)/Real.sqrt (d i)) atTop (𝓝 c))
    {b : ℝ} (hb : b < lowerSpectrumSlope (Φ (q-c))) :
    (∀ᶠ i in atTop,
      b < binaryLog (rmLowWeightCount (d i) (r i) (w i))/(w i:ℝ) ∧
      b < binaryLog (maximalListCount (indexedReedMuller (d i) (r i)) (w i))/(w i:ℝ)) ∧
    ((∀ᶠ i in atTop, reedMullerLatticeStep (d i) (r i) ∣ w i) →
      ∀ᶠ i in atTop, b < binaryLog (weightCount (indexedReedMuller (d i) (r i)) (w i))/(w i:ℝ)) := by
  let a := contactWeight (Φ (q-c))
  let p (i : ℕ) := shrinkingPrefixLength a (d i) (w i)
  let n (i : ℕ) := d i-p i
  let t (i : ℕ) := r i-p i
  obtain ⟨hn,hInner,v,out,hRatio,hD,hWin,hLift⟩ :=
    reedMuller_shrinking_prefix_inner_shells hΦ hCLT hcdf hR hRc hd hr hRate hw hsmall hscale
  let count (i : ℕ) := weightCount (indexedReedMuller (n i) (t i)) (v i)
  have hLayer := inner_shell_exponent_at_contact_interval hQ2 hPublished hRc hn hInner hD hWin
  have h := hLayer.mul hRatio
  simp only [mul_one] at h
  have hNorm : Tendsto (fun i => binaryLog (count i)/(w i:ℝ)) atTop (𝓝 (lowerSpectrumSlope (Φ (q-c)))) := by
    refine h.congr' ?_
    filter_upwards [hWin] with i hi
    have ha := (contactWeight_range hRc).1
    have hx : 0 < (v i:ℝ)/(2:ℝ)^(n i) := (show 0 < a/4 by positivity).trans_le hi.1
    have hv := (div_pos_iff_of_pos_right (by positivity : 0 < (2:ℝ)^(n i))).1 hx
    change (binaryLog (count i)/(v i:ℝ))*((v i:ℝ)/w i) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ hv.ne']
  have hLogLE {i : ℕ} {j k : ℕ} (hh : j ≤ k) :
      binaryLog (j:ℝ)/(w i:ℝ) ≤ binaryLog (k:ℝ)/(w i:ℝ) :=
    div_le_div_of_nonneg_right (binaryLog_mono_natCount hh) (by positivity)
  constructor
  · filter_upwards [hNorm.eventually (eventually_gt_nhds hb),hLift] with i hNear hi
    have hBelow := hi.2.2.trans (indexedReedMuller_weightCount_le_lowWeightCount hi.1)
    exact ⟨hNear.trans_le (hLogLE hBelow),
      hNear.trans_le (hLogLE (hBelow.trans (lowWeightCount_le_maximalListCount (d i) (r i) (w i))))⟩
  · intro hLattice
    filter_upwards [hNorm.eventually (eventually_gt_nhds hb),hLift,hLattice] with i hNear hi hdvd
    have hBelow := hi.2.2
    rw [hi.2.1 hdvd] at hBelow
    exact hNear.trans_le (hLogLE hBelow)

open Lean in
run_cmd do
  for name in #[``lowWeightCount_le_maximalListCount, ``reedMuller_shrinking_exponent_lower] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
