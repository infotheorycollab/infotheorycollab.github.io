import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerIndexed
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.SpectrumUpper

/-! The spectrum upper bound on a moving weight in the actual Reed–Muller code. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

/-- At an eventually nonempty moving shell, the normalized exact count
eventually lies below any strict upper bound for the limiting profile. -/
theorem reedMuller_exact_count_eventually_lt
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {m r w : ℕ → ℕ} {R x : ℝ} (hR : R ∈ Ioo 0 1)
    (hm : Tendsto m atTop atTop)
    (hrate : Tendsto (fun i => binomialRate (m i) (r i)) atTop (𝓝 R))
    (hw : ∀ᶠ i in atTop, w i ≤ 2^(m i))
    (hpos : ∀ᶠ i in atTop, 0 < weightCount (indexedReedMuller (m i) (r i)) (w i))
    (hx : Tendsto (fun i => (w i:ℝ)/(2:ℝ)^(m i)) atTop (𝓝 x)) :
    ∀ y > spectrumProfile R x, ∀ᶠ i in atTop,
      binaryLog (weightCount (indexedReedMuller (m i) (r i)) (w i))/(2:ℝ)^(m i) < y := by
  let C (i : ℕ) := indexedReedMuller (m i) (r i)
  let A (i : ℕ) := binaryLog (weightCount (C i) (w i))/(2:ℝ)^(m i)
  have hN : Tendsto (fun i => (2:ℕ)^(m i)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp hm
  have hR' : Tendsto (fun i => codeRate (C i)) atTop (𝓝 R) := by
    simpa only [C, indexedReedMuller_rate] using hrate
  obtain ⟨ε,hε,hu⟩ := doubly_transitive_uniform_spectrum hQ2 hPublished
    hR hN hR' (fun i => indexedReedMuller_doublyTransitive (m i) (r i))
  let E (i : ℕ) := spectrumProfile R ((w i:ℝ)/(2:ℝ)^(m i)) + ε i
  have hE : Tendsto E atTop (𝓝 (spectrumProfile R x)) := by
    simpa only [E, Function.comp_apply, add_zero] using
      (((spectrumProfile_continuous R).continuousAt.tendsto.comp hx).add hε)
  have hAE : ∀ᶠ i in atTop, A i ≤ E i := by
    filter_upwards [hw,hpos] with i hwi hpi
    change binaryLog (weightCount (C i) (w i))/(2:ℝ)^(m i) ≤ E i
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(m i))).2
    have h := binaryLog_mono (by exact_mod_cast hpi) ((hu i).1 (w i) hwi)
    simpa only [E, Nat.cast_pow, Nat.cast_ofNat, binaryLog_rpow_two, mul_comm ((2:ℝ)^(m i))] using h
  intro y hy
  filter_upwards [hAE,hE.eventually (eventually_lt_nhds hy)] with i hAi hEi
  exact hAi.trans_lt hEi

/-- Limiting upper bound in limsup form. -/
theorem reedMuller_exact_count_limsup_le
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {m r w : ℕ → ℕ} {R x : ℝ} (hR : R ∈ Ioo 0 1)
    (hm : Tendsto m atTop atTop)
    (hrate : Tendsto (fun i => binomialRate (m i) (r i)) atTop (𝓝 R))
    (hw : ∀ᶠ i in atTop, w i ≤ 2^(m i))
    (hpos : ∀ᶠ i in atTop, 0 < weightCount (indexedReedMuller (m i) (r i)) (w i))
    (hx : Tendsto (fun i => (w i:ℝ)/(2:ℝ)^(m i)) atTop (𝓝 x)) :
    limsup (fun i => binaryLog (weightCount (indexedReedMuller (m i) (r i)) (w i)) /
      (2:ℝ)^(m i)) atTop ≤ spectrumProfile R x := by
  let A (i : ℕ) := binaryLog (weightCount (indexedReedMuller (m i) (r i)) (w i))/(2:ℝ)^(m i)
  have hb := isCoboundedUnder_le_of_le (f := A) (x := (0:ℝ)) atTop fun i =>
    div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by norm_num))) (by positivity)
  change limsup A atTop ≤ spectrumProfile R x
  rw [← forall_gt_iff_le]
  intro B hB
  obtain ⟨b,hb₀,hb₁⟩ := exists_between hB
  have hAb : ∀ᶠ i in atTop, A i ≤ b :=
    (reedMuller_exact_count_eventually_lt hQ2 hPublished hR hm hrate hw hpos hx b hb₀).mono
      (fun _ h => h.le)
  exact (limsup_le_of_le hb hAb).trans_lt hb₁

open Lean in
run_cmd do
  for name in #[``reedMuller_exact_count_eventually_lt, ``reedMuller_exact_count_limsup_le] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
