import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BinomialNormalLimit
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.UnifiedLinearExponent

/-! The Gaussian forms of the two shrinking-radius Reed–Muller statements. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set Asymptotics ReedMullerGeneralDmc
open scoped Topology Asymptotics

noncomputable def standardNormalQuantile (R : ℝ) : ℝ := by
  classical
  exact if h : R ∈ Ioo 0 1 then (exists_standardNormalCdf_eq h).choose else 0

theorem standardNormalCdf_quantile {R : ℝ} (hR : R ∈ Ioo 0 1) :
    standardNormalCdf (standardNormalQuantile R) = R := by
  unfold standardNormalQuantile
  rw [dif_pos hR]
  exact (exists_standardNormalCdf_eq hR).choose_spec

noncomputable def criticalShiftedRate (R c : ℝ) : ℝ :=
  standardNormalCdf (standardNormalQuantile R-c)

/-- Part 3 of the constant-rate theorem with the Gaussian premise
discharged by the fair-binomial convergence theorem. -/
theorem reedMuller_unified_linear_regime
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r w : ℕ → ℕ} {R : ℝ} (hR : R ∈ Ioo 0 1)
    (hr : ∀ᶠ m in atTop, r m ≤ m)
    (hRate : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hw : ∀ m, 0 < w m)
    (hwCap : ∀ᶠ m in atTop, (w m:ℝ) ≤ contactWeight R*(2:ℝ)^m)
    (hscale : (fun m => binaryLog ((2:ℝ)^m/w m)) =o[atTop] (fun m => Real.sqrt (m:ℝ))) :
    Tendsto (fun m => reedMullerCumulativeExponent m (r m) (w m))
      atTop (𝓝 (lowerSpectrumSlope R)) ∧
    Tendsto (fun m => sublinearListExponent (indexedReedMuller m (r m)) (w m))
      atTop (𝓝 (lowerSpectrumSlope R)) ∧
    ((∀ᶠ m in atTop, reedMullerLatticeStep m (r m) ∣ w m) →
      Tendsto (fun m => reedMullerExactExponent m (r m) (w m)) atTop (𝓝 (lowerSpectrumSlope R))) := by
  let q := standardNormalQuantile R
  have hq : standardNormalCdf q = R := standardNormalCdf_quantile hR
  have h := reedMuller_unified_linear_exponents (d := id) (q := q)
    hQ2 hPublished standardNormalCdf_strictMono standardizedBinomialCdf_tendsto_standardNormal
    standardNormalCdf_continuous.continuousAt (by rwa [hq]) tendsto_id hr (by rwa [hq]) hw
    (by rwa [hq]) hscale
  rwa [hq] at h

/-- Part 4 of the constant-rate theorem. The critical rate is the
Gaussian shift of the original quantile, and all subsequential limits
belong to the stated interval. -/
theorem reedMuller_critical_sqrt_regime
    (hQ2 : Q2ErasureBound) (hPublished : PublishedErasureDecay)
    {r w : ℕ → ℕ} {R c : ℝ} (hR : R ∈ Ioo 0 1)
    (hr : ∀ᶠ m in atTop, r m ≤ m)
    (hRate : Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R))
    (hw : ∀ m, 0 < w m) (hc : 0 < c)
    (hscale : Tendsto (fun m => binaryLog ((2:ℝ)^m/w m)/Real.sqrt (m:ℝ)) atTop (𝓝 c)) :
    let Rc := criticalShiftedRate R c
    let I := Icc (lowerSpectrumSlope Rc) (lowerSpectrumSlope R)
    Rc ∈ Ioo 0 R ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
      Tendsto (fun i => reedMullerCumulativeExponent (φ i) (r (φ i)) (w (φ i))) atTop (𝓝 x) →
        x ∈ I) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
      Tendsto (fun i => sublinearListExponent (indexedReedMuller (φ i) (r (φ i))) (w (φ i)))
        atTop (𝓝 x) → x ∈ I) ∧
    ((∀ᶠ m in atTop, reedMullerLatticeStep m (r m) ∣ w m) →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
        Tendsto (fun i => reedMullerExactExponent (φ i) (r (φ i)) (w (φ i))) atTop (𝓝 x) →
          x ∈ I) := by
  let q := standardNormalQuantile R
  have hq : standardNormalCdf q = R := standardNormalCdf_quantile hR
  have hRc := standardNormalCdf_mem_Ioo (q-c)
  have hLess := standardNormalCdf_strictMono (sub_lt_self q hc)
  rw [hq] at hLess
  refine ⟨⟨hRc.1,hLess⟩,?_⟩
  have h := reedMuller_critical_exponent_bounds (d := id) (q := q)
    hQ2 hPublished standardNormalCdf_strictMono standardizedBinomialCdf_tendsto_standardNormal
    standardNormalCdf_continuous.continuousAt (by rwa [hq]) hRc tendsto_id hr (by rwa [hq]) hw hc hscale
  rwa [hq] at h

open Lean in
run_cmd do
  for name in #[``standardNormalCdf_quantile, ``reedMuller_unified_linear_regime,
      ``reedMuller_critical_sqrt_regime] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
