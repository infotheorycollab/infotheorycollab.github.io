import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionStep

/-! The actual finite-code concave-Gronwall bound under bandwidth compression. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped MeasureTheory Topology ENNReal ContDiff

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The finite-code inequality in Theorem 4(a), with the actual Gaussian
source, noises, and decoders. -/
theorem theorem4_part_a_finite_code_actual {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hn : 0 < n) (hnk : n < k)
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {D1 D2 : ℝ} (hD1 : code.distortion 0 ≤ D1) (hD1le : D1 ≤ 1)
    (hD2 : code.distortion 1 ≤ D2) (hD2p : 0 < D2)
    (sub : AdmissibleSubsolution ((n : ℝ) / (k : ℝ)) (cParam P N1)
      (p2pLimit P N1 ((n : ℝ) / (k : ℝ))) D1 (wParam P N1 N2))
    (hD2lt : D2 < sub.u (wParam P N1 N2))
    (T : ℝ) (hT : 0 < T) (hT_le : T ≤ Tstar (sub.u (wParam P N1 N2)) D2) :
    let b := (n : ℝ) / (k : ℝ)
    let c := cParam P N1
    let w := wParam P N1 N2
    let d₁ := p2pLimit P N1 b
    let δ := deltaExcess D1 d₁
    (∫⁻ t in Ioo (0 : ℝ) T,
      ENNReal.ofReal ((sub.u w / (1 + t) - D2 / (1 + t * D2)) ^ 2 /
        (δ + log ((1 + t) / (1 + t * d₁))))) ≤
    ENNReal.ofReal (∫ s in Ioc (0 : ℝ) w,
      (sub.W s / sub.W w) ^ 2 * (1 / (1 + s)) * (1 - dFn b c s / (1 + T))) := by
  classical
  intro b c w d₁ δ
  let μ := dualSnrMeasure code
  let m := dualSnrSourceMmse code
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  let a (p : ℝ × ℝ) := frobBracket μ k (dualSnrSourceCovariance code p.1 p.2)
  let A (t s : ℝ) := S.piecewise a (fun _ => 0) (t, s)
  let wgt (s : ℝ) := (sub.W s / sub.W w) ^ 2 * (1 / (1 + s))
  have hk := hn.trans hnk
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)
  have hb₁ : b < 1 := (div_lt_one (Nat.cast_pos.mpr hk)).mpr (Nat.cast_lt.mpr hnk)
  have hc₀ := cParam_pos hP hN1
  have hc := cParam_lt_one hP hN1
  have hw := wParam_pos hP hN1 hN12
  have hLam := sub.lam_integrable_actual hb hb₁ hc₀ hc hw
  have hD1floor : d₁ ≤ D1 :=
    (show d₁ ≤ code.distortion 0 from by
      simpa only [d₁, b, noisePair, Matrix.cons_val_zero] using
        code.p2pLimit_le_distortion hk hn hP 0 (by simpa [noisePair] using hN1)).trans hD1
  have hM : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => m p.1 p.2) S :=
    (dualSnrMmse_contDiffOn_one code hP hN1 hρ).1
  have hADomain (t s : ℝ) (ht : 0 < t) (hs : 0 < s) : A t s = a (t, s) :=
    Set.piecewise_eq_of_mem S a _ (show (t, s) ∈ S from ⟨ht, hs⟩)
  have hANN (t s : ℝ) : 0 ≤ A t s := by
    by_cases h : (t, s) ∈ S
    · unfold A
      rw [Set.piecewise_eq_of_mem S a _ h]
      exact frobBracket_nonneg μ k _
    · unfold A
      rw [Set.piecewise_eq_of_notMem S a _ h] <;> exact le_rfl
  have hAM : Measurable (fun p : ℝ × ℝ => A p.1 p.2) :=
    (dualSnrSourceCovarianceBracket_continuousOn code hP hN1 hρ).measurable_piecewise
      continuousOn_const (measurableSet_Ioi.prod measurableSet_Ioi)
  have hStep (t : ℝ) (ht : 0 < t) :=
    theorem4_part_a_gronwall_step_actual code hn hnk hP hN1 hN12 hρ hD1 hD1le hD2 hD2p sub ht
  have hAE (t : ℝ) (ht : 0 < t) :
      (fun s => wgt s * a (t, s)) =ᵐ[volume.restrict (Ioc 0 w)] (fun s => wgt s * A t s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [hADomain t s ht hs.1]
  refine compressionFiniteBound_of_gronwall hP hN1 hN12 hn hnk m A (m 0) hM
    (fun t ht s hs => ?_) hANN hAM
    (fun s hs => (dualSnrMmse_tendsto_sourceZero code hP hN1 hρ hs.le).1)
    (fun s _ => dualSnrSourceMmse_le_one code hk 0 s)
    (fun t ht s hs => dualSnrSourceMmse_ge_entropyFloor code hk hn hP hN1 hρ ht.le hs.le)
    hD1floor sub hLam hD2p hD2lt T hT hT_le (fun t ht => ?_) (hStep 1 zero_lt_one).1 (fun t ht => ?_)
  · rw [hADomain t s ht hs]
    exact (dualSnrMmse_derivative_identities code hP hN1 hρ ht hs).2.1
  · have h := (hStep t ht.1).2.2
    rw [show (∫ s in Ioc (0 : ℝ) w, wgt s * A t s) =
      ∫ s in Ioc (0 : ℝ) w, wgt s * a (t, s) from integral_congr_ae (hAE t ht.1).symm]
    exact h
  · exact (hStep t ht.1).2.1.congr (hAE t ht.1)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
