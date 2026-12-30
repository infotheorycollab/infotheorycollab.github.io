import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalChannel
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorTowers

/-! Centering the strong channel output leaves the posterior covariances unchanged. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Subtracting constant vectors preserves conditional cross-covariance. -/
theorem conditionalCrossCovariance_sub_const {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] {μ : Measure Ω} [IsFiniteMeasure μ] {H : MeasurableSpace Ω}
    (hH : H ≤ mΩ) {U : Ω → ι → ℝ} {V : Ω → κ → ℝ}
    (hU : ∀ i, MemLp (fun ω => U ω i) 2 μ) (hV : ∀ j, MemLp (fun ω => V ω j) 2 μ)
    (a : ι → ℝ) (b : κ → ℝ) :
    letI : MeasurableSpace Ω := mΩ
    conditionalCrossCovariance μ H (fun ω => U ω - a) (fun ω => V ω - b) =ᵐ[μ]
      conditionalCrossCovariance μ H U V := by
  letI : MeasurableSpace Ω := mΩ
  have hResidue {X : Ω → ℝ} (hX : MemLp X 2 μ) (x : ℝ) :
      (X - fun _ => x) - μ[X - (fun _ => x) | H] =ᵐ[μ] X - μ[X | H] := by
    have hMean := condExp_sub (hX.integrable (by norm_num)) (integrable_const x) H
    filter_upwards [hMean] with ω hω
    simp only [Pi.sub_apply] at hω ⊢
    rw [hω, condExp_const hH]
    ring
  have hEntry (i : ι) (j : κ) : ∀ᵐ ω ∂μ,
      conditionalCrossCovariance μ H (fun ω => U ω - a) (fun ω => V ω - b) ω i j =
        conditionalCrossCovariance μ H U V ω i j := by
    have hi := hResidue (hU i) (a i)
    have hj := hResidue (hV j) (b j)
    have hShift := condExp_centered_mul hH ((hU i).sub (memLp_const (a i)))
      ((hV j).sub (memLp_const (b j)))
    have hOrig := condExp_centered_mul hH (hU i) (hV j)
    exact hShift.symm.trans ((condExp_congr_ae (hi.mul hj)).trans hOrig)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hEntry i)] with ω hω
  exact Matrix.ext hω

/-- The deterministic mean vector subtracted in Appendix A. -/
def dualSnrStrongMean {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (j : Fin n) : ℝ :=
  ∫ ω, dualSnrStrongOutput (code := code) ω j ∂dualSnrMeasure code

/-- The centered strong-channel input in the regularity proof. -/
def dualSnrCenteredStrongOutput {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (ω : DualSnrSample code) : Fin n → ℝ :=
  dualSnrStrongOutput (code := code) ω - dualSnrStrongMean code

/-- The centered channel observation, with the original source observation
and auxiliary noise on the same sample. -/
def dualSnrCenteredObservation {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) (ω : DualSnrSample code) :
    (Fin k → ℝ) × (Fin n → ℝ) :=
  ((dualSnrObservation (code := code) t s ω).1,
    (dualSnrObservation (code := code) t s ω).2 - Real.sqrt s • dualSnrStrongMean code)

theorem dualSnrCenteredObservation_channel_eq {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) (ω : DualSnrSample code) :
    (dualSnrCenteredObservation code t s ω).2 =
      Real.sqrt s • dualSnrCenteredStrongOutput code ω + ω.2.2 := by
  funext j
  simp only [dualSnrCenteredObservation, dualSnrCenteredStrongOutput, dualSnrObservation,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Centering the channel observation does not change its sigma-algebra
jointly with the source observation. -/
theorem dualSnrCenteredSigma_eq {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) :
    MeasurableSpace.comap (dualSnrCenteredObservation code t s) inferInstance = dualSnrSigma code t s := by
  let c := Real.sqrt s • dualSnrStrongMean code
  let f (p : (Fin k → ℝ) × (Fin n → ℝ)) := (p.1, p.2 - c)
  let g (p : (Fin k → ℝ) × (Fin n → ℝ)) := (p.1, p.2 + c)
  have hf : Measurable f := measurable_fst.prodMk (measurable_snd.sub measurable_const)
  have hg : Measurable g := measurable_fst.prodMk (measurable_snd.add measurable_const)
  have hF : dualSnrCenteredObservation code t s = f ∘ dualSnrObservation (code := code) t s := rfl
  have hG : dualSnrObservation (code := code) t s = g ∘ dualSnrCenteredObservation code t s := by
    funext ω
    simp [Function.comp_def, g, dualSnrCenteredObservation, c]
  apply le_antisymm
  · rw [hF, dualSnrSigma, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hf.comap_le
  · rw [dualSnrSigma, hG, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le

/-- The strong-output covariance and source–channel cross covariance from
the centered model agree with the original posterior covariance blocks. -/
theorem dualSnrCenteredCovariances_ae_eq {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) :
    let μ := dualSnrMeasure code
    let H := MeasurableSpace.comap (dualSnrCenteredObservation code t s) inferInstance
    letI : MeasurableSpace (DualSnrSample code) :=
      @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
    (conditionalCrossCovariance μ H (dualSnrCenteredStrongOutput code) (dualSnrCenteredStrongOutput code)
      =ᵐ[μ] dualSnrChannelCovariance code t s) ∧
      (conditionalCrossCovariance μ H (code.S ∘ Prod.fst) (dualSnrCenteredStrongOutput code)
        =ᵐ[μ] dualSnrCrossCovariance code t s) := by
  intro μ H
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hEq : H = dualSnrSigma code t s := dualSnrCenteredSigma_eq code t s
  have hH := dualSnrSigma_le code t s
  have hS (i : Fin k) : MemLp (fun ω : DualSnrSample code => code.S ω.1 i) 2 μ :=
    (memLp_coord_of_integrable_vecNormSq code.S_meas code.S_sq_int i).comp_measurePreserving
      (dualSnrMeasure_preserving_fst code)
  have hG := dualSnrStrongOutput_memLp code
  rw [hEq]
  refine ⟨conditionalCrossCovariance_sub_const hH hG hG _ _, ?_⟩
  have h := conditionalCrossCovariance_sub_const hH hS hG 0 (dualSnrStrongMean code)
  simp only [sub_zero] at h
  exact h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
