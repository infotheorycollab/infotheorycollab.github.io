import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservations
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CitedInputs
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorDensity

/-! The actual diagonal Gaussian channel and its dual-SNR slice. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Independent isotropic Gaussian blocks concatenate to an isotropic block. -/
theorem awgnNoise_append_preserving (k n : ℕ) (N : ℝ) :
    MeasurePreserving (fun p : (Fin k → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2)
      ((awgnNoise k N).prod (awgnNoise n N)) (awgnNoise (k + n) N) := by
  let e : (Fin k → ℝ) × (Fin n → ℝ) ≃ᵐ (Fin (k + n) → ℝ) :=
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin n => ℝ)).symm).trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + n) => ℝ) finSumFinEquiv)
  have hPreserve : MeasurePreserving e ((awgnNoise k N).prod (awgnNoise n N)) (awgnNoise (k + n) N) := by
    have hSplit := measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin n => gaussianReal 0 N.toNNReal)
    have hReindex := measurePreserving_piCongrLeft (fun _ : Fin (k + n) => gaussianReal 0 N.toNNReal)
      finSumFinEquiv
    exact hReindex.comp hSplit.symm
  convert hPreserve using 1
  ext ⟨z, w⟩ a
  refine Fin.addCases (m := k) (n := n) (motive := fun a => Fin.append z w a = e (z, w) a) ?_ ?_ a
  · intro i
    rw [Fin.append_left]
    dsimp only [e, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.sumPiEquivProdPi]
    simp [Equiv.piCongrLeft_apply, Equiv.sumPiEquivProdPi_symm_apply]
  · intro j
    rw [Fin.append_right]
    dsimp only [e, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.sumPiEquivProdPi]
    simp [Equiv.piCongrLeft_apply, Equiv.sumPiEquivProdPi_symm_apply]

/-- The diagonal-channel input is exactly the concatenation of `S` and `G`. -/
def dualSnrDiagonalInput {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (ω : code.Ω) : Fin (k + n) → ℝ :=
  Fin.append (code.S ω) (fun i => (code.X ω i + code.Z 0 ω i) / Real.sqrt (P + N1))

theorem dualSnrDiagonalInput_measurable {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) : Measurable (dualSnrDiagonalInput code) := by
  refine measurable_pi_iff.mpr fun i => Fin.addCases ?_ ?_ i
  · intro j
    simpa [dualSnrDiagonalInput, Function.comp_def] using (measurable_pi_apply j).comp code.S_meas
  · intro j
    simpa [dualSnrDiagonalInput, Function.comp_def] using
      (((measurable_pi_apply j).comp code.X_meas).add
        ((measurable_pi_apply j).comp (code.Z_meas 0))).div_const (Real.sqrt (P + N1))

/-- The independent diagonal-channel Gaussian noise is the concatenation of
the actual auxiliary source and channel noise blocks. -/
def dualSnrDiagonalObservation {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (γ : Fin (k + n) → ℝ)
    (ω : DualSnrSample code) : Fin (k + n) → ℝ :=
  fun i => Real.sqrt (γ i) * dualSnrDiagonalInput code ω.1 i + Fin.append ω.2.1 ω.2.2 i

/-- The joint law is that of the actual input and the independent standard
Gaussian channel applied with coordinate gains `√γᵢ`. -/
theorem dualSnrDiagonalObservation_jointLaw {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (γ : Fin (k + n) → ℝ) :
    Measure.map (fun ω : DualSnrSample code =>
        (dualSnrDiagonalInput code ω.1, dualSnrDiagonalObservation code γ ω)) (dualSnrMeasure code) =
      gaussianObservationJoint (Measure.map (dualSnrDiagonalInput code) code.prob)
        (fun u i => Real.sqrt (γ i) * u i) 1 := by
  have hInput := dualSnrDiagonalInput_measurable code
  have hInputPreserve : MeasurePreserving (dualSnrDiagonalInput code) code.prob
      (Measure.map (dualSnrDiagonalInput code) code.prob) := ⟨hInput, rfl⟩
  have hPair := hInputPreserve.prod (awgnNoise_append_preserving k n 1)
  unfold gaussianObservationJoint
  rw [← hPair.map_eq, Measure.map_map (by fun_prop) hPair.measurable]
  rfl

/-- On the two-SNR slice, the diagonal observation is exactly `(T_t,Z_s)`
written as a single vector on the same sample. -/
theorem dualSnrDiagonalObservation_eq_slice {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) (ω : DualSnrSample code) :
    dualSnrDiagonalObservation code (diagSnrVec k n t s) ω =
      Fin.append (dualSnrObservation (code := code) t s ω).1 (dualSnrObservation (code := code) t s ω).2 := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [dualSnrDiagonalObservation, dualSnrDiagonalInput, diagSnrVec, dualSnrObservation, j.isLt]
  · intro j
    simp [dualSnrDiagonalObservation, dualSnrDiagonalInput, diagSnrVec, dualSnrObservation, dualSnrStrongOutput]

/-- Concatenating the observations on the two-SNR slice preserves their
conditioning sigma-algebra, since coordinate restriction recovers the pair. -/
theorem dualSnrDiagonalSigma_eq_slice {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) :
    MeasurableSpace.comap (dualSnrDiagonalObservation code (diagSnrVec k n t s)) inferInstance =
      dualSnrSigma code t s := by
  let pack (p : (Fin k → ℝ) × (Fin n → ℝ)) : Fin (k + n) → ℝ := Fin.append p.1 p.2
  let unpack (y : Fin (k + n) → ℝ) : (Fin k → ℝ) × (Fin n → ℝ) :=
    (fun i => y (Fin.castAdd n i), fun j => y (Fin.natAdd k j))
  have hPack : Measurable pack := (awgnNoise_append_preserving k n 1).measurable
  have hUnpack : Measurable unpack :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castAdd n i)).prodMk
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (Fin.natAdd k j))
  have hPacked : dualSnrDiagonalObservation code (diagSnrVec k n t s) =
      pack ∘ dualSnrObservation (code := code) t s :=
    funext (dualSnrDiagonalObservation_eq_slice code t s)
  have hUnpacked : dualSnrObservation (code := code) t s =
      unpack ∘ dualSnrDiagonalObservation code (diagSnrVec k n t s) := by
    rw [hPacked]
    funext ω
    apply Prod.ext <;> funext i <;> simp [unpack, pack]
  apply le_antisymm
  · rw [hPacked, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hPack.comap_le
  · unfold dualSnrSigma
    rw [hUnpacked, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hUnpack.comap_le

/-- The conditional covariance of the actual concatenated diagonal input. -/
def dualSnrDiagonalCovariance {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (γ : Fin (k + n) → ℝ)
    (ω : DualSnrSample code) : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  conditionalCrossCovariance (dualSnrMeasure code)
    (MeasurableSpace.comap (dualSnrDiagonalObservation code γ) inferInstance)
    (dualSnrDiagonalInput code ∘ Prod.fst) (dualSnrDiagonalInput code ∘ Prod.fst) ω

/-- In the diagonal-channel covariance, the source, channel, and cross blocks
on the slice are respectively the actual `A`, `B`, and `C`. -/
theorem dualSnrDiagonalCovariance_slice_blocks {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (t s : ℝ) (ω : DualSnrSample code) :
    let D := dualSnrDiagonalCovariance code (diagSnrVec k n t s) ω
    (∀ i j : Fin k, D (Fin.castAdd n i) (Fin.castAdd n j) = dualSnrSourceCovariance code t s ω i j) ∧
    (∀ i j : Fin n, D (Fin.natAdd k i) (Fin.natAdd k j) = dualSnrChannelCovariance code t s ω i j) ∧
    (∀ (i : Fin k) (j : Fin n), D (Fin.castAdd n i) (Fin.natAdd k j) =
      dualSnrCrossCovariance code t s ω i j) := by
  dsimp only
  simp only [dualSnrDiagonalCovariance, dualSnrDiagonalSigma_eq_slice, conditionalCrossCovariance,
    dualSnrDiagonalInput, Function.comp_def, Fin.append_left, Fin.append_right,
    dualSnrSourceCovariance, dualSnrChannelCovariance, dualSnrCrossCovariance, dualSnrStrongOutput,
    implies_true, and_self]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
