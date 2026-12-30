import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalGradient
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceIntegrability

/-! The three dual-SNR MMSE derivative identities for an actual Gaussian code. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

private theorem dualSnrDiagonalCovariance_entry_memLp {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (γ : Fin (k + n) → ℝ) (i j : Fin (k + n)) :
    MemLp (fun ω => dualSnrDiagonalCovariance code γ ω i j) 2 (dualSnrMeasure code) := by
  let ambient : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  letI : MeasurableSpace (DualSnrSample code) := ambient
  let H := MeasurableSpace.comap (dualSnrDiagonalObservation code γ) inferInstance
  let U := dualSnrDiagonalInput code ∘ (Prod.fst : DualSnrSample code → code.Ω)
  have hU (l : Fin (k + n)) : MemLp (fun ω => U ω l) 4 (dualSnrMeasure code) := by
    refine Fin.addCases ?_ ?_ l
    · intro a
      simpa only [U, Function.comp_def, dualSnrDiagonalInput, Fin.append_left] using
        dualSnrSource_coord_memLp code 4 (by norm_num) a
    · intro a
      simpa only [U, Function.comp_def, dualSnrDiagonalInput, Fin.append_right, dualSnrStrongOutput] using
        dualSnrStrongOutput_coord_memLp_of_radiallyBounded code hρ 4 (by norm_num) a
  exact conditionalCrossCovariance_entry_memLp (mΩ := ambient) (μ := dualSnrMeasure code) H
    (U := U) (V := U) i j (hU i) (hU j)

private theorem hasDerivAt_diagonalVariance_slice_s {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (j : Fin (k + n)) :
    HasDerivAt
      (fun r => ∫ ω, dualSnrDiagonalCovariance code (diagSnrVec k n t r) ω j j ∂dualSnrMeasure code)
      (-(∑ i : Fin n, ∫ ω,
        (dualSnrDiagonalCovariance code (diagSnrVec k n t s) ω j (Fin.natAdd k i)) ^ 2
          ∂dualSnrMeasure code)) s := by
  have hPos (i : Fin (k + n)) : 0 < diagSnrVec k n t s i := by
    unfold diagSnrVec
    split <;> assumption
  have hPath : HasDerivAt (diagSnrVec k n t) (diagSnrVec k n 0 1) s := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i.val < k
    · simpa only [diagSnrVec, if_pos hi] using hasDerivAt_const s t
    · simp only [diagSnrVec, ite_eq_right hi]
      exact hasDerivAt_id' s
  have h := hasDerivAt_dualSnrDiagonal_expectedVariance_along code hP hN hρ j hPos hPath
  simpa only [Fin.sum_univ_add, diagSnrVec_left, diagSnrVec_right, mul_zero, mul_one,
    Finset.sum_const_zero, zero_add, add_zero, Finset.sum_neg_distrib] using h

private theorem hasDerivAt_diagonalVariance_slice_t {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (j : Fin (k + n)) :
    HasDerivAt
      (fun r => ∫ ω, dualSnrDiagonalCovariance code (diagSnrVec k n r s) ω j j ∂dualSnrMeasure code)
      (-(∑ i : Fin k, ∫ ω,
        (dualSnrDiagonalCovariance code (diagSnrVec k n t s) ω j (Fin.castAdd n i)) ^ 2
          ∂dualSnrMeasure code)) t := by
  have hPos (i : Fin (k + n)) : 0 < diagSnrVec k n t s i := by
    unfold diagSnrVec
    split <;> assumption
  have hPath : HasDerivAt (fun r => diagSnrVec k n r s) (diagSnrVec k n 1 0) t := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i.val < k
    · simp only [diagSnrVec, ite_eq_left hi]
      exact hasDerivAt_id' t
    · simpa only [diagSnrVec, if_neg hi] using hasDerivAt_const t s
  have h := hasDerivAt_dualSnrDiagonal_expectedVariance_along code hP hN hρ j
    (γ := fun r => diagSnrVec k n r s) (r := t) hPos hPath
  simpa only [Fin.sum_univ_add, diagSnrVec_left, diagSnrVec_right, mul_zero, mul_one,
    Finset.sum_const_zero, zero_add, add_zero, Finset.sum_neg_distrib] using h

private theorem dualSnr_covarianceBracket_eq_entries {P N1 N2 : ℝ} {k n a b : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (γ : Fin (k + n) → ℝ) (row : Fin a → Fin (k + n)) (col : Fin b → Fin (k + n))
    {M : DualSnrSample code → Matrix (Fin a) (Fin b) ℝ}
    (hM : ∀ ω i j, dualSnrDiagonalCovariance code γ ω (row i) (col j) = M ω i j) :
    frobBracket (dualSnrMeasure code) k M =
      (∑ i : Fin a, ∑ j : Fin b, ∫ ω,
        (dualSnrDiagonalCovariance code γ ω (row i) (col j)) ^ 2 ∂dualSnrMeasure code) / (k : ℝ) := by
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hInt (i : Fin a) (j : Fin b) := (dualSnrDiagonalCovariance_entry_memLp code hρ γ (row i) (col j)).integrable_sq
  unfold frobBracket frobNormSq
  congr 1
  simp_rw [← hM]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
  exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hInt i j))

private theorem dualSnr_trace_eq_diagonalIntegrals {P N1 N2 : ℝ} {k n p : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (γ : Fin (k + n) → ℝ) (row : Fin p → Fin (k + n))
    {M : DualSnrSample code → Matrix (Fin p) (Fin p) ℝ}
    (hM : ∀ ω i, dualSnrDiagonalCovariance code γ ω (row i) (row i) = M ω i i) :
    (∫ ω, (M ω).trace ∂dualSnrMeasure code) =
      ∑ i : Fin p, ∫ ω, dualSnrDiagonalCovariance code γ ω (row i) (row i) ∂dualSnrMeasure code := by
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  unfold Matrix.trace Matrix.diag
  simp_rw [← hM]
  exact integral_finsetSum _ (fun i _ => (dualSnrDiagonalCovariance_entry_memLp code hρ γ
    (row i) (row i)).integrable (by norm_num))

/-- Lemma 1(2), the three derivative identities for the actual clipped
Gaussian model on the positive two-SNR quadrant. -/
theorem dualSnrMmse_derivative_identities {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (dualSnrSourceMmse code t)
      (-frobBracket (dualSnrMeasure code) k (dualSnrCrossCovariance code t s)) s ∧
    HasDerivAt (fun r => dualSnrSourceMmse code r s)
      (-frobBracket (dualSnrMeasure code) k (dualSnrSourceCovariance code t s)) t ∧
    HasDerivAt (dualSnrChannelMmse code t)
      (-frobBracket (dualSnrMeasure code) k (dualSnrChannelCovariance code t s)) s := by
  let jS : Fin k → Fin (k + n) := Fin.castAdd n
  let jG : Fin n → Fin (k + n) := Fin.natAdd k
  let γ := diagSnrVec k n t s
  have hS (u v : ℝ) : dualSnrSourceMmse code u v =
      (∑ j : Fin k, ∫ ω,
        dualSnrDiagonalCovariance code (diagSnrVec k n u v) ω (jS j) (jS j) ∂dualSnrMeasure code) / (k : ℝ) := by
    unfold dualSnrSourceMmse
    rw [dualSnr_trace_eq_diagonalIntegrals code hρ _ jS
      (fun ω i => (dualSnrDiagonalCovariance_slice_blocks code u v ω).1 i i)]
  have hG (u v : ℝ) : dualSnrChannelMmse code u v =
      (∑ j : Fin n, ∫ ω,
        dualSnrDiagonalCovariance code (diagSnrVec k n u v) ω (jG j) (jG j) ∂dualSnrMeasure code) / (k : ℝ) := by
    unfold dualSnrChannelMmse
    rw [dualSnr_trace_eq_diagonalIntegrals code hρ _ jG
      (fun ω i => (dualSnrDiagonalCovariance_slice_blocks code u v ω).2.1 i i)]
  have hCBracket := dualSnr_covarianceBracket_eq_entries code hρ γ jS jG
    (fun ω => (dualSnrDiagonalCovariance_slice_blocks code t s ω).2.2)
  have hABracket := dualSnr_covarianceBracket_eq_entries code hρ γ jS jS
    (fun ω => (dualSnrDiagonalCovariance_slice_blocks code t s ω).1)
  have hBBracket := dualSnr_covarianceBracket_eq_entries code hρ γ jG jG
    (fun ω => (dualSnrDiagonalCovariance_slice_blocks code t s ω).2.1)
  have hCs := HasDerivAt.fun_sum (u := Finset.univ) (fun j : Fin k => fun _ =>
    hasDerivAt_diagonalVariance_slice_s code hP hN hρ ht hs (jS j))
  have hAt := HasDerivAt.fun_sum (u := Finset.univ) (fun j : Fin k => fun _ =>
    hasDerivAt_diagonalVariance_slice_t code hP hN hρ ht hs (jS j))
  have hBs := HasDerivAt.fun_sum (u := Finset.univ) (fun j : Fin n => fun _ =>
    hasDerivAt_diagonalVariance_slice_s code hP hN hρ ht hs (jG j))
  refine ⟨?_, ?_, ?_⟩
  · change HasDerivAt (fun s' => dualSnrSourceMmse code t s') _ s
    simp_rw [hS t, hCBracket]
    simpa only [γ, Finset.sum_neg_distrib, neg_div] using hCs.div_const (k : ℝ)
  · simp_rw [hS, hABracket]
    simpa only [γ, Finset.sum_neg_distrib, neg_div] using hAt.div_const (k : ℝ)
  · change HasDerivAt (fun s' => dualSnrChannelMmse code t s') _ s
    simp_rw [hG t, hBBracket]
    simpa only [γ, Finset.sum_neg_distrib, neg_div] using hBs.div_const (k : ℝ)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
