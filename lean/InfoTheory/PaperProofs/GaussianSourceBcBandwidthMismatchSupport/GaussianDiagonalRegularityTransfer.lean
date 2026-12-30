import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrContinuity

/-! Transfer of diagonal posterior-variance regularity to both MMSEs. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Any differentiability order for the actual diagonal covariance
entries transfers to their two normalized traces on the two-SNR slice. -/
theorem dualSnrMmse_contDiffOn_of_diagonal {P N1 N2 : ℝ} {k n : ℕ} {m : ℕ∞ω}
    (code : JsccCode 2 P (noisePair N1 N2) k n) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (hEntry : ∀ i : Fin (k + n), ContDiffOn ℝ m
      (fun γ => ∫ sample, dualSnrDiagonalCovariance code γ sample i i ∂dualSnrMeasure code)
      {γ | ∀ i, 0 < γ i}) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ => dualSnrSourceMmse code p.1 p.2) (Ioi 0 ×ˢ Ioi 0) ∧
      ContDiffOn ℝ m (fun p : ℝ × ℝ => dualSnrChannelMmse code p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  let γ (p : ℝ × ℝ) := diagSnrVec k n p.1 p.2
  let D (p : ℝ × ℝ) := dualSnrDiagonalCovariance code (γ p)
  let S := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hγ : ContDiff ℝ m γ := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [γ, diagSnrVec_left] using (contDiff_fst : ContDiff ℝ m (Prod.fst : ℝ × ℝ → ℝ))
    · intro j
      simpa only [γ, diagSnrVec_right] using (contDiff_snd : ContDiff ℝ m (Prod.snd : ℝ × ℝ → ℝ))
  have hMap : MapsTo γ S {γ' | ∀ i, 0 < γ' i} := by
    intro p hp i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [γ, diagSnrVec_left, Set.mem_Ioi] using hp.1
    · intro j
      simpa only [γ, diagSnrVec_right, Set.mem_Ioi] using hp.2
  have hCoord (i : Fin (k + n)) :
      ContDiffOn ℝ m (fun p => ∫ sample, D p sample i i ∂dualSnrMeasure code) S :=
    (hEntry i).comp hγ.contDiffOn hMap
  have hS := dualSnrSource_coord_memLp code 4 (by norm_num)
  have hG := dualSnrStrongOutput_coord_memLp_of_radiallyBounded code hρ 4 (by norm_num)
  have hSourceInt (p : ℝ × ℝ) (i : Fin k) :
      Integrable (fun sample => dualSnrSourceCovariance code p.1 p.2 sample i i) (dualSnrMeasure code) :=
    (conditionalCrossCovariance_entry_memLp (dualSnrSigma code p.1 p.2) i i (hS i) (hS i)).integrable
      (by norm_num)
  have hChannelInt (p : ℝ × ℝ) (i : Fin n) :
      Integrable (fun sample => dualSnrChannelCovariance code p.1 p.2 sample i i) (dualSnrMeasure code) :=
    (conditionalCrossCovariance_entry_memLp (dualSnrSigma code p.1 p.2) i i (hG i) (hG i)).integrable
      (by norm_num)
  constructor
  · have h := (ContDiffOn.sum (s := Finset.univ) fun i _ => hCoord (Fin.castAdd n i)).div_const (k : ℝ)
    refine h.congr (fun p _ => ?_)
    unfold dualSnrSourceMmse
    congr 1
    change (∫ sample, ∑ i, dualSnrSourceCovariance code p.1 p.2 sample i i ∂dualSnrMeasure code) = _
    rw [integral_finsetSum Finset.univ (fun i _ => hSourceInt p i)]
    exact Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun sample =>
      ((dualSnrDiagonalCovariance_slice_blocks code p.1 p.2 sample).1 i i).symm)
  · have h := (ContDiffOn.sum (s := Finset.univ) fun i _ => hCoord (Fin.natAdd k i)).div_const (k : ℝ)
    refine h.congr (fun p _ => ?_)
    unfold dualSnrChannelMmse
    congr 1
    change (∫ sample, ∑ i, dualSnrChannelCovariance code p.1 p.2 sample i i ∂dualSnrMeasure code) = _
    rw [integral_finsetSum Finset.univ (fun i _ => hChannelInt p i)]
    exact Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun sample =>
      ((dualSnrDiagonalCovariance_slice_blocks code p.1 p.2 sample).2.1 i i).symm)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
