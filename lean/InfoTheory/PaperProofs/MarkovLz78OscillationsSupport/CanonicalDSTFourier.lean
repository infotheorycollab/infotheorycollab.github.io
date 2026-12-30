import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTRenewalFourierWeights
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTFixedStackProfiles
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovScalarRenewalLimit

/-! Equation (6) for the actual renewal depth and mark profiles defined
from the canonical digital search tree series. -/

noncomputable section

open Filter Set
open scoped Topology Matrix

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem fourier_phase_eq_paper (d : ℝ) (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle d) =
      Complex.exp (Complex.I * (((k : ℝ) * (2 * Real.pi / d) : ℝ) : ℂ) * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- The Fourier coefficients of the actual normalized depth profile
agree with the `α` weights in equation (6). -/
theorem fourierCoeffOn_canonicalDSTDepth {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) {k : ℤ} (hk : k ≠ 0) (i : Fin s) :
    fourierCoeffOn hd.1 (fun x => ((M.entropyRate * renewalProfileA M (canonicalPoissonDSTData M) i x : ℝ) : ℂ)) k =
      M.fourierCoeffDepth d k i := by
  let D := canonicalPoissonDSTData M
  let F := canonicalPoissonDepth M
  let A := renewalProfileA M D i
  let V := M.prodUInv *ᵥ fun j => iteratedDeriv 2 (F j) 0
  let u : ℝ := (k : ℝ) * (2 * Real.pi / d)
  have hJ' : JansonRenewalInput := markovRenewalInput_of_scalar hJ
  have hF : ∀ j, AnalyticOnNhd ℝ (F j) univ := canonicalPoissonDepth_analytic M
  have hrec (j : Fin s) (z : ℝ) : deriv (F j) z + F j z = 1 + (1 : ℝ) * z + ∑ l, F l (M.P j l * z) := by
    simpa only [one_mul] using canonicalPoissonDepth_equation M j z
  have hPer : Function.Periodic A d := ((renewal_profiles_from_janson M D hJ').2.2.2 hd.1 hd).1 i
  have hErr : Tendsto (fun x => F i (Real.exp x) / Real.exp x - (1 / M.entropyRate) * x - A x) atTop (𝓝 0) := by
    refine (renewalProfile_depth_error_tendsto M D hJ' i).congr fun x => ?_
    change F i (Real.exp x) / Real.exp x - (x / M.entropyRate + A x) = _
    ring
  have hV (j : Fin s) : V j = M.vecVF j := by
    have h0 (l : Fin s) : iteratedDeriv 2 (F l) 0 = 1 :=
      dstDepth_second_deriv_zero M F (fun k => (hF k).contDiff) (fun k => poissonAffineSeries_zero M _ _ k)
        (canonicalPoissonDepth_equation M) l
    simp only [V, PosMarkov.vecVF, Matrix.mulVec, dotProduct, h0, mul_one]
  have hCoe := dstLogProfile_fourier_weights M F (fun _ => 1) (fun _ => 1) hF hrec
    hJ' i hd hk (1 / M.entropyRate) A hPer hErr
  have hf : 2 * Real.pi * (k : ℝ) / d = u := by dsimp only [u]; ring
  rw [hf] at hCoe
  change fourierCoeffOn hd.1 (fun x => (A x : ℂ)) k = PosMarkov.fourierKernel u / (M.entropyRate : ℂ) *
      ∑ l, ((M.weightW l * V l : ℝ) : ℂ) * fourier k ((M.potential i - M.potential l : ℝ) : AddCircle d) at hCoe
  change fourierCoeffOn hd.1 (fun x => ((M.entropyRate * A x : ℝ) : ℂ)) k = _
  simp_rw [Complex.ofReal_mul]
  rw [fourierCoeffOn.const_mul, hCoe, PosMarkov.fourierCoeffDepth]
  have hRate : (M.entropyRate : ℂ) ≠ 0 := by exact_mod_cast M.entropyRate_pos.ne'
  have hSum : (∑ l, ((M.weightW l * V l : ℝ) : ℂ) * fourier k ((M.potential i - M.potential l : ℝ) : AddCircle d)) =
      ∑ l, Complex.exp (Complex.I * (((k : ℝ) * (2 * Real.pi / d) : ℝ) : ℂ) * (M.potential i - M.potential l)) *
        (M.alphaWeight l : ℂ) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hV, fourier_phase_eq_paper, PosMarkov.alphaWeight]
    push_cast
    ring
  rw [hSum]
  change (M.entropyRate : ℂ) * (PosMarkov.fourierKernel u / (M.entropyRate : ℂ) * _) =
    PosMarkov.fourierKernel u * _
  rw [← mul_assoc, mul_div_assoc', mul_comm (M.entropyRate : ℂ) (PosMarkov.fourierKernel u),
    mul_div_cancel_right₀ _ hRate]
  simp only [Complex.ofReal_mul]

/-- The Fourier coefficients of each actual mark coordinate agree with
that column of the `β` weights in equation (6). -/
theorem fourierCoeffOn_canonicalDSTMark {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) {k : ℤ} (hk : k ≠ 0) (i j : Fin s) :
    fourierCoeffOn hd.1 (fun x => (renewalProfileT M (canonicalPoissonDSTData M) i x j : ℂ)) k =
      M.fourierCoeffMark d k i j := by
  let D := canonicalPoissonDSTData M
  let F := fun i => canonicalPoissonMark M i j
  let T := fun x => renewalProfileT M D i x j
  let V := M.prodUInv *ᵥ fun l => iteratedDeriv 2 (F l) 0
  let u : ℝ := (k : ℝ) * (2 * Real.pi / d)
  have hJ' : JansonRenewalInput := markovRenewalInput_of_scalar hJ
  have hF : ∀ l, AnalyticOnNhd ℝ (F l) univ := fun l => canonicalPoissonMark_analytic M l j
  have hrec (l : Fin s) (z : ℝ) : deriv (F l) z + F l z = M.P l j + (0 : ℝ) * z + ∑ m, F m (M.P l m * z) := by
    simpa only [zero_mul, add_zero] using canonicalPoissonMark_equation M l j z
  have hPer : Function.Periodic T d := fun x => congrFun (((renewal_profiles_from_janson M D hJ').2.2.2 hd.1 hd).2 i x) j
  have hErr : Tendsto (fun x => F i (Real.exp x) / Real.exp x - 0 * x - T x) atTop (𝓝 0) := by
    simp only [zero_mul, sub_zero]
    change Tendsto (fun x => D.uG i j x - renewalProfileT M D i x j) atTop (𝓝 0)
    exact renewalProfile_mark_error_tendsto M D hJ' i j
  have hV (l : Fin s) : V l = M.matVG l j := by
    have h0 (m : Fin s) : iteratedDeriv 2 (F m) 0 = ((M.matP - 1) * M.matP) m j :=
      dstMark_second_deriv_zero M F j (fun t => (hF t).contDiff) (fun t => poissonAffineSeries_zero M _ _ t)
        (fun t x => canonicalPoissonMark_equation M t j x) m
    simp only [V, Matrix.mulVec, dotProduct, h0, PosMarkov.matVG, Matrix.mul_apply]
  have hCoe := dstLogProfile_fourier_weights M F (fun l => M.P l j) (fun _ => 0) hF hrec hJ' i hd hk 0 T hPer hErr
  have hf : 2 * Real.pi * (k : ℝ) / d = u := by dsimp only [u]; ring
  rw [hf] at hCoe
  change fourierCoeffOn hd.1 (fun x => (T x : ℂ)) k = PosMarkov.fourierKernel u / (M.entropyRate : ℂ) *
      ∑ l, ((M.weightW l * V l : ℝ) : ℂ) * fourier k ((M.potential i - M.potential l : ℝ) : AddCircle d) at hCoe
  change fourierCoeffOn hd.1 (fun x => (T x : ℂ)) k = _
  rw [hCoe, PosMarkov.fourierCoeffMark]
  simp only [hV, fourier_phase_eq_paper, PosMarkov.betaWeight, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
