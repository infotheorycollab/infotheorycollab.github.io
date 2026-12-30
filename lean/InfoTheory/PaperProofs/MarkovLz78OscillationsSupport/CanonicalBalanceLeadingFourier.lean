import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalDSTBalanceRemainder
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.LeadingBalanceHarmonic
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.PeriodicFourierShift

/-! Fourier coefficients of the leading approximation to the actual
canonical renewal balance profile. -/

noncomputable section

open Complex Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The canonical linear approximation is continuous on the real axis and
has the exact phase-weighted leading coefficient at each positive harmonic. -/
theorem canonicalBalanceLinear_fourier {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (hω : 1 ≤ 2 * Real.pi / d) {k : ℕ} (hk : 1 ≤ k) :
    Continuous (fun x : ℝ => canonicalBalanceLinear M d (x : ℂ)) ∧
    fourierCoeffOn hd.1 (fun x : ℝ => canonicalBalanceLinear M d (x : ℂ)) (k : ℤ) =
      PosMarkov.fourierKernel ((k : ℝ) * (2 * Real.pi / d)) *
        leadingHarmonicFactor M d (canonicalMarkMean M) k := by
  let t := canonicalMarkMean M
  let H := canonicalDepthStrip M d
  let R (i j : Fin s) := canonicalMarkStrip M d i j
  let ell (j : Fin s) := (canonicalBalanceEll M j : ℂ)
  let K (i : Fin s) (x : ℝ) := H i (x : ℂ) + ∑ j, R i j (x : ℂ) * ell j
  let D := canonicalPoissonDSTData M
  have hJ' : JansonRenewalInput := markovRenewalInput_of_scalar hJ
  have hProf := renewal_profiles_from_janson M D hJ'
  have htPos (i : Fin s) : 0 < t i :=
    M.eps_pos.trans_le ((canonicalMarkMean_isProbVec_and_ge_eps M hJ hd).2 i)
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hHCont (i : Fin s) : Continuous (fun x : ℝ => H i (x : ℂ)) := by
    simp_rw [H, canonicalDepthStrip_eq_real M hJ hd hω]
    exact Complex.continuous_ofReal.comp ((hProf.1 i).sub continuous_const |>.const_mul _)
  have hRCont (i j : Fin s) : Continuous (fun x : ℝ => R i j (x : ℂ)) := by
    simp_rw [R, canonicalMarkStrip_eq_real M hJ hd hω]
    exact Complex.continuous_ofReal.comp (((continuous_apply j).comp (hProf.2.1.cont i)).sub continuous_const)
  have hHPeriod (i : Fin s) : Function.Periodic (fun x : ℝ => H i (x : ℂ)) d := fun x => by
    change H i ((x + d : ℝ) : ℂ) = H i (x : ℂ)
    rw [Complex.ofReal_add]
    exact kernelStripSeries_periodic hd.1 (canonicalDepthAmplitude M d i) (x : ℂ)
  have hRPeriod (i j : Fin s) : Function.Periodic (fun x : ℝ => R i j (x : ℂ)) d := fun x => by
    change R i j ((x + d : ℝ) : ℂ) = R i j (x : ℂ)
    rw [Complex.ofReal_add]
    exact kernelStripSeries_periodic hd.1 (canonicalMarkAmplitude M d i j) (x : ℂ)
  have hKCont (i : Fin s) : Continuous (K i) := (hHCont i).add
    (continuous_finsetSum _ fun j _ => (hRCont i j).mul continuous_const)
  have hKPeriod (i : Fin s) : Function.Periodic (K i) d := fun x => by
    simp only [K, hHPeriod i x, hRPeriod i _ x]
  have hHCoeff (i : Fin s) : fourierCoeffOn hd.1 (fun x : ℝ => H i (x : ℂ)) k = M.fourierCoeffDepth d k i := by
    have h : (fun x : ℝ => H i (x : ℂ)) = fun x =>
        ((M.entropyRate * renewalProfileA M D i x : ℝ) : ℂ) -
          ((M.entropyRate * (M.fundCol i + canonicalDepthMean M) : ℝ) : ℂ) := by
      funext x
      dsimp only [H]
      rw [canonicalDepthStrip_eq_real M hJ hd hω]
      push_cast
      ring
    have hCont : Continuous (fun x => ((M.entropyRate * renewalProfileA M D i x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hProf.1 i).const_mul _)
    rw [h, fourierCoeffOn_sub_const hd.1 hk' hCont, fourierCoeffOn_canonicalDSTDepth M hJ hd hk']
  have hRCoeff (i j : Fin s) : fourierCoeffOn hd.1 (fun x : ℝ => R i j (x : ℂ)) k = M.fourierCoeffMark d k i j := by
    simp_rw [R, canonicalMarkStrip_eq_real M hJ hd hω, Complex.ofReal_sub]
    have hCont : Continuous (fun x => (renewalProfileT M D i x j : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (hProf.2.1.cont i))
    rw [fourierCoeffOn_sub_const hd.1 hk' hCont,
      fourierCoeffOn_canonicalDSTMark M hJ hd hk']
  have hKCoeff (i : Fin s) : fourierCoeffOn hd.1 (K i) k =
      M.fourierCoeffDepth d k i + ∑ j, ell j * M.fourierCoeffMark d k i j := by
    change fourierCoeffOn hd.1 (fun x => H i x + ∑ j, R i j x * ell j) k = _
    have hSumCont : Continuous (fun x : ℝ => ∑ j, R i j (x : ℂ) * ell j) :=
      continuous_finsetSum _ fun j _ => (hRCont i j).mul continuous_const
    rw [fourierCoeffOn_add_on_Icc hd.1 _ (hHCont i).continuousOn hSumCont.continuousOn, hHCoeff]
    rw [fourierCoeffOn_finsetSum hd.1 Finset.univ (fun j x => R i j x * ell j)
      (fun j _ => ((hRCont i j).mul continuous_const).continuousOn)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hMul : (fun x : ℝ => R i j (x : ℂ) * ell j) = fun x : ℝ => ell j * R i j (x : ℂ) :=
      funext fun _ => mul_comm _ _
    rw [hMul, fourierCoeffOn.const_mul, hRCoeff]
  have hLinear : (fun x : ℝ => canonicalBalanceLinear M d (x : ℂ)) =
      fun x => ∑ i, (t i : ℂ) * K i (x + Real.log (t i)) := by
    funext x
    simp only [canonicalBalanceLinear, t]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hShift :
        (x : ℂ) + Complex.log (canonicalMarkMean M i : ℂ) =
          ((x + Real.log (canonicalMarkMean M i) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log (show 0 ≤ canonicalMarkMean M i from (htPos i).le), Complex.ofReal_add]
    simp only [K, ell, H, R, hShift]
  rw [hLinear]
  have hTerm (i : Fin s) : Continuous (fun x : ℝ => (t i : ℂ) * K i (x + Real.log (t i))) :=
    ((hKCont i).comp (continuous_id.add continuous_const)).const_mul _
  refine ⟨continuous_finsetSum _ fun i _ => hTerm i, ?_⟩
  rw [fourierCoeffOn_finsetSum hd.1 Finset.univ (fun i x => (t i : ℂ) * K i (x + Real.log (t i)))
    (fun i _ => (hTerm i).continuousOn)]
  simp_rw [fourierCoeffOn.const_mul, fourierCoeffOn_periodic_translate hd.1 (hKPeriod _), hKCoeff]
  have hPhase (i : Fin s) : fourier (k : ℤ) (Real.log (t i) : AddCircle d) =
      Complex.exp (I * (((k : ℝ) * (2 * Real.pi / d) : ℝ) : ℂ) * (Real.log (t i) : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  simp_rw [hPhase, ← mul_assoc]
  exact leadingBalanceHarmonic_eq_sum M d t k

end InfoTheory.PaperProofs.MarkovLz78Oscillations
