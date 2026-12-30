import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalDSTFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ClosedBoundaryFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.FourierKernelStripSeries
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.UniformWeights
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-! Centering the actual canonical renewal profiles removes their zero
harmonics, leaving the strip extensions supplied by the Fourier kernel. -/

noncomputable section

open Complex MeasureTheory Set

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The common depth mean before adding the starting-letter constant. -/
def canonicalDepthMean {s : ℕ} (M : PosMarkov s) : ℝ :=
  nonlatticeRenewalLimit M (rewardF M (canonicalPoissonDSTData M).uF)

/-- The common mark mean over a lattice period. -/
def canonicalMarkMean {s : ℕ} (M : PosMarkov s) (j : Fin s) : ℝ :=
  nonlatticeRenewalLimit M (rewardG M (canonicalPoissonDSTData M).uG j)

theorem canonicalMarkMean_isProbVec_and_ge_eps {s : ℕ} (M : PosMarkov s)
    (hJ : JansonScalarRenewalInput) {d : ℝ} (hd : M.IsLattice d) :
    PosMarkov.IsProbVec (canonicalMarkMean M) ∧ ∀ j, M.eps ≤ canonicalMarkMean M j := by
  obtain ⟨i, _⟩ := M.univ_nonempty
  have hT := (renewal_profiles_from_janson M (canonicalPoissonDSTData M) (markovRenewalInput_of_scalar hJ)).2.1
  have hMean := markProfile_mean_prob_and_ge_eps M hT i hd.1
  have hMeanRow : (fun j => (∫ x in (0 : ℝ)..d, renewalProfileT M (canonicalPoissonDSTData M) i x j) / d) =
      canonicalMarkMean M := funext (renewalProfileT_mean_lattice M (canonicalPoissonDSTData M) hd i)
  rw [hMeanRow] at hMean
  exact hMean

/-- The depth amplitude in equation (6), before multiplication by the
Fourier kernel. -/
def canonicalDepthAmplitude {s : ℕ} (M : PosMarkov s) (d : ℝ) (i : Fin s) (k : ℤ) : ℂ :=
  ∑ j, Complex.exp (I * (((k : ℝ) * (2 * Real.pi / d) : ℝ) : ℂ) * ((M.potential i - M.potential j : ℝ) : ℂ)) *
    (M.alphaWeight j : ℂ)

/-- The mark amplitude in equation (6), before multiplication by the
Fourier kernel. -/
def canonicalMarkAmplitude {s : ℕ} (M : PosMarkov s) (d : ℝ) (i j : Fin s) (k : ℤ) : ℂ :=
  ∑ l, Complex.exp (I * (((k : ℝ) * (2 * Real.pi / d) : ℝ) : ℂ) * ((M.potential i - M.potential l : ℝ) : ℂ)) *
    (M.betaWeight l j : ℂ)

/-- The strip extension of the centered normalized depth profile. -/
def canonicalDepthStrip {s : ℕ} (M : PosMarkov s) (d : ℝ) (i : Fin s) : ℂ → ℂ :=
  kernelStripSeries (2 * Real.pi / d) (canonicalDepthAmplitude M d i)

/-- The strip extension of each centered mark coordinate. -/
def canonicalMarkStrip {s : ℕ} (M : PosMarkov s) (d : ℝ) (i j : Fin s) : ℂ → ℂ :=
  kernelStripSeries (2 * Real.pi / d) (canonicalMarkAmplitude M d i j)

private theorem norm_exp_real_phase (u x : ℝ) : ‖Complex.exp (I * (u : ℂ) * (x : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- A common positive transition floor bounds all harmonic amplitudes
uniformly in the lattice span and harmonic number. -/
theorem canonicalDSTAmplitude_bounds {s : ℕ} (M : PosMarkov s) {e : ℝ} (he : 0 < e) (heM : e ≤ M.eps) :
    let U := Real.exp (1 / e ^ 2)
    let V := Real.exp (1 / e)
    (∀ d i k, ‖canonicalDepthAmplitude M d i k‖ ≤ (s : ℝ) * (U * V)) ∧
    (∀ d i j k, ‖canonicalMarkAmplitude M d i j k‖ ≤ (s : ℝ) * (U * (2 * V) / e)) := by
  intro U V
  obtain ⟨hD, hG⟩ := M.uniform_fourier_coordinate_weights he heM
  constructor
  · intro d i k
    unfold canonicalDepthAmplitude
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin s => U * V) fun j _ => ?_).trans_eq ?_)
    · simp only [norm_mul, norm_exp_real_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hD j
    · simp
  · intro d i j k
    unfold canonicalMarkAmplitude
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin s => U * (2 * V) / e) fun l _ => ?_).trans_eq ?_)
    · simp only [norm_mul, norm_exp_real_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hG l j
    · simp

private theorem fourierCoeffOn_subtract_mean_zero {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hf : Continuous f) {m : ℝ} (hm : (∫ x in (0 : ℝ)..d, f x) / d = m) :
    fourierCoeffOn hd (fun x => ((f x - m : ℝ) : ℂ)) 0 = 0 := by
  have h := (div_eq_iff hd.ne').mp hm
  rw [fourierCoeffOn_zero_eq_integral hd]
  simp only [neg_zero, fourier_zero, one_mul, intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, h, mul_comm m d, sub_self,
    Complex.ofReal_zero, smul_zero]

/-- The centered depth series equals the actual depth profile on the real
axis, with the starting-letter and common means removed. -/
theorem canonicalDepthStrip_eq_real_of_lattice {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (i : Fin s) (x : ℝ) :
    canonicalDepthStrip M d i (x : ℂ) =
      ((M.entropyRate * (renewalProfileA M (canonicalPoissonDSTData M) i x -
        (M.fundCol i + canonicalDepthMean M)) : ℝ) : ℂ) := by
  let D := canonicalPoissonDSTData M
  let A := renewalProfileA M D i
  let mean := M.fundCol i + canonicalDepthMean M
  let f := fun x => ((M.entropyRate * (A x - mean) : ℝ) : ℂ)
  have hJ' : JansonRenewalInput := markovRenewalInput_of_scalar hJ
  have hProfiles := renewal_profiles_from_janson M D hJ'
  have hA : Continuous A := hProfiles.1 i
  have hPer : Function.Periodic A d := (hProfiles.2.2.2 hd.1 hd).1 i
  have hMean : (∫ x in (0 : ℝ)..d, A x) / d = mean := renewalProfileA_mean_lattice M D hJ' hd i
  refine kernelStripSeries_eq_on_real_of_pos hd.1 (canonicalDepthAmplitude M d i)
    ((s : ℝ) * (Real.exp (1 / M.eps ^ 2) * Real.exp (1 / M.eps))) (by positivity)
    ((canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).1 d i)
    (f := f) (fun x => by dsimp only [f]; rw [hPer x]) (by dsimp only [f]; fun_prop) ?_ x
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [ite_true]
    simp only [f, Complex.ofReal_mul]
    rw [fourierCoeffOn.const_mul, fourierCoeffOn_subtract_mean_zero hd.1 hA hMean, mul_zero]
  · rw [ite_eq_right hk]
    have hf : f = fun x => ((M.entropyRate * A x : ℝ) : ℂ) - ((M.entropyRate * mean : ℝ) : ℂ) := by
      funext x
      rw [← Complex.ofReal_sub]
      congr 1
      dsimp only [f]
      ring
    have hCont : Continuous (fun x => ((M.entropyRate * A x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hA.const_mul _)
    rw [hf, fourierCoeffOn_sub_const hd.1 hk hCont,
      fourierCoeffOn_canonicalDSTDepth M hJ hd hk, PosMarkov.fourierCoeffDepth]
    simp only [canonicalDepthAmplitude, Complex.ofReal_mul, Complex.ofReal_sub]
    apply mul_comm

/-- The centered mark series equals the actual mark profile on the real
axis, with its common mean removed. -/
theorem canonicalMarkStrip_eq_real_of_lattice {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (i j : Fin s) (x : ℝ) :
    canonicalMarkStrip M d i j (x : ℂ) =
      ((renewalProfileT M (canonicalPoissonDSTData M) i x j - canonicalMarkMean M j : ℝ) : ℂ) := by
  let D := canonicalPoissonDSTData M
  let T := fun x => renewalProfileT M D i x j
  let mean := canonicalMarkMean M j
  let f := fun x => ((T x - mean : ℝ) : ℂ)
  have hProfiles := renewal_profiles_from_janson M D (markovRenewalInput_of_scalar hJ)
  have hT : Continuous T := (continuous_apply j).comp (hProfiles.2.1.cont i)
  have hPer : Function.Periodic T d := fun x => congrFun ((hProfiles.2.2.2 hd.1 hd).2 i x) j
  have hMean : (∫ x in (0 : ℝ)..d, T x) / d = mean := renewalProfileT_mean_lattice M D hd i j
  refine kernelStripSeries_eq_on_real_of_pos hd.1 (canonicalMarkAmplitude M d i j)
    ((s : ℝ) * (Real.exp (1 / M.eps ^ 2) * (2 * Real.exp (1 / M.eps)) / M.eps))
    (by have := M.eps_pos; positivity)
    ((canonicalDSTAmplitude_bounds M M.eps_pos le_rfl).2 d i j)
    (f := f) (fun x => by dsimp only [f]; rw [hPer x]) (by dsimp only [f]; fun_prop) ?_ x
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [ite_true]
    exact fourierCoeffOn_subtract_mean_zero hd.1 hT hMean
  · rw [ite_eq_right hk]
    simp only [f, Complex.ofReal_sub]
    have hCont : Continuous (fun x => (T x : ℂ)) := Complex.continuous_ofReal.comp hT
    rw [fourierCoeffOn_sub_const hd.1 hk hCont,
      fourierCoeffOn_canonicalDSTMark M hJ hd hk, PosMarkov.fourierCoeffMark]
    simp only [canonicalMarkAmplitude, Complex.ofReal_mul, Complex.ofReal_sub]
    apply mul_comm

/-- Real-axis depth identification in the frequency range of the small-span proof. -/
theorem canonicalDepthStrip_eq_real {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (_hω : 1 ≤ 2 * Real.pi / d) (i : Fin s) (x : ℝ) :
    canonicalDepthStrip M d i (x : ℂ) =
      ((M.entropyRate * (renewalProfileA M (canonicalPoissonDSTData M) i x -
        (M.fundCol i + canonicalDepthMean M)) : ℝ) : ℂ) :=
  canonicalDepthStrip_eq_real_of_lattice M hJ hd i x

/-- Real-axis mark identification in the frequency range of the small-span proof. -/
theorem canonicalMarkStrip_eq_real {s : ℕ} (M : PosMarkov s) (hJ : JansonScalarRenewalInput)
    {d : ℝ} (hd : M.IsLattice d) (_hω : 1 ≤ 2 * Real.pi / d) (i j : Fin s) (x : ℝ) :
    canonicalMarkStrip M d i j (x : ℂ) =
      ((renewalProfileT M (canonicalPoissonDSTData M) i x j - canonicalMarkMean M j : ℝ) : ℂ) :=
  canonicalMarkStrip_eq_real_of_lattice M hJ hd i j x

/-- Common amplitude bound for both the depth profile and every mark
coordinate, given a positive lower bound on the transition entries. -/
def dstStripAmplitudeBound (s : ℕ) (e : ℝ) : ℝ :=
  (s : ℝ) * (Real.exp (1 / e ^ 2) * Real.exp (1 / e) +
    Real.exp (1 / e ^ 2) * (2 * Real.exp (1 / e)) / e)

/-- The constant in the bounds for the complex profiles and their first
derivatives. -/
def dstStripSeriesBound (s : ℕ) (e : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * dstStripAmplitudeBound s e * ∑' k : ℤ, Real.exp (-|(k : ℝ)|)

private theorem dstStripAmplitudeBound_nonneg (s : ℕ) {e : ℝ} (he : 0 < e) :
    0 ≤ dstStripAmplitudeBound s e := by unfold dstStripAmplitudeBound; positivity

theorem dstStripSeriesBound_nonneg (s : ℕ) {e : ℝ} (he : 0 < e) : 0 ≤ dstStripSeriesBound s e := by
  have hA := dstStripAmplitudeBound_nonneg s he
  have hSum : 0 ≤ ∑' k : ℤ, Real.exp (-|(k : ℝ)|) := tsum_nonneg fun _ => Real.exp_nonneg _
  unfold dstStripSeriesBound
  positivity

private theorem dstStripAmplitudeBound_spec {s : ℕ} (M : PosMarkov s) {e : ℝ}
    (he : 0 < e) (heM : e ≤ M.eps) :
    (∀ d i k, ‖canonicalDepthAmplitude M d i k‖ ≤ dstStripAmplitudeBound s e) ∧
    (∀ d i j k, ‖canonicalMarkAmplitude M d i j k‖ ≤ dstStripAmplitudeBound s e) := by
  obtain ⟨hD, hG⟩ := canonicalDSTAmplitude_bounds M he heM
  constructor
  · intro d i k
    refine (hD d i k).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (Nat.cast_nonneg _))
    positivity
  · intro d i j k
    refine (hG d i j k).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) (Nat.cast_nonneg _))
    positivity

/-- Uniform estimates for a scalar profile on the wide strip. -/
structure DSTStripProfileBounds (ω B L : ℝ) (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f (kernelClosedStrip ω)
  diff : DifferentiableOn ℂ f (kernelOpenStrip ω)
  norm_le : ∀ x ∈ kernelClosedStrip ω, ‖f x‖ ≤ B
  lip : ∀ x y, x ∈ kernelOpenStrip ω → y ∈ kernelOpenStrip ω → ‖f x - f y‖ ≤ L * ‖x - y‖

private theorem dstStripProfileBounds_of_amplitudes {ω A : ℝ} (hω : 1 ≤ ω)
    (a : ℤ → ℂ) (hA : 0 ≤ A) (ha : ∀ k, ‖a k‖ ≤ A) :
    let C := 2 * Real.sqrt Real.pi * A * ∑' k : ℤ, Real.exp (-|(k : ℝ)|)
    DSTStripProfileBounds ω (C / (ω * Real.sqrt ω)) (C / Real.sqrt ω) (kernelStripSeries ω a) := by
  intro C
  obtain ⟨hNorm, hDer, hCont, hFormula⟩ := kernelStripSeries_properties hω a hA ha
  have hConvex : Convex ℝ (kernelOpenStrip ω) := by
    change Convex ℝ {z : ℂ | |z.im| < Real.pi / 2 - 1 / ω}
    have hEq : {z : ℂ | |z.im| < Real.pi / 2 - 1 / ω} =
      {z : ℂ | -(Real.pi / 2 - 1 / ω) < z.im} ∩ {z : ℂ | z.im < Real.pi / 2 - 1 / ω} := by
      ext z
      change |z.im| < Real.pi / 2 - 1 / ω ↔
        -(Real.pi / 2 - 1 / ω) < z.im ∧ z.im < Real.pi / 2 - 1 / ω
      exact abs_lt
    rw [hEq]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hDiffAt (z : ℂ) (hz : z ∈ kernelOpenStrip ω) : DifferentiableAt ℂ (kernelStripSeries ω a) z :=
    (hFormula z hz).differentiableAt
  refine ⟨hCont, fun x hx => (hDiffAt x hx).differentiableWithinAt, hNorm, fun x y hx hy => ?_⟩
  refine Convex.norm_image_sub_le_of_norm_deriv_le hDiffAt (fun z hz => ?_) hConvex hy hx
  rw [(hFormula z hz).deriv]
  exact hDer z (show |z.im| ≤ Real.pi / 2 - 1 / ω from (show |z.im| < Real.pi / 2 - 1 / ω from hz).le)

/-- Both kinds of canonical profiles have the same uniform estimates in
a strip one inverse frequency inside the gamma boundary. -/
theorem canonicalDSTStrip_bounds {s : ℕ} (M : PosMarkov s) {e : ℝ} (he : 0 < e) (heM : e ≤ M.eps)
    (d : ℝ) (hω : 1 ≤ 2 * Real.pi / d) :
    let ω := 2 * Real.pi / d
    let C := dstStripSeriesBound s e
    (∀ i, DSTStripProfileBounds ω (C / (ω * Real.sqrt ω)) (C / Real.sqrt ω) (canonicalDepthStrip M d i)) ∧
    (∀ i j, DSTStripProfileBounds ω (C / (ω * Real.sqrt ω)) (C / Real.sqrt ω) (canonicalMarkStrip M d i j)) := by
  intro ω C
  obtain ⟨hD, hG⟩ := dstStripAmplitudeBound_spec M he heM
  exact ⟨fun i => dstStripProfileBounds_of_amplitudes hω (canonicalDepthAmplitude M d i)
    (dstStripAmplitudeBound_nonneg s he) (hD d i),
    fun i j => dstStripProfileBounds_of_amplitudes hω (canonicalMarkAmplitude M d i j)
      (dstStripAmplitudeBound_nonneg s he) (hG d i j)⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
