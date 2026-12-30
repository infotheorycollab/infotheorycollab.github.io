import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTLogProfileFourier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathFourierTransform

/-! The lattice renewal integral combines the transforms for the separate
starting letters into the paper's common ordered-product weights. -/

noncomputable section

open Filter Set
open scoped Topology Matrix

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem fourier_potential_mul {s : ℕ} (M : PosMarkov s) (d : ℝ) (k : ℤ)
    (i j l : Fin s) :
    fourier k ((M.potential i - M.potential j : ℝ) : AddCircle d) *
      fourier k ((M.potential j - M.potential l : ℝ) : AddCircle d) =
      fourier k ((M.potential i - M.potential l : ℝ) : AddCircle d) := by
  rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- After summing over the initial state, the rescaled second derivative
has the gamma multiplier and the common column weights `π U`. -/
theorem fourierCoeffOn_lattice_dstDerivativeReward {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ)
    (hrec : ∀ i z, deriv (F i) z + F i z = a i + b i * z + ∑ j, F j (M.P i j * z))
    (i : Fin s) {d : ℝ} (hd : M.IsLattice d) (k : ℤ) :
    let V := M.prodUInv *ᵥ fun j => iteratedDeriv 2 (F j) 0
    let u : ℝ := 2 * Real.pi * (k : ℝ) / d
    fourierCoeffOn hd.1 (fun x => (latticeRenewalLimit M d (dstDerivativeReward F) i x : ℂ)) k =
      Complex.Gamma (1 - Complex.I * (u : ℂ)) / (M.entropyRate : ℂ) *
        ∑ l, ((M.weightW l * V l : ℝ) : ℂ) * fourier k ((M.potential i - M.potential l : ℝ) : AddCircle d) := by
  intro V u
  let scale : ℂ := Complex.Gamma (1 - Complex.I * (u : ℂ))
  let phase (j l : Fin s) := fourier k ((M.potential j - M.potential l : ℝ) : AddCircle d)
  let W : Fin s → Fin s → ℂ := fun j l => ((M.prodU j l * V l : ℝ) : ℂ)
  let invH : ℂ := ((1 / M.entropyRate : ℝ) : ℂ)
  rw [fourierCoeffOn_latticeRenewalLimit M _ (dstDerivativeReward_exp_decay M F a b hF hrec) hd.1]
  simp_rw [integral_fourier_dstDerivativeReward M F a b hF hrec _ hd k]
  change invH * (∑ j, (M.pi j : ℂ) * (phase i j * (scale * ∑ l, W j l * phase j l))) =
    scale / (M.entropyRate : ℂ) * ∑ l, ((M.weightW l * V l : ℝ) : ℂ) * phase i l
  have hPhase (j l : Fin s) : phase i j * phase j l = phase i l := fourier_potential_mul M d k i j l
  have hRow (j : Fin s) : (M.pi j : ℂ) * (phase i j * (scale * ∑ l, W j l * phase j l)) =
      ∑ l, scale * ((M.pi j : ℂ) * W j l) * phase i l := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hPhase j l]
    ring
  have hCol (l : Fin s) : (∑ j, scale * ((M.pi j : ℂ) * W j l) * phase i l) =
      scale * (((M.weightW l * V l : ℝ) : ℂ) * phase i l) := by
    simp only [W, PosMarkov.weightW, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hRow]
  rw [Finset.sum_comm]
  simp_rw [hCol, ← Finset.mul_sum]
  dsimp only [invH]
  push_cast
  ring

/-- For every nonzero lattice harmonic, the actual log-Poisson profile
has the scalar version of the Fourier weight formula. -/
theorem dstLogProfile_fourier_weights {s : ℕ} (M : PosMarkov s)
    (F : Fin s → ℝ → ℝ) (a b : Fin s → ℝ)
    (hF : ∀ i, AnalyticOnNhd ℝ (F i) Set.univ)
    (hrec : ∀ i z, deriv (F i) z + F i z = a i + b i * z + ∑ j, F j (M.P i j * z))
    (hJ : JansonRenewalInput) (i : Fin s) {d : ℝ} (hd : M.IsLattice d) {k : ℤ} (hk : k ≠ 0)
    (slope : ℝ) (f : ℝ → ℝ) (hf : Function.Periodic f d)
    (hlim : Tendsto (fun x => F i (Real.exp x) / Real.exp x - slope * x - f x) atTop (𝓝 0)) :
    let V := M.prodUInv *ᵥ fun j => iteratedDeriv 2 (F j) 0
    let u : ℝ := 2 * Real.pi * (k : ℝ) / d
    fourierCoeffOn hd.1 (fun x => (f x : ℂ)) k =
      PosMarkov.fourierKernel u / (M.entropyRate : ℂ) *
        ∑ l, ((M.weightW l * V l : ℝ) : ℂ) * fourier k ((M.potential i - M.potential l : ℝ) : AddCircle d) := by
  intro V u
  let m := (Complex.I * (u : ℂ)) * (1 + Complex.I * (u : ℂ))
  let C := fourierCoeffOn hd.1 (fun x => (f x : ℂ)) k
  let P := ∑ l, ((M.weightW l * V l : ℝ) : ℂ) * fourier k ((M.potential i - M.potential l : ℝ) : AddCircle d)
  have hU : (u : ℂ) ≠ 0 := by
    have hi : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    exact_mod_cast (div_ne_zero (mul_ne_zero (by positivity : 2 * Real.pi ≠ 0) hi) hd.1.ne' : u ≠ 0)
  have hPlus : 1 + Complex.I * (u : ℂ) ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero hU) hPlus
  have hcoeff : m * C = Complex.Gamma (1 - Complex.I * (u : ℂ)) / (M.entropyRate : ℂ) * P :=
    (dstLogProfile_fourier_multiplier M F a b hF hrec hJ i hd hk slope f hf hlim).symm.trans
      (fourierCoeffOn_lattice_dstDerivativeReward M F a b hF hrec i hd k)
  change C = PosMarkov.fourierKernel u / (M.entropyRate : ℂ) * P
  calc
    C = (Complex.Gamma (1 - Complex.I * (u : ℂ)) / (M.entropyRate : ℂ) * P) / m :=
      (eq_div_iff hm).mpr (by rw [mul_comm, hcoeff])
    _ = _ := by rw [PosMarkov.fourierKernel]; change _ = (_ / m) / _ * _; ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
