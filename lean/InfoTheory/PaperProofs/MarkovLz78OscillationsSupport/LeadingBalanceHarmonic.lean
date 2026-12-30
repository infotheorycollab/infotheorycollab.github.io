import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.SmallSpan

/-! Algebra of the linear balance approximation: adding the depth and
mark coefficients and shifting each by its mean-proportion logarithm
produces the two phase sums in the printed leading harmonic. -/

noncomputable section

open Complex

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

set_option maxHeartbeats 1200000 in
/-- The phase-weighted depth and mark coefficients of the linear
approximation factor into the gamma kernel and `leadingHarmonicFactor`. -/
theorem leadingBalanceHarmonic_eq_sum {s : ℕ} (M : PosMarkov s) (d : ℝ)
    (t : Fin s → ℝ) (k : ℕ) :
    let u : ℝ := (k : ℝ) * (2 * Real.pi / d)
    let ell := fun j => Real.log (t j) + M.entropyRate * M.fundCol j
    (∑ i, (t i : ℂ) * Complex.exp (I * (u : ℂ) * (Real.log (t i) : ℂ)) *
      (M.fourierCoeffDepth d (k : ℤ) i + ∑ j, (ell j : ℂ) * M.fourierCoeffMark d (k : ℤ) i j)) =
      PosMarkov.fourierKernel u * leadingHarmonicFactor M d t k := by
  intro u ell
  let φ := fun x : ℝ => Complex.exp (I * (u : ℂ) * (x : ℂ))
  let c := M.potential
  let g := PosMarkov.fourierKernel u
  let B := ∑ l, ((M.alphaWeight l + ∑ j, M.betaWeight l j * ell j : ℝ) : ℂ) * φ (-c l)
  have hφ (x y : ℝ) : φ (x + y) = φ x * φ y := by
    simp only [φ, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hφsub (x y : ℝ) : φ (x - y) = φ x * φ (-y) := by
    simpa only [sub_eq_add_neg] using hφ x (-y)
  let ω := 2 * Real.pi / d
  have hFreq : ((k : ℝ) : ℂ) * (ω : ℂ) = (u : ℂ) := (Complex.ofReal_mul _ _).symm
  have hPhase (x y : ℝ) :
      Complex.exp (I * (((k : ℝ) : ℂ) * (ω : ℂ)) * ((x : ℂ) - (y : ℂ))) = φ x * φ (-y) := by
    rw [hFreq, ← Complex.ofReal_sub]
    exact hφsub x y
  have factor (i : Fin s) (a : Fin s → ℝ) :
      g * (∑ l, Complex.exp (I * (((k : ℝ) : ℂ) * (ω : ℂ)) * ((c i : ℂ) - (c l : ℂ))) * (a l : ℂ)) =
        (g * φ (c i)) * ∑ l, (a l : ℂ) * φ (-c l) := by
    simp only [hPhase, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hDepth (i : Fin s) : M.fourierCoeffDepth d (k : ℤ) i =
      (g * φ (c i)) * ∑ l, (M.alphaWeight l : ℂ) * φ (-c l) := by
    simpa only [PosMarkov.fourierCoeffDepth, Int.cast_natCast] using factor i M.alphaWeight
  have hMark (i j : Fin s) : M.fourierCoeffMark d (k : ℤ) i j =
      (g * φ (c i)) * ∑ l, (M.betaWeight l j : ℂ) * φ (-c l) := by
    simpa only [PosMarkov.fourierCoeffMark, Int.cast_natCast] using factor i (fun l => M.betaWeight l j)
  have hSwap : (∑ j, (ell j : ℂ) * ∑ l, (M.betaWeight l j : ℂ) * φ (-c l)) =
      ∑ l, (∑ j, (M.betaWeight l j : ℂ) * (ell j : ℂ)) * φ (-c l) := calc
    _ = ∑ j, ∑ l, (ell j : ℂ) * ((M.betaWeight l j : ℂ) * φ (-c l)) :=
      Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
    _ = ∑ l, ∑ j, (ell j : ℂ) * ((M.betaWeight l j : ℂ) * φ (-c l)) := Finset.sum_comm
    _ = _ := (Finset.sum_congr rfl fun l _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring)
  have hCenter (i : Fin s) : M.fourierCoeffDepth d (k : ℤ) i +
      (∑ j, (ell j : ℂ) * M.fourierCoeffMark d (k : ℤ) i j) = (g * φ (c i)) * B := by
    have hMarkSum : (∑ j, (ell j : ℂ) * M.fourierCoeffMark d (k : ℤ) i j) =
        (g * φ (c i)) * (∑ j, (ell j : ℂ) * ∑ l, (M.betaWeight l j : ℂ) * φ (-c l)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hMark]; ring
    rw [hDepth, hMarkSum, ← mul_add, hSwap, ← Finset.sum_add_distrib]
    congr 1
    simp only [B, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, add_mul]
  have hOuter : (∑ i : Fin s, (t i : ℂ) *
      Complex.exp (I * ((k : ℝ) * (ω * (c i + Real.log (t i))) : ℂ))) =
      ∑ i, (t i : ℂ) * φ (c i + Real.log (t i)) := by
    refine Finset.sum_congr rfl fun i _ => congrArg ((t i : ℂ) * ·) ?_
    apply congrArg Complex.exp
    dsimp only [φ, u, ω]
    push_cast
    ring
  have hInner : (∑ l : Fin s, ((M.alphaWeight l + ∑ j, M.betaWeight l j * ell j : ℝ) : ℂ) *
      Complex.exp (I * ((k : ℝ) * (-(ω * c l)) : ℂ))) = B := by
    refine Finset.sum_congr rfl fun l _ =>
      congrArg (((M.alphaWeight l + ∑ j, M.betaWeight l j * ell j : ℝ) : ℂ) * ·) ?_
    apply congrArg Complex.exp
    dsimp only [φ, u, ω]
    push_cast
    ring
  have hLead : leadingHarmonicFactor M d t k =
      (∑ i, (t i : ℂ) * φ (c i + Real.log (t i))) * B :=
    congrArg₂ (· * ·) hOuter hInner
  have hDistribute : g * ((∑ i, (t i : ℂ) * φ (c i + Real.log (t i))) * B) =
      ∑ i, g * (((t i : ℂ) * φ (c i + Real.log (t i))) * B) := by
    rw [Finset.sum_mul, Finset.mul_sum]
  change (∑ i, (t i : ℂ) * φ (Real.log (t i)) *
    (M.fourierCoeffDepth d (k : ℤ) i + ∑ j, (ell j : ℂ) * M.fourierCoeffMark d (k : ℤ) i j)) =
    g * leadingHarmonicFactor M d t k
  rw [hLead, hDistribute]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hCenter i, hφ]
  ring

end InfoTheory.PaperProofs.MarkovLz78Oscillations
