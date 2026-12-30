import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkObjective

/-! Benchmark orbit bounds for the actual Gaussian sign channel. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Real

noncomputable section

def preimage (s x y : ℝ) : Fin 2 → ℝ := ![x,(s*y-2*x)/4]

theorem preimage_rows (s x y : ℝ) :
    rowReadout ![1,0] (preimage s x y) = x ∧
    rowReadout ![2,4] (preimage s x y) = s*y := by
  simp [preimage, rowReadout, Fin.sum_univ_two]
  <;> ring

theorem preimage_power {s : ℝ} (hs : s = 1 ∨ s = -1) (x y : ℝ) :
    inputPower (preimage s x y) = power s x y := by
  rcases hs with rfl | rfl <;> simp [preimage, power, inputPower, Fin.sum_univ_two] <;> ring

theorem dual_value {s : ℝ} (hs : s = 1 ∨ s = -1) (x y b p : ℝ) :
    twoDualPayoff ![1,0] ![2,4] b p (preimage s x y) =
      2*log 2 - fee b p s x y := by
  rw [twoDualPayoff, twoAmplitude, twoRowCorrelation_eq, (preimage_rows s x y).1,
    (preimage_rows s x y).2, preimage_power hs, fee, loss, entropy_eq, entropy_eq,
    corr, bias_eq, bias_eq]
  have he : gaussianDivergence (-y) = gaussianDivergence y := by
    simp only [gaussianDivergence, neg_neg, gaussianPlus_neg, binEntropy_one_sub]
  rcases hs with rfl | rfl
  · rw [one_mul, gaussianDivergence, gaussianDivergence]; ring
  · rw [neg_one_mul, he, gaussianSignMean_odd, gaussianDivergence, gaussianDivergence]; ring

def correlation (w x y z t : ℝ) := avg w (corr 1 x y) (corr (-1) z t)

def orbitCost (w x y z t b p : ℝ) := avg w (fee b p 1 x y) (fee b p (-1) z t)

def dualBound (w x y z t b p : ℝ) := 2*log 2 + log (cosh b) + 16*p - orbitCost w x y z t b p

theorem dual_identity {w x y z t : ℝ}
    (hp : avg w (power 1 x y) (power (-1) z t) = 16) (b p : ℝ) :
    dualBound w x y z t b p = 2*log 2 - avg w (loss x y) (loss z t) -
      (b*correlation w x y z t - log (cosh b)) := by
  unfold dualBound orbitCost fee correlation
  unfold avg at *
  linear_combination -p*hp

theorem dual_min {w x y z t : ℝ}
    (hp : avg w (power 1 x y) (power (-1) z t) = 16)
    (h₁ : -1 < correlation w x y z t) (h₂ : correlation w x y z t < 1)
    (b p q : ℝ) :
    dualBound w x y z t (odds (correlation w x y z t)) q ≤ dualBound w x y z t b p := by
  rw [dual_identity hp, dual_identity hp, ← penalty_eq h₁ h₂]
  exact sub_le_sub_left (reference_support h₁ h₂ b) _

/-- A lower bound on capacity for any full-power two-orbit trial. Apply
the pointwise optimal dual bound, then optimize the reference for these
two trial points. The underlying input supremum ranges over all Borel laws. -/
theorem trial_lower {w x y z t : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hp : avg w (power 1 x y) (power (-1) z t) = 16)
    (h₁ : -1 < correlation w x y z t) (h₂ : correlation w x y z t < 1) (q : ℝ) :
    dualBound w x y z t (odds (correlation w x y z t)) q ≤ gaussianMimoCapacity matrix 16 := by
  obtain ⟨μ,hμ,hC⟩ := gaussianMimoCapacity_attained matrix (by norm_num : (0:ℝ) ≤ 16)
  obtain ⟨p,hp₀,hp'⟩ := gaussianMimoCapacity_has_supergradient matrix (by norm_num : (0:ℝ) < 16)
  let b := logOdds (twoOutputCorrelation ![1,0] ![2,4] μ)
  have hx (u : Fin 2 → ℝ) : twoDualPayoff ![1,0] ![2,4] b p u ≤
      gaussianMimoCapacity matrix 16 - p*16 - log (cosh b) :=
    (twoDualPayoff_optimal ![1,0] ![2,4] (by norm_num : (0:ℝ) ≤ 16) hp₀ hp' hμ hC).1 u
  have hf := hx (preimage 1 x y)
  have hg := hx (preimage (-1) z t)
  rw [dual_value (Or.inl rfl)] at hf
  rw [dual_value (Or.inr rfl)] at hg
  refine (dual_min hp h₁ h₂ b p q).trans ?_
  unfold dualBound orbitCost avg
  linarith only [mul_le_mul_of_nonneg_left hf hw, mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hw')]

end
end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``preimage_rows, ``preimage_power, ``dual_value, ``dual_identity, ``dual_min, ``trial_lower] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
