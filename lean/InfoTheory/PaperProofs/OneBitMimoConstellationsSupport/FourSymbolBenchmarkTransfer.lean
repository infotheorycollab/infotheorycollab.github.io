import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkTangent
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolBenchmarkOptimal
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolOrthant
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolWeights

/-! Identification of the analytic tangent, orbit moments and concrete matrix. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Real MeasureTheory Set

theorem threshold :
    twoRowDet ![1,0] ![2,4] ≠ 0 ∧ inverseGramTrace ![1,0] ![2,4] = 21/16 ∧
    12 * inverseGramTrace ![1,0] ![2,4] < 16 := by
  norm_num [twoRowDet, inverseGramTrace, firstMarginPrice, secondMarginPrice, inputPower,
    Fin.sum_univ_two]

theorem tangent_at {s x y u v : ℝ} (hs : s = 1 ∨ s = -1)
    (hx : 3/2 ≤ x) (hy : 3/2 ≤ y) (hu : 3/2 ≤ u) (hv : 3/2 ≤ v) :
    Tangent beta s x y u v := by
  have he : fourSymbolEntropyPayoff (beta*s) =
      fun z : ℝ × ℝ => loss z.1 z.2 + beta*corr s z.1 z.2 := by
    funext z
    simp only [fourSymbolEntropyPayoff, gaussianConditionalEntropy, loss, entropy_eq,
      gaussianPlus_eq_normalCdf, corr, bias_eq]
    ring
  obtain ⟨_,_,hb,hb',_⟩ := arithmetic
  have hm : |beta*s| ≤ 12/100 := by
    rcases hs with rfl | rfl <;> simp [abs_of_pos hb, hb'.le]
  have h := fourSymbolEntropyPayoff_tangent hm (x := (x,y)) (y := (u,v))
    ⟨hx,hy⟩ ⟨hu,hv⟩
  rw [he, directional_derivative] at h
  unfold Tangent
  linarith only [h]

theorem preimage_eq {u : Fin 2 → ℝ} {b : Bool}
    (hu : receiveSigns ![1,0] ![2,4] u = (true,b)) :
    preimage (outputSign b) |rowReadout ![1,0] u| |rowReadout ![2,4] u| = u := by
  have h := orthantInput_receiveSigns_absoluteMargins ![1,0] ![2,4] threshold.1 u
  rw [hu] at h
  refine Eq.trans ?_ h
  funext i
  fin_cases i <;> simp [preimage, orthantInput, absoluteMargins, inputOfMargins, outputSign,
    twoRowDet]

private theorem pair_sum {p q : Fin 2 → ℝ} {m : Bool × Bool → ℝ}
    (hs : ∑ i, m i = 1) (f : (Fin 2 → ℝ) → ℝ) (hf : ∀ x, f (-x) = f x) :
    ∑ i, m i * f (fourOrthantPoints p q i) =
      avg (m (true,true)+m (false,false)) (f p) (f q) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, fourOrthantPoints, ite_true,
    Bool.false_eq_true, ite_false, hf, avg] at hs ⊢
  linear_combination f q * hs

theorem orbit_equations {x y z t r : ℝ} {m : Bool × Bool → ℝ}
    (hs : ∑ i, m i = 1) (hm : ∀ i, 1/8 < m i)
    (he : ∑ i, m i • reconstructionMoments ![1,0] ![2,4]
      (fourOrthantPoints (preimage 1 x y) (preimage (-1) z t) i) = ![16,r,0,0]) :
    ∃ w, 1/4 ≤ w ∧ w ≤ 3/4 ∧ avg w (power 1 x y) (power (-1) z t) = 16 ∧
      r = correlation w x y z t := by
  have hsum := hs
  rw [Fintype.sum_prod_type] at hsum
  simp only [Fintype.sum_bool] at hsum
  refine ⟨m (true,true)+m (false,false), by linarith only [hm (true,true),hm (false,false)],
    by linarith only [hsum,hm (true,false),hm (false,true)], ?_, ?_⟩
  · have h := congrFun he 0
    have h0 (a : Fin 2 → ℝ) : reconstructionMoments ![1,0] ![2,4] a 0 = inputPower a := rfl
    have hp (a : Fin 2 → ℝ) : inputPower (-a) = inputPower a := by simp [inputPower]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h0, Matrix.cons_val_zero] at h
    rw [pair_sum hs inputPower hp, preimage_power (Or.inl rfl), preimage_power (Or.inr rfl)] at h
    exact h
  · let f (a : Fin 2 → ℝ) := reconstructionMoments ![1,0] ![2,4] a 1
    have hf (a : Fin 2 → ℝ) : f (-a) = f a := by
      simp only [f, twoRowCorrelation_eq, rowReadout_neg, gaussianSignMean_odd, neg_mul_neg]
    have h := congrFun he 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [pair_sum hs f hf] at h
    simpa only [f, correlation, corr, bias_eq, twoRowCorrelation_eq, (preimage_rows 1 x y).1,
      (preimage_rows 1 x y).2, (preimage_rows (-1) z t).1, (preimage_rows (-1) z t).2,
      one_mul, neg_one_mul, gaussianSignMean_odd, neg_mul, mul_neg] using h.symm

end InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark

open Lean InfoTheory.PaperProofs.OneBitMimoConstellations.FourSymbolBenchmark in
run_cmd do
  for result in [``threshold, ``tangent_at, ``preimage_eq, ``orbit_equations] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
