import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTFiniteMarkErrors
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeStackLaw
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.RenewalAndParser

/-! The genuine stopped Markov mark errors obey a square-root scale
concentration bound along any fixed stack prefix. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open InfoTheory.PaperProofs.PartiallyAsynchronousMac
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private def finiteMarkError {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (D : Finset (List (Fin s))) (w : Fin (n + 1) → Fin s) : ℝ :=
  if D.sup List.length < n then dstInsertionMarkError M j D (padStackWord i w) else 0

private theorem finiteMarkError_exact {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (D : Finset (List (Fin s))) (xs : List (Fin (n + 1) → Fin s))
    (hBound : D.sup List.length + xs.length ≤ n) :
    accumulatedStackScore (fun D w => dstInsert D (padStackWord i w)) (finiteMarkError M i j) D xs =
      accumulatedStackScore dstInsert (dstInsertionMarkError M j) D (xs.map (padStackWord i)) := by
  induction xs generalizing D with
  | nil => rfl
  | cons x xs ih =>
    have hLen : D.sup List.length + (xs.length + 1) ≤ n := hBound
    have hD : D.sup List.length < n := by omega
    have hNext := dstInsert_sup_le_succ D (padStackWord i x)
    have hAvail : (dstInsert D (padStackWord i x)).sup List.length + xs.length ≤ n := by omega
    simp only [accumulatedStackScore, finiteMarkError, if_pos hD, List.map_cons, ih _ hAvail]

/-- The accumulated actual mark error along the first `m` words of a
fixed state stack under the independent tape law. -/
def markovTapeStackMarkError {s : ℕ} (M : PosMarkov s) (i j : Fin s) (m : ℕ)
    (v : MarkovTape s) : ℝ :=
  accumulatedStackScore dstInsert (dstInsertionMarkError M j) ∅
    (markovTapeStrings i (markovTapeStackWindow i m m v))

private theorem weightedMean_markError_obs {s m : ℕ} (M : PosMarkov s) (i j : Fin s)
    (F : ℝ → ℝ) :
    (∫ v, F (markovTapeStackMarkError M i j m v) ∂independentMarkovTapeLaw M) =
      weightedListMean (fun w => (markovWordPMF M m i w).toReal) m
        (fun xs => F (accumulatedStackScore (fun D w => dstInsert D (padStackWord i w))
          (finiteMarkError M i j) ∅ xs)) := by
  let Q (w : DSTMarkovTape s m) := F
    (accumulatedStackScore dstInsert (dstInsertionMarkError M j) ∅ (markovTapeStrings i w))
  change (∫ v, Q (markovTapeStackWindow i m m v) ∂independentMarkovTapeLaw M) = _
  rw [markovTapeStackWindow_integral, distExpect, weightedListMean_eq_product_sum]
  refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) ?_
  have hN : (∅ : Finset (List (Fin s))).sup List.length + (List.ofFn w).length ≤ m := by simp
  rw [finiteMarkError_exact M i j ∅ _ hN, List.map_ofFn] <;> rfl

/-- The genuine accumulated mark error is centered. -/
theorem markovTapeStackMarkError_mean_zero {s : ℕ} (M : PosMarkov s) (i j : Fin s) (m : ℕ) :
    (∫ v, markovTapeStackMarkError M i j m v ∂independentMarkovTapeLaw M) = 0 := by
  rw [show (∫ v, markovTapeStackMarkError M i j m v ∂independentMarkovTapeLaw M) =
    (∫ v, id (markovTapeStackMarkError M i j m v) ∂independentMarkovTapeLaw M) from rfl,
    weightedMean_markError_obs M i j id]
  have hMass : (∑ w, (markovWordPMF M m i w).toReal) = 1 := (markovWordDist M m i).sum_one
  refine weightedListMean_accumulated_mean_zero _ hMass _ _ (fun D => ?_) m ∅
  by_cases hD : D.sup List.length < m
  · simpa only [finiteMarkError, if_pos hD] using dstInsertionMarkError_finite_mean M i j D hD
  · simp [finiteMarkError, hD]

/-- A uniform one-step sub-Gaussian bound iterates without assuming the
actual dictionary or the mark error is independent of previous words. -/
theorem markovTapeStackMarkError_exp_le {s : ℕ} (M : PosMarkov s) (i j : Fin s) (m : ℕ) (t : ℝ) :
    (∫ v, Real.exp (t * markovTapeStackMarkError M i j m v) ∂independentMarkovTapeLaw M) ≤
      Real.exp (t ^ 2 * (m : ℝ) / 2) := by
  rw [weightedMean_markError_obs M i j (fun y => Real.exp (t * y))]
  have hMass : (∑ w, (markovWordPMF M m i w).toReal) = 1 := (markovWordDist M m i).sum_one
  have hOne (D : Finset (List (Fin s))) :
      (∑ w, (markovWordPMF M m i w).toReal * Real.exp (t * finiteMarkError M i j D w)) ≤
        Real.exp (t ^ 2 / 2) := by
    by_cases hD : D.sup List.length < m
    · simpa only [finiteMarkError, if_pos hD] using dstInsertionMarkError_finite_exp_le M i j D hD t
    · simp only [finiteMarkError, if_neg hD, mul_zero, Real.exp_zero, mul_one, hMass]
      exact Real.one_le_exp_iff.mpr (by positivity)
  have h := weightedListMean_accumulated_exp_le
    (fun w => (markovWordPMF M m i w).toReal) (fun _ => ENNReal.toReal_nonneg)
    (fun D w => dstInsert D (padStackWord i w)) (finiteMarkError M i j)
    t (Real.exp (t ^ 2 / 2)) (Real.exp_pos _).le hOne m ∅
  refine h.trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Two-sided Azuma concentration for the true accumulated mark errors. -/
theorem markovTapeStackMarkError_tail {s : ℕ} (M : PosMarkov s) (i j : Fin s)
    (m : ℕ) (hm : 0 < m) {u : ℝ} (hu : 0 ≤ u) :
    (independentMarkovTapeLaw M).real {v | u ≤ |markovTapeStackMarkError M i j m v|} ≤
      2 * Real.exp (-(u ^ 2) / (2 * (m : ℝ))) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  refine azuma_hoeffding_tail (X := markovTapeStackMarkError M i j m) hmR (fun t => ⟨?_, ?_⟩) hu
  · let W := markovTapeStackWindow i m m
    let f (w : DSTMarkovTape s m) := Real.exp (t * accumulatedStackScore dstInsert
      (dstInsertionMarkError M j) ∅ (markovTapeStrings i w))
    have hW := measurable_markovTapeStackWindow i m m
    have hf : Measurable f := Measurable.of_discrete
    change Integrable (f ∘ W) (independentMarkovTapeLaw M)
    exact (integrable_map_measure hf.aestronglyMeasurable hW.aemeasurable).mp (.of_finite)
  · exact markovTapeStackMarkError_exp_le M i j m t

end InfoTheory.PaperProofs.MarkovLz78Oscillations
