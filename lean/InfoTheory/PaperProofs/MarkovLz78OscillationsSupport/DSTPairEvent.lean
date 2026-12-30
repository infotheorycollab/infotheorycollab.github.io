import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTMatchTail
import Mathlib.MeasureTheory.Measure.Prod

/-! The finite geometric bound for matching suffixes expressed as an
actual event probability under the independent word law. -/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The probability that two sampled suffixes agree is at most the
maximum transition probability raised to their common length. -/
theorem markovSuffix_pairMeasure_match_le {s n : ℕ} (M : PosMarkov s) (i j : Fin s) :
    ((markovSuffixPMF M n i).toMeasure.prod (markovSuffixPMF M n j).toMeasure).real
      {w | w.1 = w.2} ≤ M.pMax ^ n := by
  let A := Fin n → Fin s
  let p := markovSuffixPMF M n i
  let q := markovSuffixPMF M n j
  let R (w : A) : Set (A × A) := ({w} : Set A) ×ˢ ({w} : Set A)
  have hEq : {w : A × A | w.1 = w.2} = ⋃ w ∈ (Finset.univ : Finset A), R w := by
    ext w
    constructor
    · intro hw
      exact Set.mem_iUnion₂.mpr ⟨w.1, Finset.mem_univ _, rfl, hw.symm⟩
    · intro hw
      obtain ⟨u, _, hu⟩ := Set.mem_iUnion₂.mp hw
      exact hu.1.trans hu.2.symm
  have hDisj : (↑(Finset.univ : Finset A) : Set A).PairwiseDisjoint R := by
    intro v _ w _ hNe
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact hNe (hx.1.symm.trans hy.1)
  have hR (w : A) : MeasurableSet (R w) := (measurableSet_singleton w).prod (measurableSet_singleton w)
  change (p.toMeasure.prod q.toMeasure).real {w : A × A | w.1 = w.2} ≤ _
  rw [measureReal_def, hEq, measure_biUnion_finset hDisj (fun w _ => hR w)]
  have hRect (w : A) : p.toMeasure.prod q.toMeasure (R w) = p w * q w := by
    dsimp only [R]
    rw [Measure.prod_prod, PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w),
      PMF.toMeasure_apply_singleton _ w (measurableSet_singleton w)]
  simp_rw [hRect]
  rw [ENNReal.toReal_sum (fun w _ => ENNReal.mul_ne_top (p.apply_ne_top w) (q.apply_ne_top w))]
  simp_rw [ENNReal.toReal_mul]
  exact markovSuffix_pairMatch_le M i j

end InfoTheory.PaperProofs.MarkovLz78Oscillations
