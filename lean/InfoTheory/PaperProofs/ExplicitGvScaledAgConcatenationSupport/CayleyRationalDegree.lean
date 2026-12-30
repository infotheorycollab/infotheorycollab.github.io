import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyGreedyApprox
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyTransition
import Mathlib.Data.Nat.Log

/-! Dyadic degree selection using a certified rational threshold. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The first dyadic half-degree strictly above a positive rational threshold. -/
def cayleyDegreeExponent (threshold : ℚ) : ℕ := Nat.clog 2 (⌊threshold⌋₊ + 1)

theorem cayleyDegreeExponent_spec {threshold : ℚ} (hThreshold : 1 ≤ threshold) :
    let e := cayleyDegreeExponent threshold
    threshold < (2 : ℚ) ^ e ∧ (2 : ℚ) ^ e ≤ 2 * threshold ∧
      ∀ j : ℕ, threshold < (2 : ℚ) ^ j → e ≤ j := by
  intro e
  let hi := ⌊threshold⌋₊ + 1
  have hT0 : 0 ≤ threshold := zero_le_one.trans hThreshold
  have hhi : 1 < hi := by
    have hFloor : 1 ≤ ⌊threshold⌋₊ := (Nat.one_le_floor_iff _).mpr hThreshold
    dsimp only [hi]
    omega
  have hUpper : hi ≤ 2 ^ e := Nat.le_pow_clog (by decide) hi
  have hLow : threshold < (2 : ℚ) ^ e := by
    have hHi : threshold < (hi : ℚ) := by simpa only [hi, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one threshold
    exact hHi.trans_le (by exact_mod_cast hUpper)
  have hPred : 2 ^ (e - 1) < hi := by
    simpa only [e, cayleyDegreeExponent, hi, Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 hhi
  have hPredFloor : 2 ^ (e - 1) ≤ ⌊threshold⌋₊ := by
    dsimp only [hi] at hPred
    omega
  have hPredReal : (2 : ℚ) ^ (e - 1) ≤ threshold := by
    exact (by exact_mod_cast hPredFloor : (2 : ℚ) ^ (e - 1) ≤ ⌊threshold⌋₊).trans (Nat.floor_le hT0)
  have hePos : 0 < e := by
    by_contra! he
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at hLow
    exact (not_lt_of_ge hThreshold) hLow
  have hDouble : (2 : ℚ) ^ e ≤ 2 * threshold := by
    nth_rw 1 [show e = (e - 1) + 1 by omega]
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hPredReal (by norm_num)
  refine ⟨hLow, hDouble, fun j hj => ?_⟩
  apply Nat.clog_le_of_le_pow
  apply Nat.succ_le_iff.mpr
  exact (Nat.floor_lt hT0).mpr (by exact_mod_cast hj)

/-- The rational degree and rational score selection give the same spectral
and degree budget used in the constant-distance walk estimate. -/
theorem cayley_rational_degree_graph {q : ℕ} (hq : 2 ≤ q) {tilt error : ℝ} (hTilt : 0 < tilt)
    (threshold : ℚ) (hPos : 1 ≤ threshold)
    (hThreshold : 2 * Real.log (4 * (q : ℝ)) / tilt ^ 2 ≤ (threshold : ℝ))
    (score : List (Fin q) → ℚ)
    (hApprox : ∀ gs : List (Fin q), gs.length ≤ 2 ^ cayleyDegreeExponent threshold →
      |(score gs : ℝ) - cayleyPrefixPotential (2 ^ cayleyDegreeExponent threshold) tilt gs| ≤ error)
    (hError : 2 * error * ((2 : ℝ) ^ cayleyDegreeExponent threshold) ≤
      Real.exp ((2 : ℝ) ^ cayleyDegreeExponent threshold * tilt ^ 2) / 4) :
    let e := cayleyDegreeExponent threshold
    let degree := (2 : ℕ) ^ e
    (2 * degree : ℝ) ≤ 4 * (threshold : ℝ) ∧
    ∃ hLen : (rationalGreedyExtend (show 0 < q by omega) score degree []).length = degree,
      let gs := fun i : Fin degree => (rationalGreedyExtend (show 0 < q by omega) score degree []).get
        (Fin.cast hLen.symm i)
      let P := cayleyMatrix q degree gs
      P.transpose = P ∧ (∀ x, ∑ y : Fin q, P x y = 1) ∧ (∀ x y, 0 ≤ P x y) ∧
        ∀ v : Fin q → ℝ, (∑ x : Fin q, v x = 0) →
          ∑ x : Fin q, (P.mulVec v x) ^ 2 ≤ tilt ^ 2 * ∑ x : Fin q, (v x) ^ 2 := by
  intro e degree
  have hPower : (degree : ℝ) = (2 : ℝ) ^ e := by simp [degree]
  have ⟨hLo, hHi, _⟩ := cayleyDegreeExponent_spec hPos
  have hRealLo : (threshold : ℝ) < (degree : ℝ) := by exact_mod_cast hLo
  have hRealHi : (degree : ℝ) ≤ 2 * (threshold : ℝ) := by exact_mod_cast hHi
  refine ⟨by linarith only [hRealHi], ?_⟩
  have hDegree : 0 < degree := by dsimp only [degree]; positivity
  obtain ⟨hLength, hEig⟩ := cayley_rational_greedy_bound hq hDegree hTilt
    (hThreshold.trans_lt hRealLo) score hApprox (by simpa only [hPower, e] using hError)
  let gs : Fin degree → Fin q := fun i => (rationalGreedyExtend (show 0 < q by omega) score degree []).get
    (Fin.cast hLength.symm i)
  obtain ⟨hSym, hRow, hNonneg⟩ := cayleyMatrix_markov (by omega : 0 < q) hDegree gs
  exact ⟨hLength, hSym, hRow, hNonneg, cayleyMatrix_spectral_bound hq hDegree gs hTilt.le
    (fun j hj => (hEig j hj).le)⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyDegreeExponent_spec, ``cayley_rational_degree_graph] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
