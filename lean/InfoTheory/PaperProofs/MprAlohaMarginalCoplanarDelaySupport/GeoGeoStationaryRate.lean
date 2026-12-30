import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueKernels
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.BoundedPmfExpectation
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQueueRateBalance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Lean.Util.CollectAxioms

/-! Scalar stationary rate balance without a finite mean queue length. -/

open MeasureTheory Set unitInterval
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def mprBusyTest (q : ℕ) : ℝ := if 0 < q then 1 else 0

private def boolTest (b : Bool) : ℝ := if b then 1 else 0

private theorem bool_test_unit (b : Bool) : boolTest b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [boolTest]

private theorem mpr_bernoulli_test (p : I) :
    mprExpectation (mprBernoulli p) boolTest = p := by
  simp [mprExpectation, boolTest, tsum_fintype, Fintype.sum_bool, mpr_bernoulli_apply,
    ENNReal.toReal_ofReal p.2.1]

private theorem mpr_integral_prob_test {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : PMF X) (f : X → ℝ) (hf : Integrable f P.toMeasure) :
    (∫ x, f x ∂P.toMeasure) = mprExpectation P f := by
  rw [PMF.integral_eq_tsum _ _ hf]
  simp [mprExpectation, smul_eq_mul]

/-- Under a proper invariant law the mean arrivals equal the successful
service rate, even when the expected backlog is infinite. -/
theorem mpr_geo_stationary_rate (lam srv : I) (π : PMF ℕ)
    (hπ : π.bind (mprGeoGeoKernel lam srv) = π) :
    (lam : ℝ) = (srv : ℝ) * (1 - (π 0).toReal) := by
  let α := mprBernoulli lam
  let ξ := mprBernoulli srv
  let coins := mprIndependentPair ξ α
  let P := mprIndependentPair π coins
  let next (z : ℕ × (Bool × Bool)) := mprGeoGeoUpdate z.1 z.2.1 z.2.2
  let A (z : ℕ × (Bool × Bool)) := boolTest z.2.2
  let D (z : ℕ × (Bool × Bool)) := if 0 < z.1 then boolTest z.2.1 else 0
  have hfst : P.map Prod.fst = π := mpr_independent_pair_fst π coins
  have hnext : P.map next = π := by
    rw [← hπ]
    simp only [P, coins, mprGeoGeoKernel, mprIndependentPair, PMF.map_bind, PMF.map_comp]
    rfl
  have hAeq : A = ({z : ℕ × (Bool × Bool) | z.2.2 = true}).indicator (fun _ => (1 : ℝ)) := by
    funext z
    cases h : z.2.2 <;> simp [A, boolTest, h]
  have hDeq : D = ({z : ℕ × (Bool × Bool) | 0 < z.1 ∧ z.2.1 = true}).indicator (fun _ => (1 : ℝ)) := by
    funext z
    by_cases h : 0 < z.1 <;> cases hb : z.2.1 <;> simp [D, boolTest, h, hb]
  have hAi : Integrable A P.toMeasure := by
    rw [hAeq]
    exact (integrable_const _).indicator MeasurableSet.of_discrete
  have hDi : Integrable D P.toMeasure := by
    rw [hDeq]
    exact (integrable_const _).indicator MeasurableSet.of_discrete
  have hflow := SlottedAlohaThreeUserStability.stationary_nat_queue_rate_balance P.toMeasure
    Prod.fst next A D measurable_fst Measurable.of_discrete (by
      rw [PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.toMeasure_map _ _ measurable_fst, hnext, hfst])
    hAi hDi (Filter.Eventually.of_forall (fun z => by
      obtain ⟨n,d,a⟩ := z
      cases n <;> cases d <;> cases a <;>
        simp [next, A, D, mprGeoGeoUpdate, boolTest, Nat.cast_add] <;> ring))
  rw [mpr_integral_prob_test _ _ hDi, mpr_integral_prob_test _ _ hAi] at hflow
  have hA : mprExpectation P A = lam := by
    have hmap : (P.map Prod.snd).map Prod.snd = α := by
      rw [mpr_independent_pair_snd, mpr_independent_pair_snd]
    calc
      mprExpectation P A =
          mprExpectation ((P.map Prod.snd).map Prod.snd) boolTest := by
        rw [mpr_expectation_map _ _ _ bool_test_unit,
          mpr_expectation_map _ _ _ (fun _ => bool_test_unit _)]
      _ = lam := by
        rw [hmap]
        exact mpr_bernoulli_test lam
  have hD : mprExpectation P D = (srv : ℝ) * (1 - (π 0).toReal) := by
    have hb (z : ℕ × (Bool × Bool)) : D z ∈ Icc (0 : ℝ) 1 := by
      by_cases h : 0 < z.1
      · simpa only [D, if_pos h] using bool_test_unit z.2.1
      · simpa only [D, if_neg h] using (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    change mprExpectation (mprIndependentPair π coins) D = _
    rw [mprIndependentPair, mpr_expectation_bind _ _ _ hb]
    have hpoint (n : ℕ) :
        mprExpectation (coins.map (Prod.mk n)) D = if 0 < n then (srv : ℝ) else 0 := by
      rw [mpr_expectation_map _ _ _ hb]
      by_cases h : 0 < n
      · simp only [D, h, ↓reduceIte]
        rw [← mpr_expectation_map coins Prod.fst boolTest bool_test_unit, mpr_independent_pair_fst,
          mpr_bernoulli_test]
      · simp [D, h, mprExpectation]
    simp_rw [hpoint]
    have hreal := ENNReal.summable_toReal π.tsum_coe_ne_top
    have hs := hreal.tsum_eq_zero_add
    rw [← ENNReal.tsum_toReal_eq π.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one] at hs
    have hw := hreal.of_nonneg_of_le (g := fun n => (π n).toReal * (if 0 < n then (srv : ℝ) else 0))
      (fun n => mul_nonneg ENNReal.toReal_nonneg (by split; exact srv.2.1; exact le_rfl))
      (fun n => by
        apply mul_le_of_le_one_right ENNReal.toReal_nonneg
        split <;> simp [srv.2.2])
    rw [mprExpectation, hw.tsum_eq_zero_add]
    simp only [lt_irrefl, ↓reduceIte, mul_zero, zero_add, Nat.zero_lt_succ, tsum_mul_right]
    have hmass : (∑' n : ℕ, (π (n+1)).toReal) = 1 - (π 0).toReal := by linarith
    rw [hmass, mul_comm]
  rw [hA, hD] at hflow
  exact hflow.symm

open Lean Elab Command in
run_cmd do
  for n in [``mprBusyTest, ``mpr_geo_stationary_rate] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
