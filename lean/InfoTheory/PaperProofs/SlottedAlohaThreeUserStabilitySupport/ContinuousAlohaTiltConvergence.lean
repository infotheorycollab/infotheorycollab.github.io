import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTiltTickInvariant
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaMarkCouplingLimit
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ContinuousAlohaTickExpectation
import Lean.Util.CollectAxioms

/-! Stationary convergence of the actual finite-gate tilted law. -/

open MeasureTheory Filter Finset ProbabilityTheory unitInterval
open scoped BigOperators Topology NNReal ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- A Poisson mixture with increasing positive clock time converges to
the same limit as the bounded sequence of tick expectations. -/
theorem aloha_ct_poissonize_bounded_limit (R : ℝ) (hR : 0 < R) (v : ℕ → ℝ) {C x : ℝ}
    (hv : ∀ n, |v n| ≤ C) (hlim : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun t : ℝ≥0 => ∑' n, harrisPoissonWeight (R * (t : ℝ)) n * v n) atTop (𝓝 x) := by
  let W := fun (t : ℝ≥0) n => harrisPoissonWeight (R * (t : ℝ)) n
  have hW (t : ℝ≥0) (n : ℕ) : 0 ≤ W t n := by
    unfold W harrisPoissonWeight
    positivity
  have hMass (t : ℝ≥0) : HasSum (W t) 1 :=
    hasSum_one_poissonMeasure ⟨R * (t : ℝ), mul_nonneg hR.le t.2⟩
  have hWlim (n : ℕ) : Tendsto (fun t : ℝ≥0 => W t n) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
    simpa only [W, harrisPoissonWeight, Function.comp_apply, mul_comm (Real.exp _), zero_div] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (ht.const_mul_atTop hR)).div_const (n.factorial : ℝ)
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
  let B := C + |x|
  have hDiff (n : ℕ) : |v n - x| ≤ B := (abs_sub _ _).trans (add_le_add (hv n) le_rfl)
  have hFin : Tendsto (fun t => (∑ n ∈ range N, W t n) * B) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (range N) (fun n _ => hWlim n)
    simp only [Finset.sum_const_zero] at h
    simpa only [zero_mul] using h.mul_const B
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hFin.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨t₀, fun t ht => ?_⟩
  rw [Real.dist_eq]
  change |(∑' n, W t n * v n) - x| < ε
  have hSv : Summable (fun n => W t n * v n) := by
    refine ((hMass t).summable.mul_right C).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW t n)]
    exact mul_le_mul_of_nonneg_left (hv n) (hW t n)
  have hSx : Summable (fun n => W t n * x) := (hMass t).summable.mul_right x
  have hSdiff : Summable (fun n => W t n * (v n - x)) := by
    simpa only [mul_sub] using hSv.sub hSx
  have hNorm (n : ℕ) : ‖W t n * (v n - x)‖ = W t n * |v n - x| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW t n)]
  have hSabs : Summable (fun n => W t n * |v n - x|) := by
    simpa only [hNorm] using hSdiff.norm
  let head := fun n => if n < N then W t n * B else 0
  have hh : Summable head :=
    summable_of_ne_finset_zero (s := range N) (fun n hn => by simp [head, Finset.mem_range.mpr.mt hn])
  have hHeadSum : ∑' n, head n = (∑ n ∈ range N, W t n) * B := by
    rw [Finset.sum_mul, tsum_eq_sum (s := range N)]
    · exact Finset.sum_congr rfl fun n hn => by simp [head, Finset.mem_range.mp hn]
    · intro n hn
      simp [head, Finset.mem_range.mpr.mt hn]
  have hMajor (n : ℕ) : W t n * |v n - x| ≤ W t n * (ε / 2) + head n := by
    by_cases hn : n < N
    · rw [show head n = W t n * B from ite_eq_left hn]
      exact (mul_le_mul_of_nonneg_left (hDiff n) (hW t n)).trans
        (le_add_of_nonneg_left (mul_nonneg (hW t n) (half_pos hε).le))
    · rw [show head n = 0 from ite_eq_right hn, add_zero]
      exact mul_le_mul_of_nonneg_left
        ((by simpa only [Real.dist_eq] using hN n (Nat.le_of_not_gt hn) : |v n - x| < ε / 2).le)
        (hW t n)
  have hEq : (∑' n, W t n * v n) - x = ∑' n, W t n * (v n - x) := by
    simp only [mul_sub]
    rw [Summable.tsum_sub hSv hSx, tsum_mul_right, (hMass t).tsum_eq, one_mul]
  rw [hEq]
  calc
    _ ≤ ∑' n, W t n * |v n - x| := by
      simpa only [hNorm, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hSdiff.norm
    _ ≤ ∑' n, (W t n * (ε / 2) + head n) :=
      hSabs.tsum_le_tsum hMajor ((hMass t).summable.mul_right _ |>.add hh)
    _ = ε / 2 + (∑ n ∈ range N, W t n) * B := by
      rw [Summable.tsum_add ((hMass t).summable.mul_right _) hh, tsum_mul_right, (hMass t).tsum_eq, one_mul, hHeadSum]
    _ < ε := by linarith only [ht₀ t ht]

/-- The actual transformed gate-clock law started at empty converges in
bounded expectations to its normalized stationary tilt. -/
theorem aloha_ct_normalized_tilt_gate_convergence {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p))
    (hclass : AlohaCTReachableStationaryClass π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p))
    (f : AlohaCTState m → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    Tendsto (fun t => alohaCTFiniteTiltExpectation rates p₁ p j hj t 0 f) atTop
      (𝓝 (∫ x, f x ∂(alohaCTNormalizedSilenceTilt π p j hj : Measure (AlohaCTState m)))) := by
  let ν := alohaCTNormalizedSilenceTilt π p j hj
  let μ := (ν : Measure (AlohaCTState m))
  let D := alohaCTTiltMarkLaw rates p₁ p j hj
  let w := fun z => (D z).toReal
  let U := alohaCTTiltMarkUpdate rates p₁ p j hj
  have hsum : ∑ z, w z = 1 := by
    have h := D.tsum_coe
    rw [tsum_fintype] at h
    unfold w
    rw [← ENNReal.toReal_sum (fun z _ => D.apply_ne_top z), h, ENNReal.toReal_one]
  have hInvar (g : AlohaCTState m → ℝ) (hG : ∃ B, ∀ x, |g x| ≤ B) :
      (∫ x, harrisMarkStep w U g x ∂μ) = ∫ x, g x ∂μ := by
    obtain ⟨_, hB⟩ := hG
    exact aloha_ct_mark_integral_invariant ν D U
      (aloha_ct_normalized_tilt_tick_invariant rates p₁ p j hj π hflux) g hB
  have hTickLim := aloha_ct_mark_coupling_bounded_test_limit w U
    (aloha_ct_tilt_gate_update_mono rates p₁ p j hj) (fun _ => ENNReal.toReal_nonneg) hsum
    0 (fun q i => Nat.zero_le (q i)) ν hInvar
    (aloha_ct_tilt_positive_drain_words rates p₁ p j hj π hclass) f hf
  have hCap : 0 < alohaCTTiltGateClockRate rates p j := by
    let : Nonempty (Fin m) := ⟨j⟩
    unfold alohaCTTiltGateClockRate alohaCTTiltGateCap
    have hδ : 0 ≤ 1 - (p j : ℝ) := sub_nonneg.mpr (p j).2.2
    exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by positivity) hδ))
  exact aloha_ct_poissonize_bounded_limit (alohaCTTiltGateClockRate rates p j) hCap _
    (fun n => aloha_ct_mark_iterate_abs_bound w U (fun _ => ENNReal.toReal_nonneg) hsum f hf n 0) hTickLim

/-- The normalized physical silence tilt is associated under the checked
stationary generator and reachable-class assumptions. -/
theorem aloha_ct_normalized_tilt_associated {m : ℕ} (rates : Fin m → ℝ≥0)
    (p₁ : I) (p : Fin m → I) (j : Fin m) (hj : (p j : ℝ) < 1)
    (π : ProbabilityMeasure (AlohaCTState m))
    (hflux : AlohaCTStationaryFlux π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p))
    (hclass : AlohaCTReachableStationaryClass π (fun i _ => (rates i : ℝ)) (alohaCTOrdinaryDeath p₁ p)) :
    alohaCTAssociated (alohaCTNormalizedSilenceTilt π p j hj) := by
  apply aloha_ct_normalized_tilt_associated_of_gate_limit rates p₁ p j hj π
  rintro f ⟨C, hf⟩
  exact aloha_ct_normalized_tilt_gate_convergence rates p₁ p j hj π hflux hclass f hf

open Lean Elab Command in
run_cmd do
  for n in [``aloha_ct_poissonize_bounded_limit, ``aloha_ct_normalized_tilt_gate_convergence,
      ``aloha_ct_normalized_tilt_associated] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
