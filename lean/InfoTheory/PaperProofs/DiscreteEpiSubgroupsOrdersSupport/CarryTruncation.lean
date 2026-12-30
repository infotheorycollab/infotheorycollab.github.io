import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryScaling
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.SubgroupTransfer
import Mathlib.Analysis.Convex.Continuous

/-!
# Passage from finitely supported noise to arbitrary integer noise
-/

open Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

private theorem carryNoise_has_positive_atom (W : GroupPMF ℤ) : ∃ z, 0 < W.pmf z := by
  by_contra h
  push Not at h
  have hz (z : ℤ) : W.pmf z = 0 := le_antisymm (h z) (W.nonneg z)
  have hsum := W.tsum_one
  simp [hz] at hsum

theorem carryNoise_finiteApproximation (W : GroupPMF ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ P : ℕ → GroupPMF ℤ,
      (∀ n, ∃ S : Finset ℤ, ∀ z ∉ S, (P n).pmf z = 0) ∧
      (∀ n z, (P n).pmf z ≤ C * W.pmf z) ∧
      (∀ z, Tendsto (fun n => (P n).pmf z) atTop (𝓝 (W.pmf z))) := by
  classical
  obtain ⟨a, ha⟩ := carryNoise_has_positive_atom W
  let S (n : ℕ) := Finset.Icc (a - (n : ℤ)) (a + (n : ℤ))
  let M (n : ℕ) := ∑ z ∈ S n, W.pmf z
  have haS (n : ℕ) : a ∈ S n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hM (n : ℕ) : W.pmf a ≤ M n :=
    Finset.single_le_sum (fun z _ => W.nonneg z) (haS n)
  have hMpos (n : ℕ) : 0 < M n := ha.trans_le (hM n)
  let P (n : ℕ) := condPMF W (S n) (hMpos n)
  have hevent (z : ℤ) : ∀ᶠ n in atTop, z ∈ S n := by
    filter_upwards [eventually_ge_atTop ((z - a).toNat + (a - z).toNat)] with n hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hMlim : Tendsto M atTop (𝓝 1) := by
    have hmEq (n : ℕ) : M n = ∑' z : ℤ, if z ∈ S n then W.pmf z else 0 := by
      rw [tsum_eq_sum (s := S n) (fun z hz => ite_eq_right hz)]
      exact Finset.sum_congr rfl fun z hz => (ite_eq_left hz).symm
    rw [funext hmEq, ← W.tsum_one]
    refine tendsto_tsum_of_dominated_convergence W.summable (fun z => ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hevent z] with n hn
      exact (ite_eq_left hn).symm
    · exact Eventually.of_forall fun n z => by
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_nonneg (W.nonneg z)]
        · simpa using W.nonneg z
  refine ⟨1 / W.pmf a, div_nonneg zero_le_one ha.le, P, ?_, ?_, ?_⟩
  · intro n
    refine ⟨S n, fun z hz => ?_⟩
    exact ite_eq_right hz
  · intro n z
    change (if z ∈ S n then W.pmf z / M n else 0) ≤ (1 / W.pmf a) * W.pmf z
    split_ifs
    · rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (W.nonneg z) ha (hM n)
    · exact mul_nonneg (by positivity) (W.nonneg z)
  · intro z
    have ht := (tendsto_const_nhds (x := W.pmf z)).div hMlim one_ne_zero
    rw [div_one] at ht
    refine ht.congr' ?_
    filter_upwards [hevent z] with n hn
    exact (ite_eq_left hn).symm

private theorem shiftTV_tendsto_of_dominated (W : GroupPMF ℤ) (P : ℕ → GroupPMF ℤ) (r : ℤ)
    {C : ℝ} (hdom : ∀ n z, (P n).pmf z ≤ C * W.pmf z)
    (hconv : ∀ z, Tendsto (fun n => (P n).pmf z) atTop (𝓝 (W.pmf z))) :
    Tendsto (fun n => shiftTV (P n) r) atTop (𝓝 (shiftTV W r)) := by
  let g (z : ℤ) := C * (W.pmf z + W.pmf (z - r))
  have hgsum : Summable g :=
    (W.summable.add ((Equiv.subRight r).summable_iff.mpr W.summable)).mul_left _
  have ht : Tendsto (fun n => ∑' z : ℤ, |(P n).pmf z - (P n).pmf (z - r)|) atTop
      (𝓝 (∑' z : ℤ, |W.pmf z - W.pmf (z - r)|)) := by
    refine tendsto_tsum_of_dominated_convergence hgsum
      (fun z => ((hconv z).sub (hconv (z - r))).abs) ?_
    exact Eventually.of_forall fun n z => by
      rw [Real.norm_eq_abs, abs_abs]
      calc
        _ ≤ |(P n).pmf z| + |(P n).pmf (z - r)| := abs_sub _ _
        _ ≤ C * W.pmf z + C * W.pmf (z - r) := by
          rw [abs_of_nonneg ((P n).nonneg z), abs_of_nonneg ((P n).nonneg (z - r))]
          exact add_le_add (hdom n z) (hdom n (z - r))
        _ = g z := by simp [g, mul_add]
  simp_rw [← tvDist_shift_eq_shiftTV, tvDist, shiftPMF]
  exact ht.const_mul _

/-- The carry perspective upper bound holds for arbitrary integer noise,
including laws with infinite entropy. -/
theorem carryJitterOverhead_le_psi {k r : ℕ} (hk : 2 ≤ k) (hr : 0 < r) (W : GroupPMF ℤ) :
    carryJitterOverhead k (by omega) r W ≤ carryJitterPsi k (shiftTV W r) := by
  by_cases hθ : 0 < shiftTV W r
  · obtain ⟨C, hC, P, hfinite, hdom, hconv⟩ := carryNoise_finiteApproximation W
    have hA := carryJitterOverhead_tendsto_of_dominated k (by omega) r W P hC
      (Eventually.of_forall hdom) hconv
    have hTV := shiftTV_tendsto_of_dominated W P r hdom hconv
    have hψcont : ContinuousOn (carryJitterPsi k) (Set.Ioi 0) := by
      simpa only [interior_Ioi] using (carryJitterPsi_concave hk).continuousOn_interior
    have hψLim := ((hψcont _ hθ).continuousAt (Ioi_mem_nhds hθ)).tendsto.comp hTV
    apply le_of_tendsto_of_tendsto hA hψLim
    exact Eventually.of_forall fun n => by
      obtain ⟨S, hS⟩ := hfinite n
      exact carryJitterOverhead_le_psi_of_finSupp hk hr (P n) S hS
  · have hNonneg : 0 ≤ shiftTV W r := by rw [← tvDist_shift_eq_shiftTV]; exact tvDist_nonneg _ _
    have hzero := le_antisymm (not_lt.mp hθ) hNonneg
    have hA := carryJitterOverhead_le_cpe hk r W
    rw [hzero, zero_mul] at hA
    simpa [hzero, carryJitterPsi, carryLengthPerspective] using hA

/-- The two upper bounds in the carry-jitter inequality with the variance
constant on the original scale. -/
theorem carryJitterOverhead_cpe_bounds {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (W : GroupPMF ℤ) :
    carryJitterOverhead k (by omega) r W ≤ shiftTV W r * cpe (irwinHallCDF (k - 1)) ∧
    shiftTV W r * cpe (irwinHallCDF (k - 1)) ≤
      shiftTV W r * (Real.pi / 6 * Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
  have hTV : 0 ≤ shiftTV W r := by
    rw [← tvDist_shift_eq_shiftTV]
    exact tvDist_nonneg _ _
  exact ⟨carryJitterOverhead_le_cpe hk r W, mul_le_mul_of_nonneg_left
    (cpe_irwinHall_le (by omega)) hTV⟩

/-- The carry perspective is the attained maximum at the prescribed shift
distance. -/
theorem carryJitterPsi_isGreatest {k r : ℕ} (hk : 2 ≤ k) (hr : 0 < r) {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    IsGreatest {a : ℝ | ∃ W : GroupPMF ℤ, shiftTV W r = θ ∧
      carryJitterOverhead k (by omega) r W = a} (carryJitterPsi k θ) := by
  obtain ⟨L, hL, a, ha, ha', hTV, hA⟩ := carryJitterPsi_attained hk hr hθ hθ₁
  refine ⟨⟨(carrySeparatedPair k L hL a ha ha').map ((r : ℤ) * ·), hTV, hA⟩, ?_⟩
  intro x hx
  obtain ⟨W, hW, hEq⟩ := hx
  rw [← hEq, ← hW]
  exact carryJitterOverhead_le_psi hk hr W

/-- The supremum formulation of the exact carry-jitter maximum. -/
theorem carryJitterPsi_eq_sSup {k r : ℕ} (hk : 2 ≤ k) (hr : 0 < r) {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    sSup {a : ℝ | ∃ W : GroupPMF ℤ, shiftTV W r = θ ∧
      carryJitterOverhead k (by omega) r W = a} = carryJitterPsi k θ :=
  (carryJitterPsi_isGreatest hk hr hθ hθ₁).csSup_eq

theorem carryDiff_tendsto_of_dominated (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    (W : GroupPMF ℤ) (P : ℕ → GroupPMF ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ m z, (P m).pmf z ≤ C * W.pmf z)
    (hconv : ∀ z, Tendsto (fun m => (P m).pmf z) atTop (𝓝 (W.pmf z))) :
    Tendsto (fun m => carryDiff n hn r (P m)) atTop (𝓝 (carryDiff n hn r W)) := by
  unfold carryDiff
  exact (carryJitterOverhead_tendsto_of_dominated (n + 1) (by omega) r W P hC
    (Eventually.of_forall hdom) hconv).sub
      (carryJitterOverhead_tendsto_of_dominated n hn r W P hC
        (Eventually.of_forall hdom) hconv)

/-- Nonnegativity and monotonicity of the successive carry difference for
arbitrary integer noise. -/
theorem carryDiff_nonneg_and_antitone (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ) :
    0 ≤ carryDiff n hn r W ∧ carryDiff (n + 1) (by omega) r W ≤ carryDiff n hn r W := by
  obtain ⟨C, hC, P, hfinite, hdom, hconv⟩ := carryNoise_finiteApproximation W
  have hlim := carryDiff_tendsto_of_dominated n hn r W P hC hdom hconv
  have hlim' := carryDiff_tendsto_of_dominated (n + 1) (by omega) r W P hC hdom hconv
  refine ⟨ge_of_tendsto hlim (Eventually.of_forall fun m =>
    carryDiff_nonneg_finSupp n hn r (P m) (hfinite m)), ?_⟩
  exact le_of_tendsto_of_tendsto hlim' hlim (Eventually.of_forall fun m =>
    carryDiff_antitone_finSupp n hn r (P m) (hfinite m))

/-- The successive carry difference bounds on finitely supported laws extend
to arbitrary integer noise by dominated approximation. -/
theorem carryDiff_le_min (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (W : GroupPMF ℤ) :
    carryDiff n hn r W ≤ shiftTV W r * min (1 / 2 : ℝ) (cpe (irwinHallCDF n) / (n : ℝ)) ∧
    shiftTV W r * min (1 / 2 : ℝ) (cpe (irwinHallCDF n) / (n : ℝ)) ≤
      (Real.pi / (6 * Real.sqrt n)) * shiftTV W r := by
  obtain ⟨C, hC, P, hfinite, hdom, hconv⟩ := carryNoise_finiteApproximation W
  have hlim := carryDiff_tendsto_of_dominated n hn r W P hC hdom hconv
  have hTV := shiftTV_tendsto_of_dominated W P r hdom hconv
  have hright := hTV.mul_const (min (1 / 2 : ℝ) (cpe (irwinHallCDF n) / (n : ℝ)))
  refine ⟨le_of_tendsto_of_tendsto hlim hright (Eventually.of_forall fun m =>
    (carryDiff_le_min_finSupp n hn r (P m) (hfinite m)).1), ?_⟩
  exact le_of_tendsto_of_tendsto hright (hTV.const_mul (Real.pi / (6 * Real.sqrt n)))
    (Eventually.of_forall fun m => (carryDiff_le_min_finSupp n hn r (P m) (hfinite m)).2)

run_cmd do
  for result in #[``carryNoise_finiteApproximation, ``carryJitterOverhead_le_psi,
      ``carryJitterOverhead_cpe_bounds,
      ``carryJitterPsi_isGreatest, ``carryJitterPsi_eq_sSup,
      ``carryDiff_tendsto_of_dominated, ``carryDiff_nonneg_and_antitone, ``carryDiff_le_min] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
