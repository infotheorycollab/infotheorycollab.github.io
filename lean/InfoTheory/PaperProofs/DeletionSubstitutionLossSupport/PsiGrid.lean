import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AlignmentLower
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open scoped ProbabilityTheory
open Bridge
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}
open ScalarIntegral
variable {m h k : ℕ} [NeZero b] {δ s : ℝ}

theorem psi_grid : ∀ᶠ h : ℕ in atTop, 5/12 ≤ psiMean h := by
  let c := ∫ x in (0:ℝ)..1, psi x
  have hc : 5/12 < c := by
    simpa only [c,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using psi_lower
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (psi_continuous.continuousOn (s := Set.Icc 0 1))) (c-5/12) (by linarith)
  have ht := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds hd)] with n hn hnd
  change 1/(n:ℝ) < d at hnd
  let a := fun j : ℕ => (j:ℝ)/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he (j : ℕ) (hj : j < n) :
      (∫ x in a j..a (j+1), psi x) ≤ (psi (a j)+(c-5/12))/n := by
    have ha : 0 ≤ a j := by unfold a; positivity
    have hb : a (j+1) ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hj)
    have hw : a (j+1)-a j = 1/(n:ℝ) := by unfold a; rw [Nat.cast_add,Nat.cast_one]; ring
    have hab : a j ≤ a (j+1) := sub_nonneg.mp ((show 0 ≤ 1/(n:ℝ) by positivity).trans hw.ge)
    refine le_trans (intervalIntegral.integral_mono_on hab (psi_continuous.intervalIntegrable _ _)
      (intervalIntegrable_const (c := psi (a j)+(c-5/12))) ?_) ?_
    · intro x hx
      have he' := hu x ⟨ha.trans hx.1,hx.2.trans hb⟩ (a j) ⟨ha,hab.trans hb⟩
        (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2])
      rw [Real.dist_eq,abs_lt] at he'
      linarith [he'.2]
    rw [intervalIntegral.integral_const,hw,smul_eq_mul]
    exact le_of_eq (by ring)
  have hv := Finset.sum_le_sum (s := Finset.range n) (fun j hj => he j (Finset.mem_range.mp hj))
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (fun j _ => psi_continuous.intervalIntegrable _ _),
    show a 0 = 0 by simp [a],show a n = 1 by exact div_self hn'.ne',
    ← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    add_div,mul_div_cancel_left₀ _ hn'.ne'] at hv
  change c ≤ psiMean n + (c-5/12) at hv
  linarith

run_cmd do
  for result in #[``psi_grid] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
