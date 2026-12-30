import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FiniteScheduleLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCapacityFlow
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleFiniteFeatures
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Rate approximation for arbitrary probability measures on infinite
schedules of finite aggregate mean. -/

noncomputable section

open scoped BigOperators Topology
open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

private lemma tendsto_of_vanishing_abs_error {f : ℕ → ℝ} {x : ℝ}
    (h : ∀ᶠ n in atTop, |f n - x| ≤ ((n : ℝ) + 1)⁻¹) :
    Tendsto f atTop (𝓝 x) := by
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
    (by simpa only [Real.dist_eq] using h) hinv

/-- Every finite-mean schedule law is a rate limit of finite-support
schedule laws. The approximants also converge in mean and output coordinates. -/
theorem exists_finite_schedule_rate_approximation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : ProbabilityMeasure (Continuation 0))
    (hμ : ScheduleLawFiniteMean q (μ : Measure (Continuation 0))) :
    ∃ ν : ℕ → ProbabilityMeasure (Continuation 0),
      (∀ n, ∃ S : Finset (Continuation 0), (ν n : Measure (Continuation 0)) (↑S)ᶜ = 0) ∧
      (∀ n, ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (C : ι → Continuation 0),
        (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ (∀ i, ((C i).pathFlow q).FiniteMean) ∧
        (ν n : Measure (Continuation 0)) = finiteScheduleLaw a C) ∧
      (∀ n, ScheduleLawFiniteMean q (ν n : Measure (Continuation 0))) ∧
      Tendsto (fun n => scheduleLawRate q (ν n : Measure (Continuation 0))) atTop
        (𝓝 (scheduleLawRate q (μ : Measure (Continuation 0)))) := by
  let P := flowOfMeasure q (μ : Measure (Continuation 0))
  have hP : P.FiniteMean := (scheduleLawFiniteMean_iff q _).mp hμ
  have hex (n : ℕ) := exists_finite_schedule_features hq0 hq1 (μ : Measure (Continuation 0))
    hP n (inv_pos.mpr (by positivity : 0 < (n : ℝ) + 1))
  choose ι hι a C ha ha_sum hC hmean hcond houtput using hex
  letI (n : ℕ) : Fintype (ι n) := hι n
  let ν (n : ℕ) : ProbabilityMeasure (Continuation 0) :=
    ⟨finiteScheduleLaw (a n) (C n), finiteScheduleLaw_probability _ _ (ha n) (ha_sum n)⟩
  let F (n : ℕ) := flowOfMeasure q (ν n : Measure (Continuation 0))
  have hFn (n : ℕ) : (F n).FiniteMean ∧
      (∀ j, (F n).outP j = ∑ k, a n k * ((C n k).pathFlow q).outP j) ∧
      (F n).mean = ∑ k, a n k * ((C n k).pathFlow q).mean ∧
      (F n).condEnt = ∑ k, a n k * ((C n k).pathFlow q).margEnt :=
    finiteScheduleLaw_functionals hq0 hq1 _ _ (ha n) (ha_sum n) (hC n)
  have hν (n : ℕ) : ScheduleLawFiniteMean q (ν n : Measure (Continuation 0)) :=
    (scheduleLawFiniteMean_iff q _).mpr (hFn n).1
  refine ⟨ν, ?_, ?_, hν, ?_⟩
  · intro n
    exact ⟨Finset.univ.image (C n), by simpa [ν] using finiteScheduleLaw_concentrated (a n) (C n)⟩
  · exact fun n => ⟨ι n, hι n, a n, C n, ha n, ha_sum n, hC n, rfl⟩
  have hmBound (n : ℕ) : |(F n).mean - P.mean| ≤ ((n : ℝ) + 1)⁻¹ := by
    rw [(hFn n).2.2.1]
    exact (hmean n).le
  have hm : Tendsto (fun n => (F n).mean) atTop (𝓝 P.mean) :=
    tendsto_of_vanishing_abs_error (Eventually.of_forall hmBound)
  have hc : Tendsto (fun n => (F n).condEnt) atTop (𝓝 P.condEnt) := by
    apply tendsto_of_vanishing_abs_error
    exact Eventually.of_forall (fun n => by rw [(hFn n).2.2.2]; exact (hcond n).le)
  have hp (j : ℕ) : Tendsto (fun n => (F n).outP j) atTop (𝓝 (P.outP j)) := by
    apply tendsto_of_vanishing_abs_error
    refine (eventually_gt_atTop j).mono (fun n hn => ?_)
    rw [(hFn n).2.1 j]
    exact (houtput n j hn).le
  have hBound (n : ℕ) : (F n).mean ≤ P.mean + 1 := by
    have hs : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 1)
    linarith [(le_abs_self ((F n).mean - P.mean)).trans ((hmBound n).trans hs)]
  have hH : Tendsto (fun n => (F n).margEnt) atTop (𝓝 P.margEnt) :=
    (lemma3_tail_entropy_continuity (fun n => (F n).toDistN hq0 hq1) (P.toDistN hq0 hq1)
      (P.mean + 1) hp (fun n => (hFn n).1) hBound).2.2.2
  have hrate (n : ℕ) : scheduleLawRate q (ν n : Measure (Continuation 0)) = (F n).rate :=
    scheduleLawRate_eq_flow hq0 hq1 _ (hν n)
  simp_rw [hrate, scheduleLawRate_eq_flow hq0 hq1 (μ : Measure (Continuation 0)) hμ]
  have hmPos : 0 < P.mean := one_pos.trans_le ((P.toDistN hq0 hq1).mean_ge_one hP)
  exact (hH.sub hc).div hm hmPos.ne'

end Continuation

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``Continuation.exists_finite_schedule_rate_approximation
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "Continuation.exists_finite_schedule_rate_approximation depends on disallowed axioms: {extra}"
