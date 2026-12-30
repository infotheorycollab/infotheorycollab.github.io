import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.ExactIdentityClosure
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaQueueMomentFiniteness
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricAlohaSlot
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInvariantFromEmpty
import Mathlib.MeasureTheory.Measure.Portmanteau
import Lean.Util.CollectAxioms

/-! Stationary moment statements with the arrival and convergence hypotheses
used by the actual queue model. -/

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

private theorem arrival_square_of_cube (A : PMF ℕ)
    (h : Integrable (fun n : ℕ => (n : ℝ)^3) A.toMeasure) :
    Integrable (fun n : ℕ => (n : ℝ)^2) A.toMeasure := by
  apply h.mono' Measurable.of_discrete.aestronglyMeasurable
  apply ae_of_all
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hn : n = 0
  · simp [hn]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact pow_le_pow_right₀ h1 (by decide)

/-- The asymmetric boundary identity under a third arrival moment on the
two-homogeneous ray, with no assumed queue moment. -/
theorem aloha_boundary_moment_of_third_arrivals (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (ha2 : Integrable (fun n : ℕ => (n : ℝ)^3) A2.toMeasure)
    (ha3 : Integrable (fun n : ℕ => (n : ℝ)^3) A3.toMeasure)
    (hm2 : (∫ n : ℕ, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n : ℕ, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (heq : P.lam2/P.s2 = P.lam3/P.s3) (hload : P.lam2/P.s2 < 1) :
    P.s3 ^ 2 * P.r2 * (∫ q, if q.2 = 0 then (q.1 : ℝ) else 0 ∂π.toMeasure) +
      P.s2 ^ 2 * P.r3 * (∫ q, if q.1 = 0 then (q.2 : ℝ) else 0 ∂π.toMeasure) =
      P.s3 ^ 2 / 2 * ((∫ n : ℕ, (n : ℝ) ^ 2 ∂A2.toMeasure) + P.lam2 - 2 * P.lam2 ^ 2) +
      P.s2 ^ 2 / 2 * ((∫ n : ℕ, (n : ℝ) ^ 2 ∂A3.toMeasure) + P.lam3 - 2 * P.lam3 ^ 2) +
      P.s2 * P.s3 * P.lam2 * P.lam3 := by
  have h2 : P.lam2 < P.s2 := by
    simpa only [one_mul] using (div_lt_iff₀ P.s2_pos).mp hload
  have hload3 : P.lam3/P.s3 < 1 := heq ▸ hload
  have h3 : P.lam3 < P.s3 := by
    simpa only [one_mul] using (div_lt_iff₀ P.s3_pos).mp hload3
  obtain ⟨hq2, hq3⟩ := aloha_stationary_square_moments P π A2 A3 hinv ha2 ha3 hm2 hm3 h2 h3
  exact aloha_boundary_moment_of_invariant P π A2 A3 hinv
    ⟨hq2, hq3, arrival_square_of_cube A2 ha2, arrival_square_of_cube A3 ha3, hm2, hm3⟩ heq

private theorem bernoulli_arrival_cube (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Integrable (fun n : ℕ => (n : ℝ)^3) (alohaBernoulliArrivals lam h0 h1).toMeasure := by
  unfold alohaBernoulliArrivals
  rw [← PMF.toMeasure_map Bool.toNat _ Measurable.of_discrete]
  apply (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable).mpr
  apply (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
  exact ae_of_all _ fun b => by cases b <;> norm_num [Function.comp_def]

private noncomputable def queueProbability (p : PMF (ℕ × ℕ)) : ProbabilityMeasure (ℕ × ℕ) :=
  ⟨p.toMeasure, inferInstance⟩

/-- The symmetric Bernoulli boundary and total queue moments for an invariant
law reached from empty queues. The weak limit inherits swap invariance. -/
theorem aloha_symmetric_bernoulli_moments_from_empty (P : Params3) (π : PMF (ℕ × ℕ))
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (hstable : P.lam2 < P.s2)
    (hprob : P.lam2 ≤ 1)
    (hinv : π.bind (alohaAccessBitSlotLaw P
        (alohaBernoulliArrivals P.lam2 P.hlam2_pos.le hprob)
        (alohaBernoulliArrivals P.lam2 P.hlam2_pos.le hprob)) = π)
    (hlim : Tendsto
      (fun n => queueProbability (symmetricAlohaLaw P (alohaBernoulliArrivals P.lam2 P.hlam2_pos.le hprob) n))
      atTop (𝓝 (queueProbability π))) :
    (∫ q, if q.2 = 0 then (q.1 : ℝ) else 0 ∂π.toMeasure) =
      P.lam2 * (1 - P.lam2 / 2) / (P.q1 * P.p2) ∧
    (∫ q, (q.1 : ℝ) ∂π.toMeasure) =
      P.lam2 * (1 - P.p2 - (1 - P.p2 / 2) * P.lam2) / (P.q1 * P.p2 * (1 - P.p2) - P.lam2) := by
  let A := alohaBernoulliArrivals P.lam2 P.hlam2_pos.le hprob
  have h3 := bernoulli_arrival_cube P.lam2 P.hlam2_pos.le hprob
  have hm := (aloha_bernoulli_arrival_moments P.lam2 P.hlam2_pos.le hprob).2.1
  have hs : P.s3 = P.s2 := by simp [Params3.s2, Params3.s3, hp]
  obtain ⟨hq2, hq3⟩ := aloha_stationary_square_moments P π A A hinv h3 h3 hm (hm.trans hl.symm)
    hstable (by simpa only [hl, hs] using hstable)
  have hsymm : π.map Prod.swap = π := by
    apply symmetric_aloha_limit_swap P hp A π
    intro q
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
      (E := ({q} : Set (ℕ × ℕ))) (by simp)
    change Tendsto (fun n => (symmetricAlohaLaw P A n).toMeasure {q}) atTop
      (𝓝 (π.toMeasure {q})) at ht
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using ht
  exact aloha_symmetric_bernoulli_moments_of_invariant P π hp hl hstable hinv hsymm hq2 hq3

/-- At a strict symmetric Bernoulli point, the empty-start slot process
converges to an actual law with both printed boundary and total moments. -/
theorem aloha_symmetric_bernoulli_moments_of_stable (P : Params3)
    (hp : P.p3 = P.p2) (hl : P.lam3 = P.lam2) (hstable : P.lam2 < P.s2)
    (hprob : P.lam2 ≤ 1) :
    let A := alohaBernoulliArrivals P.lam2 P.hlam2_pos.le hprob
    ∃ π : PMF (ℕ × ℕ),
      π.bind (alohaAccessBitSlotLaw P A A) = π ∧
      (∫ q, if q.2 = 0 then (q.1 : ℝ) else 0 ∂π.toMeasure) =
        P.lam2 * (1 - P.lam2 / 2) / (P.q1 * P.p2) ∧
      (∫ q, (q.1 : ℝ) ∂π.toMeasure) =
        P.lam2 * (1 - P.p2 - (1 - P.p2 / 2) * P.lam2) / (P.q1 * P.p2 * (1 - P.p2) - P.lam2) := by
  let A := alohaBernoulliArrivals P.lam2 P.hlam2_pos.le hprob
  have h3 := bernoulli_arrival_cube P.lam2 P.hlam2_pos.le hprob
  have hm := (aloha_bernoulli_arrival_moments P.lam2 P.hlam2_pos.le hprob).2.1
  have hs : P.s3 = P.s2 := by simp [Params3.s2, Params3.s3, hp]
  have hB := aloha_persistent_rectangle_branch_one P hstable (by simpa only [hl, hs] using hstable)
  obtain ⟨π,hinv,hweak⟩ := aloha_invariant_from_empty_weak P A A h3 h3 hm (hm.trans hl.symm) (Or.inl hB)
  refine ⟨π,hinv,aloha_symmetric_bernoulli_moments_from_empty P π hp hl hstable hprob hinv ?_⟩
  simpa only [aloha_symmetric_iterate_eq,queueProbability,alohaQueueProbability] using hweak

open Lean Elab Command in
run_cmd do
  for n in [``aloha_boundary_moment_of_third_arrivals, ``aloha_symmetric_bernoulli_moments_from_empty,
      ``aloha_symmetric_bernoulli_moments_of_stable] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
