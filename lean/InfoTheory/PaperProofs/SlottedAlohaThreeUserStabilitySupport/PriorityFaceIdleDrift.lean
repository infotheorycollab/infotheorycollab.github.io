import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceRegeneration
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceRates
import Mathlib.MeasureTheory.Integral.Prod

/-! The idle regeneration identity gives a rate inequality without
assuming any moment of the stationary queue lengths. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private theorem idle_bounded {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, ‖f n‖ ≤ C) (q : PriorityFaceQueues) : ‖priorityIdleTest f q‖ ≤ C := by
  by_cases h : q.2 = 0
  · simpa only [priorityIdleTest, h, ite_true] using hf q.1
  · simp [priorityIdleTest, h, hC]

private theorem idle_const (π : PMF PriorityFaceQueues) (c : ℝ) :
    priorityIdleAverage π (fun _ => c) = priorityIdleMass π * c := by
  unfold priorityIdleAverage priorityIdleMass
  have h (q : PriorityFaceQueues) : priorityIdleTest (fun _ => c) q =
      {q : PriorityFaceQueues | q.2 = 0}.indicator (fun _ => c) q := by
    simp [priorityIdleTest, Set.indicator]
  simp_rw [h]
  rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul]

theorem priority_fastAverage_bound (P : PriorityFaceAccess) (A2 : PMF ℕ)
    {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C) (n : ℕ) :
    ‖priorityFastAverage P A2 f n‖ ≤ C := by
  calc
    _ ≤ ∫ z, ‖f (priorityFastNext n z.1 z.2)‖ ∂priorityFastMeasure P A2 :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _z, C ∂priorityFastMeasure P A2 :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
        (ae_of_all _ fun _ => hf _)
    _ = C := by simp

theorem priority_fastAverage_monotone (P : PriorityFaceAccess) (A2 : PMF ℕ)
    {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C) (hm : Monotone f) :
    Monotone (priorityFastAverage P A2 f) := by
  intro n k hnk
  apply integral_mono (priority_integrable_bound _ fun _ => hf _)
    (priority_integrable_bound _ fun _ => hf _)
  intro z
  exact hm (Nat.add_le_add_right (Nat.sub_le_sub_right hnk _) _)

theorem priority_fastAverage_zero (P : PriorityFaceAccess) (A2 : PMF ℕ) (f : ℕ → ℝ) :
    priorityFastAverage P A2 f 0 = ∫ a, f a ∂A2.toMeasure := by
  simp_rw [priorityFastAverage, priorityFastNext, Nat.zero_sub, Nat.zero_add]
  rw [priorityFastMeasure, integral_fun_snd, probReal_univ, one_smul]

/-- Under the conditional idle law the fast queue weakly increases every
bounded increasing test. -/
theorem priority_idle_le_fast_step (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3) {f : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) (hm : Monotone f) :
    priorityIdleAverage π f ≤ priorityIdleAverage π (priorityFastAverage P A2 f) := by
  have hF : ∀ n, ‖priorityFastAverage P A2 f n‖ ≤ C := priority_fastAverage_bound P A2 hf
  have hmono := priority_fastAverage_monotone P A2 hf hm
  let r := priorityFastAverage P A2 f 0
  have hr : priorityIdleMass π * r ≤ priorityIdleAverage π (priorityFastAverage P A2 f) := by
    rw [← idle_const]
    apply integral_mono (priority_integrable_bound _ (idle_bounded hC fun _ => hF 0))
      (priority_integrable_bound _ (idle_bounded hC hF))
    intro q
    by_cases h : q.2 = 0
    · simpa [priorityIdleTest, h, r] using hmono (Nat.zero_le q.1)
    · simp [priorityIdleTest, h]
  have hα : priorityArrivalZero A3 ≤ 1 := measureReal_le_one
  rw [priority_idle_regeneration P π A2 A3 hinv f hC hf, ← priority_fastAverage_zero P A2 f]
  calc
    _ ≤ priorityArrivalZero A3 * priorityIdleAverage π (priorityFastAverage P A2 f) +
      (1 - priorityArrivalZero A3) * priorityIdleAverage π (priorityFastAverage P A2 f) := by
        simpa only [r, mul_assoc] using
          add_le_add (le_refl (priorityArrivalZero A3 * priorityIdleAverage π (priorityFastAverage P A2 f)))
            (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hα))
    _ = _ := by ring

private def cutoff (k n : ℕ) : ℝ := min (n : ℝ) (k : ℝ)

private theorem cutoff_bound (k n : ℕ) : ‖cutoff k n‖ ≤ (k : ℝ) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact min_le_right _ _

private def fastService (n : ℕ) (b : Bool) : ℕ :=
  if n ≠ 0 ∧ b = true then 1 else 0

private theorem fastNext_real (n : ℕ) (b : Bool) (a : ℕ) :
    (priorityFastNext n b a : ℝ) = (n : ℝ) - (fastService n b : ℝ) + a := by
  cases b <;> by_cases h : n = 0
  · simp [priorityFastNext, fastService, h]
  · simp [priorityFastNext, fastService]
  · simp [priorityFastNext, fastService, h]
  · simp [priorityFastNext, fastService, h, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]

private theorem fastService_bound (n : ℕ) (b : Bool) : ‖(fastService n b : ℝ)‖ ≤ 1 := by
  unfold fastService
  split_ifs <;> norm_num

/-- The stationary mass of busy queue 2 and idle queue 3 is at most
the idle mass times λ₂/q₁. The proof truncates the queue increment. -/
theorem priority_idle_quadrant_bound (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure) :
    (P.clear : ℝ) * π.toMeasure.real alohaQuadrant10 ≤
      priorityIdleMass π * priorityArrivalMean A2 := by
  let μ := π.toMeasure.prod (priorityFastMeasure P A2)
  let F := fun (k : ℕ) (z : PriorityFaceQueues × (Bool × ℕ)) =>
    priorityIdleTest (fun n => cutoff k (priorityFastNext n z.2.1 z.2.2)) z.1 -
      priorityIdleTest (cutoff k) z.1
  let G := fun (z : PriorityFaceQueues × (Bool × ℕ)) =>
    priorityIdleTest (fun n => (z.2.2 : ℝ) - (fastService n z.2.1 : ℝ)) z.1
  have hA : Integrable (fun z : PriorityFaceQueues × (Bool × ℕ) => (z.2.2 : ℝ)) μ := by
    have hm1 : MeasurePreserving Prod.snd μ (priorityFastMeasure P A2) := measurePreserving_snd
    have hm2 : MeasurePreserving Prod.snd (priorityFastMeasure P A2) A2.toMeasure :=
      measurePreserving_snd
    exact (hm2.comp hm1).integrable_comp_of_integrable h2
  have hG : Integrable G μ := by
    refine (hA.add (integrable_const (1 : ℝ))).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    by_cases hz : z.1.2 = 0
    · simp only [G, priorityIdleTest, hz, ite_true]
      exact (norm_sub_le _ _).trans (add_le_add (by simp) (fastService_bound _ _))
    · simpa [G, priorityIdleTest, hz] using add_nonneg (Nat.cast_nonneg z.2.2) (zero_le_one : (0 : ℝ) ≤ 1)
  have hFm (k : ℕ) : AEStronglyMeasurable (F k) μ :=
    Measurable.of_discrete.aestronglyMeasurable
  have hbound (k : ℕ) (z : PriorityFaceQueues × (Bool × ℕ)) : ‖F k z‖ ≤ ‖G z‖ := by
    by_cases hz : z.1.2 = 0
    · have h := abs_min_sub_min_le_max
        (priorityFastNext z.1.1 z.2.1 z.2.2 : ℝ) (k : ℝ) (z.1.1 : ℝ) (k : ℝ)
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h
      simp only [F, G, priorityIdleTest, hz, ite_true, cutoff, Real.norm_eq_abs]
      refine h.trans_eq ?_
      rw [fastNext_real]
      congr 1
      ring
    · simp [F, G, priorityIdleTest, hz]
  have hlim (z : PriorityFaceQueues × (Bool × ℕ)) :
      Tendsto (fun k => F k z) atTop (𝓝 (G z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop z.1.1,
      eventually_ge_atTop (priorityFastNext z.1.1 z.2.1 z.2.2)] with k hk hn
    have hk' : (z.1.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hn' : (priorityFastNext z.1.1 z.2.1 z.2.2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
    by_cases hz : z.1.2 = 0
    · simp only [G, F, priorityIdleTest, hz, ite_true, cutoff, min_eq_left hk', min_eq_left hn']
      rw [fastNext_real]
      ring
    · simp [G, F, priorityIdleTest, hz]
  have ht : Tendsto (fun k => ∫ z, F k z ∂μ) atTop (𝓝 (∫ z, G z ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun z => ‖G z‖)
      (Eventually.of_forall hFm) (Eventually.of_forall fun k => ae_of_all _ (hbound k))
      hG.norm (ae_of_all _ hlim)
  have hnonneg (k : ℕ) : 0 ≤ ∫ z, F k z ∂μ := by
    let f := cutoff k
    have hm : Monotone f := fun _ _ h => min_le_min_right _ (by exact_mod_cast h)
    have hineq := priority_idle_le_fast_step P π A2 A3 hinv (Nat.cast_nonneg k) (cutoff_bound k) hm
    have hI1 : Integrable (fun z : PriorityFaceQueues × (Bool × ℕ) =>
        priorityIdleTest (fun n => f (priorityFastNext n z.2.1 z.2.2)) z.1) μ :=
      priority_integrable_bound μ fun z => idle_bounded (Nat.cast_nonneg k) (fun _ => cutoff_bound _ _) _
    have hI0 : Integrable (fun z : PriorityFaceQueues × (Bool × ℕ) =>
        priorityIdleTest f z.1) μ :=
      priority_integrable_bound μ fun _ => idle_bounded (Nat.cast_nonneg k) (cutoff_bound k) _
    change 0 ≤ ∫ z, priorityIdleTest (fun n => f (priorityFastNext n z.2.1 z.2.2)) z.1 -
      priorityIdleTest f z.1 ∂μ
    rw [integral_sub hI1 hI0, integral_fun_fst, probReal_univ, one_smul, integral_prod _ hI1]
    have hF (q : PriorityFaceQueues) :
        (∫ z, priorityIdleTest (fun n => f (priorityFastNext n z.1 z.2)) q
          ∂priorityFastMeasure P A2) = priorityIdleTest (priorityFastAverage P A2 f) q := by
      by_cases hq : q.2 = 0 <;> simp [priorityIdleTest, hq, priorityFastAverage]
    simp_rw [hF]
    exact sub_nonneg.mpr hineq
  have hgi : 0 ≤ ∫ z, G z ∂μ := ge_of_tendsto ht (Eventually.of_forall hnonneg)
  have hform (z : PriorityFaceQueues × (Bool × ℕ)) :
      G z = ({q : PriorityFaceQueues | q.2 = 0}.indicator (1 : PriorityFaceQueues → ℝ) z.1) *
          (z.2.2 : ℝ) -
        alohaQuadrant10.indicator (1 : PriorityFaceQueues → ℝ) z.1 *
          (if z.2.1 then 1 else 0 : ℝ) := by
    by_cases h2 : z.1.1 = 0 <;> by_cases h3 : z.1.2 = 0 <;> cases hb : z.2.1 <;>
      simp [G, priorityIdleTest, Set.indicator, fastService, alohaQuadrant10,
        Nat.pos_iff_ne_zero, h2, h3, hb]
  have hb2 : Integrable (fun z : PriorityFaceQueues × (Bool × ℕ) =>
      alohaQuadrant10.indicator (1 : PriorityFaceQueues → ℝ) z.1 *
        (if z.2.1 then 1 else 0 : ℝ)) μ := by
    apply priority_integrable_bound (C := 1) μ
    intro z
    by_cases hz : z.1 ∈ alohaQuadrant10 <;> cases z.2.1 <;> simp [Set.indicator, hz]
  have hb1 : Integrable (fun z : PriorityFaceQueues × (Bool × ℕ) =>
      ({q : PriorityFaceQueues | q.2 = 0}.indicator (1 : PriorityFaceQueues → ℝ) z.1) *
        (z.2.2 : ℝ)) μ := by
    refine hA.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    by_cases h : z.1.2 = 0 <;> simp [Set.indicator, h, Nat.cast_nonneg]
  simp_rw [hform] at hgi
  rw [integral_sub hb1 hb2,
    integral_prod_mul ({q : PriorityFaceQueues | q.2 = 0}.indicator 1)
      (fun z : Bool × ℕ => (z.2 : ℝ)),
    integral_prod_mul (alohaQuadrant10.indicator 1)
      (fun z : Bool × ℕ => if z.1 then (1 : ℝ) else 0),
    integral_indicator_one .of_discrete, integral_indicator_one .of_discrete,
    priorityFastMeasure, integral_fun_snd (fun n : ℕ => (n : ℝ)),
    integral_fun_fst (fun b : Bool => (if b then 1 else 0 : ℝ)),
    priority_integral_bits P.clear (fun b => if b then (1 : ℝ) else 0)] at hgi
  simp only [probReal_univ, one_smul] at hgi
  simpa [priorityIdleMass, priorityArrivalMean, mul_comm, sub_nonneg] using hgi

open Lean Elab Command in
run_cmd do
  for n in [``priority_fastAverage_bound, ``priority_fastAverage_monotone,
      ``priority_fastAverage_zero, ``priority_idle_le_fast_step, ``priority_idle_quadrant_bound] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
