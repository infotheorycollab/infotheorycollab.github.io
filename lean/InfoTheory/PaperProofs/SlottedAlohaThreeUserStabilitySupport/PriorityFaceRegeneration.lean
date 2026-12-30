import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceModel
import Mathlib.MeasureTheory.Integral.Prod

/-! Stationary idle entry at the priority face resets queue 2 to the
current independent arrival. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

def priorityArrivalZero (A : PMF ℕ) : ℝ := A.toMeasure.real {0}

def priorityIdleMass (π : PMF PriorityFaceQueues) : ℝ :=
  π.toMeasure.real {q | q.2 = 0}

theorem priority_idleAverage_one (π : PMF PriorityFaceQueues) :
    priorityIdleAverage π 1 = priorityIdleMass π := by
  unfold priorityIdleAverage priorityIdleMass
  rw [← integral_indicator_one (.of_discrete : MeasurableSet {q : PriorityFaceQueues | q.2 = 0})]
  apply integral_congr_ae
  exact ae_of_all _ fun q => by simp [priorityIdleTest, Set.indicator]

private theorem idleTest_bound {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, ‖f n‖ ≤ C) (q : PriorityFaceQueues) : ‖priorityIdleTest f q‖ ≤ C := by
  by_cases h : q.2 = 0
  · simpa only [priorityIdleTest, h, ite_true] using hf q.1
  · simp [priorityIdleTest, h, hC]

private theorem integrate_idle_after_arrivals (A2 A3 : PMF ℕ) (f : ℕ → ℝ)
    (q : PriorityFaceQueues) :
    (∫ a, priorityIdleTest f (q.1 + a.1, q.2 + a.2) ∂A2.toMeasure.prod A3.toMeasure) =
      if q.2 = 0 then priorityArrivalZero A3 * (∫ a, f (q.1 + a) ∂A2.toMeasure) else 0 := by
  by_cases hq : q.2 = 0
  · have htest (a : PriorityFaceQueues) :
        priorityIdleTest f (q.1 + a.1, q.2 + a.2) =
          f (q.1 + a.1) * ({0} : Set ℕ).indicator (1 : ℕ → ℝ) a.2 := by
      by_cases ha : a.2 = 0 <;> simp [priorityIdleTest, hq, ha, Set.indicator]
    simp_rw [htest]
    rw [integral_prod_mul (fun a : ℕ => f (q.1 + a)) (({0} : Set ℕ).indicator 1), integral_indicator_one (.of_discrete : MeasurableSet ({0} : Set ℕ))]
    simp [priorityArrivalZero, hq, mul_comm]
  · have htest (a : PriorityFaceQueues) :
        priorityIdleTest f (q.1 + a.1, q.2 + a.2) = 0 := by
      simp [priorityIdleTest, Nat.add_eq_zero_iff, hq]
    simp [htest, hq]

private theorem priorityPostService_idle (q : PriorityFaceQueues) (b : PriorityFaceBits)
    (h : q.2 = 0) :
    priorityPostService q b = (priorityFastNext q.1 b.1 0, 0) := by
  rcases q with ⟨n, k⟩
  rcases b with ⟨c, d⟩
  dsimp at h
  subst k
  cases c <;> by_cases hn : n = 0 <;>
    simp [priorityPostService, priorityDeparture2, priorityDeparture3, priorityFastNext, hn]

private theorem priorityPostService_busy (q : PriorityFaceQueues) (b : PriorityFaceBits)
    (h : q.2 ≠ 0) :
    (priorityPostService q b).2 = 0 ↔ q = (0, 1) ∧ b = (true, true) := by
  rcases q with ⟨n, k⟩
  rcases b with ⟨c, d⟩
  dsimp at h
  cases c <;> cases d <;> by_cases hn : n = 0 <;>
    simp [priorityPostService, priorityDeparture3, h, hn, Prod.mk.injEq]
  omega

private theorem integrate_idle_slot (P : PriorityFaceAccess) (A2 A3 : PMF ℕ)
    (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C)
    (q : PriorityFaceQueues) :
    (∫ z, priorityIdleTest f (priorityNextQueues (q, z))
      ∂(priorityAccessMeasure P).prod (A2.toMeasure.prod A3.toMeasure)) =
      priorityArrivalZero A3 * priorityIdleTest (priorityFastAverage P A2 f) q +
        priorityArrivalZero A3 * (P.clear : ℝ) * (P.contend : ℝ) *
          (∫ a, f a ∂A2.toMeasure) *
            ({(0, 1)} : Set PriorityFaceQueues).indicator (1 : PriorityFaceQueues → ℝ) q := by
  let μ := (priorityAccessMeasure P).prod (A2.toMeasure.prod A3.toMeasure)
  rw [integral_prod _ (priority_integrable_bound μ fun _ => idleTest_bound hC hf _)]
  simp only [priorityNextQueues]
  simp_rw [integrate_idle_after_arrivals]
  by_cases hq : q.2 = 0
  · have hs : q ∉ ({(0, 1)} : Set PriorityFaceQueues) := by
      intro h
      rw [mem_singleton_iff.mp h] at hq
      contradiction
    simp only [priorityPostService_idle q _ hq, ite_true]
    rw [integral_const_mul]
    simp only [priorityIdleTest, hq, ite_true, indicator_of_notMem hs, mul_zero, add_zero]
    congr 1
    change (∫ b, (∫ a, f (priorityFastNext q.1 b.1 a) ∂A2.toMeasure)
      ∂(priorityBitMeasure P.clear).prod (priorityBitMeasure P.contend)) = _
    rw [integral_fun_fst (fun b : Bool => ∫ a, f (priorityFastNext q.1 b a) ∂A2.toMeasure)]
    simp only [probReal_univ, one_smul, priorityFastAverage, priorityFastMeasure]
    rw [integral_prod _ (priority_integrable_bound (priorityFastMeasure P A2) fun _ => hf _)]
  · by_cases he : q = (0, 1)
    · subst q
      have hb (b : PriorityFaceBits) :
          (if (priorityPostService (0, 1) b).2 = 0 then
              priorityArrivalZero A3 * (∫ a, f ((priorityPostService (0, 1) b).1 + a)
                ∂A2.toMeasure) else 0) =
            ((if b.1 then (1 : ℝ) else 0) * (if b.2 then (1 : ℝ) else 0)) *
              (priorityArrivalZero A3 * (∫ a, f a ∂A2.toMeasure)) := by
        rcases b with ⟨c, d⟩
        cases c <;> cases d <;> simp [priorityPostService, priorityDeparture2, priorityDeparture3]
      simp_rw [hb]
      rw [integral_mul_const]
      unfold priorityAccessMeasure
      rw [integral_prod_mul (fun b : Bool => if b then (1 : ℝ) else 0)
        (fun b : Bool => if b then (1 : ℝ) else 0), priority_integral_bits, priority_integral_bits]
      simp [priorityIdleTest, Set.indicator]
      ring
    · have hnever (b : PriorityFaceBits) : (priorityPostService q b).2 ≠ 0 :=
        fun h => he ((priorityPostService_busy q b hq).mp h).1
      simp [hnever, hq, he, priorityIdleTest, Set.indicator]

/-- A slot either stays idle with no new queue 3 arrival, or enters idle
from (0,1) and initializes queue 2 with its independent arrival. -/
theorem priority_idle_regeneration_flux (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) :
    priorityIdleAverage π f =
      priorityArrivalZero A3 * priorityIdleAverage π (priorityFastAverage P A2 f) +
        priorityArrivalZero A3 * (P.clear : ℝ) * (P.contend : ℝ) *
          π.toMeasure.real {(0, 1)} * (∫ a, f a ∂A2.toMeasure) := by
  let μ := prioritySlotMeasure P π A2 A3
  have hmap : μ.map priorityNextQueues = π.toMeasure := hinv
  have hmeas : AEMeasurable priorityNextQueues μ := Measurable.of_discrete.aemeasurable
  have htest : AEStronglyMeasurable (priorityIdleTest f) (μ.map priorityNextQueues) :=
    Measurable.of_discrete.aestronglyMeasurable
  have hnext : priorityIdleAverage π f = ∫ z, priorityIdleTest f (priorityNextQueues z) ∂μ := by
    unfold priorityIdleAverage
    rw [← hmap, integral_map hmeas htest]
  rw [hnext]
  unfold priorityIdleAverage
  have hfub (n : ℕ) : ‖priorityFastAverage P A2 f n‖ ≤ C := by
    calc
      _ ≤ ∫ z, ‖f (priorityFastNext n z.1 z.2)‖ ∂priorityFastMeasure P A2 :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _z, C ∂priorityFastMeasure P A2 :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun _ => hf _)
      _ = C := by simp
  change (∫ z, priorityIdleTest f (priorityNextQueues z)
      ∂π.toMeasure.prod ((priorityAccessMeasure P).prod (A2.toMeasure.prod A3.toMeasure))) = _
  rw [integral_prod _ (priority_integrable_bound μ fun _ => idleTest_bound hC hf _)]
  simp_rw [integrate_idle_slot P A2 A3 f hC hf]
  have hI : Integrable (priorityIdleTest (priorityFastAverage P A2 f)) π.toMeasure :=
    priority_integrable_bound _ (idleTest_bound hC hfub)
  have hS : Integrable (({(0, 1)} : Set PriorityFaceQueues).indicator
      (1 : PriorityFaceQueues → ℝ)) π.toMeasure :=
    (integrable_const (1 : ℝ)).indicator .of_discrete
  rw [integral_add (hI.const_mul _) (hS.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator_one (.of_discrete : MeasurableSet ({(0, 1)} : Set PriorityFaceQueues))]
  ring

/-- The idle entry mass is (1 - P(A₃=0)) P(Q₃=0). -/
theorem priority_idle_entry_mass (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3) :
    priorityArrivalZero A3 * (P.clear : ℝ) * (P.contend : ℝ) *
      π.toMeasure.real {(0, 1)} = (1 - priorityArrivalZero A3) * priorityIdleMass π := by
  have h := priority_idle_regeneration_flux P π A2 A3 hinv (1 : ℕ → ℝ)
    zero_le_one (fun _ => by simp)
  have hk : priorityFastAverage P A2 1 = 1 := by
    funext n
    simp [priorityFastAverage]
  rw [hk, priority_idleAverage_one] at h
  simp only [Pi.one_apply, integral_const, probReal_univ, one_smul, mul_one] at h
  linarith

/-- The unnormalized stationary idle marginal is the geometric resolvent
of the fast queue, without a queue length moment assumption. -/
theorem priority_idle_regeneration (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ n, ‖f n‖ ≤ C) :
    priorityIdleAverage π f =
      priorityArrivalZero A3 * priorityIdleAverage π (priorityFastAverage P A2 f) +
        (1 - priorityArrivalZero A3) * priorityIdleMass π * (∫ a, f a ∂A2.toMeasure) := by
  rw [priority_idle_regeneration_flux P π A2 A3 hinv f hC hf,
    priority_idle_entry_mass P π A2 A3 hinv]

open Lean Elab Command in
run_cmd do
  for n in [``priorityArrivalZero, ``priorityIdleMass, ``priority_idleAverage_one,
      ``priority_idle_regeneration_flux, ``priority_idle_entry_mass,
      ``priority_idle_regeneration] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
