import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceIdleDrift

/-! Stochastic comparison of the stationary idle marginal with the
invariant law of the fast queue. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The operational invariant law for the fast standalone queue. -/
def priorityFastInvariant (P : PriorityFaceAccess) (A2 ν : PMF ℕ) : Prop :=
  (ν.toMeasure.prod (priorityFastMeasure P A2)).map
    (fun z : ℕ × (Bool × ℕ) => priorityFastNext z.1 z.2.1 z.2.2) = ν.toMeasure

private theorem fast_invariant_average (P : PriorityFaceAccess) (A2 ν : PMF ℕ)
    (hν : priorityFastInvariant P A2 ν) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ C) :
    (∫ n, priorityFastAverage P A2 f n ∂ν.toMeasure) = ∫ n, f n ∂ν.toMeasure := by
  let μ := ν.toMeasure.prod (priorityFastMeasure P A2)
  let F := fun z : ℕ × (Bool × ℕ) => priorityFastNext z.1 z.2.1 z.2.2
  have hmap : μ.map F = ν.toMeasure := hν
  calc
    _ = ∫ z, f (F z) ∂μ := by
      symm
      rw [integral_prod _ (priority_integrable_bound μ fun z => hf (F z))]
      rfl
    _ = _ := by
      rw [← hmap, integral_map (Measurable.of_discrete.aemeasurable : AEMeasurable F μ)
        Measurable.of_discrete.aestronglyMeasurable]

/-- The busy probability of a stationary fast queue is its arrival
rate divided by its nonzero service probability. -/
theorem priority_fast_busy_probability (P : PriorityFaceAccess) (A2 ν : PMF ℕ)
    (hν : priorityFastInvariant P A2 ν)
    (hA : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure) :
    ν.toMeasure.real {n | 0 < n} = priorityArrivalMean A2 / (P.clear : ℝ) := by
  let μ := ν.toMeasure.prod (priorityFastMeasure P A2)
  let F := fun z : ℕ × (Bool × ℕ) => priorityFastNext z.1 z.2.1 z.2.2
  let D := fun z : ℕ × (Bool × ℕ) => if 0 < z.1 ∧ z.2.1 = true then (1 : ℝ) else 0
  have hmap : μ.map F = ν.toMeasure := hν
  have hpre : MeasurePreserving Prod.fst μ ν.toMeasure := measurePreserving_fst
  have hfirst : MeasurePreserving Prod.snd μ (priorityFastMeasure P A2) := measurePreserving_snd
  have hsecond : MeasurePreserving Prod.snd (priorityFastMeasure P A2) A2.toMeasure :=
    measurePreserving_snd
  have hD : Integrable D μ := by
    apply priority_integrable_bound (C := 1) μ
    intro z
    unfold D
    split_ifs <;> norm_num
  have hupdate (z : ℕ × (Bool × ℕ)) : (F z : ℝ) = (z.1 : ℝ) - D z + z.2.2 := by
    by_cases hq : z.1 = 0 <;> cases hb : z.2.1
    · simp [F, D, priorityFastNext, hq, hb]
    · simp [F, D, priorityFastNext, hq, hb]
    · simp [F, D, priorityFastNext, hb]
    · simp [F, D, priorityFastNext, hb, Nat.pos_iff_ne_zero, hq,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hq)]
  have h := stationary_nat_queue_rate_balance μ Prod.fst F (fun z => (z.2.2 : ℝ)) D
    measurable_fst .of_discrete (hmap.trans hpre.map_eq.symm)
    ((hsecond.comp hfirst).integrable_comp_of_integrable hA) hD (ae_of_all _ hupdate)
  have hDform (z : ℕ × (Bool × ℕ)) : D z =
      {n : ℕ | 0 < n}.indicator (1 : ℕ → ℝ) z.1 * (if z.2.1 then (1 : ℝ) else 0) := by
    by_cases hq : 0 < z.1 <;> cases hb : z.2.1 <;> simp [D, Set.indicator, hq, hb]
  simp_rw [hDform] at h
  rw [integral_prod_mul ({n : ℕ | 0 < n}.indicator 1)
      (fun z : Bool × ℕ => if z.1 then (1 : ℝ) else 0),
    integral_indicator_one .of_discrete, integral_fun_snd (fun z : Bool × ℕ => (z.2 : ℝ)),
    priorityFastMeasure, integral_fun_fst (fun b : Bool => if b then (1 : ℝ) else 0),
    integral_fun_snd (fun n : ℕ => (n : ℝ)),
    priority_integral_bits P.clear (fun b => if b then (1 : ℝ) else 0)] at h
  simp only [probReal_univ, one_smul] at h
  exact (eq_div_iff P.clear_pos.ne').mpr (by simpa [priorityArrivalMean] using h)

private theorem norm_of_unit {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ‖x‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg h0] using h1

private theorem fast_unit (P : PriorityFaceAccess) (A2 : PMF ℕ) {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (n : ℕ) :
    0 ≤ priorityFastAverage P A2 f n ∧ priorityFastAverage P A2 f n ≤ 1 := by
  constructor
  · apply integral_nonneg
    exact fun _ => (hf _).1
  · have hn := priority_fastAverage_bound P A2
      (fun k => norm_of_unit (hf k).1 (hf k).2) n
    rw [Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans hn

/-- Positive arrivals exclude an almost surely zero arrival. -/
theorem priority_arrival_zero_lt_one (A : PMF ℕ) (hA : 0 < priorityArrivalMean A) :
    priorityArrivalZero A < 1 := by
  have hle : priorityArrivalZero A ≤ 1 := measureReal_le_one
  by_contra! h
  have he := le_antisymm hle h
  have h0 : A.toMeasure ({0} : Set ℕ)ᶜ = 0 := by
    rw [← measureReal_eq_zero_iff]
    rw [measureReal_compl .of_discrete, probReal_univ]
    exact sub_eq_zero.mpr he.symm
  have hz : (fun n : ℕ => (n : ℝ)) =ᵐ[A.toMeasure] 0 := by
    change ∀ᵐ n : ℕ ∂A.toMeasure, (n : ℝ) = 0
    have hs : {n : ℕ | ¬(n : ℝ) = 0} = ({0} : Set ℕ)ᶜ := by
      ext n
      simp
    rw [ae_iff, hs, h0]
  exact hA.ne' (integral_eq_zero_of_ae hz)

/-- At every idle time the queue dominates its independent reset law
for bounded increasing tests. -/
theorem priority_arrival_stochastically_le_idle (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ)
    (hinv : priorityInvariant P π A2 A3) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (hm : Monotone f) :
    priorityIdleMass π * (∫ a, f a ∂A2.toMeasure) ≤ priorityIdleAverage π f := by
  have hn : ∀ n, ‖f n‖ ≤ 1 := fun n => norm_of_unit (hf n).1 (hf n).2
  have hmono := priority_fastAverage_monotone P A2 hn hm
  let c := ∫ a, f a ∂A2.toMeasure
  have hc : c = priorityFastAverage P A2 f 0 := (priority_fastAverage_zero P A2 f).symm
  have htest (q : PriorityFaceQueues) :
      {q : PriorityFaceQueues | q.2 = 0}.indicator (fun _ => c) q ≤
        priorityIdleTest (priorityFastAverage P A2 f) q := by
    by_cases hq : q.2 = 0
    · simpa [Set.indicator, priorityIdleTest, hq, hc] using hmono (Nat.zero_le q.1)
    · simp [Set.indicator, priorityIdleTest, hq]
  have hstep : priorityIdleMass π * c ≤ priorityIdleAverage π (priorityFastAverage P A2 f) := by
    unfold priorityIdleMass priorityIdleAverage
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator .of_discrete]
    apply integral_mono ((integrable_const c).indicator .of_discrete)
      (priority_integrable_bound (C := 1) _ fun q => ?_) htest
    by_cases hq : q.2 = 0
    · simpa only [priorityIdleTest, hq, ite_true] using priority_fastAverage_bound P A2 hn q.1
    · simp [priorityIdleTest, hq]
  rw [priority_idle_regeneration P π A2 A3 hinv f zero_le_one hn]
  have ha : 0 ≤ priorityArrivalZero A3 := measureReal_nonneg
  have hscaled := mul_le_mul_of_nonneg_left hstep ha
  dsimp only [c] at hscaled
  nlinarith only [hscaled]

/-- For any bounded increasing test with values in [0,1], the stationary
idle marginal, scaled by its conditioning mass, is below the fast queue's
invariant law. This is stochastic domination when the idle mass is positive. -/
theorem priority_idle_stochastically_le_fast (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 ν : PMF ℕ)
    (hinv : priorityInvariant P π A2 A3) (hν : priorityFastInvariant P A2 ν)
    (hα : priorityArrivalZero A3 < 1) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (hm : Monotone f) :
    priorityIdleAverage π f ≤ priorityIdleMass π * (∫ n, f n ∂ν.toMeasure) := by
  let u := priorityIdleMass π
  let α := priorityArrivalZero A3
  let K := priorityFastAverage P A2
  let D := fun g : ℕ → ℝ => priorityIdleAverage π g - u * (∫ n, g n ∂ν.toMeasure)
  let S := {x : ℝ | ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n ∧ g n ≤ 1) ∧ Monotone g ∧ x = D g}
  have hu : 0 ≤ u := measureReal_nonneg
  have ha : 0 ≤ α := measureReal_nonneg
  have hs0 : (0 : ℝ) ∈ S := by
    refine ⟨0, by simp, monotone_const, ?_⟩
    have h : priorityIdleTest (0 : ℕ → ℝ) = 0 := by
      funext q
      by_cases h : q.2 = 0 <;> simp [priorityIdleTest, h]
    simp [D, priorityIdleAverage, h]
  have hsbd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro x ⟨g, hg, _, rfl⟩
    have hnonneg : 0 ≤ ∫ n, g n ∂ν.toMeasure := integral_nonneg fun n => (hg n).1
    have hI : priorityIdleAverage π g ≤ 1 := by
      calc
        _ ≤ ∫ _q, (1 : ℝ) ∂π.toMeasure :=
          integral_mono_of_nonneg (ae_of_all _ fun q => by
            by_cases h : q.2 = 0 <;> simp [priorityIdleTest, h, (hg q.1).1])
            (integrable_const _) (ae_of_all _ fun q => by
              by_cases h : q.2 = 0 <;> simp [priorityIdleTest, h, (hg q.1).2])
        _ = 1 := by simp
    dsimp only [D]
    linarith only [hI, mul_nonneg hu hnonneg]
  have hS (x : ℝ) (hx : x ∈ S) : x ≤ α * sSup S := by
    obtain ⟨g, hg, hgm, rfl⟩ := hx
    have hn : ∀ n, ‖g n‖ ≤ 1 := fun n => norm_of_unit (hg n).1 (hg n).2
    have hunit := fast_unit P A2 hg
    have hmono := priority_fastAverage_monotone P A2 hn hgm
    have hentry : (∫ a, g a ∂A2.toMeasure) ≤ ∫ n, g n ∂ν.toMeasure := by
      rw [← priority_fastAverage_zero P A2, ← fast_invariant_average P A2 ν hν hn]
      calc
        _ = ∫ _n, priorityFastAverage P A2 g 0 ∂ν.toMeasure := by simp
        _ ≤ _ := integral_mono (integrable_const _)
          (priority_integrable_bound _ (priority_fastAverage_bound P A2 hn))
          (fun n => hmono (Nat.zero_le n))
    have hx : D (K g) ∈ S := ⟨K g, hunit, hmono, rfl⟩
    have hcontr : D g ≤ α * D (K g) := by
      dsimp only [D, K, α, u]
      rw [priority_idle_regeneration P π A2 A3 hinv g zero_le_one hn,
        fast_invariant_average P A2 ν hν hn]
      have hw := mul_le_mul_of_nonneg_left hentry
        (mul_nonneg (sub_nonneg.mpr hα.le) hu)
      dsimp only [α, u] at hw
      nlinarith only [hw]
    exact hcontr.trans (mul_le_mul_of_nonneg_left (le_csSup hsbd hx) ha)
  have hsup := csSup_le ⟨0, hs0⟩ (fun x hx => hS x hx)
  have hnonneg := le_csSup hsbd hs0
  have hz : sSup S = 0 := by
    by_contra hz
    have hpos : 0 < sSup S := lt_of_le_of_ne hnonneg (Ne.symm hz)
    exact (not_lt_of_ge hsup) (mul_lt_of_lt_one_left hpos hα)
  have hD : D f ≤ sSup S := le_csSup hsbd ⟨f, hf, hm, rfl⟩
  rw [hz] at hD
  exact sub_nonpos.mp hD

open Lean Elab Command in
run_cmd do
  for n in [``priorityFastInvariant, ``priority_fast_busy_probability, ``priority_arrival_zero_lt_one,
      ``priority_arrival_stochastically_le_idle, ``priority_idle_stochastically_le_fast] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
