import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.BernoulliDepartures
import Mathlib.MeasureTheory.Integral.Prod
import Lean.Util.CollectAxioms

/-! Joint sampling and moment factorizations for an actual ALOHA slot. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Queue state and the three access bits drawn before arrivals. -/
abbrev AlohaServiceSample := (ℕ × ℕ) × (Bool × Bool × Bool)

/-- Complete input to one slot: the incumbent queues, access bits and arrivals. -/
abbrev AlohaMomentSample := AlohaServiceSample × (ℕ × ℕ)

/-- Joint measure of the incumbent queues and independent access bits. -/
def alohaServiceMeasure (P : Params3) (π : PMF (ℕ × ℕ)) : Measure AlohaServiceSample :=
  π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure

/-- Joint measure of the slot inputs, including two independent arrivals. -/
def alohaMomentMeasure (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ) : Measure AlohaMomentSample :=
  (alohaServiceMeasure P π).prod (A2.toMeasure.prod A3.toMeasure)

/-- Moment-valued indicator of a specified exclusive departure outcome. -/
def alohaDepartureIndicator (d : Fin 3) (z : AlohaServiceSample) : ℝ :=
  if alohaDepartureFromBits z.1 z.2 = d then 1 else 0

private theorem conditional_departure_moment (P : Params3) (q : ℕ × ℕ) (d : Fin 3) :
    (∫ b, alohaDepartureIndicator d (q, b) ∂(alohaAccessBitsLaw P).toMeasure) =
      (alohaDepartureLaw P q d).toReal := by
  have hd : Measurable (alohaDepartureFromBits q) := .of_discrete
  have hs : MeasurableSet ({d} : Set (Fin 3)) := measurableSet_singleton d
  have hf : (fun b => alohaDepartureIndicator d (q, b)) =
      ((alohaDepartureFromBits q) ⁻¹' ({d} : Set (Fin 3))).indicator 1 := by
    funext b
    by_cases hb : alohaDepartureFromBits q b = d <;>
      simp [alohaDepartureIndicator, hb]
  rw [hf, integral_indicator_one (hs.preimage hd), measureReal_def, ← Measure.map_apply hd hs,
    PMF.toMeasure_map _ _ hd, aloha_access_bits_departure_map, PMF.toMeasure_apply_singleton _ _ hs]

/-- Weighting a departure by any integrable queue-state term integrates out the
access bits exactly, leaving the conditional departure probability. -/
theorem aloha_weighted_departure_moment (P : Params3) (π : PMF (ℕ × ℕ)) (d : Fin 3)
    (w : ℕ × ℕ → ℝ) (hw : Integrable (fun z => w z.1 * alohaDepartureIndicator d z) (alohaServiceMeasure P π)) :
    (∫ z, w z.1 * alohaDepartureIndicator d z ∂alohaServiceMeasure P π) =
      ∫ q, w q * (alohaDepartureLaw P q d).toReal ∂π.toMeasure := by
  unfold alohaServiceMeasure at hw ⊢
  rw [integral_prod _ hw]
  simp_rw [integral_const_mul, conditional_departure_moment]

private theorem departure_law_one (P : Params3) (q : ℕ × ℕ) :
    (alohaDepartureLaw P q 1).toReal = alohaDepartureProb2 P q := by
  change (ENNReal.ofReal (alohaDepartureProb2 P q)).toReal = _
  apply ENNReal.toReal_ofReal
  unfold alohaDepartureProb2
  split_ifs <;> first | exact le_rfl | exact P.r2_pos.le | exact P.s2_pos.le

private theorem departure_law_two (P : Params3) (q : ℕ × ℕ) :
    (alohaDepartureLaw P q 2).toReal = alohaDepartureProb3 P q := by
  change (ENNReal.ofReal (alohaDepartureProb3 P q)).toReal = _
  apply ENNReal.toReal_ofReal
  unfold alohaDepartureProb3
  split_ifs <;> first | exact le_rfl | exact P.r3_pos.le | exact P.s3_pos.le

/-- The two mixed queue-length/departure moments used in the cross identity. -/
theorem aloha_cross_service_moments (P : Params3) (π : PMF (ℕ × ℕ))
    (h23 : Integrable (fun z => (z.1.1 : ℝ) * alohaDepartureIndicator 2 z) (alohaServiceMeasure P π))
    (h32 : Integrable (fun z => (z.1.2 : ℝ) * alohaDepartureIndicator 1 z) (alohaServiceMeasure P π)) :
    (∫ z, (z.1.1 : ℝ) * alohaDepartureIndicator 2 z ∂alohaServiceMeasure P π) =
      P.s3 * (∫ q, if 0 < q.2 then (q.1 : ℝ) else 0 ∂π.toMeasure) ∧
    (∫ z, (z.1.2 : ℝ) * alohaDepartureIndicator 1 z ∂alohaServiceMeasure P π) =
      P.s2 * (∫ q, if 0 < q.1 then (q.2 : ℝ) else 0 ∂π.toMeasure) := by
  have h23' (q : ℕ × ℕ) : (q.1 : ℝ) * (alohaDepartureLaw P q 2).toReal =
      P.s3 * (if 0 < q.2 then (q.1 : ℝ) else 0) := by
    rw [departure_law_two]
    by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
      simp [alohaDepartureProb3, h2, h3, Nat.pos_iff_ne_zero, mul_comm]
  have h32' (q : ℕ × ℕ) : (q.2 : ℝ) * (alohaDepartureLaw P q 1).toReal =
      P.s2 * (if 0 < q.1 then (q.2 : ℝ) else 0) := by
    rw [departure_law_one]
    by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
      simp [alohaDepartureProb2, h2, h3, Nat.pos_iff_ne_zero, mul_comm]
  constructor
  · rw [aloha_weighted_departure_moment P π 2 (fun q => q.1) h23]
    simp_rw [h23', integral_const_mul]
  · rw [aloha_weighted_departure_moment P π 1 (fun q => q.2) h32]
    simp_rw [h32', integral_const_mul]

private theorem queue_indicator_integrable (π : PMF (ℕ × ℕ)) {w : ℕ × ℕ → ℝ}
    (hw : Integrable w π.toMeasure) (hn : ∀ q, 0 ≤ w q) (p : ℕ × ℕ → Prop) [DecidablePred p] :
    Integrable (fun q => if p q then w q else 0) π.toMeasure := by
  apply hw.mono' (Measurable.of_discrete.aestronglyMeasurable)
  exact ae_of_all _ fun q => by split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hn q), hn q]

/-- The two same-queue departure moments used in the individual second-moment
balances. Occupancy of the opposing queue determines the service rate. -/
theorem aloha_diagonal_service_moments (P : Params3) (π : PMF (ℕ × ℕ))
    (hq2 : Integrable (fun q : ℕ × ℕ => (q.1 : ℝ)) π.toMeasure)
    (hq3 : Integrable (fun q : ℕ × ℕ => (q.2 : ℝ)) π.toMeasure)
    (h22 : Integrable (fun z => (z.1.1 : ℝ) * alohaDepartureIndicator 1 z) (alohaServiceMeasure P π))
    (h33 : Integrable (fun z => (z.1.2 : ℝ) * alohaDepartureIndicator 2 z) (alohaServiceMeasure P π)) :
    (∫ z, (z.1.1 : ℝ) * alohaDepartureIndicator 1 z ∂alohaServiceMeasure P π) =
      P.r2 * (∫ q, if q.2 = 0 then (q.1 : ℝ) else 0 ∂π.toMeasure) +
      P.s2 * (∫ q, if 0 < q.2 then (q.1 : ℝ) else 0 ∂π.toMeasure) ∧
    (∫ z, (z.1.2 : ℝ) * alohaDepartureIndicator 2 z ∂alohaServiceMeasure P π) =
      P.r3 * (∫ q, if q.1 = 0 then (q.2 : ℝ) else 0 ∂π.toMeasure) +
      P.s3 * (∫ q, if 0 < q.1 then (q.2 : ℝ) else 0 ∂π.toMeasure) := by
  have h22' (q : ℕ × ℕ) : (q.1 : ℝ) * (alohaDepartureLaw P q 1).toReal =
      P.r2 * (if q.2 = 0 then (q.1 : ℝ) else 0) + P.s2 * (if 0 < q.2 then (q.1 : ℝ) else 0) := by
    rw [departure_law_one]
    by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
      simp [alohaDepartureProb2, h2, h3, Nat.pos_iff_ne_zero, mul_comm]
  have h33' (q : ℕ × ℕ) : (q.2 : ℝ) * (alohaDepartureLaw P q 2).toReal =
      P.r3 * (if q.1 = 0 then (q.2 : ℝ) else 0) + P.s3 * (if 0 < q.1 then (q.2 : ℝ) else 0) := by
    rw [departure_law_two]
    by_cases h2 : q.1 = 0 <;> by_cases h3 : q.2 = 0 <;>
      simp [alohaDepartureProb3, h2, h3, Nat.pos_iff_ne_zero, mul_comm]
  have hq2e := queue_indicator_integrable π hq2 (fun _ => Nat.cast_nonneg _) (fun q => q.2 = 0)
  have hq2b := queue_indicator_integrable π hq2 (fun _ => Nat.cast_nonneg _) (fun q => 0 < q.2)
  have hq3e := queue_indicator_integrable π hq3 (fun _ => Nat.cast_nonneg _) (fun q => q.1 = 0)
  have hq3b := queue_indicator_integrable π hq3 (fun _ => Nat.cast_nonneg _) (fun q => 0 < q.1)
  constructor
  · rw [aloha_weighted_departure_moment P π 1 (fun q => q.1) h22]
    simp_rw [h22']
    rw [integral_add (hq2e.const_mul P.r2) (hq2b.const_mul P.s2), integral_const_mul, integral_const_mul]
  · rw [aloha_weighted_departure_moment P π 2 (fun q => q.2) h33]
    simp_rw [h33']
    rw [integral_add (hq3e.const_mul P.r3) (hq3b.const_mul P.s3), integral_const_mul, integral_const_mul]

/-- Multiplying any moment of the pre-arrival sample by a function of the
arrivals factors into independent moments. -/
theorem aloha_arrival_moment_factor (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (f : AlohaServiceSample → ℝ) (g : ℕ × ℕ → ℝ) :
    (∫ z, f z.1 * g z.2 ∂alohaMomentMeasure P π A2 A3) =
      (∫ z, f z ∂alohaServiceMeasure P π) * (∫ a, g a ∂A2.toMeasure.prod A3.toMeasure) :=
  integral_prod_mul f g

private def independentPmfPair {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a => q.bind fun b => PMF.pure (a, b)

private theorem independentPmfPair_apply {α β : Type*} (p : PMF α) (q : PMF β) (a : α) (b : β) :
    independentPmfPair p q (a, b) = p a * q b := by
  classical
  simp only [independentPmfPair, PMF.bind_apply, PMF.pure_apply, Prod.mk.injEq]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [Ne.symm hb']
  · intro a' ha'
    simp [Ne.symm ha']

private theorem independentPmfPair_toMeasure {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (p : PMF α) (q : PMF β) : (independentPmfPair p q).toMeasure = p.toMeasure.prod q.toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), independentPmfPair_apply,
    ← singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- The queues after the actual departure outcome and the two additions. -/
def alohaNextQueues (z : AlohaMomentSample) : ℕ × ℕ :=
  let d := alohaDepartureFromBits z.1.1 z.1.2
  (z.1.1.1 - (if d = 1 then 1 else 0) + z.2.1,
    z.1.1.2 - (if d = 2 then 1 else 0) + z.2.2)

/-- In the actual slot, a successful departure always has a packet to remove,
so the two queue updates agree with real subtraction and addition. -/
theorem aloha_next_queues_real (z : AlohaMomentSample) :
    ((alohaNextQueues z).1 : ℝ) = (z.1.1.1 : ℝ) - alohaDepartureIndicator 1 z.1 + (z.2.1 : ℝ) ∧
    ((alohaNextQueues z).2 : ℝ) = (z.1.1.2 : ℝ) - alohaDepartureIndicator 2 z.1 + (z.2.2 : ℝ) := by
  constructor
  · by_cases h : alohaDepartureFromBits z.1.1 z.1.2 = 1
    · have hq : z.1.1.1 ≠ 0 := by
        intro hzero
        simp only [alohaDepartureFromBits, hzero, ne_eq, not_true_eq_false, and_false, ite_false] at h
        split_ifs at h <;> norm_num at h
      simp only [alohaNextQueues, alohaDepartureIndicator, h, ite_true, Nat.cast_add,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hq), Nat.cast_one]
    · simp [alohaNextQueues, alohaDepartureIndicator, h]
  · by_cases h : alohaDepartureFromBits z.1.1 z.1.2 = 2
    · have hq : z.1.1.2 ≠ 0 := by
        intro hzero
        simp only [alohaDepartureFromBits, hzero, ne_eq, not_true_eq_false, and_false, ite_false] at h
        split_ifs at h <;> norm_num at h
      simp only [alohaNextQueues, alohaDepartureIndicator, h, ite_true, Nat.cast_add,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hq), Nat.cast_one]
    · simp [alohaNextQueues, alohaDepartureIndicator, h]

/-- Access bits can cause at most one departure, and departure indicators are binary. -/
theorem aloha_departures_exclusive (z : AlohaServiceSample) :
    alohaDepartureIndicator 1 z * alohaDepartureIndicator 2 z = 0 ∧
    (alohaDepartureIndicator 1 z) ^ 2 = alohaDepartureIndicator 1 z ∧
    (alohaDepartureIndicator 2 z) ^ 2 = alohaDepartureIndicator 2 z := by
  have hne : (1 : Fin 3) ≠ 2 := by decide
  by_cases h1 : alohaDepartureFromBits z.1 z.2 = 1
  · simp [alohaDepartureIndicator, h1, hne]
  · by_cases h2 : alohaDepartureFromBits z.1 z.2 = 2 <;>
      simp [alohaDepartureIndicator, h1, h2]

/-- The concrete joint sample pushes forward by the queue update to the
one-slot transition of the incumbent PMF. -/
theorem aloha_slot_measure_map (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ) :
    (alohaMomentMeasure P π A2 A3).map alohaNextQueues =
      (π.bind (alohaAccessBitSlotLaw P A2 A3)).toMeasure := by
  have hpair : (independentPmfPair (independentPmfPair π (alohaAccessBitsLaw P))
      (independentPmfPair A2 A3)).toMeasure = alohaMomentMeasure P π A2 A3 := by
    simp only [independentPmfPair_toMeasure, alohaMomentMeasure, alohaServiceMeasure]
  rw [← hpair, PMF.toMeasure_map _ _ Measurable.of_discrete]
  congr 1
  simp only [independentPmfPair, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply,
    alohaNextQueues]
  rfl

/-- Every queue-state moment agrees before and after the transition when the
PMF is invariant under the actual bit-sampled slot law. -/
theorem aloha_stationary_slot_moment (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π) (f : ℕ × ℕ → ℝ) :
    (∫ z, f (alohaNextQueues z) ∂alohaMomentMeasure P π A2 A3) =
      ∫ z, f z.1.1 ∂alohaMomentMeasure P π A2 A3 := by
  rw [← integral_map (Measurable.of_discrete (f := alohaNextQueues)).aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable, aloha_slot_measure_map, hinv]
  rw [alohaMomentMeasure, integral_fun_fst (fun z : AlohaServiceSample => f z.1),
    alohaServiceMeasure, integral_fun_fst f]
  simp [probReal_univ]

private theorem aloha_integral_service (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (f : AlohaServiceSample → ℝ) :
    (∫ z, f z.1 ∂alohaMomentMeasure P π A2 A3) = ∫ z, f z ∂alohaServiceMeasure P π := by
  simp [alohaMomentMeasure, integral_fun_fst, probReal_univ]

/-- The arrival factors for a weighted pre-arrival moment and for the two
arrival counts together. -/
theorem aloha_independent_arrival_moments (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (f : AlohaServiceSample → ℝ) :
    (∫ z, f z.1 * (z.2.1 : ℝ) ∂alohaMomentMeasure P π A2 A3) =
      (∫ z, f z.1 ∂alohaMomentMeasure P π A2 A3) * (∫ a : ℕ, (a : ℝ) ∂A2.toMeasure) ∧
    (∫ z, f z.1 * (z.2.2 : ℝ) ∂alohaMomentMeasure P π A2 A3) =
      (∫ z, f z.1 ∂alohaMomentMeasure P π A2 A3) * (∫ a : ℕ, (a : ℝ) ∂A3.toMeasure) ∧
    (∫ z, (z.2.1 : ℝ) * (z.2.2 : ℝ) ∂alohaMomentMeasure P π A2 A3) =
      (∫ a : ℕ, (a : ℝ) ∂A2.toMeasure) * (∫ a : ℕ, (a : ℝ) ∂A3.toMeasure) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [aloha_arrival_moment_factor P π A2 A3 f (fun a => a.1), aloha_integral_service]
    simp [integral_fun_fst, probReal_univ]
  · rw [aloha_arrival_moment_factor P π A2 A3 f (fun a => a.2), aloha_integral_service]
    simp [integral_fun_snd, probReal_univ]
  · unfold alohaMomentMeasure
    rw [integral_fun_snd (fun a : ℕ × ℕ => (a.1 : ℝ) * (a.2 : ℝ)),
      integral_prod_mul (fun a : ℕ => (a : ℝ)) (fun a : ℕ => (a : ℝ))]
    simp [alohaServiceMeasure, probReal_univ]

private theorem slot_departure_mean {μ : Measure AlohaMomentSample} {Q D A : AlohaMomentSample → ℝ}
    (hQ : Integrable Q μ) (hD : Integrable D μ) (hA : Integrable A μ)
    (hstat : (∫ z, Q z - D z + A z ∂μ) = ∫ z, Q z ∂μ) :
    (∫ z, D z ∂μ) = ∫ z, A z ∂μ := by
  have hsub : Integrable (fun z => Q z - D z) μ := hQ.sub hD
  rw [integral_add hsub hA, integral_sub hQ hD] at hstat
  linarith only [hstat]

private theorem aloha_slot_departure_integrable {μ : Measure AlohaMomentSample} [IsFiniteMeasure μ] (d : Fin 3) :
    Integrable (fun z => alohaDepartureIndicator d z.1) μ := by
  apply (integrable_const (1 : ℝ)).mono' (Measurable.of_discrete.aestronglyMeasurable)
  exact ae_of_all _ fun z => by
    unfold alohaDepartureIndicator
    split_ifs <;> norm_num

/-- Equation (cross-moment) for an invariant PMF of the bit-sampled slot law.
Moment existence is expressed by integrability of the terms in the expansion. -/
theorem aloha_cross_moment_of_invariant (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hmeanA2 : (∫ a : ℕ, (a : ℝ) ∂A2.toMeasure) = P.lam2)
    (hmeanA3 : (∫ a : ℕ, (a : ℝ) ∂A3.toMeasure) = P.lam3) :
    let μ := alohaMomentMeasure P π A2 A3
    let Q2 := fun z : AlohaMomentSample => (z.1.1.1 : ℝ)
    let Q3 := fun z : AlohaMomentSample => (z.1.1.2 : ℝ)
    let D2 := fun z : AlohaMomentSample => alohaDepartureIndicator 1 z.1
    let D3 := fun z : AlohaMomentSample => alohaDepartureIndicator 2 z.1
    let X2 := fun z : AlohaMomentSample => (z.2.1 : ℝ)
    let X3 := fun z : AlohaMomentSample => (z.2.2 : ℝ)
    Integrable Q2 μ → Integrable Q3 μ → Integrable X2 μ → Integrable X3 μ →
    Integrable (fun z => Q2 z * Q3 z) μ → Integrable (fun z => Q2 z * D3 z) μ →
    Integrable (fun z => D2 z * Q3 z) μ → Integrable (fun z => (Q2 z - D2 z) * X3 z) μ →
    Integrable (fun z => X2 z * (Q3 z - D3 z)) μ → Integrable (fun z => X2 z * X3 z) μ →
    P.s3 * (∫ z, if 0 < Q3 z then Q2 z else 0 ∂μ) +
      P.s2 * (∫ z, if 0 < Q2 z then Q3 z else 0 ∂μ) =
      P.lam3 * (∫ z, Q2 z ∂μ) + P.lam2 * (∫ z, Q3 z ∂μ) - P.lam2 * P.lam3 := by
  intro μ Q2 Q3 D2 D3 X2 X3 hQ2 hQ3 hX2 hX3 hqq h23 h32 hq2a3 ha2q3 haa
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure ((π.toMeasure.prod (alohaAccessBitsLaw P).toMeasure).prod
      (A2.toMeasure.prod A3.toMeasure)))
  have hD2 : Integrable D2 μ := aloha_slot_departure_integrable 1
  have hD3 : Integrable D3 μ := aloha_slot_departure_integrable 2
  have hnext2 (z) : ((alohaNextQueues z : ℕ × ℕ).1 : ℝ) = Q2 z - D2 z + X2 z :=
    (aloha_next_queues_real z).1
  have hnext3 (z) : ((alohaNextQueues z : ℕ × ℕ).2 : ℝ) = Q3 z - D3 z + X3 z :=
    (aloha_next_queues_real z).2
  have hstat2 : (∫ z, Q2 z - D2 z + X2 z ∂μ) = ∫ z, Q2 z ∂μ := by
    simpa only [hnext2] using aloha_stationary_slot_moment P π A2 A3 hinv (fun q => (q.1 : ℝ))
  have hstat3 : (∫ z, Q3 z - D3 z + X3 z ∂μ) = ∫ z, Q3 z ∂μ := by
    simpa only [hnext3] using aloha_stationary_slot_moment P π A2 A3 hinv (fun q => (q.2 : ℝ))
  have hs2 : (∫ z, D2 z ∂μ) = P.lam2 := by
    rw [slot_departure_mean hQ2 hD2 hX2 hstat2]
    change (∫ z : AlohaMomentSample, (z.2.1 : ℝ) ∂alohaMomentMeasure P π A2 A3) = _
    rw [alohaMomentMeasure, integral_fun_snd (fun a : ℕ × ℕ => (a.1 : ℝ)),
      integral_fun_fst (fun a : ℕ => (a : ℝ))]
    simp [alohaServiceMeasure, probReal_univ, hmeanA2]
  have hs3 : (∫ z, D3 z ∂μ) = P.lam3 := by
    rw [slot_departure_mean hQ3 hD3 hX3 hstat3]
    change (∫ z : AlohaMomentSample, (z.2.2 : ℝ) ∂alohaMomentMeasure P π A2 A3) = _
    rw [alohaMomentMeasure, integral_fun_snd (fun a : ℕ × ℕ => (a.2 : ℝ)),
      integral_fun_snd (fun a : ℕ => (a : ℝ))]
    simp [alohaServiceMeasure, probReal_univ, hmeanA3]
  have hfst : MeasurePreserving Prod.fst μ (alohaServiceMeasure P π) := measurePreserving_fst
  have h23s : Integrable (fun z => (z.1.1 : ℝ) * alohaDepartureIndicator 2 z) (alohaServiceMeasure P π) :=
    (hfst.integrable_comp Measurable.of_discrete.aestronglyMeasurable).mp h23
  have h32s : Integrable (fun z => (z.1.2 : ℝ) * alohaDepartureIndicator 1 z) (alohaServiceMeasure P π) := by
    apply (hfst.integrable_comp Measurable.of_discrete.aestronglyMeasurable).mp
    simpa only [Function.comp_def, Q3, D2, mul_comm] using h32
  have hdep := aloha_cross_service_moments P π h23s h32s
  have hd23 : (∫ z, Q2 z * D3 z ∂μ) = P.s3 * (∫ z, if 0 < Q3 z then Q2 z else 0 ∂μ) := by
    change (∫ z : AlohaMomentSample, (z.1.1.1 : ℝ) * alohaDepartureIndicator 2 z.1
      ∂alohaMomentMeasure P π A2 A3) = P.s3 * (∫ z : AlohaMomentSample,
        if 0 < (z.1.1.2 : ℝ) then (z.1.1.1 : ℝ) else 0 ∂alohaMomentMeasure P π A2 A3)
    rw [aloha_integral_service P π A2 A3 (fun z => (z.1.1 : ℝ) * alohaDepartureIndicator 2 z),
      aloha_integral_service P π A2 A3 (fun z => if 0 < (z.1.2 : ℝ) then (z.1.1 : ℝ) else 0),
      alohaServiceMeasure, integral_fun_fst (fun q : ℕ × ℕ => if 0 < (q.2 : ℝ) then (q.1 : ℝ) else 0)]
    simpa [alohaServiceMeasure, probReal_univ, Nat.cast_pos] using hdep.1
  have hd32 : (∫ z, D2 z * Q3 z ∂μ) = P.s2 * (∫ z, if 0 < Q2 z then Q3 z else 0 ∂μ) := by
    change (∫ z : AlohaMomentSample, alohaDepartureIndicator 1 z.1 * (z.1.1.2 : ℝ)
      ∂alohaMomentMeasure P π A2 A3) = P.s2 * (∫ z : AlohaMomentSample,
        if 0 < (z.1.1.1 : ℝ) then (z.1.1.2 : ℝ) else 0 ∂alohaMomentMeasure P π A2 A3)
    rw [aloha_integral_service P π A2 A3 (fun z => alohaDepartureIndicator 1 z * (z.1.2 : ℝ)),
      aloha_integral_service P π A2 A3 (fun z => if 0 < (z.1.1 : ℝ) then (z.1.2 : ℝ) else 0),
      alohaServiceMeasure, integral_fun_fst (fun q : ℕ × ℕ => if 0 < (q.1 : ℝ) then (q.2 : ℝ) else 0)]
    simpa [alohaServiceMeasure, probReal_univ, Nat.cast_pos, mul_comm] using hdep.2
  have ha3 : (∫ z, (Q2 z - D2 z) * X3 z ∂μ) = P.lam3 * ((∫ z, Q2 z ∂μ) - P.lam2) := by
    have h :=
      (aloha_independent_arrival_moments P π A2 A3 (fun z => (z.1.1 : ℝ) - alohaDepartureIndicator 1 z)).2.1
    change (∫ z, (Q2 z - D2 z) * X3 z ∂μ) = (∫ z, Q2 z - D2 z ∂μ) * _ at h
    rw [integral_sub hQ2 hD2, hs2, hmeanA3] at h
    simpa only [mul_comm] using h
  have ha2 : (∫ z, X2 z * (Q3 z - D3 z) ∂μ) = P.lam2 * ((∫ z, Q3 z ∂μ) - P.lam3) := by
    have h :=
      (aloha_independent_arrival_moments P π A2 A3 (fun z => (z.1.2 : ℝ) - alohaDepartureIndicator 2 z)).1
    change (∫ z, (Q3 z - D3 z) * X2 z ∂μ) = (∫ z, Q3 z - D3 z ∂μ) * _ at h
    rw [integral_sub hQ3 hD3, hs3, hmeanA2] at h
    simpa only [mul_comm] using h
  have ha23 : (∫ z, X2 z * X3 z ∂μ) = P.lam2 * P.lam3 := by
    simpa only [hmeanA2, hmeanA3] using (aloha_independent_arrival_moments P π A2 A3 0).2.2
  have hstat : (∫ z, (Q2 z - D2 z + X2 z) * (Q3 z - D3 z + X3 z) ∂μ) = ∫ z, Q2 z * Q3 z ∂μ := by
    simpa only [hnext2, hnext3] using
      aloha_stationary_slot_moment P π A2 A3 hinv (fun q => (q.1 : ℝ) * (q.2 : ℝ))
  exact exact_cross_moment μ P Q2 Q3 D2 D3 X2 X3 hqq h23 h32 hq2a3 ha2q3 haa
    (ae_of_all _ fun z => (aloha_departures_exclusive z.1).1) hd23 hd32 ha3 ha2 ha23 hstat

open Lean Elab Command in
run_cmd do
  for n in [``aloha_weighted_departure_moment, ``aloha_cross_service_moments,
      ``aloha_diagonal_service_moments, ``aloha_arrival_moment_factor,
      ``aloha_next_queues_real, ``aloha_departures_exclusive, ``aloha_slot_measure_map,
      ``aloha_stationary_slot_moment, ``aloha_independent_arrival_moments, ``aloha_cross_moment_of_invariant] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
