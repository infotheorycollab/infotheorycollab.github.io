import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQueueRateBalance
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Lean.Util.CollectAxioms

/-! Exact collision and departure probabilities for the general dominant system. -/

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The silence probability of an ordinary user at a fixed queue state. -/
def ordinaryAlohaSilence {m : ℕ} (p : Fin m → I) (q : Fin m → ℕ) (j : Fin m) : ℝ :=
  if q j = 0 then 1 else 1 - (p j : ℝ)

/-- The users whose queues are occupied and whose access bits are set. -/
def ordinaryAlohaAttempts {m : ℕ} (q : Fin m → ℕ) (b : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun j => b j = true ∧ 0 < q j)

/-- Independent ordinary-user access bits. -/
def ordinaryAlohaBitLaw {m : ℕ} (p : Fin m → I) : Measure (Fin m → Bool) :=
  Measure.pi (fun j => bernoulliMeasure true false (p j))

/-- Independent dominant and ordinary access bits, freshly sampled for a slot. -/
def generalAlohaBitLaw {m : ℕ} (p₁ : I) (p : Fin m → I) : Measure (Bool × (Fin m → Bool)) :=
  (bernoulliMeasure true false p₁).prod (ordinaryAlohaBitLaw p)

instance {m : ℕ} (p : Fin m → I) : IsProbabilityMeasure (ordinaryAlohaBitLaw p) := by
  unfold ordinaryAlohaBitLaw
  infer_instance

instance {m : ℕ} (p₁ : I) (p : Fin m → I) : IsProbabilityMeasure (generalAlohaBitLaw p₁ p) := by
  unfold generalAlohaBitLaw
  infer_instance

private def quietBit (q : ℕ) : Set Bool := if q = 0 then univ else {false}
private def activeBit (q : ℕ) : Set Bool := if q = 0 then ∅ else {true}

private theorem mem_quietBit (q : ℕ) (b : Bool) : b ∈ quietBit q ↔ ¬(b = true ∧ 0 < q) := by
  by_cases hq : q = 0 <;> cases b <;> simp [quietBit, hq, Nat.pos_iff_ne_zero]

private theorem mem_activeBit (q : ℕ) (b : Bool) : b ∈ activeBit q ↔ b = true ∧ 0 < q := by
  by_cases hq : q = 0 <;> cases b <;> simp [activeBit, hq, Nat.pos_iff_ne_zero]

private theorem quietBit_mass {m : ℕ} (p : Fin m → I) (q : Fin m → ℕ) (j : Fin m) :
    (bernoulliMeasure true false (p j)).real (quietBit (q j)) = ordinaryAlohaSilence p q j := by
  by_cases hq : q j = 0
  · simp [quietBit, ordinaryAlohaSilence, hq]
  · rw [quietBit, ordinaryAlohaSilence, ite_eq_right hq, ite_eq_right hq]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)

private theorem activeBit_mass {m : ℕ} (p : Fin m → I) (q : Fin m → ℕ) (j : Fin m) :
    (bernoulliMeasure true false (p j)).real (activeBit (q j)) = 1 - ordinaryAlohaSilence p q j := by
  by_cases hq : q j = 0
  · simp [activeBit, ordinaryAlohaSilence, hq, measureReal_def]
  · rw [activeBit, ordinaryAlohaSilence, ite_eq_right hq, ite_eq_right hq, sub_sub_cancel]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)

private theorem silent_rectangle {m : ℕ} (q : Fin m → ℕ) :
    {b | ordinaryAlohaAttempts q b = ∅} = univ.pi (fun j => quietBit (q j)) := by
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, mem_quietBit]
  rw [Finset.eq_empty_iff_forall_notMem]
  simp [ordinaryAlohaAttempts]

private theorem single_rectangle {m : ℕ} (q : Fin m → ℕ) (j : Fin m) :
    {b | ordinaryAlohaAttempts q b = {j}} =
      univ.pi (fun i => if i = j then activeBit (q i) else quietBit (q i)) := by
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h i
    by_cases hij : i = j
    · subst i
      have hm : j ∈ ordinaryAlohaAttempts q b := by simp [h]
      simpa [ordinaryAlohaAttempts, mem_activeBit] using hm
    · have hm : i ∉ ordinaryAlohaAttempts q b := by simp [h, hij]
      simpa [ordinaryAlohaAttempts, mem_quietBit, hij] using hm
  · intro h
    ext i
    by_cases hij : i = j
    · subst i
      simpa [ordinaryAlohaAttempts, mem_activeBit] using h j
    · simpa [ordinaryAlohaAttempts, mem_quietBit, hij] using h i

/-- Conditional probability of zero ordinary access attempts. -/
theorem ordinary_aloha_zero_probability {m : ℕ} (p : Fin m → I) (q : Fin m → ℕ) :
    (ordinaryAlohaBitLaw p).real {b | ordinaryAlohaAttempts q b = ∅} = ∏ j, ordinaryAlohaSilence p q j := by
  rw [silent_rectangle, measureReal_def, ordinaryAlohaBitLaw, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => quietBit_mass p q j

/-- Conditional probability that user `j` is the only ordinary transmitter. -/
theorem ordinary_aloha_single_probability {m : ℕ} (p : Fin m → I) (q : Fin m → ℕ) (j : Fin m) :
    (ordinaryAlohaBitLaw p).real {b | ordinaryAlohaAttempts q b = {j}} =
      (1 - ordinaryAlohaSilence p q j) * ∏ i ∈ Finset.univ.erase j, ordinaryAlohaSilence p q i := by
  rw [single_rectangle, measureReal_def, ordinaryAlohaBitLaw, Measure.pi_pi, ENNReal.toReal_prod]
  let f := fun i => (bernoulliMeasure true false (p i)).real
    (if i = j then activeBit (q i) else quietBit (q i))
  change (∏ i, f i) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  have hj : f j = 1 - ordinaryAlohaSilence p q j := by simpa [f] using activeBit_mass p q j
  rw [hj]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    simpa [f, (Finset.mem_erase.mp hi).1] using quietBit_mass p q i

/-- The full slot sample pairs an arbitrary queue/arrival state with fresh access bits. -/
abbrev GeneralAlohaSample (Ω : Type*) (m : ℕ) := Ω × (Bool × (Fin m → Bool))

/-- A slot measure with fresh access bits, allowing dependence between the incumbent
queue state and the arrivals. -/
def generalAlohaSlotMeasure {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) (p₁ : I) (p : Fin m → I) : Measure (GeneralAlohaSample Ω m) :=
  μ.prod (generalAlohaBitLaw p₁ p)

/-- The actual service of a single ordinary queue, including the dominant bit. -/
def generalAlohaDeparture {Ω : Type*} {m : ℕ} (Q : Ω → Fin m → ℕ) (j : Fin m)
    (z : GeneralAlohaSample Ω m) : ℕ :=
  if z.2.1 = false ∧ ordinaryAlohaAttempts (Q z.1) z.2.2 = {j} then 1 else 0

/-- The departure-first queue update with arbitrary arrivals. -/
def generalAlohaNextQueues {Ω : Type*} {m : ℕ} (Q A : Ω → Fin m → ℕ)
    (z : GeneralAlohaSample Ω m) (j : Fin m) : ℕ :=
  Q z.1 j - generalAlohaDeparture Q j z + A z.1 j

/-- The dominant attempt succeeds when all ordinary users are silent. -/
def generalAlohaDominantSuccess {Ω : Type*} {m : ℕ} (Q : Ω → Fin m → ℕ) :
    Set (GeneralAlohaSample Ω m) :=
  {z | z.2.1 = true ∧ ordinaryAlohaAttempts (Q z.1) z.2.2 = ∅}

/-- A collision involving at least two ordinary access attempts, regardless of the dominant bit. -/
def generalAlohaOrdinaryCollision {Ω : Type*} {m : ℕ} (Q : Ω → Fin m → ℕ) :
    Set (GeneralAlohaSample Ω m) :=
  {z | 2 ≤ (ordinaryAlohaAttempts (Q z.1) z.2.2).card}

private def ordinarySilenceEvent {Ω : Type*} {m : ℕ} (Q : Ω → Fin m → ℕ) :
    Set (GeneralAlohaSample Ω m) := {z | ordinaryAlohaAttempts (Q z.1) z.2.2 = ∅}

private def ordinarySingletonEvent {Ω : Type*} {m : ℕ} (Q : Ω → Fin m → ℕ) (j : Fin m) :
    Set (GeneralAlohaSample Ω m) := {z | ordinaryAlohaAttempts (Q z.1) z.2.2 = {j}}

private def ordinaryDepartureEvent {Ω : Type*} {m : ℕ} (Q : Ω → Fin m → ℕ) (j : Fin m) :
    Set (GeneralAlohaSample Ω m) :=
  {z | z.2.1 = false ∧ ordinaryAlohaAttempts (Q z.1) z.2.2 = {j}}

private theorem sample_event_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {Q : Ω → Fin m → ℕ} (hQ : Measurable Q) (S : Set ((Fin m → ℕ) × (Bool × (Fin m → Bool)))) :
    MeasurableSet ((fun z : GeneralAlohaSample Ω m => (Q z.1, z.2)) ⁻¹' S) :=
  (MeasurableSet.of_discrete : MeasurableSet S).preimage ((hQ.comp measurable_fst).prodMk measurable_snd)

private theorem joint_event_probability {Ω Β : Type*} [MeasurableSpace Ω] [MeasurableSpace Β]
    (μ : Measure Ω) (ν : Measure Β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (Ω × Β)} (hE : MeasurableSet E) :
    (μ.prod ν).real E = ∫ ω, ν.real ((fun b => (ω, b)) ⁻¹' E) ∂μ := by
  let f := E.indicator (1 : Ω × Β → ℝ)
  calc
    _ = ∫ z, f z ∂μ.prod ν := (integral_indicator_one hE).symm
    _ = ∫ ω, ∫ b, f (ω, b) ∂ν ∂μ := integral_prod f ((integrable_const (1 : ℝ)).indicator hE)
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by
        have hslice : (fun b => f (ω, b)) = ((fun b => (ω, b)) ⁻¹' E).indicator 1 := by
          funext b
          change E.indicator (1 : Ω × Β → ℝ) (ω, b) = _
          by_cases hb : (ω, b) ∈ E
          · have hb' : b ∈ (fun b => (ω, b)) ⁻¹' E := hb
            rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb']
            rfl
          · have hb' : b ∉ (fun b => (ω, b)) ⁻¹' E := hb
            rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb']
        change (∫ b, f (ω, b) ∂ν) = _
        rw [hslice]
        exact integral_indicator_one (hE.preimage measurable_prodMk_left)

private theorem dominant_false_mass (p₁ : I) : (bernoulliMeasure true false p₁).real {false} = 1 - (p₁ : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) (by simp)

private theorem dominant_true_mass (p₁ : I) : (bernoulliMeasure true false p₁).real {true} = (p₁ : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)

private theorem bit_rectangle_mass {m : ℕ} (p₁ : I) (p : Fin m → I) (E : Set Bool) (F : Set (Fin m → Bool)) :
    (generalAlohaBitLaw p₁ p).real (E ×ˢ F) =
      (bernoulliMeasure true false p₁).real E * (ordinaryAlohaBitLaw p).real F := by
  rw [generalAlohaBitLaw, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

private theorem general_silence_probability {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin m → I)
    (Q : Ω → Fin m → ℕ) (hQ : Measurable Q) :
    (generalAlohaSlotMeasure μ p₁ p).real (ordinarySilenceEvent Q) =
      ∫ ω, ∏ j, ordinaryAlohaSilence p (Q ω) j ∂μ := by
  have hE : MeasurableSet (ordinarySilenceEvent Q) :=
    sample_event_measurable hQ {z | ordinaryAlohaAttempts z.1 z.2.2 = ∅}
  rw [generalAlohaSlotMeasure, joint_event_probability μ _ hE]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    have he : (fun b => (ω, b)) ⁻¹' ordinarySilenceEvent Q =
        (univ : Set Bool) ×ˢ {b | ordinaryAlohaAttempts (Q ω) b = ∅} := by
      ext b
      simp [ordinarySilenceEvent]
    dsimp only
    rw [he, bit_rectangle_mass, probReal_univ, one_mul, ordinary_aloha_zero_probability]

private theorem general_singleton_probability {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin m → I)
    (Q : Ω → Fin m → ℕ) (hQ : Measurable Q) (j : Fin m) :
    (generalAlohaSlotMeasure μ p₁ p).real (ordinarySingletonEvent Q j) =
      ∫ ω, (1 - ordinaryAlohaSilence p (Q ω) j) *
        ∏ i ∈ Finset.univ.erase j, ordinaryAlohaSilence p (Q ω) i ∂μ := by
  have hE : MeasurableSet (ordinarySingletonEvent Q j) :=
    sample_event_measurable hQ {z | ordinaryAlohaAttempts z.1 z.2.2 = {j}}
  rw [generalAlohaSlotMeasure, joint_event_probability μ _ hE]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    have he : (fun b => (ω, b)) ⁻¹' ordinarySingletonEvent Q j =
        (univ : Set Bool) ×ˢ {b | ordinaryAlohaAttempts (Q ω) b = {j}} := by
      ext b
      simp [ordinarySingletonEvent]
    dsimp only
    rw [he, bit_rectangle_mass, probReal_univ, one_mul, ordinary_aloha_single_probability]

private theorem general_dominant_success_probability {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin m → I)
    (Q : Ω → Fin m → ℕ) (hQ : Measurable Q) :
    (generalAlohaSlotMeasure μ p₁ p).real (generalAlohaDominantSuccess Q) =
      (p₁ : ℝ) * (∫ ω, ∏ j, ordinaryAlohaSilence p (Q ω) j ∂μ) := by
  have hE : MeasurableSet (generalAlohaDominantSuccess Q) :=
    sample_event_measurable hQ {z | z.2.1 = true ∧ ordinaryAlohaAttempts z.1 z.2.2 = ∅}
  rw [generalAlohaSlotMeasure, joint_event_probability μ _ hE, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    change (generalAlohaBitLaw p₁ p).real (({true} : Set Bool) ×ˢ {b | ordinaryAlohaAttempts (Q ω) b = ∅}) = _
    rw [bit_rectangle_mass, dominant_true_mass, ordinary_aloha_zero_probability]

private theorem general_departure_probability {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin m → I)
    (Q : Ω → Fin m → ℕ) (hQ : Measurable Q) (j : Fin m) :
    (generalAlohaSlotMeasure μ p₁ p).real (ordinaryDepartureEvent Q j) =
      (1 - (p₁ : ℝ)) * (∫ ω, (1 - ordinaryAlohaSilence p (Q ω) j) *
        ∏ i ∈ Finset.univ.erase j, ordinaryAlohaSilence p (Q ω) i ∂μ) := by
  have hE : MeasurableSet (ordinaryDepartureEvent Q j) :=
    sample_event_measurable hQ {z | z.2.1 = false ∧ ordinaryAlohaAttempts z.1 z.2.2 = {j}}
  rw [generalAlohaSlotMeasure, joint_event_probability μ _ hE, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    change (generalAlohaBitLaw p₁ p).real (({false} : Set Bool) ×ˢ {b | ordinaryAlohaAttempts (Q ω) b = {j}}) = _
    rw [bit_rectangle_mass, dominant_false_mass, ordinary_aloha_single_probability]

private theorem next_queues_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {Q A : Ω → Fin m → ℕ} (hQ : Measurable Q) (hA : Measurable A) : Measurable (generalAlohaNextQueues Q A) := by
  let f := generalAlohaNextQueues (fun q : (Fin m → ℕ) × (Fin m → ℕ) => q.1) (fun q => q.2)
  have hf : Measurable f := .of_discrete
  exact hf.comp (((hQ.comp measurable_fst).prodMk (hA.comp measurable_fst)).prodMk measurable_snd)

private theorem next_queue_cast {Ω : Type*} {m : ℕ} (Q A : Ω → Fin m → ℕ) (j : Fin m)
    (z : GeneralAlohaSample Ω m) :
    (generalAlohaNextQueues Q A z j : ℝ) = (Q z.1 j : ℝ) - (generalAlohaDeparture Q j z : ℝ) + (A z.1 j : ℝ) := by
  have hd : generalAlohaDeparture Q j z ≤ Q z.1 j := by
    unfold generalAlohaDeparture
    split_ifs with h
    · have hm : j ∈ ordinaryAlohaAttempts (Q z.1) z.2.2 := by simp [h.2]
      exact (Finset.mem_filter.mp hm).2.2
    · exact Nat.zero_le _
  unfold generalAlohaNextQueues
  rw [Nat.cast_add, Nat.cast_sub hd]

/-- Stationary rate balance for ordinary queue `j` in the general slot model.
The arrivals can be correlated with the queue state or with each other. -/
theorem general_aloha_stationary_rate_balance {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin m → I)
    (Q A : Ω → Fin m → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (j : Fin m) (hint : Integrable (fun ω => (A ω j : ℝ)) μ) :
    (∫ ω, (A ω j : ℝ) ∂μ) = (1 - (p₁ : ℝ)) *
      (∫ ω, (1 - ordinaryAlohaSilence p (Q ω) j) * ∏ i ∈ Finset.univ.erase j, ordinaryAlohaSilence p (Q ω) i ∂μ) := by
  let M := generalAlohaSlotMeasure μ p₁ p
  letI : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.prod (generalAlohaBitLaw p₁ p)))
  have hf : MeasurePreserving Prod.fst M μ := measurePreserving_fst
  have heval : Measurable (fun q : Fin m → ℕ => q j) := measurable_pi_apply j
  have hn := next_queues_measurable hQ hA
  have hmaps : M.map (fun z => generalAlohaNextQueues Q A z j) = M.map (fun z => Q z.1 j) := by
    calc
      _ = (M.map (generalAlohaNextQueues Q A)).map (fun q => q j) := (Measure.map_map heval hn).symm
      _ = (μ.map Q).map (fun q => q j) := by rw [hstat]
      _ = (M.map Prod.fst).map (fun ω => Q ω j) := by
        rw [hf.map_eq, Measure.map_map heval hQ]
        rfl
      _ = _ := Measure.map_map (heval.comp hQ) measurable_fst
  have hE : MeasurableSet (ordinaryDepartureEvent Q j) :=
    sample_event_measurable hQ {z | z.2.1 = false ∧ ordinaryAlohaAttempts z.1 z.2.2 = {j}}
  have hD : (fun z => (generalAlohaDeparture Q j z : ℝ)) = (ordinaryDepartureEvent Q j).indicator 1 := by
    funext z
    by_cases h : z.2.1 = false ∧ ordinaryAlohaAttempts (Q z.1) z.2.2 = {j} <;>
      simp [generalAlohaDeparture, ordinaryDepartureEvent, h]
  have hDI : Integrable (fun z => (generalAlohaDeparture Q j z : ℝ)) M := by
    rw [hD]
    exact (integrable_const (1 : ℝ)).indicator hE
  have hbal := stationary_nat_queue_rate_balance M (fun z => Q z.1 j) (fun z => generalAlohaNextQueues Q A z j)
    (fun z => (A z.1 j : ℝ)) (fun z => (generalAlohaDeparture Q j z : ℝ))
    ((heval.comp hQ).comp measurable_fst) (heval.comp hn) hmaps
    (hf.integrable_comp_of_integrable hint) hDI (ae_of_all _ (next_queue_cast Q A j))
  rw [hD, integral_indicator_one hE] at hbal
  have hInt : (∫ (z : GeneralAlohaSample Ω m), (A z.1 j : ℝ) ∂M) = ∫ ω, (A ω j : ℝ) ∂μ := by
    calc
      _ = (generalAlohaBitLaw p₁ p).real univ • (∫ ω, (A ω j : ℝ) ∂μ) :=
        integral_fun_fst (μ := μ) (ν := generalAlohaBitLaw p₁ p) (fun ω => (A ω j : ℝ))
      _ = _ := by rw [probReal_univ, one_smul]
  have hbalance : (M.real (ordinaryDepartureEvent Q j)) = ∫ ω, (A ω j : ℝ) ∂μ :=
    hbal.trans hInt
  exact hbalance.symm.trans (general_departure_probability μ p₁ p Q hQ j)

private theorem attempt_count_partition {m : ℕ} (s : Finset (Fin m)) :
    (if s = ∅ then (1 : ℝ) else 0) + (∑ j : Fin m, if s = {j} then (1 : ℝ) else 0) =
      1 - (if 2 ≤ s.card then (1 : ℝ) else 0) := by
  classical
  by_cases he : s = ∅
  · simp [he]
  by_cases hone : s.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hone
    simp
  have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have htwo : 2 ≤ s.card := by omega
  have hj (j : Fin m) : s ≠ {j} := by
    intro h
    exact hone (by simp [h])
  simp [he, hj, htwo]

private theorem general_aloha_collision_partition {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin m → I) (Q : Ω → Fin m → ℕ)
    (hQ : Measurable Q) :
    (generalAlohaSlotMeasure μ p₁ p).real (ordinarySilenceEvent Q) +
      (∑ j : Fin m, (generalAlohaSlotMeasure μ p₁ p).real (ordinarySingletonEvent Q j)) =
      1 - (generalAlohaSlotMeasure μ p₁ p).real (generalAlohaOrdinaryCollision Q) := by
  let M := generalAlohaSlotMeasure μ p₁ p
  letI : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ.prod (generalAlohaBitLaw p₁ p)))
  have hzero : MeasurableSet (ordinarySilenceEvent Q) :=
    sample_event_measurable hQ {z | ordinaryAlohaAttempts z.1 z.2.2 = ∅}
  have hone (j : Fin m) : MeasurableSet (ordinarySingletonEvent Q j) :=
    sample_event_measurable hQ {z | ordinaryAlohaAttempts z.1 z.2.2 = {j}}
  have hcol : MeasurableSet (generalAlohaOrdinaryCollision Q) :=
    sample_event_measurable hQ {z | 2 ≤ (ordinaryAlohaAttempts z.1 z.2.2).card}
  have hpoint (z : GeneralAlohaSample Ω m) :
      (ordinarySilenceEvent Q).indicator (1 : GeneralAlohaSample Ω m → ℝ) z +
      (∑ j, (ordinarySingletonEvent Q j).indicator (1 : GeneralAlohaSample Ω m → ℝ) z) =
      1 - (generalAlohaOrdinaryCollision Q).indicator (1 : GeneralAlohaSample Ω m → ℝ) z := by
    simpa [Set.indicator_apply, ordinarySilenceEvent, ordinarySingletonEvent, generalAlohaOrdinaryCollision]
      using attempt_count_partition (ordinaryAlohaAttempts (Q z.1) z.2.2)
  have hIz : Integrable ((ordinarySilenceEvent Q).indicator (1 : GeneralAlohaSample Ω m → ℝ)) M :=
    (integrable_const (1 : ℝ)).indicator hzero
  have hIo (j : Fin m) : Integrable ((ordinarySingletonEvent Q j).indicator (1 : GeneralAlohaSample Ω m → ℝ)) M :=
    (integrable_const (1 : ℝ)).indicator (hone j)
  have hIc : Integrable ((generalAlohaOrdinaryCollision Q).indicator (1 : GeneralAlohaSample Ω m → ℝ)) M :=
    (integrable_const (1 : ℝ)).indicator hcol
  have hIs : Integrable (fun z => ∑ j, (ordinarySingletonEvent Q j).indicator (1 : GeneralAlohaSample Ω m → ℝ) z) M :=
    integrable_finsetSum Finset.univ (fun j _ => hIo j)
  have heq := integral_congr_ae (μ := M) (ae_of_all _ hpoint)
  rw [integral_add hIz hIs, integral_finsetSum _ (fun j _ => hIo j), integral_sub (integrable_const (1 : ℝ)) hIc,
    integral_indicator_one hzero, integral_indicator_one hcol, integral_const, probReal_univ, one_smul] at heq
  have ho (j : Fin m) : (∫ z, (ordinarySingletonEvent Q j).indicator 1 z ∂M) =
      M.real (ordinarySingletonEvent Q j) := integral_indicator_one (hone j)
  simpa only [ho] using heq

/-- Part 1 of the general-user collision identity. An invariant queue law under
fresh independent access bits yields all ordinary rate identities, the dominant
service identity, and the exact probability of avoiding an ordinary collision.
The one-slot queue/arrival state is arbitrary apart from stationarity and the
finite individual arrival means. -/
theorem general_aloha_collision_identity {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p₁ : I) (p : Fin m → I)
    (hp₁pos : 0 < (p₁ : ℝ)) (hp₁lt : (p₁ : ℝ) < 1)
    (Q A : Ω → Fin m → ℕ) (hQ : Measurable Q) (hA : Measurable A)
    (hstat : (generalAlohaSlotMeasure μ p₁ p).map (generalAlohaNextQueues Q A) = μ.map Q)
    (hint : ∀ j, Integrable (fun ω => (A ω j : ℝ)) μ) :
    let a₀ := ∫ ω, ∏ j, ordinaryAlohaSilence p (Q ω) j ∂μ
    let a := fun j => (∫ ω, (A ω j : ℝ) ∂μ) / (1 - (p₁ : ℝ))
    (∀ j, a j = ∫ ω, (1 - ordinaryAlohaSilence p (Q ω) j) *
      ∏ i ∈ Finset.univ.erase j, ordinaryAlohaSilence p (Q ω) i ∂μ) ∧
    (generalAlohaSlotMeasure μ p₁ p).real (generalAlohaDominantSuccess Q) / (p₁ : ℝ) = a₀ ∧
    a₀ + (∑ j, a j) = 1 - (generalAlohaSlotMeasure μ p₁ p).real (generalAlohaOrdinaryCollision Q) := by
  intro a₀ a
  have hrate (j : Fin m) : a j = ∫ ω, (1 - ordinaryAlohaSilence p (Q ω) j) *
      ∏ i ∈ Finset.univ.erase j, ordinaryAlohaSilence p (Q ω) i ∂μ := by
    apply (div_eq_iff (sub_pos.mpr hp₁lt).ne').mpr
    simpa only [mul_comm] using general_aloha_stationary_rate_balance μ p₁ p Q A hQ hA hstat j (hint j)
  refine ⟨hrate, ?_, ?_⟩
  · apply (div_eq_iff hp₁pos.ne').mpr
    simpa only [mul_comm] using general_dominant_success_probability μ p₁ p Q hQ
  · have htotal := general_aloha_collision_partition μ p₁ p Q hQ
    have hs (j) : (generalAlohaSlotMeasure μ p₁ p).real (ordinarySingletonEvent Q j) = a j :=
      (general_singleton_probability μ p₁ p Q hQ j).trans (hrate j).symm
    simpa only [general_silence_probability μ p₁ p Q hQ, hs] using htotal

open Lean Elab Command in
run_cmd do
  for n in [``ordinary_aloha_zero_probability, ``ordinary_aloha_single_probability,
      ``general_aloha_stationary_rate_balance, ``general_aloha_collision_identity] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
