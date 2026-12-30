import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalKernel
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalRateBalance
import Lean.Util.CollectAxioms

/-! The law of all variables in an MPR slot and its stationary throughput. -/

noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Sample a discrete variable and keep its tag while sampling a dependent variable. -/
def mprTaggedBind {α β : Type*} (p : PMF α) (q : α → PMF β) : PMF (α × β) :=
  p.bind fun a => (q a).map fun b => (a, b)

@[simp] theorem mprTaggedBind_apply {α β : Type*} (p : PMF α) (q : α → PMF β)
    (a : α) (b : β) : mprTaggedBind p q (a, b) = p a * q a b := by
  classical
  rw [mprTaggedBind, PMF.bind_apply, tsum_eq_single a]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro j hj
      simp [hj.symm]
  · intro i hi
    simp [PMF.map_apply, hi.symm]

@[simp] theorem mprTaggedBind_map_fst {α β : Type*} (p : PMF α) (q : α → PMF β) :
    (mprTaggedBind p q).map Prod.fst = p := by
  rw [mprTaggedBind, PMF.map_bind]
  simp only [PMF.map_comp]
  change (p.bind fun a => (q a).map (Function.const β a)) = p
  simp [PMF.bind_pure]

@[simp] theorem mprTaggedBind_map_snd {α β : Type*} (p : PMF α) (q : α → PMF β) :
    (mprTaggedBind p q).map Prod.snd = p.bind q := by
  rw [mprTaggedBind, PMF.map_bind]
  simp only [PMF.map_comp]
  change (p.bind fun a => (q a).map id) = p.bind q
  simp only [PMF.map_id]

private theorem mprTaggedBind_map_fst_comp {α β γ : Type*} (p : PMF α)
    (q : α → PMF β) (f : α → γ) :
    (mprTaggedBind p q).map (fun z => f z.1) = p.map f := by
  rw [show (fun z : α × β => f z.1) = f ∘ Prod.fst from rfl, ← PMF.map_comp,
    mprTaggedBind_map_fst]

private theorem mprTaggedBind_map_change_tag {α β γ : Type*} (p : PMF α)
    (q : γ → PMF β) (f : α → γ) :
    (mprTaggedBind p (q ∘ f)).map (fun z => (f z.1, z.2)) = mprTaggedBind (p.map f) q := by
  simp only [mprTaggedBind, PMF.map_bind, PMF.bind_map, PMF.map_comp] <;> rfl

/-- Rectangular event mass for two independently sampled variables. -/
theorem mpr_independent_pair_mass {α β : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    [DiscreteMeasurableSpace (α × β)]
    (p : PMF α) (q : PMF β) (E : Set α) (F : Set β) :
    (mprTaggedBind p (fun _ => q)).toMeasure.real (E ×ˢ F) =
      p.toMeasure.real E * q.toMeasure.real F := by
  classical
  suffices h : (mprTaggedBind p (fun _ => q)).toMeasure (E ×ˢ F) =
      p.toMeasure E * q.toMeasure F by
    simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal h
  rw [mprTaggedBind, PMF.toMeasure_bind_apply _ _ _ MeasurableSet.of_discrete]
  have hmap (a : α) :
      (q.map (fun b => (a, b))).toMeasure (E ×ˢ F) =
        if a ∈ E then q.toMeasure F else 0 := by
    rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete]
    by_cases ha : a ∈ E <;> simp [show (fun b => (a, b)) ⁻¹' (E ×ˢ F) =
      if a ∈ E then F else ∅ by ext b; simp [ha], ha]
  simp_rw [hmap]
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply p (s := E) MeasurableSet.of_discrete,
    PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ E <;> simp [ha]

/-- State, attempt coins, decoded subset, and arrival vector. -/
abbrev MprSlot (N : ℕ) :=
  (((Fin N → ℕ) × (Fin N → Bool)) × Finset (Fin N)) × (Fin N → ℕ)

def mprSlotQueue {N : ℕ} (z : MprSlot N) : Fin N → ℕ := z.1.1.1

def mprSlotBits {N : ℕ} (z : MprSlot N) : Fin N → Bool := z.1.1.2

def mprSlotTransmit {N : ℕ} (z : MprSlot N) : Finset (Fin N) :=
  mprTransmitSet z.1.1.1 z.1.1.2

def mprSlotReceive {N : ℕ} (z : MprSlot N) : Finset (Fin N) := z.1.2

def mprSlotArrival {N : ℕ} (z : MprSlot N) : Fin N → ℕ := z.2

def mprSlotNext {N : ℕ} (z : MprSlot N) : Fin N → ℕ :=
  queueStep (mprSlotQueue z) (mprSlotReceive z) (mprSlotArrival z)

/-- Joint slot law with the given queue law and independent access and arrival samples. -/
def mprSlotLaw {N : ℕ} (C : MprChannel N) (arrivals π : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : PMF (MprSlot N) :=
  mprTaggedBind
    (mprTaggedBind (mprTaggedBind π (fun _ => mprAttemptsPMF p hp)) fun z =>
      mprReceptionPMF C (mprTransmitSet z.1 z.2))
    (fun _ => arrivals)

@[simp] theorem mprSlotLaw_map_queue {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (mprSlotLaw C arrivals π p hp).map mprSlotQueue = π := by
  change (mprSlotLaw C arrivals π p hp).map (fun z => z.1.1.1) = π
  rw [mprSlotLaw,
    mprTaggedBind_map_fst_comp _ _
      (fun z : ((Fin N → ℕ) × (Fin N → Bool)) × Finset (Fin N) => z.1.1),
    mprTaggedBind_map_fst_comp _ _ Prod.fst, mprTaggedBind_map_fst]

@[simp] theorem mprSlotLaw_map_arrival {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (mprSlotLaw C arrivals π p hp).map mprSlotArrival = arrivals := by
  change (mprSlotLaw C arrivals π p hp).map Prod.snd = arrivals
  rw [mprSlotLaw, mprTaggedBind_map_snd, PMF.bind_const]

/-- The initial queues and the sampled access coins are independent. -/
theorem mprSlotLaw_map_queue_bits {N : ℕ} (C : MprChannel N) (arrivals π : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (mprSlotLaw C arrivals π p hp).map (fun z => (mprSlotQueue z, mprSlotBits z)) =
      mprTaggedBind π (fun _ => mprAttemptsPMF p hp) := by
  change (mprSlotLaw C arrivals π p hp).map (fun z => z.1.1) = _
  rw [mprSlotLaw, mprTaggedBind_map_fst_comp, mprTaggedBind_map_fst]

/-- The initial queues and the fresh arrivals are independent. -/
theorem mprSlotLaw_map_queue_arrival {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (mprSlotLaw C arrivals π p hp).map (fun z => (mprSlotQueue z, mprSlotArrival z)) =
      mprTaggedBind π (fun _ => arrivals) := by
  let before := mprTaggedBind
    (mprTaggedBind π (fun _ => mprAttemptsPMF p hp)) fun z =>
      mprReceptionPMF C (mprTransmitSet z.1 z.2)
  change (mprTaggedBind before (fun _ => arrivals)).map (fun z => (z.1.1.1, z.2)) = _
  have htag := mprTaggedBind_map_change_tag before (fun _ : Fin N → ℕ => arrivals)
    (fun z => z.1.1)
  change (mprTaggedBind before (fun _ => arrivals)).map (fun z => (z.1.1.1, z.2)) =
    mprTaggedBind (before.map fun z => z.1.1) (fun _ => arrivals) at htag
  rw [htag]
  change mprTaggedBind
    ((mprTaggedBind (mprTaggedBind π (fun _ => mprAttemptsPMF p hp)) (fun z =>
      mprReceptionPMF C (mprTransmitSet z.1 z.2))).map (fun z => z.1.1))
    (fun _ => arrivals) = _
  rw [mprTaggedBind_map_fst_comp _ _ Prod.fst, mprTaggedBind_map_fst]

/-- For a given current state, the slot records access, then dependent
reception, then an independent arrival vector. -/
theorem mprSlotLaw_given_queue_project {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (Q : Fin N → ℕ) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (mprSlotLaw C arrivals (PMF.pure Q) p hp).map
      (fun z => (mprSlotBits z, mprSlotReceive z, mprSlotArrival z)) =
    mprTaggedBind (mprAttemptsPMF p hp) (fun B =>
      mprTaggedBind (mprReceptionPMF C (mprTransmitSet Q B)) (fun _ => arrivals)) := by
  simp only [mprSlotLaw, mprTaggedBind, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
    PMF.map_comp, PMF.pure_bind, PMF.pure_map, Function.comp_def] <;> rfl

@[simp] theorem mprSlotLaw_map_next {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (mprSlotLaw C arrivals π p hp).map mprSlotNext =
      π.bind (mprQueueKernel C arrivals p hp) := by
  unfold mprSlotLaw mprTaggedBind mprQueueKernel
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map,
    Function.comp_apply] <;> rfl

/-- Transmissions and receptions have the exact conditional channel law. -/
theorem mprSlotLaw_map_transmit_receive {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    (mprSlotLaw C arrivals π p hp).map (fun z => (mprSlotTransmit z, mprSlotReceive z)) =
      mprTaggedBind ((mprSlotLaw C arrivals π p hp).map mprSlotTransmit) (mprReceptionPMF C) := by
  let Qb := mprTaggedBind π (fun _ => mprAttemptsPMF p hp)
  let f := fun z : (Fin N → ℕ) × (Fin N → Bool) => mprTransmitSet z.1 z.2
  change (mprSlotLaw C arrivals π p hp).map (fun z => (f z.1.1, z.1.2)) =
    mprTaggedBind ((mprSlotLaw C arrivals π p hp).map (fun z => f z.1.1))
      (mprReceptionPMF C)
  rw [mprSlotLaw,
    mprTaggedBind_map_fst_comp _ _
      (fun z : ((Fin N → ℕ) × (Fin N → Bool)) × Finset (Fin N) => (f z.1, z.2)),
    mprTaggedBind_map_fst_comp _ _
      (fun z : ((Fin N → ℕ) × (Fin N → Bool)) × Finset (Fin N) => f z.1),
    mprTaggedBind_map_fst_comp _ _ f]
  exact mprTaggedBind_map_change_tag Qb (mprReceptionPMF C) f

/-- Under the actual slot law, the conditional reception law gives its real atom masses. -/
theorem mprSlotLaw_receive_mass {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (s r : Finset (Fin N)) :
    let μ := (mprSlotLaw C arrivals π p hp).toMeasure
    μ.real {z | mprSlotTransmit z = s ∧ mprSlotReceive z = r} =
      μ.real {z | mprSlotTransmit z = s} * C.q s r := by
  change (mprSlotLaw C arrivals π p hp).toMeasure.real _ = _
  simp only [measureReal_def]
  have hpair : {z | mprSlotTransmit z = s ∧ mprSlotReceive z = r} =
      (fun z => (mprSlotTransmit z, mprSlotReceive z)) ⁻¹' {(s, r)} := by
    ext z
    simp
  have hs : {z | mprSlotTransmit z = s} = mprSlotTransmit ⁻¹' {s} := rfl
  rw [hpair, hs, ← PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete
    (MeasurableSet.singleton (s, r)), ← PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete
    (MeasurableSet.singleton s), mprSlotLaw_map_transmit_receive,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton (s, r)),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton s),
    mprTaggedBind_apply, ENNReal.toReal_mul, mprReceptionPMF_apply,
    ENNReal.toReal_ofReal (C.nonneg s r)]

/-- Only users with nonempty queues can depart in the realized slot. -/
theorem mprSlotLaw_receive_busy {N : ℕ} (C : MprChannel N) (arrivals π : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ z ∂(mprSlotLaw C arrivals π p hp).toMeasure,
      ∀ i ∈ mprSlotReceive z, 0 < mprSlotQueue z i := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
  rintro ⟨⟨⟨Q, B⟩, R⟩, A⟩ hz hbad
  apply hbad
  intro i hi
  have he : R ∈ (mprReceptionPMF C (mprTransmitSet Q B)).support := by
    rw [PMF.mem_support_iff] at hz ⊢
    exact fun hzero => hz (by simp [mprSlotLaw, hzero])
  exact ((mem_mprTransmitSet Q B i).mp (mprReceptionPMF_support C _ _ he hi)).1

/-- Rate balance with the actual stationary probabilities of the transmitting subsets. -/
theorem mpr_invariant_flow_balance_weights {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C arrivals p hp) = π)
    (hArr : ∀ i : Fin N, Integrable (fun a : Fin N → ℕ => (a i : ℝ)) arrivals.toMeasure) :
    let μ := (mprSlotLaw C arrivals π p hp).toMeasure
    ∀ i : Fin N, (∫ a, (a i : ℝ) ∂arrivals.toMeasure) =
      ∑ s : Finset (Fin N), μ.real {z | mprSlotTransmit z = s} * C.vertex s i := by
  let μ := (mprSlotLaw C arrivals π p hp).toMeasure
  change ∀ i : Fin N, (∫ a, (a i : ℝ) ∂arrivals.toMeasure) =
    ∑ s : Finset (Fin N), μ.real {z | mprSlotTransmit z = s} * C.vertex s i
  intro i
  have hArrivalMap : μ.map mprSlotArrival = arrivals.toMeasure := by
    change (mprSlotLaw C arrivals π p hp).toMeasure.map mprSlotArrival = _
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, mprSlotLaw_map_arrival]
  have hNextMap : μ.map mprSlotNext = μ.map mprSlotQueue := by
    change (mprSlotLaw C arrivals π p hp).toMeasure.map mprSlotNext =
      (mprSlotLaw C arrivals π p hp).toMeasure.map mprSlotQueue
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, mprSlotLaw_map_next, hInv,
      PMF.toMeasure_map _ _ Measurable.of_discrete, mprSlotLaw_map_queue]
  have hAi (j : Fin N) :
      Integrable (fun z => (mprSlotArrival z j : ℝ)) μ := by
    have ha : Integrable (fun a : Fin N → ℕ => (a j : ℝ)) (μ.map mprSlotArrival) := by
      rw [hArrivalMap]
      exact hArr j
    exact ha.comp_measurable Measurable.of_discrete
  have hbalance := mpr_stationary_flow_balance μ C mprSlotTransmit mprSlotReceive
    mprSlotQueue mprSlotArrival Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete (mprSlotLaw_receive_mass C arrivals π p hp)
    (mprSlotLaw_receive_busy C arrivals π p hp) hNextMap hAi i
  have heq := integral_map (Measurable.of_discrete : Measurable (@mprSlotArrival N)).aemeasurable
    (Measurable.of_discrete : Measurable (fun a : Fin N → ℕ => (a i : ℝ))).aestronglyMeasurable
      (μ := μ)
  rw [hArrivalMap] at heq
  exact heq.trans hbalance

/-- The rate balance of an invariant law of the actual PMF queue kernel. -/
theorem mpr_invariant_flow_balance {N : ℕ} (C : MprChannel N)
    (arrivals π : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C arrivals p hp) = π)
    (hArr : ∀ i : Fin N, Integrable (fun a : Fin N → ℕ => (a i : ℝ)) arrivals.toMeasure) :
    ∃ w : Finset (Fin N) → ℝ, (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧
      ∀ i, (∫ a, (a i : ℝ) ∂arrivals.toMeasure) = ∑ s, w s * C.vertex s i := by
  let μ := (mprSlotLaw C arrivals π p hp).toMeasure
  exact ⟨fun s => μ.real {z | mprSlotTransmit z = s}, fun _ => ENNReal.toReal_nonneg,
    mpr_transmit_weights_sum μ mprSlotTransmit Measurable.of_discrete,
    mpr_invariant_flow_balance_weights C arrivals π p hp hInv hArr⟩

theorem mprSlotLaw_pure_support_queue {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (Q : Fin N → ℕ) (z : MprSlot N)
    (hz : z ∈ (mprSlotLaw C arrivals (PMF.pure Q) p hp).support) :
    mprSlotQueue z = Q := by
  have hQ : mprSlotQueue z ∈ ((mprSlotLaw C arrivals (PMF.pure Q) p hp).map mprSlotQueue).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
  rw [mprSlotLaw_map_queue, PMF.mem_support_pure_iff] at hQ
  exact hQ

theorem mpr_history_ae_support {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (p : PMF α) : ∀ᵐ x ∂p.toMeasure, x ∈ p.support := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
  exact fun _ hz hn => hn hz

open Lean Elab Command in
run_cmd do
  for declaration in #[``mprSlotLaw_pure_support_queue, ``mpr_history_ae_support, ``mprTaggedBind_apply, ``mprTaggedBind_map_fst, ``mprTaggedBind_map_snd,
      ``mpr_independent_pair_mass, ``mprSlotLaw_map_queue_bits, ``mprSlotLaw_map_queue_arrival,
      ``mprSlotLaw_given_queue_project,
      ``mprSlotLaw_map_queue, ``mprSlotLaw_map_arrival, ``mprSlotLaw_map_next,
      ``mprSlotLaw_map_transmit_receive, ``mprSlotLaw_receive_mass, ``mprSlotLaw_receive_busy,
      ``mpr_invariant_flow_balance_weights, ``mpr_invariant_flow_balance] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
