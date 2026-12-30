import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalSlotLaw
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalReceptionKernel
import Lean.Util.CollectAxioms

/-! Deterministic subset access and its reception law. -/

noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- The access vector at a scheduler vertex. -/
def mprVertexAccess {N : ℕ} (U : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ U then 1 else 0

theorem mprVertexAccess_valid {N : ℕ} (U : Finset (Fin N)) (i : Fin N) :
    mprVertexAccess U i ∈ Set.Icc 0 1 := by
  unfold mprVertexAccess
  split <;> constructor <;> norm_num

/-- The attempt coins at a deterministic vertex are the subset mask. -/
theorem mpr_vertex_attempts_eq_pure {N : ℕ} (U : Finset (Fin N)) :
    mprAttemptsPMF (mprVertexAccess U) (mprVertexAccess_valid U) =
      PMF.pure (fun i => decide (i ∈ U)) := by
  classical
  apply PMF.ext
  intro b
  by_cases hb : b = fun i => decide (i ∈ U)
  · rw [hb]
    have hone (i : Fin N) :
        mprAttemptWeight (mprVertexAccess U i) (decide (i ∈ U)) = 1 := by
      by_cases hi : i ∈ U <;> simp [mprVertexAccess, mprAttemptWeight, hi]
    simp [hone]
  · have hne : ∃ i, b i ≠ decide (i ∈ U) := by
      by_contra! hall
      exact hb (funext hall)
    obtain ⟨i, hi⟩ := hne
    have hz : mprAttemptWeight (mprVertexAccess U i) (b i) = 0 := by
      by_cases hU : i ∈ U <;> cases hbit : b i <;>
        simp [mprVertexAccess, mprAttemptWeight, hU, hbit] at hi ⊢
    have hprod : (∏ i, mprAttemptWeight (mprVertexAccess U i) (b i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    simp [PMF.pure_apply, hb, hprod]

/-- The live transmitting set is contained in the saturated one. -/
theorem mpr_vertex_transmit_subset {N : ℕ} (U : Finset (Fin N)) (Q : Fin N → ℕ) :
    mprTransmitSet Q (fun i => decide (i ∈ U)) ⊆ U := by
  intro i hi
  exact of_decide_eq_true ((mem_mprTransmitSet Q (fun i => decide (i ∈ U)) i).1 hi).2

/-- The actual vertex-slot reception law is the channel on the live set. -/
theorem mpr_vertex_slot_receive {N : ℕ} (C : MprChannel N)
    (A : PMF (Fin N → ℕ)) (U : Finset (Fin N)) (Q : Fin N → ℕ) :
    (mprSlotLaw C A (PMF.pure Q) (mprVertexAccess U) (mprVertexAccess_valid U)).map
      mprSlotReceive = mprReceptionPMF C (mprTransmitSet Q (fun i => decide (i ∈ U))) := by
  let f : (Fin N → Bool) × Finset (Fin N) × (Fin N → ℕ) → Finset (Fin N) := fun z => z.2.1
  change (mprSlotLaw C A (PMF.pure Q) (mprVertexAccess U) (mprVertexAccess_valid U)).map
    (f ∘ fun z => (mprSlotBits z, mprSlotReceive z, mprSlotArrival z)) = _
  rw [← PMF.map_comp, mprSlotLaw_given_queue_project, mpr_vertex_attempts_eq_pure]
  simp only [mprTaggedBind, PMF.pure_bind, PMF.map_comp]
  change (mprTaggedBind (mprReceptionPMF C (mprTransmitSet Q (fun i => decide (i ∈ U))))
    (fun _ => A)).map Prod.fst = _
  rw [mprTaggedBind_map_fst]

/-- Hence each occupied queue in the vertex's saturated set receives at least
its saturated marginal service in the actual slot. -/
theorem mpr_vertex_slot_service_lower {N : ℕ} (C : MprChannel N)
    (hmono : C.InterferenceMonotone) (A : PMF (Fin N → ℕ)) (U : Finset (Fin N))
    (Q : Fin N → ℕ) (i : Fin N) (hi : i ∈ U) (hq : 0 < Q i) :
    let μ := (mprSlotLaw C A (PMF.pure Q) (mprVertexAccess U) (mprVertexAccess_valid U)).toMeasure
    C.vertex U i ≤ μ.real {z | i ∈ mprSlotReceive z} := by
  change C.vertex U i ≤ _
  simp only [measureReal_def]
  rw [show {z : MprSlot N | i ∈ mprSlotReceive z} = mprSlotReceive ⁻¹' {R | i ∈ R} from rfl,
    ← PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete MeasurableSet.of_discrete,
    mpr_vertex_slot_receive]
  change C.vertex U i ≤ (mprReceptionPMF C _).toMeasure.real _
  rw [mpr_reception_mass]
  simp only [C.vertex_eq_marginal]
  exact hmono (mpr_vertex_transmit_subset U Q) i
    ((mem_mprTransmitSet Q _ i).2 ⟨hq, by simp [hi]⟩)

open Lean Elab Command in
run_cmd do
  for n in #[``mprVertexAccess_valid, ``mpr_vertex_attempts_eq_pure,
      ``mpr_vertex_transmit_subset, ``mpr_vertex_slot_receive, ``mpr_vertex_slot_service_lower] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
