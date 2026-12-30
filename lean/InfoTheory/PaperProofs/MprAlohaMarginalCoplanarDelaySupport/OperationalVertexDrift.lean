import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalVertexKernel
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.DominantVertexDrift
import Lean.Util.CollectAxioms

/-! The actual one-step quadratic drift under deterministic subset access. -/

noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- The actual square drift with the saturated marginal in its linear term. -/
theorem mpr_vertex_coordinate_drift {N : ℕ} (C : MprChannel N) (hmono : C.InterferenceMonotone)
    (arrivals : PMF (Fin N → ℕ)) (U : Finset (Fin N)) (Q : Fin N → ℕ)
    (i : Fin N) (hi : i ∈ U)
    (hArr : MemLp (fun a : Fin N → ℕ => (a i : ℝ)) 2 arrivals.toMeasure) :
    let μ := (mprQueueKernel C arrivals (mprVertexAccess U) (mprVertexAccess_valid U) Q).toMeasure
    Integrable (fun q : Fin N → ℕ => (q i : ℝ) ^ 2) μ ∧
      (∫ q, (q i : ℝ) ^ 2 ∂μ) - (Q i : ℝ) ^ 2 ≤
        2 * (Q i : ℝ) * ((∫ a, (a i : ℝ) ∂arrivals.toMeasure) - C.vertex U i) +
          (∫ a, (a i : ℝ) ^ 2 ∂arrivals.toMeasure) + 1 := by
  let p := mprVertexAccess U
  let hp := mprVertexAccess_valid U
  let law := mprSlotLaw C arrivals (PMF.pure Q) p hp
  let μ := law.toMeasure
  let A (z : MprSlot N) : ℝ := mprSlotArrival z i
  let d (z : MprSlot N) : ℝ := if i ∈ mprSlotReceive z then 1 else 0
  let q := (Q i : ℝ)
  have hAm : MeasurePreserving (@mprSlotArrival N) μ arrivals.toMeasure := by
    refine ⟨Measurable.of_discrete, ?_⟩
    simp only [μ, law]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, mprSlotLaw_map_arrival]
  have hA₂ : MemLp A 2 μ := hArr.comp_measurePreserving hAm
  have hdm : MemLp d 2 μ := by
    apply MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    exact ae_of_all μ fun z => by unfold d; split <;> norm_num
  have hd0 : ∀ z, 0 ≤ d z := fun z => by unfold d; split <;> norm_num
  have hd1 : ∀ z, d z ≤ 1 := fun z => by unfold d; split <;> norm_num
  have hnext : ∀ᵐ z ∂μ, (mprSlotNext z i : ℝ) = q + A z - d z := by
    filter_upwards [mprSlotLaw_receive_busy C arrivals (PMF.pure Q) p hp,
      mpr_history_ae_support law] with z hbusy hz
    have hQ := congrFun (mprSlotLaw_pure_support_queue C arrivals p hp Q z hz) i
    change ((queueStep (mprSlotQueue z) (mprSlotReceive z) (mprSlotArrival z) i : ℕ) : ℝ) = _
    by_cases hiR : i ∈ mprSlotReceive z
    · have hpos := hbusy i hiR
      rw [queueStep, if_pos hiR, Nat.cast_add, Nat.cast_sub hpos, hQ]
      simp only [A, q, d, hiR, if_true, Nat.cast_one]
      ring
    · simp [queueStep, hiR, hQ, A, q, d]
  have hpush : MeasurePreserving (@mprSlotNext N) μ
      (mprQueueKernel C arrivals p hp Q).toMeasure := by
    refine ⟨Measurable.of_discrete, ?_⟩
    simp only [μ, law]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, mprSlotLaw_map_next, PMF.pure_bind]
  have hlin₂ : MemLp (fun z => q + A z - d z) 2 μ :=
    ((memLp_const q).add hA₂).sub hdm
  have hsqEq : (fun z => (q + A z - d z) ^ 2) =ᵐ[μ]
      (fun z => (mprSlotNext z i : ℝ) ^ 2) := by
    filter_upwards [hnext] with z hz
    rw [hz]
  have hsquare : Integrable (fun z => (mprSlotNext z i : ℝ) ^ 2) μ :=
    hlin₂.integrable_sq.congr hsqEq
  have hInt : Integrable (fun Q' : Fin N → ℕ => (Q' i : ℝ) ^ 2)
      (mprQueueKernel C arrivals p hp Q).toMeasure := by
    rw [← hpush.map_eq]
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).2 hsquare
  have hmean := integral_map hAm.aemeasurable
    (f := fun a : Fin N → ℕ => (a i : ℝ)) Measurable.of_discrete.aestronglyMeasurable
  have hmoment := integral_map hAm.aemeasurable
    (f := fun a : Fin N → ℕ => (a i : ℝ) ^ 2) Measurable.of_discrete.aestronglyMeasurable
  rw [hAm.map_eq] at hmean hmoment
  have hdrift := mpr_coordinate_square_drift μ q (Nat.cast_nonneg _) A d
    Measurable.of_discrete Measurable.of_discrete (fun _ => Nat.cast_nonneg _) hd0 hd1
    (hA₂.integrable (by norm_num)) (hdm.integrable (by norm_num)) hA₂.integrable_sq
  have hchange : (∫ z, (q + A z - d z) ^ 2 - q ^ 2 ∂μ) =
      (∫ Q' : Fin N → ℕ, (Q' i : ℝ) ^ 2 ∂(mprQueueKernel C arrivals p hp Q).toMeasure) - q ^ 2 := by
    rw [integral_sub hlin₂.integrable_sq (integrable_const (q ^ 2))]
    have he := integral_map hpush.aemeasurable
      (f := fun a : Fin N → ℕ => (a i : ℝ) ^ 2) Measurable.of_discrete.aestronglyMeasurable
    rw [hpush.map_eq] at he
    rw [he, integral_congr_ae hsqEq]
    simp
  rw [hchange, ← hmean, ← hmoment] at hdrift
  refine ⟨hInt, hdrift.trans ?_⟩
  by_cases hqi : Q i = 0
  · simp [q, hqi]
  · have he : (∫ z, d z ∂μ) = μ.real {z | i ∈ mprSlotReceive z} := by
      simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, d] using
        (integral_indicator_one (μ := μ)
          (MeasurableSet.of_discrete (s := {z : MprSlot N | i ∈ mprSlotReceive z})))
    have hs : C.vertex U i ≤ μ.real {z | i ∈ mprSlotReceive z} :=
      mpr_vertex_slot_service_lower C hmono arrivals U Q i hi (Nat.pos_of_ne_zero hqi)
    have hd : C.vertex U i ≤ ∫ z, d z ∂μ := hs.trans_eq he.symm
    have hq : 0 ≤ 2 * q := by positivity
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hd _) hq) le_rfl) le_rfl

open Lean Elab Command in
run_cmd do
  let extra := (← Lean.collectAxioms ``mpr_vertex_coordinate_drift).filter
    (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "mpr_vertex_coordinate_drift depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
