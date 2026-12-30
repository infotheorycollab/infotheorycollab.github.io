import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalHistoryMartingale
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FluidMartingaleEnergy
import Lean.Util.CollectAxioms

/-! Actual cumulative arrival and reception innovations of a persistent queue path. -/

noncomputable section

open MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- The cumulative centered arrivals on a finite recorded path. -/
def mprArrivalError {N : ℕ} (L : ℕ) (f : (Fin N → ℕ) → ℝ) (mean : ℝ) :
    ℕ → List (MprSlot N) → ℝ :=
  mprHistorySum L (fun _ h => f (mprSlotArrival (h.headD default)) - mean)

/-- The cumulative centered reception indicators on a persistent path. -/
def mprReceptionError {N : ℕ} (C : MprChannel N) (initial : Fin N → ℕ)
    (L : ℕ) (i : Fin N) : ℕ → List (MprSlot N) → ℝ :=
  mprHistorySum L (fun _ h =>
    (if i ∈ mprSlotReceive (h.headD default) then (1 : ℝ) else 0) -
      C.vertex (mprTransmitSet (mprHistoryQueue initial h.tail) (fun _ => true)) i)

private theorem mprHistory_event_predecessor {N : ℕ} (L n : ℕ) (hn : n < L)
    (E : Set (List (MprSlot N))) :
    mprHistoryPrefix L n ⁻¹' E = {h | (h.drop (L - (n + 1))).tail ∈ E} := by
  ext h
  change h.drop (L - n) ∈ E ↔ (h.drop (L - (n + 1))).tail ∈ E
  rw [show L - n = L - (n + 1) + 1 by omega, List.drop_add_one_eq_tail_drop]

theorem mprHistoryLaw_arrival_marginal {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Icc 0 1) (initial : Fin N → ℕ) (n m : ℕ) :
    (mprHistoryLaw C arrivals p hp initial (n + 1 + m)).map
      (fun h => mprSlotArrival ((h.drop m).headD default)) = arrivals := by
  change (mprHistoryLaw C arrivals p hp initial (n + 1 + m)).map
    (Prod.snd ∘ fun h => ((h.drop m).tail, mprSlotArrival ((h.drop m).headD default))) = _
  rw [← PMF.map_comp, mprHistoryLaw_map_past_arrival, mprTaggedBind_map_snd, PMF.bind_const]

/-- The actual cumulative arrivals form a martingale after centering by their
fresh-arrival mean, with linear second-moment growth. -/
theorem mpr_arrivalError_martingale {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Icc 0 1) (initial : Fin N → ℕ) (L : ℕ)
    (f : (Fin N → ℕ) → ℝ) (hf : MemLp f 2 arrivals.toMeasure) :
    let μ := (mprHistoryLaw C arrivals p hp initial L).toMeasure
    let mean := ∫ a, f a ∂arrivals.toMeasure
    let M := mprArrivalError L f mean
    Martingale M (mprHistoryFiltration N L) μ ∧ (∀ n, MemLp (M n) 2 μ) ∧
      ∀ n, (∫ h, M n h ^ 2 ∂μ) ≤ (∫ a, (f a - mean) ^ 2 ∂arrivals.toMeasure) * (n : ℝ) := by
  let μ := (mprHistoryLaw C arrivals p hp initial L).toMeasure
  let mean := ∫ a, f a ∂arrivals.toMeasure
  let M := mprArrivalError L f mean
  let A (n : ℕ) (h : List (MprSlot N)) :=
    mprSlotArrival ((mprHistoryPrefix L (n+1) h).headD default)
  let delta (n : ℕ) (h : List (MprSlot N)) := f (A n h) - mean
  have hpull (n : ℕ) (hn : n < L) : MeasurePreserving (A n) μ arrivals.toMeasure := by
    refine ⟨Measurable.of_discrete, ?_⟩
    have he : n + 1 + (L - (n + 1)) = L := by omega
    simp only [μ]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    congr 1
    simpa only [he, A, mprHistoryPrefix] using
      mprHistoryLaw_arrival_marginal C arrivals p hp initial n (L - (n+1))
  have hdelta (n : ℕ) (hn : n < L) : MemLp (delta n) 2 μ :=
    (hf.sub (memLp_const mean)).comp_measurePreserving (hpull n hn)
  have hcenter (n : ℕ) (hn : n < L) (E : Set (List (MprSlot N))) :
      ∫ h in mprHistoryPrefix L n ⁻¹' E, delta n h ∂μ = 0 := by
    have hInt : Integrable (fun h => f (A n h)) μ :=
      (hf.comp_measurePreserving (hpull n hn)).integrable (by norm_num)
    change ∫ h in mprHistoryPrefix L n ⁻¹' E, (f (A n h) - mean) ∂μ = 0
    rw [integral_sub hInt.integrableOn (integrable_const mean).integrableOn, sub_eq_zero,
      mprHistory_event_predecessor L n hn E]
    have he : n + 1 + (L - (n+1)) = L := by omega
    simpa only [he, μ, A, mprHistoryPrefix, mean] using
      mpr_history_arrival_setIntegral C arrivals p hp initial n (L - (n+1))
        f (hf.integrable (by norm_num)) E
  obtain ⟨hM, hM₂⟩ := mprHistorySum_martingale L μ
    (fun _ h => f (mprSlotArrival (h.headD default)) - mean) hdelta hcenter
  refine ⟨hM, hM₂, mpr_martingale_second_moment_le μ _ M hM hM₂ (fun _ => rfl) _ ?_⟩
  intro n
  by_cases hn : n < L
  · have hstep (h : List (MprSlot N)) : M (n+1) h - M n h = delta n h := by
      simp only [M, mprArrivalError, mprHistorySum, if_pos hn, delta, A]
      ring
    simp only [hstep]
    have hmap := integral_map (hpull n hn).aemeasurable
      (f := fun a => (f a - mean) ^ 2) Measurable.of_discrete.aestronglyMeasurable
    rw [(hpull n hn).map_eq] at hmap
    exact hmap.symm.le
  · have hstep (h : List (MprSlot N)) : M (n+1) h = M n h := by
      simp [M, mprArrivalError, mprHistorySum, hn]
    simp only [hstep, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]
    exact integral_nonneg (fun a => sq_nonneg _)

private theorem mpr_reception_vertex_le_one {N : ℕ} (C : MprChannel N)
    (S : Finset (Fin N)) (i : Fin N) : C.vertex S i ≤ 1 := by
  rw [C.vertex_eq_marginal]
  exact C.marginal_le_one S i

/-- The actual persistent reception innovations form a martingale with
second moments bounded by the number of observed slots. -/
theorem mpr_receptionError_martingale {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Icc 0 1)
    (initial : Fin N → ℕ) (L : ℕ) (i : Fin N) :
    let μ := (mprHistoryLaw C arrivals (fun _ => 1) hp initial L).toMeasure
    let M := mprReceptionError C initial L i
    Martingale M (mprHistoryFiltration N L) μ ∧ (∀ n, MemLp (M n) 2 μ) ∧
      ∀ n, (∫ h, M n h ^ 2 ∂μ) ≤ (n : ℝ) := by
  let μ := (mprHistoryLaw C arrivals (fun _ => 1) hp initial L).toMeasure
  let M := mprReceptionError C initial L i
  let D (h : List (MprSlot N)) := if i ∈ mprSlotReceive (h.headD default) then (1 : ℝ) else 0
  let S (h : List (MprSlot N)) := mprTransmitSet (mprHistoryQueue initial h.tail) (fun _ => true)
  let v (h : List (MprSlot N)) := C.vertex (S h) i
  let d (h : List (MprSlot N)) := D h - v h
  have hv (h : List (MprSlot N)) : ‖v h‖ ≤ 1 := by
    simp only [v]
    rw [Real.norm_of_nonneg (C.vertex_nonneg _ _)]
    exact mpr_reception_vertex_le_one C _ _
  have hD (h : List (MprSlot N)) : ‖D h‖ ≤ 1 := by
    unfold D
    split <;> norm_num
  have hd (h : List (MprSlot N)) : ‖d h‖ ≤ 1 := by
    have h0 := C.vertex_nonneg (S h) i
    have h1 := mpr_reception_vertex_le_one C (S h) i
    change 0 ≤ v h at h0
    change v h ≤ 1 at h1
    simp only [d, Real.norm_eq_abs, abs_le]
    unfold D
    split <;> constructor <;> linarith only [h0, h1]
  have hdelta (n : ℕ) (_ : n < L) :
      MemLp (fun h => d (mprHistoryPrefix L (n+1) h)) 2 μ :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun h => hd _)
  have hcenter (n : ℕ) (hn : n < L) (E : Set (List (MprSlot N))) :
      ∫ h in mprHistoryPrefix L n ⁻¹' E, d (mprHistoryPrefix L (n+1) h) ∂μ = 0 := by
    let g := mprHistoryPrefix (N := N) L (n+1)
    have hDint : Integrable (fun h => D (g h)) μ :=
      (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
        (Filter.Eventually.of_forall fun h => hD _)
    have hvint : Integrable (fun h => v (g h)) μ :=
      (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
        (Filter.Eventually.of_forall fun h => hv _)
    change ∫ h in mprHistoryPrefix L n ⁻¹' E, (D (g h) - v (g h)) ∂μ = 0
    rw [integral_sub hDint.integrableOn hvint.integrableOn, sub_eq_zero,
      mprHistory_event_predecessor L n hn E]
    have he : n + 1 + (L - (n+1)) = L := by omega
    simpa only [he, μ, g, mprHistoryPrefix, D, v, S] using
      mpr_history_receive_setIntegral C arrivals hp initial n (L - (n+1)) i E
  obtain ⟨hM, hM₂⟩ := mprHistorySum_martingale L μ (fun _ => d) hdelta hcenter
  refine ⟨hM, hM₂, ?_⟩
  have hstepAll : ∀ n : ℕ, (∫ h, (M (n + 1) h - M n h) ^ 2 ∂μ) ≤ 1 := by
    intro n
    by_cases hn : n < L
    · have hstep (h : List (MprSlot N)) :
          M (n+1) h - M n h = d (mprHistoryPrefix L (n+1) h) := by
        change mprHistorySum L (fun _ => d) (n+1) h - mprHistorySum L (fun _ => d) n h = _
        simp only [mprHistorySum, if_pos hn]
        ring
      simp only [hstep]
      simpa using integral_mono (hdelta n hn).integrable_sq (integrable_const (1 : ℝ))
        (fun h => by
          have hh := hd (mprHistoryPrefix L (n+1) h)
          rw [Real.norm_eq_abs, abs_le] at hh
          have hl : 0 ≤ 1 + d (mprHistoryPrefix L (n+1) h) := by linarith only [hh.1]
          nlinarith only [mul_nonneg (sub_nonneg.mpr hh.2) hl])
    · have hstep (h : List (MprSlot N)) : M (n+1) h = M n h := by
        simp [M, mprReceptionError, mprHistorySum, hn]
      simp [hstep]
  simpa only [one_mul] using
    mpr_martingale_second_moment_le μ _ M hM hM₂ (fun _ => rfl) 1 hstepAll

open Lean Elab Command in
run_cmd do
  for n in #[``mprHistoryLaw_arrival_marginal, ``mpr_arrivalError_martingale, ``mpr_receptionError_martingale] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
