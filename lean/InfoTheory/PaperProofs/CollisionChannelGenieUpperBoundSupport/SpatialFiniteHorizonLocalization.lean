import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.ReachableTestRegions
import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialAdaptiveState
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Lean.Util.CollectAxioms

/-! Localize an adaptive spatial query policy over a finite horizon. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α Ω : Type*} [MeasurableSpace α]

/-- Union of every query reached by the original policy before the horizon,
over all realizations of the full count model. -/
def spatialFiniteHorizonRegion (μ : Measure α) (count : Set α → Ω → ℕ)
    (policy : List (List GenieReveal) → Set α) (T : ℕ) : Set α :=
  reachableTestUnion (adaptiveCountScanHistory (spatialAdaptivePlan μ count policy))
    (fun _ h => [policy h]) T

/-- Every query reached before the horizon is contained in its localizing
region. -/
theorem spatialFiniteHorizon_query_subset (μ : Measure α) (count : Set α → Ω → ℕ)
    (policy : List (List GenieReveal) → Set α) (T t : ℕ) (ht : t < T) (ω : Ω) :
    policy (adaptiveCountScanHistory (spatialAdaptivePlan μ count policy) t ω) ⊆
      spatialFiniteHorizonRegion μ count policy T := by
  let H := adaptiveCountScanHistory (spatialAdaptivePlan μ count policy)
  exact reachableTestRegions_subset_union H (fun _ h => [policy h])
    ((mem_reachableTestRegions H (fun _ h => [policy h]) T (policy (H t ω))).mpr
      ⟨t, ht, ω, List.mem_singleton.mpr rfl⟩)

/-- Pointwise finite query mass suffices for a measurable finite-mass common
window over any fixed horizon. -/
theorem spatialFiniteHorizonRegion_measurable_finite (μ : Measure α)
    (count : Set α → Ω → ℕ) (policy : List (List GenieReveal) → Set α) (T : ℕ)
    (hm : ∀ h, MeasurableSet (policy h)) (hfin : ∀ h, μ (policy h) ≠ ∞) :
    MeasurableSet (spatialFiniteHorizonRegion μ count policy T) ∧
      μ (spatialFiniteHorizonRegion μ count policy T) ≠ ∞ := by
  let plan := spatialAdaptivePlan μ count policy
  let H := adaptiveCountScanHistory plan
  apply reachableTestUnion_measurable_finite μ H (fun _ h => [policy h]) T
  · intro t _
    exact adaptiveCountScan_reachable_histories_finite plan t
  · intro t _ ω E hE
    obtain rfl := List.mem_singleton.mp hE
    exact ⟨hm _, hfin _⟩

/-- Clipping the policy by its finite-horizon union preserves every
realized history and spatial state through the horizon, and every report
before the horizon. -/
theorem spatialFiniteHorizon_clip_replay (μ : Measure α) (count : Set α → Ω → ℕ)
    (policy : List (List GenieReveal) → Set α) (T : ℕ) (ω : Ω) :
    let D := spatialFiniteHorizonRegion μ count policy T
    let clipped := fun h => policy h ∩ D
    let plan := spatialAdaptivePlan μ count policy
    let clippedPlan := spatialAdaptivePlan μ count clipped
    let history := adaptiveCountScanHistory plan
    let clippedHistory := adaptiveCountScanHistory clippedPlan
    ∀ t ≤ T, clippedHistory t ω = history t ω ∧
      spatialAdaptiveState μ clipped (clippedHistory t ω) =
        spatialAdaptiveState μ policy (history t ω) ∧
      (t < T → (clippedPlan t (clippedHistory t ω)).report ω = (plan t (history t ω)).report ω) := by
  let D := spatialFiniteHorizonRegion μ count policy T
  let clipped := fun h => policy h ∩ D
  let plan := spatialAdaptivePlan μ count policy
  let clippedPlan := spatialAdaptivePlan μ count clipped
  let history := adaptiveCountScanHistory plan
  let clippedHistory := adaptiveCountScanHistory clippedPlan
  have hstep (t : ℕ) (ht : t < T) (hh : clippedHistory t ω = history t ω)
      (hs : spatialAdaptiveState μ clipped (clippedHistory t ω) =
        spatialAdaptiveState μ policy (history t ω)) :
      clipped (clippedHistory t ω) = policy (history t ω) ∧
      (clippedPlan t (clippedHistory t ω)).report ω = (plan t (history t ω)).report ω := by
    have hq : clipped (clippedHistory t ω) = policy (history t ω) := by
      change policy (clippedHistory t ω) ∩ D = policy (history t ω)
      rw [hh]
      exact inter_eq_left.mpr (spatialFiniteHorizon_query_subset μ count policy T t ht ω)
    refine ⟨hq, ?_⟩
    change (spatialSlotCountPlan μ count (clipped (clippedHistory t ω))
      (spatialAdaptiveState μ clipped (clippedHistory t ω))).report ω =
      (spatialSlotCountPlan μ count (policy (history t ω))
        (spatialAdaptiveState μ policy (history t ω))).report ω
    rw [hq, hs]
  change ∀ t ≤ T, clippedHistory t ω = history t ω ∧
    spatialAdaptiveState μ clipped (clippedHistory t ω) =
      spatialAdaptiveState μ policy (history t ω) ∧
    (t < T → (clippedPlan t (clippedHistory t ω)).report ω = (plan t (history t ω)).report ω)
  intro t ht
  induction t with
  | zero => exact ⟨rfl, rfl, fun hlt => (hstep 0 hlt rfl rfl).2⟩
  | succ t ih =>
    have hlt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hh, hs, _⟩ := ih hlt.le
    obtain ⟨hq, hr⟩ := hstep t hlt hh hs
    have hh' : clippedHistory (t + 1) ω = history (t + 1) ω :=
      congrArg₂ List.cons hr hh
    have hs' : spatialAdaptiveState μ clipped (clippedHistory (t + 1) ω) =
        spatialAdaptiveState μ policy (history (t + 1) ω) := by
      change (spatialSlotNext μ (clipped (clippedHistory t ω))
          (spatialAdaptiveState μ clipped (clippedHistory t ω))
          ((clippedPlan t (clippedHistory t ω)).report ω)).getD [] =
        (spatialSlotNext μ (policy (history t ω))
          (spatialAdaptiveState μ policy (history t ω))
          ((plan t (history t ω)).report ω)).getD []
      rw [hq, hs, hr]
    exact ⟨hh', hs', fun hlt' => (hstep (t + 1) hlt' hh' hs').2⟩

/-- Every finite-mass measurable region in an infinite σ-finite space can
be enlarged to a finite measurable window with positive padding. -/
theorem exists_padded_spatial_window (μ : Measure α) [SigmaFinite μ]
    (hinfinite : μ (univ : Set α) = ∞) (D : Set α) (hD : MeasurableSet D) (hfin : μ D ≠ ∞) :
    ∃ C : Set α, MeasurableSet C ∧ μ C ≠ ∞ ∧ D ⊆ C ∧ μ (C \ D) ≠ 0 := by
  have hcompl : μ Dᶜ ≠ 0 := by
    rw [measure_compl hD hfin, hinfinite, ENNReal.top_sub hfin]
    simp
  have hcover : (⋃ n, spanningSets μ n \ D) = Dᶜ := by
    simp only [← iUnion_sdiff, iUnion_spanningSets, ← compl_eq_univ_sdiff]
  have hnonzero : μ (⋃ n, spanningSets μ n \ D) ≠ 0 := by
    rw [hcover]
    exact hcompl
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hnonzero
  refine ⟨D ∪ spanningSets μ n, hD.union (measurableSet_spanningSets μ n), ?_, subset_union_left, ?_⟩
  · exact ne_of_lt ((measure_union_le D (spanningSets μ n)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, measure_spanningSets_lt_top μ n⟩))
  · intro hz
    have hsub : spanningSets μ n \ D ⊆ (D ∪ spanningSets μ n) \ D := by
      intro x hx
      exact ⟨Or.inr hx.1, hx.2⟩
    exact hn.ne' (measure_mono_null hsub hz)

/-- The reachable query union admits a padded finite ambient window whenever
each query has finite mass and the ambient measure is infinite and σ-finite. -/
theorem spatialFiniteHorizon_exists_padded_window (μ : Measure α) [SigmaFinite μ]
    (hinfinite : μ (univ : Set α) = ∞) (count : Set α → Ω → ℕ)
    (policy : List (List GenieReveal) → Set α) (T : ℕ)
    (hm : ∀ h, MeasurableSet (policy h)) (hfin : ∀ h, μ (policy h) ≠ ∞) :
    let D := spatialFiniteHorizonRegion μ count policy T
    MeasurableSet D ∧ μ D ≠ ∞ ∧
      ∃ C : Set α, MeasurableSet C ∧ μ C ≠ ∞ ∧ D ⊆ C ∧ μ (C \ D) ≠ 0 := by
  obtain ⟨hD, hDfin⟩ := spatialFiniteHorizonRegion_measurable_finite μ count policy T hm hfin
  exact ⟨hD, hDfin, exists_padded_spatial_window μ hinfinite _ hD hDfin⟩

open Lean Elab Command in
run_cmd do
  for n in [``spatialFiniteHorizon_query_subset, ``spatialFiniteHorizonRegion_measurable_finite,
      ``spatialFiniteHorizon_clip_replay, ``exists_padded_spatial_window,
      ``spatialFiniteHorizon_exists_padded_window] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
