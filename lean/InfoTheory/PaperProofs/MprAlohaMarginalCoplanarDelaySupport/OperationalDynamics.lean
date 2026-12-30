import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalKernel
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaStationaryContinuity
import Lean.Util.CollectAxioms

/-! Empty-start operational stability of the finite-user MPR queue. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Queue distribution after `n` slots, started empty. -/
def mprQueueIterate {N : ℕ} (C : MprChannel N) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ℕ → PMF (Fin N → ℕ)
  | 0 => PMF.pure 0
  | n + 1 => (mprQueueIterate C arrivals p hp n).bind (mprQueueKernel C arrivals p hp)

/-- Convergence from the empty state to a proper queue law, expressed on discrete atoms. -/
def mprStableAt {N : ℕ} (C : MprChannel N) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) : Prop :=
  ∃ π : PMF (Fin N → ℕ), ∀ q,
    Tendsto (fun n => (mprQueueIterate C arrivals p hp n q).toReal) atTop (𝓝 (π q).toReal)

/-- Every empty-start limit of the operational kernel is invariant. -/
theorem mpr_stableAt_has_invariant {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (h : mprStableAt C arrivals p hp) :
    ∃ π : PMF (Fin N → ℕ), π.bind (mprQueueKernel C arrivals p hp) = π := by
  obtain ⟨π, hπ⟩ := h
  let qlaws := mprQueueIterate C arrivals p hp
  let K := mprQueueKernel C arrivals p hp
  refine ⟨π, ?_⟩
  ext q
  have hb := SlottedAlohaThreeUserStability.aloha_pmf_bind_tendsto_pointwise
    qlaws π (fun _ => K) K hπ (fun _ _ => tendsto_const_nhds) q
  have hs : Tendsto (fun n => ((qlaws n).bind K q).toReal) atTop (𝓝 (π q).toReal) :=
    (hπ q).comp (tendsto_add_atTop_nat 1)
  exact (ENNReal.toReal_eq_toReal_iff' ((π.bind K).apply_ne_top q) (π.apply_ne_top q)).mp
    (tendsto_nhds_unique hb hs)

/-- Nonnegative arrival rates that are stable under a fixed access vector. -/
def mprStableRates {N : ℕ} (C : MprChannel N)
    (arrivalFamily : (Fin N → ℝ) → PMF (Fin N → ℕ)) (p : Fin N → ℝ) :
    Set (Fin N → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧
    ∃ hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1, mprStableAt C (arrivalFamily lam) p hp}

/-- Fixed-control region in the published closure convention. -/
def mprFixedRegion {N : ℕ} (C : MprChannel N)
    (arrivalFamily : (Fin N → ℝ) → PMF (Fin N → ℕ)) (p : Fin N → ℝ) :
    Set (Fin N → ℝ) :=
  closure (mprStableRates C arrivalFamily p)

/-- Union region in the published closure convention. -/
def mprUnionRegion {N : ℕ} (C : MprChannel N)
    (arrivalFamily : (Fin N → ℝ) → PMF (Fin N → ℕ)) : Set (Fin N → ℝ) :=
  closure (⋃ p ∈ {p : Fin N → ℝ | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1},
    mprFixedRegion C arrivalFamily p)

theorem mpr_stableRates_subset_fixed {N : ℕ} (C : MprChannel N)
    (arrivalFamily : (Fin N → ℝ) → PMF (Fin N → ℕ)) (p : Fin N → ℝ) :
    mprStableRates C arrivalFamily p ⊆ mprFixedRegion C arrivalFamily p :=
  subset_closure

theorem mpr_fixedRegion_subset_union {N : ℕ} (C : MprChannel N)
    (arrivalFamily : (Fin N → ℝ) → PMF (Fin N → ℕ)) (p : Fin N → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    mprFixedRegion C arrivalFamily p ⊆ mprUnionRegion C arrivalFamily :=
  (Set.subset_biUnion_of_mem (u := fun q => mprFixedRegion C arrivalFamily q) hp).trans
    subset_closure

/-- Taking the closure at each control does not change the final closed union. -/
theorem mpr_unionRegion_eq_stableRates {N : ℕ} (C : MprChannel N)
    (arrivalFamily : (Fin N → ℝ) → PMF (Fin N → ℕ)) :
    mprUnionRegion C arrivalFamily =
      closure (⋃ p : Fin N → ℝ, mprStableRates C arrivalFamily p) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    refine Set.iUnion₂_subset fun p hp => ?_
    exact closure_mono (Set.subset_iUnion (fun q => mprStableRates C arrivalFamily q) p)
  · apply closure_minimal _ isClosed_closure
    refine Set.iUnion_subset fun p lam hlam => ?_
    have hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨_, hp, _⟩ := hlam
      exact hp
    exact mpr_fixedRegion_subset_union C arrivalFamily p hp
      (mpr_stableRates_subset_fixed C arrivalFamily p hlam)

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_stableAt_has_invariant, ``mpr_stableRates_subset_fixed,
      ``mpr_fixedRegion_subset_union, ``mpr_unionRegion_eq_stableRates] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
