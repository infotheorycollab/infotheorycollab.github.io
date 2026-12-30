import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalMonotoneIterates
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OrderedPmfLimit
import Lean.Util.CollectAxioms

/-! Tightness below an invariant law gives proper empty-start convergence. -/

open Set Filter MeasureTheory Finset
open scoped ENNReal BigOperators Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem mpr_network_ordered_invariant_iterates {N : ℕ} (C' C : MprChannel N)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S)) (arrivals π : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C' arrivals p hp) = π) (n : ℕ) :
    ∃ μ : PMF ((Fin N → ℕ) × (Fin N → ℕ)),
      μ.map Prod.fst = π ∧ μ.map Prod.snd = mprQueueIterate C arrivals p hp n ∧
      ∀ z ∈ μ.support, z.2 ≤ z.1 := by
  induction n with
  | zero =>
    let f := fun x : Fin N → ℕ => (x, (0 : Fin N → ℕ))
    refine ⟨π.map f, ?_, ?_, ?_⟩
    · rw [PMF.map_comp]
      exact PMF.map_id π
    · rw [PMF.map_comp]
      exact PMF.map_const π _
    · intro z hz
      obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff f π z).mp hz
      exact fun i => Nat.zero_le (x i)
  | succ n ih =>
    have h := mpr_network_ordered_bind_of_couplings C' C hCoupl arrivals p hp _ _ ih
    rw [hInv] at h
    exact h

private theorem mpr_network_box_of_invariant {N : ℕ} (C' C : MprChannel N)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S)) (arrivals π : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C' arrivals p hp) = π)
    (n : ℕ) (b : Fin N → ℕ) :
    π.toMeasure (Set.Iic b) ≤ (mprQueueIterate C arrivals p hp n).toMeasure (Set.Iic b) := by
  obtain ⟨μ, hfst, hsnd, hord⟩ :=
    mpr_network_ordered_invariant_iterates C' C hCoupl arrivals π p hp hInv n
  have hm : MeasurableSet (Set.Iic b) := .of_discrete
  rw [← hfst, ← hsnd, ← PMF.toMeasure_map _ _ measurable_fst, ← PMF.toMeasure_map _ _ measurable_snd,
    Measure.map_apply measurable_fst hm, Measure.map_apply measurable_snd hm,
    ← μ.toMeasure_apply_inter_support (measurable_fst hm)]
  exact measure_mono fun z hz => (hord z hz.2).trans hz.1

private theorem mpr_network_tight_of_invariant {N : ℕ} (C' C : MprChannel N)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S)) (arrivals π : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C' arrivals p hp) = π) :
    ∀ ε : ℝ, 0 < ε → ∃ B : Finset (Fin N → ℕ), ∀ᶠ n in atTop,
      1 - ε ≤ ∑ x ∈ B, (mprQueueIterate C arrivals p hp n x).toReal := by
  classical
  intro ε hε
  obtain ⟨s, hs⟩ := pmf_eventually_tight_of_pointwise (fun _ => π) π
    (fun _ => tendsto_const_nhds) ε hε
  obtain ⟨_, hs⟩ := hs.exists
  let b : Fin N → ℕ := fun i => s.sup (fun x => x i)
  let B := Fintype.piFinset (fun i => Finset.range (b i + 1))
  have hB : (B : Set (Fin N → ℕ)) = Set.Iic b := by
    ext x
    simp only [B, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range,
      Set.mem_Iic, Pi.le_def, Nat.lt_succ_iff]
  have hsub : (s : Set (Fin N → ℕ)) ⊆ Set.Iic b :=
    fun x hx i => Finset.le_sup (f := fun y => y i) hx
  have hMass (P : PMF (Fin N → ℕ)) (s : Finset (Fin N → ℕ)) :
      (P.toMeasure (s : Set (Fin N → ℕ))).toReal = ∑ x ∈ s, (P x).toReal := by
    rw [PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun x _ => P.apply_ne_top x)]
  refine ⟨B, Eventually.of_forall fun n => hs.trans ?_⟩
  rw [← hMass, ← hMass, hB]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((measure_mono hsub).trans (mpr_network_box_of_invariant C' C hCoupl arrivals π p hp hInv n b))

private theorem mpr_network_stable_of_tightness {N : ℕ} (C : MprChannel N)
    (hSelf : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C C S' S))
    (A : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ B : Finset (Fin N → ℕ), ∀ᶠ n in atTop,
      1 - ε ≤ ∑ x ∈ B, (mprQueueIterate C A p hp n x).toReal) : mprStableAt C A p hp := by
  classical
  let P := mprQueueIterate C A p hp
  have ho (n : ℕ) : ∃ μ : PMF ((Fin N → ℕ) × (Fin N → ℕ)),
      μ.map Prod.fst = P (n+1) ∧ μ.map Prod.snd = P n ∧ ∀ z ∈ μ.support, z.2 ≤ z.1 := by
    induction n with
    | zero =>
      let f := fun x : Fin N → ℕ => (x, (0 : Fin N → ℕ))
      refine ⟨(P 1).map f, ?_, ?_, ?_⟩
      · rw [PMF.map_comp]
        exact PMF.map_id _
      · rw [PMF.map_comp]
        exact PMF.map_const _ _
      · intro z hz
        obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff f _ _).mp hz
        exact fun i => Nat.zero_le (x i)
    | succ n ih =>
      exact mpr_network_ordered_bind_of_couplings C C hSelf A p hp _ _ ih
  apply mpr_pmf_limit_of_antitone_boxes P
  · intro b
    apply antitone_nat_of_succ_le
    intro n
    obtain ⟨μ, hf, hs, hord⟩ := ho n
    have hm : MeasurableSet (Set.Iic b) := .of_discrete
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← hf, ← hs, ← PMF.toMeasure_map _ _ measurable_fst, ← PMF.toMeasure_map _ _ measurable_snd,
      Measure.map_apply measurable_fst hm, Measure.map_apply measurable_snd hm,
      ← μ.toMeasure_apply_inter_support (measurable_fst hm)]
    exact measure_mono fun z hz => (hord z hz.2).trans hz.1
  · exact ht

/-- Ordered comparison with a slower network's invariant law gives actual
empty-start stability when the faster network is internally monotone. -/
theorem mpr_network_stable_of_ordered_invariant {N : ℕ} (C' C : MprChannel N)
    (hCross : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (hSelf : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C C S' S))
    (A π : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C' A p hp) = π) : mprStableAt C A p hp :=
  mpr_network_stable_of_tightness C hSelf A p hp (mpr_network_tight_of_invariant C' C hCross A π p hp hInv)

/-- Internally monotone empty-start dynamics converge when every individual
queue length is eventually tight. -/
theorem mpr_network_stable_of_coordinate_tails {N : ℕ} (C : MprChannel N)
    (hSelf : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C C S' S))
    (A : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (h : ∀ (i : Fin N) (δ : ℝ), 0 < δ → ∃ b : ℕ, ∀ᶠ n in atTop,
      (mprQueueIterate C A p hp n).toMeasure.real {q | b < q i} ≤ δ) : mprStableAt C A p hp :=
  mpr_network_stable_of_tightness C hSelf A p hp (mpr_pmf_finite_tightness_of_coordinate_tails _ h)

/-- An invariant law for an internally monotone network gives proper
empty-start convergence. -/
theorem mpr_network_stable_of_coupled_invariant {N : ℕ} (C : MprChannel N)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C C S' S))
    (A π : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hInv : π.bind (mprQueueKernel C A p hp) = π) : mprStableAt C A p hp :=
  mpr_network_stable_of_ordered_invariant C C hCoupl hCoupl A π p hp hInv

/-- The fixed and union inclusions when the stronger channel is internally
monotone, using invariant comparison at each stable control and rate. -/
theorem mpr_network_regions_of_ordered_invariant {N : ℕ} (C' C : MprChannel N)
    (hCross : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (hSelf : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C C S' S))
    (A : (Fin N → ℝ) → PMF (Fin N → ℕ)) :
    (∀ p, mprFixedRegion C' A p ⊆ mprFixedRegion C A p) ∧
      mprUnionRegion C' A ⊆ mprUnionRegion C A := by
  have hFixed (p : Fin N → ℝ) : mprFixedRegion C' A p ⊆ mprFixedRegion C A p := by
    apply closure_mono
    rintro lam ⟨hRate, hp, hStable⟩
    obtain ⟨π, hπ⟩ := mpr_stableAt_has_invariant C' (A lam) p hp hStable
    exact ⟨hRate, hp, mpr_network_stable_of_ordered_invariant C' C hCross hSelf (A lam) π p hp hπ⟩
  refine ⟨hFixed, ?_⟩
  apply closure_mono
  exact Set.iUnion₂_mono fun p _ => hFixed p

open Lean Elab Command in
run_cmd do
  for n in [``mpr_network_stable_of_ordered_invariant, ``mpr_network_stable_of_coordinate_tails,
      ``mpr_network_stable_of_coupled_invariant,
      ``mpr_network_regions_of_ordered_invariant] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
