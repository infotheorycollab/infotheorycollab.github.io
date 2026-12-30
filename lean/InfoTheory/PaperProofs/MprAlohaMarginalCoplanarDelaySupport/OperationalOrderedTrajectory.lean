import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalMonotoneStep
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Lean.Util.CollectAxioms

/-! A single coupling of the two queue trajectories, ordered at every time. -/

open Finset Set MeasureTheory Preorder ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

abbrev MprOrderedBacklog (N : ℕ) :=
  {q : (Fin N → ℕ) × (Fin N → ℕ) // q.2 ≤ q.1}

def mprOrderedZero (N : ℕ) : MprOrderedBacklog N := ⟨(0, 0), le_rfl⟩

def mprOrderedHistoryStep {N : ℕ} (K : MprOrderedBacklog N → PMF (MprOrderedBacklog N))
    (n : ℕ) : Kernel (Finset.Iic n → MprOrderedBacklog N) (MprOrderedBacklog N) :=
  Kernel.ofFunOfCountable fun h => (K (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure

private instance mprOrderedHistoryStep_markov {N : ℕ}
    (K : MprOrderedBacklog N → PMF (MprOrderedBacklog N)) (n : ℕ) :
    IsMarkovKernel (mprOrderedHistoryStep K n) :=
  ⟨fun h => by
    change IsProbabilityMeasure ((K (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure)
    infer_instance⟩

private theorem mpr_ordered_trajectory_start {N : ℕ}
    (K : MprOrderedBacklog N → PMF (MprOrderedBacklog N)) :
    (Kernel.trajMeasure (X := fun _ => MprOrderedBacklog N)
      (Measure.dirac (mprOrderedZero N)) (mprOrderedHistoryStep K)).map
      (fun q => q 0) = Measure.dirac (mprOrderedZero N) := by
  let E := (MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => MprOrderedBacklog N)).symm
  unfold Kernel.trajMeasure
  rw [Measure.map_dirac' E.measurable]
  change ((Measure.dirac (E (mprOrderedZero N))).bind
    (Kernel.traj (X := fun _ => MprOrderedBacklog N) (mprOrderedHistoryStep K) 0)).map _ = _
  rw [Measure.dirac_bind (Kernel.measurable _)]
  let initial (q : Finset.Iic (0 : ℕ) → MprOrderedBacklog N) := q ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  have hinitial : Measurable initial := measurable_pi_apply _
  have hrestrict := measurable_frestrictLe (X := fun _ : ℕ => MprOrderedBacklog N) 0
  change Measure.map (initial ∘ frestrictLe (π := fun _ : ℕ => MprOrderedBacklog N) 0) _ = _
  rw [← Measure.map_map hinitial hrestrict,
    Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
    Measure.map_dirac' hinitial] <;> rfl

/-- One probability law couples the full queue paths. Its common transition
kernel has exactly the two physical one-step marginals. The ordered state
space gives coordinatewise order simultaneously at every time. -/
theorem mpr_network_ordered_trajectory_of_couplings {N : ℕ} (C' C : MprChannel N)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (K : MprOrderedBacklog N → PMF (MprOrderedBacklog N))
      (μ : Measure (ℕ → MprOrderedBacklog N)),
      IsProbabilityMeasure μ ∧
      (∀ z, (K z).map (fun y => y.val.1) = mprQueueKernel C' arrivals p hp z.val.1) ∧
      (∀ z, (K z).map (fun y => y.val.2) = mprQueueKernel C arrivals p hp z.val.2) ∧
      μ.map (fun q => q 0) = Measure.dirac (mprOrderedZero N) ∧
      (∀ n, (μ.map (frestrictLe n)) ⊗ₘ (mprOrderedHistoryStep K n) =
        μ.map (fun q => (frestrictLe n q, q (n + 1)))) := by
  classical
  let X := (Fin N → ℕ) × (Fin N → ℕ)
  let Z := MprOrderedBacklog N
  let k (z : Z) : PMF X :=
    (mpr_network_ordered_step_of_couplings C' C hCoupl arrivals p hp z.val.1 z.val.2 z.prop).choose
  have hk (z : Z) :=
    (mpr_network_ordered_step_of_couplings C' C hCoupl arrivals p hp z.val.1 z.val.2 z.prop).choose_spec
  let pack (z : X) : Z := if h : z.2 ≤ z.1 then ⟨z, h⟩ else mprOrderedZero N
  let K (z : Z) : PMF Z := (k z).map pack
  have hval (z : Z) : (K z).map Subtype.val = k z := by
    change ((k z).map pack).map Subtype.val = k z
    rw [PMF.map_comp]
    conv_rhs => rw [← PMF.map_id (k z)]
    ext u
    simp only [PMF.map_apply, Function.comp_apply, id_eq]
    apply tsum_congr
    intro v
    by_cases hv : v ∈ (k z).support
    · by_cases huv : u = v <;> simp [pack, (hk z).2.2 v hv, huv]
    · have hv0 : k z v = 0 := by simpa only [PMF.mem_support_iff, ne_eq, not_not] using hv
      simp [hv0]
  let μ := Kernel.trajMeasure (X := fun _ => MprOrderedBacklog N)
    (Measure.dirac (mprOrderedZero N)) (mprOrderedHistoryStep K)
  refine ⟨K, μ, inferInstance, ?_, ?_, mpr_ordered_trajectory_start K, ?_⟩
  · intro z
    simpa only [PMF.map_comp, Function.comp_def] using
      (congrArg (fun ν : PMF X => ν.map Prod.fst) (hval z)).trans (hk z).1
  · intro z
    simpa only [PMF.map_comp, Function.comp_def] using
      (congrArg (fun ν : PMF X => ν.map Prod.snd) (hval z)).trans (hk z).2.1
  · intro n
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => MprOrderedBacklog N) (μ₀ := Measure.dirac (mprOrderedZero N))
      (κ := mprOrderedHistoryStep K) (a := n)

theorem mpr_network_ordered_trajectory {N : ℕ} (C' C : MprChannel N)
    (hStr : StrassenCouplingInput) (hfull : C'.FullStochDom ∨ C.FullStochDom)
    (hdom : C'.StochDom C) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (K : MprOrderedBacklog N → PMF (MprOrderedBacklog N))
      (μ : Measure (ℕ → MprOrderedBacklog N)),
      IsProbabilityMeasure μ ∧
      (∀ z, (K z).map (fun y => y.val.1) = mprQueueKernel C' arrivals p hp z.val.1) ∧
      (∀ z, (K z).map (fun y => y.val.2) = mprQueueKernel C arrivals p hp z.val.2) ∧
      μ.map (fun q => q 0) = Measure.dirac (mprOrderedZero N) ∧
      (∀ n, (μ.map (frestrictLe n)) ⊗ₘ (mprOrderedHistoryStep K n) =
        μ.map (fun q => (frestrictLe n q, q (n + 1)))) := by
  exact mpr_network_ordered_trajectory_of_couplings C' C (fun S S' h =>
    hStr.exists_coupling C' C S' S h (stochDomRestricted_of_fullStochDom C' C hfull hdom h)) arrivals p hp

open Lean Elab Command in
run_cmd do
  for n in [``mpr_network_ordered_trajectory_of_couplings, ``mpr_network_ordered_trajectory] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
