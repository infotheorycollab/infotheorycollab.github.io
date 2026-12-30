import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalDynamics
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalMonotoneStep
import Lean.Util.CollectAxioms

/-! Actual empty-start finite-horizon couplings and lower-box probabilities. -/

open Set Finset MeasureTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private def unorderedQueuePairStep {N : ℕ} (C' C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (z : (Fin N → ℕ) × (Fin N → ℕ)) : PMF ((Fin N → ℕ) × (Fin N → ℕ)) :=
  (mprQueueKernel C' arrivals p hp z.1).bind fun x =>
    (mprQueueKernel C arrivals p hp z.2).map (Prod.mk x)

/-- The slot coupling propagates queue order for any ordered initial laws. -/
theorem mpr_network_ordered_bind_of_couplings {N : ℕ} (C' C : MprChannel N)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (P Q : PMF (Fin N → ℕ))
    (h : ∃ ν : PMF ((Fin N → ℕ) × (Fin N → ℕ)),
      ν.map Prod.fst = P ∧ ν.map Prod.snd = Q ∧ ∀ z ∈ ν.support, z.2 ≤ z.1) :
    ∃ μ : PMF ((Fin N → ℕ) × (Fin N → ℕ)),
      μ.map Prod.fst = P.bind (mprQueueKernel C' arrivals p hp) ∧
      μ.map Prod.snd = Q.bind (mprQueueKernel C arrivals p hp) ∧
      ∀ z ∈ μ.support, z.2 ≤ z.1 := by
  classical
  obtain ⟨ν, hfst, hsnd, hν⟩ := h
  let X := Fin N → ℕ
  let H : ∀ z : X × X, z.2 ≤ z.1 → PMF (X × X) := fun z hz =>
    (mpr_network_ordered_step_of_couplings C' C hCoupl arrivals p hp z.1 z.2 hz).choose
  have hH (z : X × X) (hz : z.2 ≤ z.1) :=
    (mpr_network_ordered_step_of_couplings C' C hCoupl arrivals p hp z.1 z.2 hz).choose_spec
  let K : X × X → PMF (X × X) := fun z =>
    if hz : z.2 ≤ z.1 then H z hz else unorderedQueuePairStep C' C arrivals p hp z
  have h₁ (z : X × X) : (K z).map Prod.fst = mprQueueKernel C' arrivals p hp z.1 := by
    unfold K
    split_ifs with hz
    · exact (hH z hz).1
    · simp only [unorderedQueuePairStep, PMF.map_bind, PMF.map_comp]
      change ((mprQueueKernel C' arrivals p hp z.1).bind fun q =>
        (mprQueueKernel C arrivals p hp z.2).map (Function.const X q)) = _
      simp [PMF.map_const, PMF.bind_pure]
  have h₂ (z : X × X) : (K z).map Prod.snd = mprQueueKernel C arrivals p hp z.2 := by
    unfold K
    split_ifs with hz
    · exact (hH z hz).2.1
    · simp only [unorderedQueuePairStep, PMF.map_bind, PMF.map_comp]
      change ((mprQueueKernel C' arrivals p hp z.1).bind fun _ =>
        (mprQueueKernel C arrivals p hp z.2).map id) = _
      simp [PMF.map_id, PMF.bind_const]
  refine ⟨ν.bind K, ?_, ?_, ?_⟩
  · rw [PMF.map_bind, ← hfst, PMF.bind_map]
    exact congrArg (ν.bind) (funext h₁)
  · rw [PMF.map_bind, ← hsnd, PMF.bind_map]
    exact congrArg (ν.bind) (funext h₂)
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    have hxorder := hν x hx
    change z ∈ (if hx : x.2 ≤ x.1 then H x hx else unorderedQueuePairStep C' C arrivals p hp x).support at hzx
    rw [dite_eq_left hxorder] at hzx
    exact (hH x hxorder).2.2 z hzx

theorem mpr_network_ordered_bind {N : ℕ} (C' C : MprChannel N)
    (hStr : StrassenCouplingInput) (hfull : C'.FullStochDom ∨ C.FullStochDom)
    (hdom : C'.StochDom C) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (P Q : PMF (Fin N → ℕ))
    (h : ∃ ν : PMF ((Fin N → ℕ) × (Fin N → ℕ)),
      ν.map Prod.fst = P ∧ ν.map Prod.snd = Q ∧ ∀ z ∈ ν.support, z.2 ≤ z.1) :
    ∃ μ : PMF ((Fin N → ℕ) × (Fin N → ℕ)),
      μ.map Prod.fst = P.bind (mprQueueKernel C' arrivals p hp) ∧
      μ.map Prod.snd = Q.bind (mprQueueKernel C arrivals p hp) ∧
      ∀ z ∈ μ.support, z.2 ≤ z.1 := by
  exact mpr_network_ordered_bind_of_couplings C' C (fun S S' h =>
    hStr.exists_coupling C' C S' S h (stochDomRestricted_of_fullStochDom C' C hfull hdom h)) arrivals p hp P Q h

/-- The two actual empty-start queue laws admit an ordered probability
coupling at every horizon, using shared coins and arrivals in every step. -/
theorem mpr_network_ordered_iterates_of_couplings {N : ℕ} (C' C : MprChannel N)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ∃ μ : PMF ((Fin N → ℕ) × (Fin N → ℕ)),
      μ.map Prod.fst = mprQueueIterate C' arrivals p hp n ∧
      μ.map Prod.snd = mprQueueIterate C arrivals p hp n ∧
      ∀ z ∈ μ.support, z.2 ≤ z.1 := by
  classical
  induction n with
  | zero =>
    refine ⟨PMF.pure (0, 0), ?_, ?_, ?_⟩
    · exact PMF.pure_map Prod.fst (0, 0)
    · exact PMF.pure_map Prod.snd (0, 0)
    · intro z hz
      have he : z = (0, 0) := by simpa using hz
      simp [he]
  | succ n ih => exact mpr_network_ordered_bind_of_couplings C' C hCoupl arrivals p hp _ _ ih

theorem mpr_network_ordered_iterates {N : ℕ} (C' C : MprChannel N)
    (hStr : StrassenCouplingInput) (hfull : C'.FullStochDom ∨ C.FullStochDom)
    (hdom : C'.StochDom C) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ∃ μ : PMF ((Fin N → ℕ) × (Fin N → ℕ)),
      μ.map Prod.fst = mprQueueIterate C' arrivals p hp n ∧
      μ.map Prod.snd = mprQueueIterate C arrivals p hp n ∧
      ∀ z ∈ μ.support, z.2 ≤ z.1 := by
  exact mpr_network_ordered_iterates_of_couplings C' C (fun S S' h =>
    hStr.exists_coupling C' C S' S h (stochDomRestricted_of_fullStochDom C' C hfull hdom h)) arrivals p hp n

/-- The probability of each lower box is larger for the stronger channel,
with both processes started empty. -/
theorem mpr_network_box_dominance_of_couplings {N : ℕ} (C' C : MprChannel N)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (n : ℕ) (b : Fin N → ℕ) :
    (mprQueueIterate C' arrivals p hp n).toMeasure (Set.Iic b) ≤
      (mprQueueIterate C arrivals p hp n).toMeasure (Set.Iic b) := by
  obtain ⟨μ, hfst, hsnd, hμ⟩ := mpr_network_ordered_iterates_of_couplings C' C hCoupl arrivals p hp n
  have hm : MeasurableSet (Set.Iic b) := .of_discrete
  rw [← hfst, ← hsnd, PMF.toMeasure_map_apply _ _ _ measurable_fst hm,
    PMF.toMeasure_map_apply _ _ _ measurable_snd hm]
  exact μ.toMeasure_mono (measurable_fst hm) (fun z hz => (hμ z hz.2).trans hz.1)

theorem mpr_network_box_dominance {N : ℕ} (C' C : MprChannel N)
    (hStr : StrassenCouplingInput) (hfull : C'.FullStochDom ∨ C.FullStochDom)
    (hdom : C'.StochDom C) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (n : ℕ) (b : Fin N → ℕ) :
    (mprQueueIterate C' arrivals p hp n).toMeasure (Set.Iic b) ≤
      (mprQueueIterate C arrivals p hp n).toMeasure (Set.Iic b) := by
  exact mpr_network_box_dominance_of_couplings C' C (fun S S' h =>
    hStr.exists_coupling C' C S' S h (stochDomRestricted_of_fullStochDom C' C hfull hdom h)) arrivals p hp n b

open Lean Elab Command in
run_cmd do
  for n in [``mpr_network_ordered_bind_of_couplings, ``mpr_network_ordered_iterates_of_couplings,
      ``mpr_network_box_dominance_of_couplings, ``mpr_network_ordered_bind,
      ``mpr_network_ordered_iterates, ``mpr_network_box_dominance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
