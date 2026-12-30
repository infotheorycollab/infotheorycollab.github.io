import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalKernel
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ReceptionCouplingPMF
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.NetworkMonotonicity
import Lean.Util.CollectAxioms

/-! The common-arrival and common-access Markov coupling for Lemma 1. -/

open Set Finset

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem transmit_set_subset {N : ℕ} {Q Q' : Fin N → ℕ} (hQ : Q ≤ Q')
    (B : Fin N → Bool) : mprTransmitSet Q B ⊆ mprTransmitSet Q' B := by
  intro i hi
  have hi' := (mem_mprTransmitSet Q B i).mp hi
  exact (mem_mprTransmitSet Q' B i).mpr ⟨hi'.1.trans_le (hQ i), hi'.2⟩

private theorem reception_pair_fst {N : ℕ} {C' C : MprChannel N} {S' S : Finset (Fin N)}
    (H : MonotoneOneStepCoupling C' C S' S) :
    (mprReceptionCouplingPMF H).map Prod.fst = mprReceptionPMF C' S' := by
  ext R
  rw [mpr_reception_coupling_fst_mass, mprReceptionPMF_apply]

private theorem reception_pair_snd {N : ℕ} {C' C : MprChannel N} {S' S : Finset (Fin N)}
    (H : MonotoneOneStepCoupling C' C S' S) :
    (mprReceptionCouplingPMF H).map Prod.snd = mprReceptionPMF C S := by
  ext R
  rw [mpr_reception_coupling_snd_mass, mprReceptionPMF_apply]

/-- Shared access and arrival draws and coupled decoded subsets at an ordered
pair of queue states. -/
def mprOrderedQueueStep {N : ℕ} (C' C : MprChannel N)
    (H : ∀ S S' : Finset (Fin N), S ⊆ S' → MonotoneOneStepCoupling C' C S' S)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (Q' Q : Fin N → ℕ) (hQ : Q ≤ Q') : PMF ((Fin N → ℕ) × (Fin N → ℕ)) :=
  (mprAttemptsPMF p hp).bind fun B =>
    (mprReceptionCouplingPMF
      (H (mprTransmitSet Q B) (mprTransmitSet Q' B) (transmit_set_subset hQ B))).bind fun R =>
        arrivals.map fun A => (queueStep Q' R.1 A, queueStep Q R.2 A)

theorem mpr_ordered_step_fst {N : ℕ} (C' C : MprChannel N)
    (H : ∀ S S' : Finset (Fin N), S ⊆ S' → MonotoneOneStepCoupling C' C S' S)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (Q' Q : Fin N → ℕ) (hQ : Q ≤ Q') :
    (mprOrderedQueueStep C' C H arrivals p hp Q' Q hQ).map Prod.fst =
      mprQueueKernel C' arrivals p hp Q' := by
  simp only [mprOrderedQueueStep, mprQueueKernel, PMF.map_bind, PMF.map_comp]
  congr 1
  funext B
  rw [← reception_pair_fst (H _ _ (transmit_set_subset hQ B)), PMF.bind_map]
  rfl

theorem mpr_ordered_step_snd {N : ℕ} (C' C : MprChannel N)
    (H : ∀ S S' : Finset (Fin N), S ⊆ S' → MonotoneOneStepCoupling C' C S' S)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (Q' Q : Fin N → ℕ) (hQ : Q ≤ Q') :
    (mprOrderedQueueStep C' C H arrivals p hp Q' Q hQ).map Prod.snd =
      mprQueueKernel C arrivals p hp Q := by
  simp only [mprOrderedQueueStep, mprQueueKernel, PMF.map_bind, PMF.map_comp]
  congr 1
  funext B
  rw [← reception_pair_snd (H _ _ (transmit_set_subset hQ B)), PMF.bind_map]
  rfl

theorem mpr_ordered_step_support {N : ℕ} (C' C : MprChannel N)
    (H : ∀ S S' : Finset (Fin N), S ⊆ S' → MonotoneOneStepCoupling C' C S' S)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (Q' Q : Fin N → ℕ) (hQ : Q ≤ Q') (z : (Fin N → ℕ) × (Fin N → ℕ))
    (hz : z ∈ (mprOrderedQueueStep C' C H arrivals p hp Q' Q hQ).support) :
    z.2 ≤ z.1 := by
  unfold mprOrderedQueueStep at hz
  obtain ⟨B, _, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨R, hR, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨A, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨hR', _, hC⟩ := mpr_reception_coupling_support
    (H _ _ (transmit_set_subset hQ B)) R hR
  exact queueStep_mono Q Q' A B R.2 R.1 hQ (fun i hi => (mem_mprTransmitSet Q' B i).mp (hR' hi))
    (fun i hi hq hb => hC (Finset.mem_inter.mpr ⟨hi, (mem_mprTransmitSet Q B i).mpr ⟨hq, hb⟩⟩))

/-- At every ordered pair of queue states, the two genuine one-step laws admit
an order-preserving coupling. -/
theorem mpr_network_ordered_step_of_couplings {N : ℕ} (C' C : MprChannel N)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (Q' Q : Fin N → ℕ) (hQ : Q ≤ Q') :
    ∃ μ : PMF ((Fin N → ℕ) × (Fin N → ℕ)),
      μ.map Prod.fst = mprQueueKernel C' arrivals p hp Q' ∧
      μ.map Prod.snd = mprQueueKernel C arrivals p hp Q ∧
      ∀ z ∈ μ.support, z.2 ≤ z.1 := by
  let H := fun S S' h => Classical.choice (hCoupl S S' h)
  exact ⟨mprOrderedQueueStep C' C H arrivals p hp Q' Q hQ,
    mpr_ordered_step_fst C' C H arrivals p hp Q' Q hQ,
    mpr_ordered_step_snd C' C H arrivals p hp Q' Q hQ,
    fun z => mpr_ordered_step_support C' C H arrivals p hp Q' Q hQ z⟩

/-- At every ordered pair of queue states, the two genuine one-step laws admit
an order-preserving coupling. -/
theorem mpr_network_ordered_step {N : ℕ} (C' C : MprChannel N)
    (hStr : StrassenCouplingInput) (hfull : C'.FullStochDom ∨ C.FullStochDom)
    (hdom : C'.StochDom C) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (Q' Q : Fin N → ℕ) (hQ : Q ≤ Q') :
    ∃ μ : PMF ((Fin N → ℕ) × (Fin N → ℕ)),
      μ.map Prod.fst = mprQueueKernel C' arrivals p hp Q' ∧
      μ.map Prod.snd = mprQueueKernel C arrivals p hp Q ∧
      ∀ z ∈ μ.support, z.2 ≤ z.1 := by
  exact mpr_network_ordered_step_of_couplings C' C (fun S S' h =>
    hStr.exists_coupling C' C S' S h (stochDomRestricted_of_fullStochDom C' C hfull hdom h))
    arrivals p hp Q' Q hQ

open Lean Elab Command in
run_cmd do
  for n in [``mpr_ordered_step_fst, ``mpr_ordered_step_snd, ``mpr_ordered_step_support,
      ``mpr_network_ordered_step_of_couplings, ``mpr_network_ordered_step] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
