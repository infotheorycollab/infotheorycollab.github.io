import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalMonotoneIterates
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalClosedClassHolding
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.TightPmfLimit
import Lean.Util.CollectAxioms

/-! Tightness transfer and the countable-chain limit input of Lemma 1. -/

open Set Finset Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Distribution of the countable-state Markov chain after `n` steps. -/
noncomputable def mprChainIterate {X : Type*} (K : X → PMF X) (μ : PMF X) : ℕ → PMF X
  | 0 => μ
  | n + 1 => (mprChainIterate K μ n).bind K

/-- Countable-state pointwise convergence with a holding state in each
closed communicating class. For the positive recurrent classes this is
Müller–Skerman–Verstraaten, EJC 32(4) (2025), Lemma 3.8. Transient and
null recurrent coordinates have limit zero by the countable-chain
classification and first-hitting decomposition. -/
def MprCountableClassLimitInput : Prop :=
  ∀ {X : Type} [Countable X] (K : X → PMF X) (μ : PMF X),
    (∀ C : Set X, C.Nonempty →
      (∀ x ∈ C, ∀ y ∈ (K x).support, y ∈ C) →
      (∀ x ∈ C, ∀ y ∈ C, MprQueueReachable K x y) →
      ∃ x ∈ C, x ∈ (K x).support) →
    ∃ g : X → ℝ, ∀ x, Tendsto (fun n => (mprChainIterate K μ n x).toReal) atTop (𝓝 (g x))

private theorem mpr_chain_iterate_empty {N : ℕ} (C : MprChannel N)
    (A : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    mprChainIterate (mprQueueKernel C A p hp) (PMF.pure 0) n = mprQueueIterate C A p hp n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mprChainIterate, mprQueueIterate, ih]

private theorem pmf_real_finset_mass {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : PMF X) (s : Finset X) :
    (P.toMeasure (s : Set X)).toReal = ∑ x ∈ s, (P x).toReal := by
  rw [PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun x _ => P.apply_ne_top x)]

/-- Tightness on finite queue sets transfers from the weaker channel to
the stronger channel by the probability of a common lower box. -/
theorem mpr_network_eventually_tight_of_couplings {N : ℕ} (C' C : MprChannel N)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (A : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hstable : mprStableAt C' A p hp) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset (Fin N → ℕ), ∀ᶠ n in atTop,
      1 - ε ≤ ∑ x ∈ s, (mprQueueIterate C A p hp n x).toReal := by
  classical
  obtain ⟨π, hπ⟩ := hstable
  obtain ⟨s, hs⟩ := pmf_eventually_tight_of_pointwise (mprQueueIterate C' A p hp) π hπ ε hε
  let b : Fin N → ℕ := fun i => s.sup (fun x => x i)
  let B := Fintype.piFinset (fun i => Finset.range (b i + 1))
  have hB : (B : Set (Fin N → ℕ)) = Set.Iic b := by
    ext x
    simp only [B, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range,
      Set.mem_Iic, Pi.le_def, Nat.lt_succ_iff]
  have hsub : (s : Set (Fin N → ℕ)) ⊆ Set.Iic b := by
    intro x hx i
    exact Finset.le_sup (f := fun y => y i) hx
  refine ⟨B, hs.mono fun n hn => hn.trans ?_⟩
  rw [← pmf_real_finset_mass, ← pmf_real_finset_mass, hB]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact (measure_mono hsub).trans (mpr_network_box_dominance_of_couplings C' C hCoupl A p hp n b)

/-- Lemma 1 at a fixed control. The order coupling supplies tightness, and
minimum states supply the holding condition of the cited countable-chain
limit theorem. -/
theorem mpr_network_stableAt_of_couplings {N : ℕ} (C' C : MprChannel N)
    (hClass : MprCountableClassLimitInput)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (A : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (d : Finset (Fin N))
    (hmono : ∀ a ∈ A.support, ∀ i ∈ d, 1 ≤ a i)
    (a₀ : Fin N → ℕ) (ha₀ : a₀ ∈ A.support) (hz : ∀ i ∉ d, a₀ i = 0)
    (hstable : mprStableAt C' A p hp) : mprStableAt C A p hp := by
  obtain ⟨g, hg⟩ := hClass (mprQueueKernel C A p hp) (PMF.pure 0)
    (fun C₀ hne hc hcomm =>
      mpr_queue_closed_class_holding C A p hp C₀ d hne hc hcomm hmono a₀ ha₀ hz)
  have hlim (q : Fin N → ℕ) :
      Tendsto (fun n => (mprQueueIterate C A p hp n q).toReal) atTop (𝓝 (g q)) := by
    simpa only [mpr_chain_iterate_empty] using hg q
  obtain ⟨π, hπ⟩ := pmf_limit_of_finite_tightness (mprQueueIterate C A p hp) g hlim
    (fun ε hε => mpr_network_eventually_tight_of_couplings C' C hCoupl A p hp hstable ε hε)
  exact ⟨π, fun q => by rw [hπ q]; exact hlim q⟩

/-- Fixed-control and closed-union stability inclusion for a common arrival
family with the holding-step support property at each tested rate. -/
theorem mpr_network_region_inclusion_of_couplings {N : ℕ} (C' C : MprChannel N)
    (hClass : MprCountableClassLimitInput)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (A : (Fin N → ℝ) → PMF (Fin N → ℕ))
    (hHolding : ∀ lam p (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1),
      (∀ i, 0 ≤ lam i) → mprStableAt C' (A lam) p hp →
      ∃ d : Finset (Fin N), ∃ a₀ ∈ (A lam).support,
        (∀ a ∈ (A lam).support, ∀ i ∈ d, 1 ≤ a i) ∧ ∀ i ∉ d, a₀ i = 0) :
    (∀ p, mprFixedRegion C' A p ⊆ mprFixedRegion C A p) ∧
      mprUnionRegion C' A ⊆ mprUnionRegion C A := by
  have hf (p : Fin N → ℝ) : mprFixedRegion C' A p ⊆ mprFixedRegion C A p := by
    apply closure_mono
    intro lam h
    obtain ⟨hn, hp, hstable⟩ := h
    obtain ⟨d, a₀, ha₀, hmono, hz⟩ := hHolding lam p hp hn hstable
    exact ⟨hn, hp, mpr_network_stableAt_of_couplings C' C hClass hCoupl (A lam) p hp d hmono a₀ ha₀ hz hstable⟩
  refine ⟨hf, closure_mono ?_⟩
  exact Set.iUnion₂_mono fun p _ => hf p

theorem mpr_network_region_inclusion {N : ℕ} (C' C : MprChannel N)
    (hClass : MprCountableClassLimitInput)
    (hStr : StrassenCouplingInput) (hfull : C'.FullStochDom ∨ C.FullStochDom)
    (hdom : C'.StochDom C)
    (A : (Fin N → ℝ) → PMF (Fin N → ℕ))
    (hHolding : ∀ lam p (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1),
      (∀ i, 0 ≤ lam i) → mprStableAt C' (A lam) p hp →
      ∃ d : Finset (Fin N), ∃ a₀ ∈ (A lam).support,
        (∀ a ∈ (A lam).support, ∀ i ∈ d, 1 ≤ a i) ∧ ∀ i ∉ d, a₀ i = 0) :
    (∀ p, mprFixedRegion C' A p ⊆ mprFixedRegion C A p) ∧
      mprUnionRegion C' A ⊆ mprUnionRegion C A := by
  exact mpr_network_region_inclusion_of_couplings C' C hClass
    (fun S S' h => hStr.exists_coupling C' C S' S h
      (stochDomRestricted_of_fullStochDom C' C hfull hdom h)) A hHolding

/-- Under positive all-zero-batch probability, the operational closure
inclusion depends directly on the supplied exact cross-set couplings. -/
theorem mpr_network_regions_of_couplings_of_no_arrival {N : ℕ} (C' C : MprChannel N)
    (hClass : MprCountableClassLimitInput)
    (hCoupl : ∀ S S' : Finset (Fin N), S ⊆ S' → Nonempty (MonotoneOneStepCoupling C' C S' S))
    (A : (Fin N → ℝ) → PMF (Fin N → ℕ))
    (hZero : ∀ lam p (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1), (∀ i, 0 ≤ lam i) →
      mprStableAt C' (A lam) p hp → (0 : Fin N → ℕ) ∈ (A lam).support) :
    (∀ p, mprFixedRegion C' A p ⊆ mprFixedRegion C A p) ∧
      mprUnionRegion C' A ⊆ mprUnionRegion C A := by
  apply mpr_network_region_inclusion_of_couplings C' C hClass hCoupl A
  intro lam p hp hn hs
  exact ⟨∅, 0, hZero lam p hp hn hs, (fun _ _ _ h => False.elim (by simpa using h)), (fun _ _ => rfl)⟩

open Lean Elab Command in
run_cmd do
  for n in [``mpr_network_eventually_tight_of_couplings, ``mpr_network_stableAt_of_couplings,
      ``mpr_network_region_inclusion_of_couplings, ``mpr_network_region_inclusion,
      ``mpr_network_regions_of_couplings_of_no_arrival] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
