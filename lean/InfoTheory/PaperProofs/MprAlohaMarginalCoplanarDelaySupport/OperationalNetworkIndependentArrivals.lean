import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalNetworkStability
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalIndependentCoins
import Lean.Util.CollectAxioms

/-! The closed-class holding condition under the independent arrival model of operational MPR. -/

open MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- A batch is supported precisely when every coordinate arrival is supported. -/
theorem mpr_product_arrivals_mem_support {N : ℕ} (A : Fin N → PMF ℕ) (a : Fin N → ℕ) :
    a ∈ (mprProductArrivals A).support ↔ ∀ i, a i ∈ (A i).support := by
  have hm : mprProductArrivals A a = ∏ i, A i (a i) := by
    rw [← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      mprProductArrivals, Measure.toPMF_toMeasure, Measure.pi_singleton]
    simp [PMF.toMeasure_apply_singleton]
  simp only [PMF.mem_support_iff, hm, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]

/-- Choose zero arrivals wherever possible. Other coordinates cannot
decrease, so they require no condition on the selected positive atom. -/
theorem mpr_product_arrivals_holding_witness {N : ℕ} (A : Fin N → PMF ℕ) :
    ∃ d : Finset (Fin N), ∃ a₀ ∈ (mprProductArrivals A).support,
      (∀ a ∈ (mprProductArrivals A).support, ∀ i ∈ d, 1 ≤ a i) ∧ ∀ i ∉ d, a₀ i = 0 := by
  classical
  let d := Finset.univ.filter (fun i => 0 ∉ (A i).support)
  choose w hw using fun i => (A i).support_nonempty
  let a₀ : Fin N → ℕ := fun i => if i ∈ d then w i else 0
  refine ⟨d, a₀, (mpr_product_arrivals_mem_support A a₀).mpr ?_, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ d
    · simpa [a₀, h] using hw i
    · have hzero : 0 ∈ (A i).support := by simpa [d] using h
      simp [a₀, h, hzero]
  · intro a ha i hi
    have hm := (mpr_product_arrivals_mem_support A a).mp ha i
    have hzero : 0 ∉ (A i).support := by simpa [d] using hi
    exact Nat.one_le_iff_ne_zero.mpr (fun h => hzero (h ▸ hm))
  · intro i hi
    simp [a₀, hi]

/-- Operational fixed-access and union stability transfer for the same independent
per-user arrival laws in both channels. The class-limit input is the cited
countable Markov chain limit theorem. -/
theorem mpr_network_independent_arrival_regions {N : ℕ} (C' C : MprChannel N)
    (hClass : MprCountableClassLimitInput)
    (hStr : StrassenCouplingInput) (hfull : C'.FullStochDom ∨ C.FullStochDom)
    (hdom : C'.StochDom C)
    (A : (Fin N → ℝ) → Fin N → PMF ℕ) :
    (∀ p, mprFixedRegion C' (fun l => mprProductArrivals (A l)) p ⊆
      mprFixedRegion C (fun l => mprProductArrivals (A l)) p) ∧
      mprUnionRegion C' (fun l => mprProductArrivals (A l)) ⊆
        mprUnionRegion C (fun l => mprProductArrivals (A l)) := by
  exact mpr_network_region_inclusion C' C hClass hStr hfull hdom _ (fun l _ _ _ _ =>
    mpr_product_arrivals_holding_witness (A l))

open Lean Elab Command in
run_cmd do
  for n in [``mpr_product_arrivals_mem_support, ``mpr_product_arrivals_holding_witness,
      ``mpr_network_independent_arrival_regions] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
