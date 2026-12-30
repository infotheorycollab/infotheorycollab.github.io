import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoMarginalLaw
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInvariantUniqueness
import Lean.Util.CollectAxioms

/-! Uniqueness of the invariant Geo/Geo/1 law. -/

open unitInterval
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- Positive service and no-arrival probabilities make the empty queue chargeable
in every invariant law. -/
theorem mpr_geo_invariant_charges_zero (lam srv : I)
    (hl : (lam : ℝ) < 1) (hs : 0 < (srv : ℝ)) (π : PMF ℕ)
    (hπ : π.bind (mprGeoGeoKernel lam srv) = π) : 0 ∈ π.support := by
  have hS : true ∈ (mprBernoulli srv).support := by
    simpa [PMF.mem_support_iff, mpr_bernoulli_apply] using (ENNReal.ofReal_pos.mpr hs).ne'
  have hL : false ∈ (mprBernoulli lam).support := by
    simpa [PMF.mem_support_iff, mpr_bernoulli_apply] using (ENNReal.ofReal_pos.mpr (sub_pos.mpr hl)).ne'
  have hstep (k : ℕ) (hk : k + 1 ∈ π.support) : k ∈ π.support := by
    rw [← hπ]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨k+1, hk, ?_⟩
    rw [mprGeoGeoKernel]
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨true, hS, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨false, hL, by simp [mprGeoGeoUpdate]⟩
  obtain ⟨k, hk⟩ := π.support_nonempty
  induction k with
  | zero => exact hk
  | succ k ih => exact ih (hstep k hk)

theorem mpr_geo_invariant_unique (lam srv : I)
    (hl : (lam : ℝ) < 1) (hs : 0 < (srv : ℝ)) (μ ν : PMF ℕ)
    (hμ : μ.bind (mprGeoGeoKernel lam srv) = μ)
    (hν : ν.bind (mprGeoGeoKernel lam srv) = ν) : μ = ν :=
  SlottedAlohaThreeUserStability.aloha_invariant_unique_of_common_state
    (mprGeoGeoKernel lam srv) 0 (mpr_geo_invariant_charges_zero lam srv hl hs) μ ν hμ hν

theorem mpr_geo_invariant_eq (lam srv : I) (h : (lam : ℝ) < srv)
    (π : PMF ℕ) (hπ : π.bind (mprGeoGeoKernel lam srv) = π) :
    π = mprGeoGeoStationary lam srv h := by
  apply mpr_geo_invariant_unique lam srv (h.trans_le srv.2.2) (lam.2.1.trans_lt h)
    π _ hπ (mpr_geo_stationary_invariant lam srv h)

open Lean Elab Command in
run_cmd do
  for n in [``mpr_geo_invariant_charges_zero, ``mpr_geo_invariant_unique, ``mpr_geo_invariant_eq] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
