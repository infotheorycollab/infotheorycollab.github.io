import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.CitedInputs
import Lean.Util.CollectAxioms

/-! A finite Strassen witness as an actual reception-pair probability law. -/

open Finset
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private def coupledReceptionWeight {N : ℕ} {C' C : MprChannel N} {S' S : Finset (Fin N)}
    (H : MonotoneOneStepCoupling C' C S' S) (z : Finset (Fin N) × Finset (Fin N)) : ℝ :=
  if z.1 ∈ S'.powerset ∧ z.2 ∈ S.powerset then H.joint z.1 z.2 else 0

private theorem coupled_reception_nonneg {N : ℕ} {C' C : MprChannel N} {S' S : Finset (Fin N)}
    (H : MonotoneOneStepCoupling C' C S' S) (z : Finset (Fin N) × Finset (Fin N)) :
    0 ≤ coupledReceptionWeight H z := by
  unfold coupledReceptionWeight
  split
  · exact H.nonneg _ _
  · exact le_rfl

private theorem sum_restrict_receptions {X : Type*} [Fintype X] [DecidableEq X]
    (s : Finset X) (w : X → ℝ) :
    (∑ x, if x ∈ s then w x else 0) = ∑ x ∈ s, w x := by
  rw [← Finset.sum_filter]
  simp

private theorem coupled_reception_row {N : ℕ} {C' C : MprChannel N} {S' S : Finset (Fin N)}
    (H : MonotoneOneStepCoupling C' C S' S) (R' : Finset (Fin N)) :
    (∑ R, coupledReceptionWeight H (R', R)) = C'.q S' R' := by
  by_cases hR' : R' ∈ S'.powerset
  · simp only [coupledReceptionWeight, hR', true_and, sum_restrict_receptions]
    exact H.fst_marginal R' hR'
  · simp only [coupledReceptionWeight, hR', false_and, ite_false, Finset.sum_const_zero]
    exact (C'.support S' R' (Finset.mem_powerset.not.mp hR')).symm

private theorem coupled_reception_col {N : ℕ} {C' C : MprChannel N} {S' S : Finset (Fin N)}
    (H : MonotoneOneStepCoupling C' C S' S) (R : Finset (Fin N)) :
    (∑ R', coupledReceptionWeight H (R', R)) = C.q S R := by
  by_cases hR : R ∈ S.powerset
  · simp only [coupledReceptionWeight, hR, and_true, sum_restrict_receptions]
    exact H.snd_marginal R hR
  · simp only [coupledReceptionWeight, hR, and_false, ite_false, Finset.sum_const_zero]
    exact (C.support S R (Finset.mem_powerset.not.mp hR)).symm

/-- The joint law uses only pairs in the two reception powersets. -/
def mprReceptionCouplingPMF {N : ℕ} {C' C : MprChannel N} {S' S : Finset (Fin N)}
    (H : MonotoneOneStepCoupling C' C S' S) : PMF (Finset (Fin N) × Finset (Fin N)) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (coupledReceptionWeight H z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => coupled_reception_nonneg H z),
      Fintype.sum_prod_type]
    simp_rw [coupled_reception_row H]
    have hq : (∑ R', C'.q S' R') = ∑ R' ∈ S'.powerset, C'.q S' R' := by
      rw [← sum_restrict_receptions S'.powerset (C'.q S')]
      apply Finset.sum_congr rfl
      intro R' _
      by_cases hR' : R' ∈ S'.powerset
      · simp [hR']
      · simp [hR', C'.support S' R' (Finset.mem_powerset.not.mp hR')]
    rw [hq, C'.sum_one, ENNReal.ofReal_one])

theorem mpr_reception_coupling_fst_mass {N : ℕ} {C' C : MprChannel N} {S' S : Finset (Fin N)}
    (H : MonotoneOneStepCoupling C' C S' S) (R' : Finset (Fin N)) :
    ((mprReceptionCouplingPMF H).map Prod.fst) R' = ENNReal.ofReal (C'.q S' R') := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single R']
  · simp only [mprReceptionCouplingPMF, PMF.ofFintype_apply, ite_true]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun R _ => coupled_reception_nonneg H (R', R)),
      coupled_reception_row H]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem mpr_reception_coupling_snd_mass {N : ℕ} {C' C : MprChannel N} {S' S : Finset (Fin N)}
    (H : MonotoneOneStepCoupling C' C S' S) (R : Finset (Fin N)) :
    ((mprReceptionCouplingPMF H).map Prod.snd) R = ENNReal.ofReal (C.q S R) := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single R]
  · simp only [mprReceptionCouplingPMF, PMF.ofFintype_apply, ite_true]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun R' _ => coupled_reception_nonneg H (R', R)),
      coupled_reception_col H]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Positive-mass reception pairs have the two physical supports and
the restricted subset relation. -/
theorem mpr_reception_coupling_support {N : ℕ} {C' C : MprChannel N} {S' S : Finset (Fin N)}
    (H : MonotoneOneStepCoupling C' C S' S) (z : Finset (Fin N) × Finset (Fin N))
    (hz : z ∈ (mprReceptionCouplingPMF H).support) :
    z.1 ⊆ S' ∧ z.2 ⊆ S ∧ z.1 ∩ S ⊆ z.2 := by
  have hne := (PMF.mem_support_iff _ _).mp hz
  change ENNReal.ofReal (coupledReceptionWeight H z) ≠ 0 at hne
  unfold coupledReceptionWeight at hne
  split_ifs at hne with hmem
  · exact ⟨Finset.mem_powerset.mp hmem.1, Finset.mem_powerset.mp hmem.2,
      not_not.mp fun hm => hne (by simp [H.mono_support z.1 z.2 hm])⟩
  · simp at hne

open Lean Elab Command in
run_cmd do
  for n in [``mpr_reception_coupling_fst_mass, ``mpr_reception_coupling_snd_mass,
      ``mpr_reception_coupling_support] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
