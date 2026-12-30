import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalKernel
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PointwiseBasicChannels
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.CitedInputs
import Lean.Util.CollectAxioms

/-! Finite marked reception constructions realize the operational channel PMF. -/

open Finset
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- Finite deterministic packet reception driven by genuine probability marks. -/
def mprChannelOfMarks {N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin N) → Finset (Fin N))
    (hsub : ∀ ω S, decode ω S ⊆ S) : MprChannel N :=
  mprOfPointwise (fun ω => (P ω).toReal) (fun _ => ENNReal.toReal_nonneg)
    (by
      calc
        (∑ ω : Ω, (P ω).toReal) = ∑' ω : Ω, (P ω).toReal :=
          (tsum_fintype (fun ω : Ω => (P ω).toReal)).symm
        _ = 1 := by
          rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one])
    decode hsub

theorem mpr_pointwise_reception_pmf {N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = 1)
    (decode : Ω → Finset (Fin N) → Finset (Fin N))
    (hsub : ∀ ω S, decode ω S ⊆ S) (S : Finset (Fin N)) :
    mprReceptionPMF (mprOfPointwise w hw hs decode hsub) S =
      (PMF.ofFintype (fun ω => ENNReal.ofReal (w ω))
        (by rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hw ω), hs, ENNReal.ofReal_one])).map
        (fun ω => decode ω S) := by
  ext R
  rw [mprReceptionPMF_apply, PMF.map_apply, tsum_fintype]
  change ENNReal.ofReal (∑ ω ∈ Finset.univ.filter (fun ω => decode ω S = R), w ω) = _
  rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => hw ω), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hR : decode ω S = R
  · simp [hR, PMF.ofFintype_apply]
  · simp [hR, Ne.symm hR]

theorem mpr_marked_reception_pmf {N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin N) → Finset (Fin N))
    (hsub : ∀ ω S, decode ω S ⊆ S) (S : Finset (Fin N)) :
    mprReceptionPMF (mprChannelOfMarks P decode hsub) S = P.map (fun ω => decode ω S) := by
  unfold mprChannelOfMarks
  rw [mpr_pointwise_reception_pmf]
  congr 1
  ext ω
  exact ENNReal.ofReal_toReal (P.apply_ne_top ω)

/-- A common physical mark gives the exact cross-set coupling directly. -/
theorem mpr_marked_cross_set_coupling {N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (f g : Ω → Finset (Fin N) → Finset (Fin N))
    (hf : ∀ w S, f w S ⊆ S) (hg : ∀ w S, g w S ⊆ S)
    (S T : Finset (Fin N))
    (hm : ∀ w, f w T ∩ S ⊆ g w S) :
    Nonempty (MonotoneOneStepCoupling (mprChannelOfMarks P f hf) (mprChannelOfMarks P g hg) T S) := by
  classical
  let both (u v : Finset (Fin N)) := Finset.univ.filter (fun w => f w T = u ∧ g w S = v)
  refine ⟨⟨fun u v => ∑ w ∈ both u v, (P w).toReal, ?_, ?_, ?_, ?_⟩⟩
  · intro u v
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  · intro u v huv
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨hu,hv⟩ := (Finset.mem_filter.mp hw).2
    exact (huv (hu ▸ hv ▸ hm w)).elim
  · intro u _
    rw [← Finset.sum_biUnion]
    · change (∑ w ∈ S.powerset.biUnion (both u), (P w).toReal) =
        ∑ w ∈ Finset.univ.filter (fun w => f w T = u), (P w).toReal
      congr 1
      ext w
      simp only [both, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, _, hu, _⟩ => hu, fun hu => ⟨g w S, hg w S, hu, rfl⟩⟩
    · intro v _ v' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hv hv'
      exact hne ((Finset.mem_filter.mp hv).2.2.symm.trans (Finset.mem_filter.mp hv').2.2)
  · intro v _
    rw [← Finset.sum_biUnion]
    · change (∑ w ∈ T.powerset.biUnion (fun u => both u v), (P w).toReal) =
        ∑ w ∈ Finset.univ.filter (fun w => g w S = v), (P w).toReal
      congr 1
      ext w
      simp only [both, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, _, _, hv⟩ => hv, fun hv => ⟨f w T, hf w T, rfl, hv⟩⟩
    · intro u _ u' _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hu hu'
      exact hne ((Finset.mem_filter.mp hu).2.1.symm.trans (Finset.mem_filter.mp hu').2.1)

open Lean Elab Command in
run_cmd do
  for n in [``mpr_pointwise_reception_pmf, ``mpr_marked_reception_pmf, ``mpr_marked_cross_set_coupling] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
