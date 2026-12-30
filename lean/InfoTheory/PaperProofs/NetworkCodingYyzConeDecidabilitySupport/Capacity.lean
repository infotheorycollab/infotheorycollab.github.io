import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScalingForward
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Asymptotic
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.DagSystem
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Unbounded
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Dag
variable {V K : ℕ} {N : MultiSourceDAG V K}

/-- CITED: Yan–Yeung–Zhang, as stated in Chan–Grant (arXiv:1201.1062,
Thm 2.1, Eq. 21), restricted to symmetric rates and unit edges.
Padding finite edge alphabets to their maximum preserves fitness under the
common unit bound, as the maximum of finitely many convergent sequences
converges. The empty edge set uses a singleton. Joint error tends to zero
iff every demand error does, by the finite union bound. -/
def YYZ (N : MultiSourceDAG V K) :=
  ∀ r, Scaling.Fit N r ↔ r ∈ (system N).sequenceRates

lemma nonlocal_system (hd : Cert.Nonlocal N) : ∃ i, (system N).nonlocal i := by
  obtain ⟨v,i,hv,hi⟩ := hd
  exact ⟨s N i,(nonlocal_iff N i).mpr ⟨v,hv,hi⟩⟩

open NetworkCodingCapacityWellPosed

theorem operational_maximum (hd : Cert.Nonlocal N) (hy : YYZ N) :
    ∃ p ∈ (system N).feasible (system N).yyz, p.2 = dagAsympCapacity N ∧
      ∀ q ∈ (system N).feasible (system N).yyz, q.2 ≤ p.2 := by
  obtain ⟨p,hp,hm⟩ := (system N).sequence_attained (nonlocal_system hd)
  refine ⟨p,hp,le_antisymm (Scaling.fit_le hd ((hy _).mpr hm.1)) ?_,?_⟩
  · exact csSup_le ⟨0,zero_achievable N⟩ fun _ ha =>
      hm.2 ((hy _).mp (Scaling.achievable_fit ha))
  · intro q hq
    exact hm.2 ((system N).constant_sequence hq.1 hq.2.1)

/-- Theorem 1(3), with the two compact feasible sets and a common pair of
optimizers for the capped and uncapped problems. -/
theorem part_three (hd : Cert.Nonlocal N) (hy : YYZ N) :
    let D := system N
    IsCompact (D.feasible D.yyz) ∧ IsCompact (D.feasible D.outer) ∧
    ∃ p ∈ D.feasible D.yyz, ∃ q ∈ D.feasible D.outer,
      IsGreatest {r | ∃ x ∈ D.yyz, D.positiveRank x r} p.2 ∧
      IsGreatest {r | ∃ x ∈ D.outer, D.positiveRank x r} q.2 ∧
      dagAsympCapacity N = p.2 ∧ p.2 ≤ q.2 := by
  let D := system N
  have h := nonlocal_system hd
  obtain ⟨y,hy',he,hm⟩ := operational_maximum hd hy
  obtain ⟨p,hp,mp⟩ := System.uncapped_maximum D.yyz_subset_outer D.yyz_cone (stable_yyz D) h
  obtain ⟨q,hq,mq⟩ := System.uncapped_maximum (Set.Subset.refl D.outer)
    D.outer_cone (stable_outer D) h
  refine ⟨D.feasible_compact _ D.yyz_cone D.yyz_subset_outer h,
    D.feasible_compact _ D.outer_cone (Set.Subset.refl _) h,p,hp,q,hq,mp,mq,?_,?_⟩
  · exact he.symm.trans (le_antisymm (mp.2 ⟨_,hy'.1,hy'.2.1⟩) (hm p hp))
  · exact mq.2 ⟨_,D.yyz_subset_outer hp.1,hp.2.1⟩

end Dag

open Lean in
run_cmd do
  for n in #[``Dag.YYZ, ``Dag.nonlocal_system, ``Dag.operational_maximum, ``Dag.part_three] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
