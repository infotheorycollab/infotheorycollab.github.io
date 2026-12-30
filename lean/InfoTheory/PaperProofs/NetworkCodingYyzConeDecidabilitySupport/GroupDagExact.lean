import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDagCapacity
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ProjectDag
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Capacity
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.EelIdentity

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

open InfoTheory.Problems.NetworkCodingCapacityDecidability
namespace IC

variable {n : ℕ} (I : IC n) (c : ℕ)

/-- The weighted IC graph's exact capacities, including both
closure-first models. YYZ and normalized Chan–Yeung density are cited. -/
theorem dag_exact (hd : I.demands.Nonempty) (hn : ∀ p ∈ I.demands, p.1 ∉ p.2)
    (hc : I.outer ≤ c) (d : Density (n+1)) (hy : Dag.YYZ (I.dag c)) :
    dagZeroErrorCapacity (I.dag c) = I.outer ∧
    dagAsympCapacity (I.dag c) = I.outer ∧
    sSup (Dag.system (I.dag c)).outerRates = I.outer := by
  let D := Dag.system (I.dag c)
  have he : Cert.Nonlocal (I.dag c) := I.dag_nonlocal c hd
  obtain ⟨_,_,p,_,q,hq,_,hm,eq,hpq⟩ := Dag.part_three he hy
  have hr := I.project_dag c hd hn hq.1 hq.2.1
  have hb : BddAbove I.outerRates := ⟨_,I.outer_bound hd⟩
  have hu : q.2 ≤ I.outer := le_csSup hb hr
  have hv : dagAsympCapacity (I.dag c) ≤ q.2 := eq.trans_le hpq
  obtain ⟨h1,h2⟩ := I.dag_equal c hd hc d (hv.trans hu)
  exact ⟨h1,h2,hm.csSup_eq.trans (le_antisymm hu (h2.symm.trans_le hv))⟩

end IC

namespace System

variable {n p q : ℕ} (D : System n) (hp : 0 < p) (hq : 0 < q) (he : D.edges.Nonempty)

theorem eel_dag_exact (hd : ∃ i, D.nonlocal i) (d : Density n) (d' : Density (n+1))
    (hy : Dag.YYZ ((D.eel hp hq he).dag 1)) :
    let N := (D.eel hp hq he).dag 1
    dagZeroErrorCapacity N = dagAsympCapacity N ∧ dagAsympCapacity N ≤ 1 ∧
      (dagAsympCapacity N = 1 ↔ (p:ℝ)/q ≤ sSup D.outerRates) := by
  let I := D.eel hp hq he
  have hu := D.eel_bound hp hq he
  obtain ⟨h1,h2,_⟩ := I.dag_exact 1 (D.eel_nonempty hp hq he) (D.eel_nonlocal hp hq he)
    (by simpa using hu) d' hy
  refine ⟨h1.trans h2.symm,h2.trans_le hu,?_⟩
  change dagAsympCapacity (I.dag 1) = 1 ↔ _
  rw [h2,← I.zero_eq_outer d']
  exact D.eel_exact hp hq he d d' hd

theorem eel_dag_all (hd : ∃ i, D.nonlocal i) (d : Density n) (d' : Density (n+1))
    (hy : ∀ p q : ℕ, ∀ hp : 0 < p, ∀ hq : 0 < q, Dag.YYZ ((D.eel hp hq he).dag 1))
    (a : ℝ) (ha : 0 ≤ a) :
    (∀ p q : ℕ, ∀ hp : 0 < p, ∀ hq : 0 < q,
      dagAsympCapacity ((D.eel hp hq he).dag 1) = 1 ↔ (p:ℝ)/q ≤ a) ↔ sSup D.outerRates = a := by
  rw [← D.eel_all_rates he d d' hd a ha]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hi => forall_congr' fun hj => ?_
  rw [(D.eel_dag_exact hi hj he hd d d' (hy i j hi hj)).2.2,D.eel_exact hi hj he d d' hd]

end System

open Lean in
run_cmd do
  for n in #[``IC.dag_exact, ``System.eel_dag_exact, ``System.eel_dag_all] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
