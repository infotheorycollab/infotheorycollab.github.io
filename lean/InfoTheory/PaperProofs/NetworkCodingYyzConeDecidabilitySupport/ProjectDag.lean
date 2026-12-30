import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Combine
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Equalize
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Dag
namespace IC
variable {n : ℕ} (I : IC n) (c : ℕ)
variable {h : Finset (idx (I.dag c)) → ℝ}

theorem project_exact (hd : I.demands.Nonempty) (hn : ∀ p ∈ I.demands, p.1 ∉ p.2)
    {r : ℝ} (hh : h ∈ (system (I.dag c)).outer)
    (hf : (system (I.dag c)).positiveRank h r) :
    ∃ g, I.feasible g r ∧ ∀ i, before g {i} = (I.w i:ℝ)*r := by
  obtain ⟨x,hx,fx,sx⟩ := equalize hh hf
  let g := I.grouped c x
  have hg : InAlmostEntropicCone (n+1) g := almost_biUnion hx.1 (I.bundle c)
  have hp := Known.almostEntropic_isPolymatroid hg
  have hb : g {Fin.last n} ≤ I.bc := I.group_broadcast c hx fx
  have hm (A) : before g A = ∑ i ∈ A, (I.w i:ℝ)*r := I.group_mass c hx sx A
  have hs (i) : before g {i} = (I.w i:ℝ)*r := by rw [hm,sum_singleton]
  have he (p) (h : p ∈ I.demands) : after g (insert p.1 p.2) = after g p.2 := by
    rw [show g = I.grouped c x from rfl,I.group_after,I.group_after,
      I.sink_decodes c hx fx.1 ⟨p,h⟩]
  have hr : r ≤ I.bc := by
    obtain ⟨p,hp'⟩ := hd
    have hu : g (insert (Fin.last n) (lift (insert p.1 p.2))) =
        g (insert (Fin.last n) (lift p.2)) := by
      have hk := he p hp'
      rw [after,after,contract_apply,contract_apply] at hk
      exact sub_left_inj.mp hk
    have hl := hp.2.1 _ _ (subset_insert (Fin.last n) (lift (insert p.1 p.2)))
    rw [hu] at hl
    have ht := bounded_union hp (lift p.2) {Fin.last n}
    rw [union_singleton,sum_singleton] at ht
    have hi : before g (insert p.1 p.2) ≤ before g p.2 + g {Fin.last n} := hl.trans ht
    rw [hm,hm,sum_insert (hn p hp')] at hi
    have h1 : 1 ≤ (I.w p.1:ℝ) := by exact_mod_cast I.pos p.1
    exact (le_mul_of_one_le_left hf.2.1 h1).trans (by linarith only [hi,hb])
  refine ⟨g,⟨hg,?_,?_,hb,he⟩,hs⟩
  · simp_rw [hs]
    exact hm univ
  · intro i
    rw [hs]
    exact ⟨le_rfl,mul_le_mul_of_nonneg_left hr (by positivity)⟩

theorem project_dag (hd : I.demands.Nonempty) (hn : ∀ p ∈ I.demands, p.1 ∉ p.2)
    {r : ℝ} (hh : h ∈ (system (I.dag c)).outer)
    (hf : (system (I.dag c)).positiveRank h r) : r ∈ I.outerRates := by
  obtain ⟨g,hg,_⟩ := I.project_exact c hd hn hh hf
  exact ⟨hf.2.1,g,hg⟩

end IC

open Lean in
run_cmd do
  for n in #[``IC.project_exact, ``IC.project_dag] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
