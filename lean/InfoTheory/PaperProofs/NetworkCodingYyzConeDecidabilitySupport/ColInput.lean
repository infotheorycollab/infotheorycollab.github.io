import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColView
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Relay
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open Dag
variable {h : Sites w → ℝ}

def trunk (l : Label n) (k : Fin (w l)) : Wire w := ⟨l,none,k⟩
def branch (l : Label n) (p : Port n) (k : Fin (w l)) : Wire w := ⟨l,some p,k⟩

lemma stored_input (l : Label n) {z} (hz : z ∈ received w l) :
    ∃ k, z = e (dag w) (arc w (.recv (trunk w l k) trivial)) := by
  obtain ⟨u,a,hez⟩ := incoming w (v:=store w l) (by simp [store,home]) hz
  rw [hez]
  clear hz hez
  revert a
  generalize hv : store w l = v
  intro a
  cases a with
  | send b hb => simp [store,relay] at hv
  | recv b hb =>
    rcases b with ⟨l',(_|p),k⟩
    · have he : l = l' := by simpa [finish,store] using hv
      subst l'
      exact ⟨k,rfl⟩
    · simp [finish,store,gate] at hv

lemma port_input (p : Port n) {z} (hz : z ∈ observed w p) :
    ∃ l, ∃ k : Fin (w l), ∃ hl : l ∈ need p,
      z = e (dag w) (arc w (.recv (branch w l p k) hl)) := by
  obtain ⟨u,a,hez⟩ := incoming w (v:=gate w p) (by simp [gate,home]) hz
  rw [hez]
  clear hz hez
  revert a
  generalize hv : gate w p = v
  intro a
  cases a with
  | send b hb => simp [gate,relay] at hv
  | recv b hb =>
    rcases b with ⟨l,(_|p'),k⟩
    · simp [finish,store,gate] at hv
    · have he : p = p' := by simpa [finish,gate] using hv
      subst p'
      exact ⟨l,k,hb,rfl⟩

lemma local_rule (ht : (system (dag w)).deterministic h)
    {u v} (l : Link w u v) :
    h (insert (e (dag w) (arc w l)) (localView w u)) = h (localView w u) := by
  have he := ht (e (dag w) (arc w l)) (mem_compl.mpr (edge_label _ _))
  change h (insert _ (Dag.inputs (dag w) _)) = h (Dag.inputs (dag w) _) at he
  rw [inputs_edge] at he
  exact he

lemma path_rule (hp : IsPolymatroid _ h) (ht : (system (dag w)).deterministic h)
    (a : Wire w) (ha : live w a) :
    h (insert (e (dag w) (arc w (.recv a ha))) (localView w (start w a))) =
      h (localView w (start w a)) := by
  apply relay_step hp _ (local_rule w ht (.recv a ha))
  intro i hi
  rw [mem_singleton.mp (relay_in w a ha hi)]
  exact local_rule w ht (.send a ha)

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.stored_input, ``Gadget.Col.port_input, ``Gadget.Col.local_rule, ``Gadget.Col.path_rule] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
