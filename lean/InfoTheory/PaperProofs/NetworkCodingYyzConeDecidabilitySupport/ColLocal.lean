import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColMembership
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open Dag Expansion
variable (u : Finset (Label n) → ℝ)
def mapped := pulled w u (color w)

lemma home_row (A : Part n) (k : Fin (w (src A))) :
    (⟨src A,k⟩ : Atom w) ∈ (localView w (home w)).biUnion (color w) := by
  refine mem_biUnion.mpr ⟨s (dag w) (frag w ⟨A,k⟩),(sees_source _ _ _).mpr rfl,?_⟩
  rw [color_src]
  exact mem_singleton_self _

lemma send_rank (hu : Poly u) (hw : ∀ z, 0 < w z) (hc : ∀ z, u {z} ≤ w z)
    (hl : ∀ x, u (insert (sig x) (Gadget.inputs x)) = u (Gadget.inputs x))
    (a : Wire w) (ha : live w a) :
    mapped w u (insert (e (dag w) (arc w (.send a ha))) (localView w (start w a))) =
      mapped w u (localView w (start w a)) := by
  rcases a with ⟨l,(_|p),k⟩
  · cases l with
    | inl A =>
      apply Expansion.copy
      rw [color_send w _ ha]
      exact singleton_subset_iff.mpr (home_row w A k)
    | inr j =>
      apply Expansion.recover w u (color w) hu hw hc (port_rows w (.inl j)) _ (hl j)
      rw [color_send w _ ha]
      exact singleton_subset_iff.mpr ((mem_row ..).mpr rfl)
  · apply Expansion.copy
    rw [color_send w _ ha]
    exact singleton_subset_iff.mpr (store_rows w l ((mem_row ..).mpr rfl))

lemma receive_rank (a : Wire w) (ha : live w a) :
    mapped w u (insert (e (dag w) (arc w (.recv a ha))) (localView w (relay w a))) =
      mapped w u (localView w (relay w a)) := by
  apply Expansion.copy
  rw [color_recv w _ ha]
  exact singleton_subset_iff.mpr (mem_biUnion.mpr ⟨_,local_contains w (.send a ha),
    by rw [color_send w _ ha];exact mem_singleton_self _⟩)

lemma local_rank (hu : Poly u) (hw : ∀ z, 0 < w z) (hc : ∀ z, u {z} ≤ w z)
    (hl : ∀ x, u (insert (sig x) (Gadget.inputs x)) = u (Gadget.inputs x)) :
    (system (dag w)).deterministic (mapped w u) := by
  intro i hi
  obtain ⟨x,y,a,rfl⟩ := classify_edge w hi
  change mapped w u (insert _ (Dag.inputs (dag w) _)) = mapped w u (Dag.inputs (dag w) _)
  rw [inputs_edge]
  cases a with
  | send a ha => exact send_rank w u hu hw hc hl a ha
  | recv a ha => exact receive_rank w u a ha

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.home_row, ``Gadget.Col.send_rank, ``Gadget.Col.receive_rank, ``Gadget.Col.local_rank] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
