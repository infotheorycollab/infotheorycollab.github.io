import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColGraph
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.NetworkCone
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
abbrev Sites := Finset (idx (dag w))

def localView (v : Node w) := view (dag w) (number w v)
def sourcesOf (A : Part n) : Sites w :=
  univ.image (fun k : Fin (w (src A)) => s (dag w) (frag w ⟨A,k⟩))
def received (l : Label n) := localView w (store w l)
def observed (p : Port n) := localView w (gate w p)

lemma source_subset (A) : sourcesOf w A ⊆ (system (dag w)).src := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact source_label _ _

lemma source_size (A) : (sourcesOf w A).card = w (src A) := by
  unfold sourcesOf
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j h
  have e := (frag w).injective (Sum.inl.inj ((label (dag w)).injective h))
  exact eq_of_heq (Sigma.mk.inj e).2

lemma source_sep {A B} (hne : A ≠ B) : Disjoint (sourcesOf w A) (sourcesOf w B) := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  obtain ⟨j,_,he⟩ := mem_image.mp hz'
  exact hne (congrArg Sigma.fst ((frag w).injective
    (Sum.inl.inj ((label (dag w)).injective he)))).symm

lemma all_edges {V K : ℕ}
    (N : InfoTheory.Problems.NetworkCodingCapacityDecidability.MultiSourceDAG V K)
    (v : Fin V) (h : ∀ i, N.src i ≠ v) (z : idx N) (hz : z ∈ view N v) :
    ∃ a : Arc N, z = e N a ∧ tip N a = v := by
  rcases label_cases N z with ⟨i,rfl⟩ | ⟨a,rfl⟩
  · exact (h i ((sees_source N i v).mp hz)).elim
  exact ⟨a,rfl,(sees_edge N a v).mp hz⟩

lemma named {V K : ℕ}
    (N : InfoTheory.Problems.NetworkCodingCapacityDecidability.MultiSourceDAG V K)
    {U : Type} (num : U ≃ Fin V) (L : U → U → Prop)
    (hadj : ∀ u v, N.adj (num u) (num v) = true ↔ L u v)
    (edge : ∀ {u v}, L u v → Arc N)
    (he : ∀ {u v} (a : L u v), tail N (edge a) = num u ∧ tip N (edge a) = num v)
    (v : U) (hn : ∀ i, N.src i ≠ num v) (z : idx N) (hz : z ∈ view N (num v)) :
    ∃ u, ∃ a : L u v, z = e N (edge a) := by
  obtain ⟨a,hz',ht⟩ := all_edges N (num v) hn z hz
  obtain ⟨u,hu⟩ := num.surjective (tail N a)
  have ha : N.adj (tail N a) (tip N a) = true := (mem_filter.mp a.property).2.2
  rw [← hu,ht] at ha
  let l := (hadj u v).mp ha
  refine ⟨u,l,hz'.trans (congrArg (e N) ?_)⟩
  apply Subtype.ext
  apply (ofLex : _ ≃ _).injective
  exact Prod.ext (hu.symm.trans (he l).1.symm) (ht.trans (he l).2.symm)

lemma incoming {v : Node w} (hv : v ≠ home w) {z} (hz : z ∈ localView w v) :
    ∃ u : Node w, ∃ a : Link w u v, z = e (dag w) (arc w a) := by
  have hn : ∀ i, (dag w).src i ≠ number w v :=
    fun _ h => hv ((number w).injective h.symm)
  exact named (dag w) (number w) (Link w) (adj w) (fun h => arc w h)
    (fun _ => ⟨rfl,rfl⟩) v hn z hz

lemma only_send {u} (a : Wire w) (h : Link w u (relay w a)) : u = start w a := by
  generalize hv : relay w a = v at h
  cases h with
  | send b hb =>
    have he : a = b := by simpa [relay] using hv
    rw [he]
  | recv b hb => exact (end_ne w b a hv.symm).elim

lemma relay_in (a : Wire w) (ha : live w a) :
    localView w (relay w a) ⊆ {e (dag w) (arc w (.send a ha))} := by
  intro z hz
  obtain ⟨u,l,he⟩ := incoming w (v:=relay w a) (by simp [home,relay]) hz
  have hu := only_send w a l
  subst u
  exact mem_singleton.mpr he

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.source_subset, ``Gadget.Col.source_size, ``Gadget.Col.source_sep, ``Gadget.Col.incoming, ``Gadget.Col.relay_in] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
