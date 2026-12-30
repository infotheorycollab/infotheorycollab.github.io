import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.BroadcastRows
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Shannon
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Dag Expansion
namespace IC
variable {n : ℕ} (I : IC n)

variable (u : Finset (Fin n ⊕ Unit) → ℝ)
def lp := pulled I.cost u I.atoms

lemma lp_local (hu : Poly u) (hc : ∀ z, u {z} = I.cost z)
    (he : u univ = u (allMessages (n:=n))) :
    (system (I.dag 1)).deterministic (I.lp u) := by
  intro i hi
  obtain ⟨x,y,a,rfl⟩ := I.arc_form hi
  change I.lp u (insert _ (inputs (I.dag 1) _)) = I.lp u (inputs (I.dag 1) _)
  rw [inputs_edge,I.arc_tail]
  rcases I.copy_atoms a with h|⟨j,hx,hy⟩
  · apply Expansion.copy
    rw [I.atoms_arc]
    exact h
  · subst x y
    have hh : u (insert (.inr ()) (allMessages (n:=n))) = u (allMessages (n:=n)) := by
      convert he using 2
      ext z
      cases z <;> simp [allMessages]
    apply Expansion.recover I.cost u I.atoms hu I.cost_pos (fun z => (hc z).le)
      I.hub_atoms _ hh
    rw [I.atoms_arc]
    exact singleton_subset_iff.mpr ((mem_row ..).mpr rfl)

lemma lp_decode (hu : Poly u) (hc : ∀ z, u {z} = I.cost z)
    (hd : ∀ p : I.demands,
      u (insert (.inl p.val.1) (insert (.inr ()) (p.val.2.image Sum.inl))) =
        u (insert (.inr ()) (p.val.2.image Sum.inl))) :
    (system (I.dag 1)).decoded (I.lp u) := by
  intro a ha
  obtain ⟨⟨v,i⟩,hvi,rfl⟩ := mem_image.mp ha
  have he : (I.dag 1).dem v i = true := (mem_filter.mp hvi).2
  obtain ⟨x,rfl⟩ := (I.number 1).surjective v
  obtain ⟨j,rfl⟩ := I.frag.surjective i
  rw [I.dem] at he
  change I.lp u (insert (s _ (I.frag j)) (view (I.dag 1) (I.number 1 x))) =
    I.lp u (view (I.dag 1) (I.number 1 x))
  cases he with
  | ask p k =>
    apply Expansion.recover I.cost u I.atoms hu I.cost_pos (fun z => (hc z).le)
      (I.sink_atoms p) _ (hd p)
    rw [I.atoms_source]
    exact singleton_subset_iff.mpr ((mem_row ..).mpr rfl)

theorem lp_one (hu : Poly u) (hc : ∀ z, u {z} = I.cost z)
    (hi : u (allMessages (n:=n)) = ∑ i, (I.w i:ℝ))
    (he : u univ = u (allMessages (n:=n)))
    (hd : ∀ p : I.demands,
      u (insert (.inl p.val.1) (insert (.inr ()) (p.val.2.image Sum.inl))) =
        u (insert (.inr ()) (p.val.2.image Sum.inl))) :
    1 ∈ (system (I.dag 1)).linearRates := by
  have hs (i) : I.lp u {i} = 1 := by
    obtain ⟨z,hz⟩ := I.atom_single i
    exact Expansion.unit I.cost u I.atoms hu I.cost_pos hc hz
  refine ⟨I.lp u,Expansion.pulled_poly _ _ _ hu,?_,I.lp_local u hu hc he,
    I.lp_decode u hu hc hd,zero_le_one,fun i _ => (hs i).ge,fun i _ => (hs i).le⟩
  unfold System.independent
  simp_rw [hs]
  rw [sum_const,nsmul_eq_mul,mul_one,(counts (I.dag 1)).1]
  unfold lp pulled
  rw [I.source_atoms,exact_rows _ _ hu I.cost_pos (fun z => (hc z).le),hi]
  simp [K,Fragment,Fintype.card_sigma]

end IC

open Lean in
run_cmd do
  for n in #[``IC.lp_local, ``IC.lp_decode, ``IC.lp_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
