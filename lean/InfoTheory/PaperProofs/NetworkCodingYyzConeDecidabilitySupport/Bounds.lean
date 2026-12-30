import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.System
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

lemma add_determined (hp : IsPolymatroid n h) (S T : Finset (Fin n))
    (hk : ∀ i ∈ T, h (insert i S) = h S) : h (S ∪ T) = h S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [union_insert,enlarge hp subset_union_left (hk i (mem_insert_self ..))]
    exact ih fun j hj => hk j (mem_insert_of_mem hj)

theorem total_eq_sources (hp : IsPolymatroid n h) (ht : D.deterministic h) :
    h univ = h D.src := by
  suffices hs : ∀ i, h (insert i D.src) = h D.src by
    simpa using add_determined hp D.src univ (fun i _ => hs i)
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i ∈ D.src
    · rw [insert_eq_of_mem hi]
    have hi' : i ∈ D.edges := mem_compl.mpr hi
    have hu : h (D.src ∪ D.prev i) = h D.src := by
      apply add_determined hp
      intro j hj
      by_cases hj' : j ∈ D.src
      · rw [insert_eq_of_mem hj']
      exact ih j (D.order i hi j hj hj')
    have he := enlarge hp (show D.prev i ⊆ D.src ∪ D.prev i from subset_union_right) (ht i hi')
    exact le_antisymm
      ((hp.2.1 _ _ (insert_subset_insert i subset_union_left)).trans_eq (he.trans hu))
      (hp.2.1 _ _ (subset_insert ..))

theorem demanded_bound (hp : IsPolymatroid n h) (hi : D.independent h)
    {t : ℝ} (hf : D.positiveRank h t) {i : Fin n} (hd : D.nonlocal i) :
    h {i} ≤ D.edges.card := by
  obtain ⟨p,hp',rfl,hn⟩ := hd
  let L := p.2 ∩ D.src
  have hL : L ⊆ D.src := inter_subset_right
  have hI : insert p.1 L ⊆ D.src := insert_subset (D.source p hp') hL
  have he : h (insert p.1 L) = h {p.1} + h L := by
    rw [source_sum hp hi hI,source_sum hp hi hL,sum_insert]
    exact fun e => hn (mem_inter.mp e).1
  have hsub : p.2 ⊆ L ∪ D.edges := by
    intro j hj
    by_cases e : j ∈ D.src
    · exact mem_union_left _ (mem_inter.mpr ⟨hj,e⟩)
    exact mem_union_right _ (mem_compl.mpr e)
  have hle := hp.2.1 _ _ (show insert p.1 L ⊆ insert p.1 p.2 from
    insert_subset_insert p.1 inter_subset_left)
  rw [he,hf.1 p hp'] at hle
  have hedge : ∑ j ∈ D.edges, h {j} ≤ (D.edges.card : ℝ) := by
    simpa using (sum_le_sum (s:=D.edges) fun j hj => hf.2.2.2 j hj)
  linarith only [hle,hp.2.1 _ _ hsub,bounded_union hp L D.edges,hedge]

theorem box_bound (hp : IsPolymatroid n h) (hi : D.independent h)
    (ht : D.deterministic h) (hc : D.capped h) (A : Finset (Fin n)) :
    0 ≤ h A ∧ h A ≤ (D.src.card : ℝ) * D.edges.card := by
  refine ⟨by rw [← hp.1];exact hp.2.1 _ _ (empty_subset _),?_⟩
  refine (hp.2.1 A _ (subset_univ _)).trans ?_
  rw [total_eq_sources hp ht]
  unfold System.independent at hi
  rw [hi]
  simpa using (sum_le_sum (s:=D.src) fun j hj => hc j hj)

open Lean in
run_cmd do
  for n in #[``add_determined, ``total_eq_sources, ``demanded_bound, ``box_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
