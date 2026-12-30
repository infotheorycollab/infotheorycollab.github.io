import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Reset
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

namespace System
variable {K : Set (Space n)} {t : ℝ}

theorem rate_bound (hd : ∃ i, D.nonlocal i) (hh : h ∈ D.outer) (hf : D.positiveRank h t) :
    t ≤ D.edges.card := by
  obtain ⟨i,hi⟩ := hd
  have hs : i ∈ D.src := by
    obtain ⟨p,hp,hpi,_⟩ := hi
    exact hpi ▸ D.source p hp
  exact (hf.2.2.1 i hs).trans (demanded_bound (D.outer_poly hh) hh.2.1 hf hi)

theorem cap_sources (hsub : K ⊆ D.outer) (hk : Stable D K)
    (hd : ∃ i, D.nonlocal i) (hh : h ∈ K) (hf : D.positiveRank h t) :
    ∃ g, (g,t) ∈ D.feasible K := by
  have hb := rate_bound hd (hsub hh) hf
  suffices aux : ∀ S : Finset (Fin n), S ⊆ D.src →
      ∃ g ∈ K, D.positiveRank g t ∧ ∀ i ∈ S, g {i} ≤ D.edges.card by
    obtain ⟨g,hg,hg',hg''⟩ := aux D.src (Subset.refl _)
    exact ⟨g,hg,hg',hg''⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨h,hh,hf,by simp⟩
  | @insert j S hj ih =>
    intro hs
    have hj' := hs (mem_insert_self j S)
    have hs' := (subset_insert j S).trans hs
    obtain ⟨x,hx,hx',hx''⟩ := ih hs'
    have ho := hsub hx
    by_cases hn : D.nonlocal j
    · refine ⟨x,hx,hx',?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hit
      · exact demanded_bound (D.outer_poly ho) ho.2.1 hx' hn
      exact hx'' i hit
    refine ⟨reset j t x,hk j hj' t hf.2.1 x hx,
      ⟨reset_decodes hn t ho hx'.1,hf.2.1,?_,?_⟩,?_⟩
    · intro i hi
      rw [reset_single hj' t ho hi]
      split
      · exact le_rfl
      exact hx'.2.2.1 i hi
    · exact fun i hi => (reset_edge hj' t ho hi).trans (hx'.2.2.2 i hi)
    · intro i hi
      rw [reset_single hj' t ho (hs hi)]
      split
      · exact hb
      · rename_i hne
        exact hx'' i ((mem_insert.mp hi).resolve_left hne)

theorem uncapped_maximum (hsub : K ⊆ D.outer) (hc : ClosedCone K)
    (hk : Stable D K) (hd : ∃ i, D.nonlocal i) :
    ∃ p ∈ D.feasible K, IsGreatest {r | ∃ x ∈ K, D.positiveRank x r} p.2 := by
  obtain ⟨p,hp,hm⟩ := D.maximum K hc hsub hd
  refine ⟨p,hp,⟨p.1,hp.1,hp.2.1⟩,?_⟩
  rintro r ⟨x,hx,hf⟩
  obtain ⟨g,hg⟩ := cap_sources hsub hk hd hx hf
  exact hm (g,r) hg

end System

open Lean in
run_cmd do
  for n in #[``System.rate_bound, ``System.cap_sources, ``System.uncapped_maximum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
