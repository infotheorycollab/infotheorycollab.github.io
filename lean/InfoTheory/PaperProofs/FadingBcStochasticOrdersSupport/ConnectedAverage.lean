import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.ConnectedSimplex
import Mathlib.Analysis.Convex.Integral

/-! Finite auxiliary reduction for a continuous vector of statistics. -/

open Set Module MeasureTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_connected_hull {S : Set E} (hs : IsPreconnected S) (hc : IsCompact S)
    (ℓ : E →ₗ[ℝ] ℝ) (hl : ∀ x ∈ S, ℓ x = 1) (hd : 1 < finrank ℝ E) :
    IsCompact (convexHull ℝ S) := by
  let D := fun n : ℕ => stdSimplex ℝ (Fin n) ×ˢ (univ : Set (Fin n)).pi (fun _ => S)
  let T := fun n : ℕ => fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i
  have he : convexHull ℝ S = ⋃ n : Fin (finrank ℝ E), T n '' D n := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,hι,hn,z,w,hz,hw,hw₁,hx'⟩ := connected_simplex_reduction hs ℓ hl hd hx
      let e := (Fintype.equivFin ι).symm
      apply mem_iUnion.mpr
      refine ⟨⟨Fintype.card ι,hn⟩,(w ∘ e,z ∘ e),⟨⟨fun i => hw _,?_⟩,?_⟩,?_⟩
      · exact (e.sum_comp w).trans hw₁
      · exact fun i _ => hz _
      · exact (e.sum_comp (fun i => w i • z i)).trans hx'
    · intro hx
      obtain ⟨n,⟨p,hp,rfl⟩⟩ := mem_iUnion.mp hx
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hp.1.1 i) hp.1.2
        (fun i _ => subset_convexHull ℝ S (hp.2 i (mem_univ _)))
  rw [he]
  apply isCompact_iUnion
  intro n
  have hD : IsCompact (D n) :=
    (isCompact_stdSimplex _ _).prod (isCompact_univ_pi (fun _ => hc))
  exact hD.image (show Continuous (T n) by unfold T;fun_prop)

open Lean in
run_cmd do
  let decl := ``compact_connected_hull
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
