import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Lean.Util.CollectAxioms

/-!
# Vertex transitivity of the canonical Johnson layers
-/

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

private lemma exists_ground_relabel {r k : ℕ} (U V : JohnsonVertex r k) :
    ∃ e : Equiv.Perm (Fin r), U.1.map e.toEmbedding = V.1 := by
  classical
  have hCard : Fintype.card {x : Fin r // x ∈ U.1} = Fintype.card {x : Fin r // x ∈ V.1} := by
    rw [Fintype.card_coe, Fintype.card_coe, U.2, V.2]
  have hCardC : Fintype.card {x : Fin r // x ∉ U.1} = Fintype.card {x : Fin r // x ∉ V.1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hCard]
  let e := (Equiv.sumCompl (fun x : Fin r => x ∈ U.1)).symm.trans
    ((Equiv.sumCongr (Fintype.equivOfCardEq hCard) (Fintype.equivOfCardEq hCardC)).trans
      (Equiv.sumCompl (fun x : Fin r => x ∈ V.1)))
  have hMem (x : Fin r) : e x ∈ V.1 ↔ x ∈ U.1 := by
    by_cases hx : x ∈ U.1
    · simp only [hx, iff_true, e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      exact ((Fintype.equivOfCardEq hCard) ⟨x, hx⟩).2
    · simp only [hx, iff_false, e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
      exact ((Fintype.equivOfCardEq hCardC) ⟨x, hx⟩).2
  refine ⟨e, ?_⟩
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hMem y).mpr hy
  · intro hx
    refine ⟨e.symm x, (hMem (e.symm x)).mp (by simpa using hx), e.apply_symm_apply x⟩

private def johnsonVertexRelabel {r k : ℕ} (e : Equiv.Perm (Fin r)) :
    Equiv.Perm (JohnsonVertex r k) where
  toFun := fun U => ⟨U.1.map e.toEmbedding, by rw [Finset.card_map, U.2]⟩
  invFun := fun U => ⟨U.1.map e.symm.toEmbedding, by rw [Finset.card_map, U.2]⟩
  left_inv := fun U => Subtype.ext (e.finsetCongr.left_inv U.1)
  right_inv := fun U => Subtype.ext (e.finsetCongr.right_inv U.1)

/-- Every two vertices of a Johnson distance graph are related by a graph automorphism. -/
theorem johnsonGraph_vertex_transitive (r k : ℕ) (D : Finset ℕ) :
    ∀ U V : JohnsonVertex r k, ∃ e : johnsonGraph r k D ≃g johnsonGraph r k D, e U = V := by
  classical
  intro U V
  obtain ⟨π, hπ⟩ := exists_ground_relabel U V
  let e := johnsonVertexRelabel (k := k) π
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, Subtype.ext hπ⟩
  intro X Y
  change (e X ≠ e Y ∧ k - ((e X).1 ∩ (e Y).1).card ∈ D) ↔
    (X ≠ Y ∧ k - (X.1 ∩ Y.1).card ∈ D)
  have hCard : ((e X).1 ∩ (e Y).1).card = (X.1 ∩ Y.1).card := by
    change (X.1.map π.toEmbedding ∩ Y.1.map π.toEmbedding).card = _
    rw [← Finset.map_inter, Finset.card_map]
  rw [hCard, e.injective.ne_iff]

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  let decl := ``johnsonGraph_vertex_transitive
  let axioms ← collectAxioms decl
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for {decl}: {axioms}"
