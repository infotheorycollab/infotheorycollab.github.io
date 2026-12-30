import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedIncidence

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Fintype F] [Fintype V]

lemma card_in_span (S : Finset V) :
    S.card ≤ (Fintype.card F) ^ Module.finrank F (Submodule.span F (S : Set V)) := by
  let U := Submodule.span F (S : Set V)
  let f : S → U := fun x => ⟨x.1,Submodule.subset_span x.2⟩
  have h := Fintype.card_le_of_injective f (fun _ _ e => Subtype.ext (congrArg (fun z : U => z.1) e))
  rw [Fintype.card_coe,← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=F),
    Nat.card_eq_fintype_card] at h
  exact h

lemma large_independent (S : Finset V) {d : ℕ}
    (h : Fintype.card F ^ (d-1) < S.card) :
    ∃ x : Fin d → V, (∀ i, x i ∈ S) ∧ LinearIndependent F x := by
  obtain ⟨b,hb,he,hi⟩ := exists_linearIndependent F (S:Set V)
  have hs := card_in_span (F:=F) S
  rw [← he,← show Set.range (fun x : b => x.1) = b from Subtype.range_coe,finrank_span_eq_card hi] at hs
  have hc : d ≤ Fintype.card b := by
    by_contra! hn
    have hh := Nat.pow_le_pow_right (Fintype.card_pos (α:=F))
      (show Fintype.card b ≤ d-1 by omega)
    exact h.not_ge (hs.trans hh)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card b by simpa using hc)
  exact ⟨fun i => (j i).1,fun i => hb (j i).2,hi.comp j j.injective⟩


open Lean in
run_cmd do
  for n in #[``card_in_span, ``large_independent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
