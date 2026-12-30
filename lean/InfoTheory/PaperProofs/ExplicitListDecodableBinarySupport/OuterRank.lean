import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterCount
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.FieldTheory.Finiteness

/-! A large fiber contains a free tuple whose images under a random map
are jointly uniform. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Finset Module
open scoped Classical

variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

lemma extend_tuple {d : ℕ} {v : Fin d → U} (hv : LinearIndependent F v) (y : Fin d → V) :
    ∃ G : U →ₗ[F] V, ∀ i, G (v i) = y i := by
  let b := Basis.span hv
  obtain ⟨G,hG⟩ := (b.constr F y).exists_extend
  refine ⟨G,fun i => ?_⟩
  have hi := LinearMap.congr_fun hG (b i)
  rw [LinearMap.comp_apply,Submodule.coe_subtype,Basis.constr_basis] at hi
  simpa only [b,Basis.span_apply] using hi

lemma free_tuple [Fintype U] [Fintype F] {d : ℕ} {P : U → Prop}
    (h : Fintype.card F ^ (d-1) < (univ.filter P).card) :
    ∃ v : Fin d → U, LinearIndependent F v ∧ ∀ i, P (v i) := by
  classical
  let S := univ.filter P
  obtain ⟨T,hs,he,hi⟩ := exists_linearIndependent F (S : Set U)
  let W := Submodule.span F (S : Set U)
  have hm : d ≤ Fintype.card T := by
    by_contra! hh
    have hdim := finrank_span_eq_card hi
    rw [Subtype.range_coe,he] at hdim
    have hcard : S.card ≤ Fintype.card W := by
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective
        (fun x : S => (⟨x.1,Submodule.subset_span x.2⟩ : W))
        (fun _ _ eq => Subtype.ext (congrArg (Subtype.val : W → U) eq))
    rw [Module.card_eq_pow_finrank (K:=F) (V:=W),show finrank F W = Fintype.card T from hdim] at hcard
    exact h.not_ge (hcard.trans (Nat.pow_le_pow_right Fintype.card_pos (by omega)))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card T by simpa using hm)
  exact ⟨fun i => (e i).1,hi.comp e e.injective,fun i => (mem_filter.mp (hs (e i).2)).2⟩

open Lean in
run_cmd do
  for n in #[``extend_tuple, ``free_tuple] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
