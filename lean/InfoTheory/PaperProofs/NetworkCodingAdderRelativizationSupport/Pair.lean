import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Cosets
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {Ω : Type} [Fintype Ω] {Y X : Ω → Ω → Prop} {a b : ℕ}

def same {α : Type} (f : Ω → α) := fun x y => f x = f y

theorem same_equiv {α : Type} (f : Ω → α) : Equivalence (same f) :=
  ⟨fun _ => rfl,fun h => Eq.symm h,fun h k => Eq.trans h k⟩

theorem pair_dichotomy {α β : Type} [Nonempty Ω] (f : Ω → α) (g : Ω → β)
    (ha : Flat (same g) a) (hb : Flat (Joint (same g) (same f)) b) :
    (∀ d : β → α, (univ.filter fun x => d (g x) = f x).card * a ≤ Fintype.card Ω * b) ∧
    ((∃ d : β → α, ∀ x, d (g x) = f x) ∨
      (2*b ≤ a ∧ ∀ d : β → α,
        2*(univ.filter fun x => d (g x) = f x).card ≤ Fintype.card Ω)) := by
  have hs (d : β → α) : ∀ x ∈ univ.filter (fun z => d (g z) = f z),
      ∀ y ∈ univ.filter (fun z => d (g z) = f z), same g x y → same f x y :=
    fun _ hx _ hy h => ((mem_filter.mp hx).2).symm.trans
      ((congrArg d h).trans (mem_filter.mp hy).2)
  refine ⟨fun d => success_bound (same_equiv g) ha hb _ (hs d),?_⟩
  by_cases h : ∀ x y, same g x y → same f x y
  · refine Or.inl ⟨fun y => if h : ∃ x, g x = y then f h.choose else f (Classical.arbitrary Ω),?_⟩
    intro x
    have he : ∃ z, g z = g x := ⟨x,rfl⟩
    simp only [dite_eq_left he]
    exact h _ _ he.choose_spec
  have h := not_forall.mp h
  obtain ⟨x,h⟩ := h
  obtain ⟨y,h⟩ := not_forall.mp h
  obtain ⟨h,k⟩ := Classical.not_imp.mp h
  refine Or.inr ⟨twice_joint (same_equiv g) (same_equiv f) ha hb h k,?_⟩
  intro d
  exact le_of_not_gt fun hn => k (functional (same_equiv g) (same_equiv f)
    ha hb _ (hs d) hn x y h)

open Lean in
run_cmd do
  for n in #[``same, ``same_equiv, ``pair_dichotomy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
