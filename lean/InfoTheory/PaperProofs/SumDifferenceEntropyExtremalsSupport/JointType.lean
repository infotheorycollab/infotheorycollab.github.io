import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Empirical
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

abbrev Twins (α : Type) (n : ℕ) := (Fin n → α) × (Fin n → α)

def zipWord (x : Twins α n) (i : Fin n) : α × α := (x.1 i,x.2 i)

theorem zip_injective : Function.Injective (zipWord (α := α) (n := n)) := by
  intro x y h
  exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
    (funext fun i => congrArg Prod.snd (congrFun h i))

def jointType (hn : 0 < n) (x : Twins α n) := empiricalType hn (zipWord x)

def liftLetter (f : α × α → β) (x : Twins α n) := f ∘ zipWord x

theorem joint_map (hn : 0 < n) (f : α × α → β) (x : Twins α n) :
    (jointType hn x).map f = empiricalType hn (liftLetter f x) :=
  empirical_map hn _ _

def sameType (hn : 0 < n) (P : ProbDist α) := typeClass hn P ×ˢ typeClass hn P

theorem same_margins (hn : 0 < n) {P : ProbDist α} {x : Twins α n}
    (hx : x ∈ sameType hn P) : (jointType hn x).fst = P ∧ (jointType hn x).snd = P := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hx
  obtain ⟨h₁,h₂⟩ := map_marginals (jointType hn x)
  rw [← h₁,← h₂,joint_map,joint_map]
  exact ⟨(Finset.mem_filter.mp hx).2,(Finset.mem_filter.mp hy).2⟩

theorem letter_perm (hn : 0 < n) (P : ProbDist α) (f : α × α → β)
    (σ : Equiv.Perm (Fin n)) :
    ∃ g : Twins α n → Twins α n, Function.Injective g ∧
      ∀ x ∈ sameType hn P, g x ∈ sameType hn P ∧ liftLetter f (g x) = liftLetter f x ∘ σ := by
  let g := fun x : Twins α n => (x.1 ∘ σ,x.2 ∘ σ)
  refine ⟨g,?_,?_⟩
  · intro x y h
    exact Prod.ext (funext fun i => by simpa [g] using congrFun (congrArg Prod.fst h) (σ.symm i))
      (funext fun i => by simpa [g] using congrFun (congrArg Prod.snd h) (σ.symm i))
  intro x hx
  have he (y : Fin n → α) (hy : y ∈ typeClass hn P) : y ∘ σ ∈ typeClass hn P := by
    simpa [typeClass,type_perm] using hy
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hx
  exact ⟨Finset.mem_product.mpr ⟨he _ hx,he _ hy⟩,rfl⟩

open Lean in
run_cmd do
  for n in #[``zipWord, ``zip_injective, ``jointType, ``liftLetter, ``joint_map, ``sameType, ``same_margins, ``letter_perm] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
