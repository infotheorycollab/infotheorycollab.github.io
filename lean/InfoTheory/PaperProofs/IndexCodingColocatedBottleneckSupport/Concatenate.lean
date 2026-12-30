import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Confusion
import Mathlib.Data.Fin.Tuple.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}

theorem Stable.embed {S : Finset (Fin n → A)} (h : Stable G S) (f : A ↪ B) :
    Stable G (S.image fun x => f ∘ x) := by
  intro i x hx y hy he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact congrArg f (h i a ha b hb fun j hj => f.injective (he j hj))

theorem Stable.product {S : Finset (Fin n → A)} {T : Finset (Fin n → B)}
    (h : Stable G S) (k : Stable G T) :
    Stable G ((S ×ˢ T).image fun p i => (p.1 i,p.2 i)) := by
  intro i x hx y hy he
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨c,d⟩,hcd,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  exact Prod.ext (h i a ha c hc fun j hj => congrArg Prod.fst (he j hj))
    (k i b hb d hd fun j hj => congrArg Prod.snd (he j hj))

theorem stable_mul [Fintype A] [Fintype B] (G : IndexCodingInstance n) :
    independence G A * independence G B ≤ independence G (A × B) := by
  have h := ((maximum_stable G A).product (maximum_stable G B)).bound
  rw [card_image_of_injective _ (by
    intro a b he
    exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun he i))
      (funext fun i => congrArg Prod.snd (congrFun he i))),card_product] at h
  exact h

theorem alphabet_mono [Fintype A] [Fintype B] (G : IndexCodingInstance n)
    (hc : Fintype.card A ≤ Fintype.card B) : independence G A ≤ independence G B := by
  let f := (Function.Embedding.nonempty_of_card_le hc).some
  have h := ((maximum_stable G A).embed f).bound
  have hi : Function.Injective (fun x : Fin n → A => f ∘ x) :=
    fun _ _ e => funext fun i => f.injective (congrFun e i)
  rw [card_image_of_injective _ hi] at h
  exact h

theorem alpha_mul (G : IndexCodingInstance n) (t u : ℕ) :
    alpha G t * alpha G u ≤ alpha G (t+u) :=
  (stable_mul G).trans (alphabet_mono G (by simp [Word,Fintype.card_fun,pow_add]))

open Lean in
run_cmd do
  for n in #[``Stable.embed, ``Stable.product, ``stable_mul, ``alphabet_mono, ``alpha_mul] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
