import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Gadget
import Mathlib.Data.Fintype.Prod
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

theorem coordinate_cut {Ω : Type} [Fintype Ω] {G : Finset Ω} (f : Ω → Fin (2^t))
    (g : Ω → Fin M) (h : ∀ x ∈ G, ∀ y ∈ G, f x = f y → g x = g y)
    (put : Ω → Fin M → Ω)
    (hi : ∀ x y a b, g x = g y → put x a = put y b → x = y ∧ a = b) :
    G.card*M ≤ Fintype.card Ω * 2^t := by
  let A (p : Ω × Fin M) := (put p.1 p.2,f p.1)
  have ha : Set.InjOn A (G ×ˢ univ : Finset (Ω × Fin M)) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    have hh := hi x y a b (h x (mem_product.mp hx).1 y (mem_product.mp hy).1
      (congrArg Prod.snd he)) (congrArg Prod.fst he)
    exact Prod.ext hh.1 hh.2
  simpa using (card_le_card_of_injOn A (fun _ _ => mem_univ _) ha :
    (G ×ˢ (univ : Finset (Fin M))).card ≤ (univ : Finset (Ω × Fin (2^t))).card)

theorem replace_inj (i : Fin K) (x y : Msg K M) (a b : Fin M) (he : x i = y i)
    (h : Function.update x i a = Function.update y i b) : x = y ∧ a = b := by
  refine ⟨?_,by simpa using congrFun h i⟩
  funext j
  by_cases hj : j = i
  · rwa [hj]
  simpa [hj] using congrFun h j

theorem hub_cut (i : Fin K) {G : Finset (Msg K M)} (h : HubCode N M t G) :
    G.card*M ≤ Fintype.card (Msg K M) * 2^t := by
  obtain ⟨Y,_,hy⟩ := h
  exact coordinate_cut (fun x => Y x i) (fun x => x i) (hy.extra i)
    (fun x => Function.update x i) (replace_inj i)

theorem joined_cut {i : Fin K} {G : Finset (JointMsg K M)} (h : JoinedCode N i M t G) :
    G.card*M ≤ Fintype.card (JointMsg K M) * 2^t := by
  obtain ⟨Y,_,_,hy,_⟩ := h
  refine coordinate_cut (fun x => Y x i) (fun x => x.2 i) (hy.extra i)
    (fun x a => (x.1,Function.update x.2 i a)) ?_
  intro x y a b he hu
  have ht := replace_inj i x.2 y.2 a b he (congrArg Prod.snd hu)
  have hx := congrArg Prod.fst hu
  exact ⟨Prod.ext hx ht.1,ht.2⟩

open Lean in
run_cmd do
  for n in #[``coordinate_cut, ``replace_inj, ``hub_cut, ``joined_cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
