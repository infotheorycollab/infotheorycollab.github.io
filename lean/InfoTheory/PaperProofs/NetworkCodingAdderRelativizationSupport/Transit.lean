import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Delivery
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

def leftPair (x : Msg 3 M) := (x 0,x 1)

def Implements (F : Frame D) (cap : Edge V) (M t : ℕ) :=
  (∀ v i, D.dem v i = true → v = F.sink) ∧
  ∀ (f : Fin M × Fin M → Bits t) (g : Fin M → Bits t)
    (Z : Msg 3 M → Packet t),
    Effect (fun x => f (leftPair x)) (fun x => g (x 2)) Z →
    ∃ e : Encoder D M cap, Computes F e (fun x => f (leftPair x)) (fun x => g (x 2)) Z

theorem Implements.transfer {F : Frame D} (h : Implements F cap M t)
    {f : Fin M × Fin M → Bits t} {g : Fin M → Bits t} {S : Finset (Triple M)}
    (hs : Resolves f g S) :
    ∃ e : Encoder D M cap, F.prescribed e t ∧
      ∃ U, Decodes e U ∧ Uᶜ.card = Sᶜ.card := by
  let Z (x : Msg 3 M) := splitSum (f (leftPair x)) (g (x 2))
  obtain ⟨e,he⟩ := h.2 f g Z (fun _ _ hl hr => congrArg₂ splitSum hl hr)
  refine ⟨e,he.adder,S.image (tuple M).symm,he.delivers h.1 ?_,?_⟩
  · intro x hx y hy hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact congrArg (tuple M).symm (hs _ ha _ hb (split_iff.mp hh))
  rw [card_compl,card_compl,card_image_of_injective _ (tuple M).symm.injective,
    Fintype.card_congr (tuple M)]

theorem route_letters (hm : M^2 ≤ 2^t) :
    ∃ (f : Fin M × Fin M → Bits t) (g : Fin M → Bits t),
      Function.Injective f ∧ Function.Injective g := by
  have hc : Fintype.card (Fin M × Fin M) ≤ Fintype.card (Bits t) := by
    simpa [Bits,pow_two,Fintype.card_fun] using hm
  let f := Function.Embedding.nonempty_of_card_le hc |>.some
  exact ⟨f,fun i => f (i,i),f.injective,
    fun _ _ he => congrArg Prod.fst (f.injective he)⟩

theorem Implements.route {F : Frame D} (h : Implements F cap M t) (hm : M^2 ≤ 2^t) :
    ∃ e : Encoder D M cap, Decodes e univ := by
  obtain ⟨f,g,hf,hg⟩ := route_letters hm
  obtain ⟨e,he⟩ := h.2 f g (fun x => (f (leftPair x),g (x 2)))
    (fun _ _ hl hr => Prod.ext hl hr)
  exact ⟨e,he.routes h.1 (fun _ _ hx hy => (tuple M).injective (Prod.ext (hf hx) (hg hy)))⟩

open Lean in
run_cmd do
  for n in #[``leftPair, ``Implements, ``Implements.transfer, ``route_letters, ``Implements.route] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
