import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Forward
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

def Frame.separate (F : Frame D) (e : Encoder D M cap) :=
  (∀ x y : Msg 3 M, x 0 = y 0 → x 1 = y 1 → e.send x F.left F.merge = e.send y F.left F.merge) ∧
  (∀ x y : Msg 3 M, x 2 = y 2 → e.send x F.right F.merge = e.send y F.right F.merge)

theorem Frame.inputs_factor (F : Frame D) (t : ℕ) (hs : F.separate e) (hm : 0 < M) :
    ∃ (f : Fin M × Fin M → Bits t) (g : Fin M → Bits t),
      ∀ x, F.sum e t x = addWord (f ((tuple M) x).1) (g ((tuple M) x).2) := by
  let j : Fin M := ⟨0,hm⟩
  refine ⟨fun a => F.read e t F.left ((tuple M).symm (a,j)),
    fun b => F.read e t F.right ((tuple M).symm ((j,j),b)),?_⟩
  intro x
  have hl := hs.1 x ((tuple M).symm (((tuple M) x).1,j)) rfl rfl
  have hr := hs.2 x ((tuple M).symm ((j,j),((tuple M) x).2)) rfl
  unfold Frame.sum Frame.read
  simp only [hl,hr]

theorem Frame.decoded (F : Frame D) (hp : F.prescribed e t)
    {S : Finset (Msg 3 M)} (hd : Decodes e S) {x y : Msg 3 M}
    (hx : x ∈ S) (hy : y ∈ S) (h : F.sum e t x = F.sum e t y) : x = y :=
  funext fun i => hd _ i (F.demands i) x hx y hy (F.forward (hp x y h))

theorem Frame.resolves (F : Frame D) (hp : F.prescribed e t) (hs : F.separate e)
    (hm : 0 < M) {S : Finset (Msg 3 M)} (hd : Decodes e S) :
    ∃ (f : Fin M × Fin M → Bits t) (g : Fin M → Bits t),
      Resolves f g (S.image (tuple M)) := by
  obtain ⟨f,g,h⟩ := F.inputs_factor t hs hm
  refine ⟨f,g,?_⟩
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [← h,← h] at he
  exact congrArg (tuple M) (F.decoded hp hd hu hv he)

open Lean in
run_cmd do
  for n in #[``Frame.separate, ``Frame.inputs_factor, ``Frame.decoded, ``Frame.resolves] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
