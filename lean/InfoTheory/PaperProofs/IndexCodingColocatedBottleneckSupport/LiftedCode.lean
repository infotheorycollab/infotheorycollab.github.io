import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedMask
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EmbeddingUpper
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget
namespace Lifted
variable {n : ℕ} [NeZero n]

variable {w : Label n → ℕ} {M t : ℕ} [NeZero M]
    (C : Gadget.Code n w t M) (e : Fin M ↪ Word t) (f : IC.Word t ↪ Word t)

theorem correct (i : Wire n) (x y : Messages w M)
    (h : same C e f x y (see i)) : mask C e f x i = mask C e f y i := by
  rcases i with ((A|j)|(⟨A,j⟩|⟨A,j⟩))
  · exact congrArg (fun z => e ∘ z) (at_carry C e f A (Fin.last _) h)
  · have hs := C.localRule j x.1 y.1
      (fun l hl => mask_old C e f (h _ (mem_image_of_mem old hl)))
    exact congrArg (fun z => f ∘ z) hs
  · have hs := mask_sum C e f (h (bottleneck A j) (mem_insert_self _ _))
    have hx := at_sink C e f A j.succ (x:=x) (y:=y)
      (fun l hl => h l (mem_insert_of_mem hl))
    rw [hx] at hs
    have hxy : x.2 A j = y.2 A j := add_left_cancel hs
    exact congrArg (fun z => e ∘ z) hxy
  have hr := mask_fresh C e f (h (fresh A j) (mem_insert_self _ _))
  have hx := at_carry C e f A j.castSucc (x:=x) (y:=y)
    (fun l hl => h l (mem_insert_of_mem hl))
  change e ∘ (x.1 A + x.2 A j) = e ∘ (y.1 A + y.2 A j)
  rw [hx,hr]

theorem lift (w : Label n → ℕ) : Route.Lift (graph w) w (sources w).card := by
  intro t M hM ht C
  letI : NeZero M := ⟨hM.ne'⟩
  have he : Fintype.card (IC.Word t) = Fintype.card (Word t) := by
    simp [IC.Word,Word]
  let f := (Fintype.equivOfCardEq he).toEmbedding
  let e : Fin M ↪ Word t := (Fin.castLEEmb ht).trans f
  rw [← messageSize]
  exact Fragment.pack_bound _ (rules n) (mask C e f) (mask_injective C e f)
    (correct C e f)

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.correct, ``Lifted.lift] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
