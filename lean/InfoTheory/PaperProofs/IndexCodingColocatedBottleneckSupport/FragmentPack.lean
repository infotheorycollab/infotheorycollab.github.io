import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Fragment
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
namespace Fragment
variable {ι : Type} [Fintype ι] (w : ι → ℕ)

variable {t : ℕ} {M : Type}

abbrev Payload (t : ℕ) := (i : ι) → Fin (w i) → Word t

def flatten (x : Payload w t) : TupleOf (size w) t :=
  fun i => x (owner w i) ((idx w).symm i).2

@[simp] theorem read (x : Payload w t) (i : ι) (j : Fin (w i)) :
    flatten w x (idx w ⟨i,j⟩) = x i j := by
  exact congrArg (fun z : Σ i, Fin (w i) => x z.1 z.2) ((idx w).symm_apply_apply ⟨i,j⟩)

theorem flatten_inj : Function.Injective (flatten w (t:=t)) := by
  intro x y h
  funext i j
  simpa only [read] using congrFun h (idx w ⟨i,j⟩)

theorem pack_bound (R : Rules ι) [Fintype M] (c : M → Payload w t)
    (hi : Function.Injective c)
    (localRule : ∀ i x y, (∀ j ∈ R.see i, c x j = c y j) → c x i = c y i) :
    Fintype.card M ≤ alpha (graph w R) t := by
  have hs : Stable (graph w R) (univ.image (flatten w ∘ c)) := by
    intro a x hx y hy hl
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    obtain ⟨s,_,rfl⟩ := mem_image.mp hy
    have he : c r (owner w a) = c s (owner w a) := by
      apply localRule
      intro j hj
      funext k
      have hm : (graph w R).sideInfo a (idx w ⟨j,k⟩) := by
        change owner w (idx w ⟨j,k⟩) ∈ R.see (owner w a)
        simpa only [owner,Equiv.symm_apply_apply] using hj
      simpa only [Function.comp_apply,read] using hl _ hm
    exact congrFun he ((idx w).symm a).2
  have hb := hs.bound
  rw [card_image_of_injective _ ((flatten_inj w).comp hi),card_univ] at hb
  exact hb

end Fragment

open Lean in
run_cmd do
  for n in #[``Fragment.read, ``Fragment.flatten_inj, ``Fragment.pack_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
