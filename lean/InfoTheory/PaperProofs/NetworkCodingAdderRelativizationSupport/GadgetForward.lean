import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Gadget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

theorem hub_forward {e : Encoder N M (units V t)} (hd : Decodes e univ)
    (hm : M ≤ 2^t) : HubCode N M t univ := by
  let a := Fin.castLE hm
  have hi : Function.Injective a := fun _ _ h => Fin.ext (congrArg (fun z : Fin (2^t) => z.val) h)
  refine ⟨fun x i => a (x i),fun x u v => ⟨e.send x u v,e.fits x u v⟩,⟨⟨?_,?_⟩,?_⟩⟩
  · intro x y u h
    exact (encoder_simulates hd).causal x y u ⟨h.1,fun i he => hi (h.2 i he)⟩
  · intro v i hd' x _ y _ h
    exact (encoder_simulates hd).decodes v i hd' x trivial y trivial
      ⟨h.1,fun j he => hi (h.2 j he)⟩
  exact fun _ _ _ _ _ h => hi h

theorem joint_forward (i : Fin K) (h : HubCode N M t univ)
    (hm : M ≤ 2^t) : JoinedCode N i M t univ := by
  obtain ⟨Y,e,hY⟩ := h
  let a := Fin.castLE hm
  have hi : Function.Injective a := fun _ _ h => Fin.ext (congrArg (fun z : Fin (2^t) => z.val) h)
  let l := fun x : JointMsg K M => a x.1
  let r := fun x : JointMsg K M => a (x.2 i)
  let w : Wings (JointMsg K M) (Fin (2^t)) := ⟨l,l,l,r,r,l,r⟩
  refine ⟨Y ∘ Prod.snd,e ∘ Prod.snd,w,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact fun x y u hv => hY.causal x.2 y.2 u hv
  · exact fun v j hd x _ y _ hv =>
      hY.decodes v j hd x.2 (mem_univ _) y.2 (mem_univ _) hv
  · exact fun j x _ y _ hv => hY.extra j x.2 (mem_univ _) y.2 (mem_univ _) hv
  refine ⟨fun _ _ he => ⟨congrArg a he,congrArg a he,congrArg a he⟩,?_,
    fun _ _ hl hr => ⟨hl,hr⟩,fun _ _ _ _ he _ => hi he,fun _ _ _ _ he _ => hi he⟩
  intro x y he _
  have hh := congrArg a (congrFun he i)
  exact ⟨congrArg Y he,hh,hh⟩

open Lean in
run_cmd do
  for n in #[``hub_forward, ``joint_forward] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
