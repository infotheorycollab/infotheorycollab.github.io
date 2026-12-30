import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Frame
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

theorem incoming_eq (e : Encoder N M cap) (u : Fin V) {x y : Msg K M}
    (h : ∀ w, active N w u → e.send x w u = e.send y w u) :
    ∀ w, e.send x w u = e.send y w u := by
  intro w
  by_cases hw : active N w u
  · exact h w hw
  rw [e.off _ _ _ hw,e.off _ _ _ hw]

theorem Frame.forward (F : Frame D) {x y : Msg 3 M}
    (h : ∀ v, e.send x F.merge v = e.send y F.merge v) : view D e.send F.sink x y := by
  have step (u : Fin V) (hu : ∀ w, active D w u → w = F.merge)
      (hi : ∀ i, D.src i ≠ u) : e.send x u F.sink = e.send y u F.sink := by
    apply e.causal
    refine ⟨incoming_eq e u ?_,fun i he => (hi i he).elim⟩
    intro w hw
    rw [hu w hw,h]
  refine ⟨incoming_eq e F.sink ?_,fun i he => ((F.internal i).2.2.2 he).elim⟩
  intro w hw
  rcases F.outputs w hw with ha|hb
  · rw [ha]
    exact step _ F.upper (fun i => (F.internal i).2.1)
  rw [hb]
  exact step _ F.lower (fun i => (F.internal i).2.2.1)

theorem Frame.cut (F : Frame D) {S : Finset (Msg 3 M)} (hd : Decodes e S)
    {x y : Msg 3 M} (hx : x ∈ S) (hy : y ∈ S)
    (hl : e.send x F.left F.merge = e.send y F.left F.merge)
    (hr : e.send x F.right F.merge = e.send y F.right F.merge) : x = y := by
  have hm : view D e.send F.merge x y := by
    refine ⟨incoming_eq e F.merge ?_,fun i he => ((F.internal i).1 he).elim⟩
    intro w hw
    rcases F.inputs w hw with h|h
    · rwa [h]
    rwa [h]
  exact funext fun i => hd _ i (F.demands i) x hx y hy (F.forward (e.causal x y F.merge hm))

open Lean in
run_cmd do
  for n in #[``incoming_eq, ``Frame.forward, ``Frame.cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
