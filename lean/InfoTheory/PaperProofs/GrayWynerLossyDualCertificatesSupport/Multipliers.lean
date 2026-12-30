import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.InteriorSupport
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set
namespace Broadcast
variable {X : Type} [Fintype X] (A B : Layer X) (q : X → ℝ)
  (hq : q ∈ simplex X) (ha : ∀ r ∈ simplex X, 0 ≤ A.e r)
  (hb : ∀ r ∈ simplex X, 0 ≤ B.e r)
include hq ha hb

theorem lower {D F a b w : ℝ} (h : (rates A B q D F).Nonempty)
    (hx : 0 ≤ a) (hy : 0 ≤ b) (hw : w ∈ Icc (0:ℝ) 1) :
    V A B q D F a b w ≤ sInf (rates A B q D F) := by
  exact ((maximum A B q hq ha hb D F a b hx hy).2 ⟨w,hw,rfl⟩).trans
    ((formula A B q hq ha hb h).1 ⟨a,b,hx,hy,rfl⟩)

theorem multipliers {D F T δ : ℝ} (hd : 0 < δ) (ht : T ∈ rates A B q (D-δ) (F-δ)) :
    ∃ a b w, 0 ≤ a ∧ 0 ≤ b ∧ w ∈ Icc (0:ℝ) 1 ∧
      V A B q D F a b w = sInf (rates A B q D F) := by
  have hn : (rates A B q D F).Nonempty :=
    ⟨T,upper A B q (a := (T,D-δ,F-δ)) (b := (T,D,F))
      ⟨le_rfl,sub_le_self _ hd.le,sub_le_self _ hd.le⟩ ht⟩
  have hm := attained A B q hn
  obtain ⟨a,b,hx,hy,hs⟩ := Boundary.support (convex A B q) (closed A B q)
    (upper A B q) (D := D) (F := F) (T := T) hm.1 (fun _ h => hm.2 h) hd ht
  obtain ⟨w,hw,he⟩ := (maximum A B q hq ha hb D F a b hx hy).1
  obtain ⟨t,htt,heq⟩ := (penalty A B q hq ha hb a b hx hy).1.1
  have hk := hs t htt
  change t.1+a*t.2.1+b*t.2.2 = peak A B q a b at heq
  exact ⟨a,b,w,hx,hy,hw,le_antisymm (lower A B q hq ha hb hn hx hy hw)
    (by linarith only [he,heq,hk])⟩

end Broadcast

open Lean in
run_cmd do
  for n in #[``Broadcast.lower, ``Broadcast.multipliers] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
