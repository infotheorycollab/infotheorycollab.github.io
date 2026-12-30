import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Early
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TailCost
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SelectBook
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Filter Topology
variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O] [Nonempty O]
  [Nonempty X] [Nonempty Y] [Nonempty D] [Nonempty E]
namespace Channel
variable (C : Channel A B X Y G H O D E)

open Packing Sensing
variable [Nonempty A] [Nonempty B] (U : Cloud X Y) {x z : Point}
  {r s η W : ℝ} {t : Tests} {b k R n m : ℕ}

def operating (b R : ℕ) (W η : ℝ) (x : Point) : Point :=
  (Stream.fraction b R*x.1, Stream.fraction b R*x.2.1,
    adjusted b R W (x.2.2.1+η), adjusted b R W (x.2.2.2+η))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
theorem blocks [NeZero n] [NeZero m]
    (hr : r ∈ Set.Icc 0 x.1) (hs : s ∈ Set.Icc 0 x.2.1)
    (hz : z.1 ≤ shannonEntropy C.a ∧ z.2.1 ≤ shannonEntropy C.b)
    (hg : margins C z x r s t η) (he : 0 < η) (hm' : 1/(m:ℝ) ≤ η)
    (S : Sensing A B D E m k) (hp : packed C.a C.b C.d C.e z η S)
    (hd : z.2.2.1 ≤ x.2.2.1) (hf : z.2.2.2 ≤ x.2.2.2)
    (hx : 0 ≤ x.2.2.1+η) (hy : 0 ≤ x.2.2.2+η)
    (hW : 0 ≤ W) (hd' : ∀ i j w, |C.d i j w| ≤ W) (he' : ∀ i j w, |C.e i j w| ≤ W)
    (hR : b+k ≤ R) (hb : b < R) (hm : R*m ≤ n) (hn : n ≤ (R+1)*m) :
    let y := operating b R W η x
    let f := (R:ℝ) * envelope C U t η m
    ∃ p ∈ Set.Icc 0 f, C.realizes n y.1 y.2.1 (y.2.2.1+2*W*f) (y.2.2.2+2*W*f) p := by
  obtain ⟨F⟩ := Stream.mail (b:=b) hr hn
  obtain ⟨L⟩ := Stream.mail (b:=b) hs hn
  let a := Classical.arbitrary A
  let c := Classical.arbitrary B
  have h := estimate C U hr hs hz hg he (NeZero.pos m) hm' S hp
  obtain ⟨T,hT⟩ := selectBook C U S F L a c (Classical.arbitrary _) (Classical.arbitrary _) R hm h
  obtain ⟨p,hp',hc⟩ := S.finite_code T C a c _ _ F L (Classical.arbitrary X)
    (Classical.arbitrary Y) (Classical.arbitrary D) (Classical.arbitrary E)
    (Classical.arbitrary O) R hm hR hb W hW hd' he'
  have hbm := (Nat.mul_le_mul_right m hb.le).trans hm
  have h₀ := hp'.1.trans (hp'.2.trans hT)
  refine ⟨p,⟨hp'.1,hp'.2.trans hT⟩,C.enlarge hc ?_ ?_⟩
  · exact overhead_le (NeZero.pos n) hbm hn hW hx
      (hp.1.trans (add_le_add_left hd η)) hT h₀
  · exact overhead_le (NeZero.pos n) hbm hn hW hy
      (hp.2.1.trans (add_le_add_left hf η)) hT h₀
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.operating, ``Channel.blocks] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
