import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FiniteCode
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Ensemble
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Block Decode Dialogue Bridge
open scoped Classical
variable {A B D E X Y G H O U V J K M N : Type} {m t b n : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype M] [Fintype N]

namespace Sensing
variable (S : Sensing A B D E m t) (T : S.Books X Y G H O U V J K)
  (F : Stream M U J b) (L : Stream N V K b)
  (C : Channel A B X Y G H O D E)
  (a : A) (c : B) (d : G × H) (o : O)
  (z : Logbook M N A B X Y G H n)
  (x : Record M A n) (y : Record N B n)

variable [NeZero m] [NeZero n] [Nonempty M] [Nonempty N] [Nonempty O]

variable {Ω : Type} [Fintype Ω] (P : ProbDist Ω)
  (Q : Ω → Link A B X Y G H O U V J K S.Left S.Right m)

theorem derandomize (R : ℕ) (hr : R*m ≤ n) (ε : ℝ)
    (he : Link.ensemble C P Q ε) :
    ∃ B : S.Books X Y G H O U V J K, S.budget B F L C a c R n ≤ R*ε := by
  obtain ⟨f,hf,he⟩ := he
  let books := fun i : Ω => (fun _ : ℕ => Q i)
  let cost := fun i r (x : Record M A n) (y : Record N B n) =>
    S.charge (books i) F L C a c x y r
  have h (r : ℕ) (hR : r < R) :
      ∑ i, P.pmf i * average (inputs M n C.a) (inputs N n C.b) (cost i r) ≤ ε := by
    rw [Link.swap_mean P _ _ (fun i => cost i r)]
    refine le_trans ?_ ((Block.block_mean M N C.a C.b hr ⟨r,hR⟩ a c f).trans_le hf)
    apply average_le
    intro x y
    exact he (F.fresh x.2 r,L.fresh y.2 r)
      (F.fresh x.2 (r+1),L.fresh y.2 (r+1))
      (S.leftPacket (view (b:=b) a x.1) (view c y.1) r)
      (S.rightPacket (view (b:=b) a x.1) (view c y.1) r)
      (F.privatePart x.2 r) (L.privatePart y.2 r) (Block.read a x.1 r) (Block.read c y.1 r)
  suffices ∑ i, P.pmf i * S.budget (books i) F L C a c R n ≤ R*ε by
    obtain ⟨i,hi⟩ := Link.select P (fun i => S.budget (books i) F L C a c R n) _ this
    exact ⟨books i,hi⟩
  have e (i : Ω) : S.budget (books i) F L C a c R n =
      ∑ r ∈ range R, average (inputs M n C.a) (inputs N n C.b) (cost i r) :=
    average_sum _ _ _ (cost i)
  simp_rw [e,mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (fun r h' => h r (mem_range.mp h'))).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.derandomize] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
