import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FirstBound
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SecondBound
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

theorem error_interval (R : ℕ) (hr : R*m ≤ n) (hb : b < R) :
    (S.design T F L C a c d n).error z C (S.receiver T F L a c o) ∈
      Set.Icc 0 (S.budget T F L C a c R n) := by
  constructor
  · unfold Policy.error average Decode.penalty
    apply sum_nonneg
    intro x _
    refine mul_nonneg (ProbDist.nonneg _ _) (sum_nonneg fun y _ =>
      mul_nonneg (ProbDist.nonneg _ _) (sum_nonneg fun w _ =>
        mul_nonneg (ProbDist.nonneg _ _) ?_))
    unfold miss
    split <;> norm_num
  · exact average_le _ _ fun x y => S.penalty_bound T F L C a c d o z x y R hr hb

theorem finite_code [Nonempty X] [Nonempty Y] (r s : ℝ)
    (F' : Stream (Mail r n) U J b) (L' : Stream (Mail s n) V K b)
    (x₀ : X) (y₀ : Y) (d₀ : D) (e₀ : E) (o₀ : O)
    (R : ℕ) (hr : R*m ≤ n) (hb : b+t ≤ R) (ht : b < R)
    (H₀ : ℝ) (hh : 0 ≤ H₀) (hd : ∀ i j w, |C.d i j w| ≤ H₀)
    (he : ∀ i j w, |C.e i j w| ≤ H₀) :
    let ε := S.budget T F' L' C a c R n
    ∃ e ∈ Set.Icc 0 ε, C.realizes n r s
      (overhead b m n H₀ ε (S.firstLoss C.a C.b C.d))
      (overhead b m n H₀ ε (S.secondLoss C.a C.b C.e)) e := by
  let pair := (C.g x₀,C.h y₀)
  let init : Logbook (Mail r n) (Mail s n) A B X Y G H n :=
    fun _ => ⟨ProbDist.uniform,ProbDist.uniform,fun _ => x₀,fun _ => y₀,pair⟩
  refine ⟨_,S.error_interval T F' L' C a c pair o₀ init R hr ht,
    S.design T F' L' C a c pair n,init,S.receiver T F' L' a c o₀,
    S.estimateX T a pair F'.fresh L'.seed b d₀,
    S.estimateY T c pair L'.fresh F'.seed b e₀,?_,rfl,rfl,rfl,?_,?_⟩
  · exact S.frame_causal T a c pair C.g C.h F'.fresh L'.fresh F'.privatePart L'.privatePart
      F'.seed L'.seed b n
  · exact S.first_bound T F' L' C a c pair init R hr hb d₀ e₀ H₀ hh hd
  · exact S.second_bound T F' L' C a c pair init R hr hb d₀ e₀ H₀ hh he
end Sensing
open Lean in
run_cmd do
  for n in #[``Sensing.error_interval, ``Sensing.finite_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
