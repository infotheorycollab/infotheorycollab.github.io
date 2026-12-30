import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Normalized
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Slack
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Dialogue
open Record
variable {M N L : Type} [Fintype M] [Fintype N] {n : ℕ} {u : List Bool}
variable (c : Dialogue (Record M A n) (Record N B n) L u)

variable [Nonempty M] [Nonempty N] [NeZero n] [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
variable {G H O : Type} [Fintype G] [Fintype H] [Fintype O]
variable (C : Channel A B X Y G H O D E) (U : Cloud X Y)

def loss1 (r : Fin n → L → Record M A n → D) :=
  (∑ i, average (inputs M n C.a) (inputs N n C.b)
    (fun x y => C.d (x.1 i) (y.1 i) (r i (label c x y) x))) / n

def loss2 (s : Fin n → L → Record N B n → E) :=
  (∑ i, average (inputs M n C.a) (inputs N n C.b)
    (fun x y => C.e (y.1 i) (x.1 i) (s i (label c x y) y))) / n

theorem reduce_block
    (r : Fin n → L → Record M A n → D) (s : Fin n → L → Record N B n → E)
    {η δ ε : ℝ} (he : 0 ≤ η) (hd : loss1 c C r ≤ δ) (hk : loss2 c C s ≤ ε)
    (hb : charge false c (inputs M n C.a) (inputs N n C.b) / n ≤ C.budget₁ U)
    (hc : charge true c (inputs M n C.a) (inputs N n C.b) / n ≤ C.budget₂ U)
    (h1 : private1 c C.a C.b ≤ C.cut U C.first + η)
    (h2 : private2 c C.a C.b ≤ C.cut U C.second + η)
    (h3 : private1 c C.a C.b + private2 c C.a C.b ≤ C.cut U C.tag + η)
    (h4 : rate M n + rate N n ≤ C.joint U + η) :
    Channel.trim (rate M n, rate N n, δ, ε) η ∈ C.region u.length := by
  obtain ⟨z,hz,hx,hy,hf,hg⟩ := random_coordinate c C.a C.b ProbDist.uniform ProbDist.uniform
    C.d C.e r s
  obtain ⟨ha,hp⟩ := split1 c C.a C.b
  obtain ⟨ht,hq⟩ := split2 c C.a C.b
  refine ⟨z,hz,U,C.absorb U he (hf.trans hd) (hg.trans hk) ha ht ?_ ?_ h1 h2 h3 h4⟩
  · rw [hx]
    exact hp.trans hb
  · rw [hy]
    exact hq.trans hc
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.loss1, ``Dialogue.loss2, ``Dialogue.reduce_block] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
