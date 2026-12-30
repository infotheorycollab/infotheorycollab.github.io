import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Actual
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Predictor
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Toll
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Record
variable {M N : Type} [Fintype M] [Fintype N] {n : ℕ}

namespace Policy
variable {G H : Type} [Fintype G] [Fintype H]
variable (P : Policy (Record M A n) (Record N B n) X Y G H n)
  (p : ProbDist (Record M A n)) (q : ProbDist (Record N B n)) (l : List (G × H))
  (z : Fin n → Node (Record M A n) (Record N B n) X Y G H)
  (a : ProbDist A) (b : ProbDist B)

variable [NeZero n] [Nonempty M] [Nonempty N]

variable {O : Type} [Fintype O] [Nonempty O] (C : Channel A B X Y G H O D E)
open Decode

def transition (v : Record M A n × Record N B n) (i : Fin n) :=
  C.W (v.1.1 i) (v.2.1 i) (P.send z C.a C.b v.1 v.2 i)

variable {T : Type} (tag : X × Y → T)

def localLaw (x : Record M A n) (y : Record N B n) (i : Fin n) :=
  let v := P.active z C.a C.b x y i
  forecast (v.px.prod v.py) (C.W (x.1 i) (y.1 i)) tag (tag (P.send z C.a C.b x y i))

theorem local_cost (hc : P.causal) :
    average (inputs M n C.a) (inputs N n C.b) (fun x y =>
      ∑ i, price (P.transition z C (x,y) i) (P.localLaw z C tag x y i)) / n =
      C.cut (P.induced z C.a C.b) tag := by
  let F := fun (s : ProbDist X) (t : ProbDist Y) (v : X × Y) (u : A) (w : B) =>
    price (C.W u w v) (forecast (s.prod t) (C.W u w) tag (tag v))
  have eq (s : ProbDist X) (t : ProbDist Y) :
      forecastMean C.a C.b F s t = stateGain C.a C.b (s.prod t) C.W tag := by
    simp only [forecastMean,F,average,mean_price,stateGain]
  have h := P.sample_mean z C.a C.b hc F
  dsimp only at h
  simp_rw [eq] at h
  exact h

theorem budgets (hg : P.g = C.g) (hh : P.h = C.h) :
    let p := inputs M n C.a
    let q := inputs N n C.b
    let c := P.tree z (List.finRange n) p q []
    charge false c p q / n = C.budget₁ (P.induced z C.a C.b) ∧
    charge true c p q / n = C.budget₂ (P.induced z C.a C.b) := by
  intro p q c
  unfold c
  rw [total_toll _ _ _ _ _ _ _ (List.nodup_finRange n),
    total_toll _ _ _ _ _ _ _ (List.nodup_finRange n)]
  simp only [toll,hg,hh,Bool.false_eq_true,↓reduceIte]
  exact ⟨(P.time_share p q [] z (fun s _ => shannonEntropy (s.map C.g))).symm,
    (P.time_share p q [] z (fun _ t => shannonEntropy (t.map C.h))).symm⟩
end Policy
open Lean in
run_cmd do
  for n in #[``Policy.transition, ``Policy.localLaw, ``Policy.local_cost, ``Policy.budgets] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
