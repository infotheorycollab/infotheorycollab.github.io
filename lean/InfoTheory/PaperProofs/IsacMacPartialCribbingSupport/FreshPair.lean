import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ConditionFresh
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

open Dialogue Record
variable {M N : Type} [Fintype M] [Fintype N] {n : ℕ}

theorem exchange_order (p : ProbDist X) (q : ProbDist Y) (a : ProbDist A) (b : ProbDist B)
    (F : X × Y → A → B → ℝ) :
    average p a (fun x i => average q b (fun y j => F (x,y) i j)) =
    average a b (fun i j => ∑ v, (p.prod q).pmf v * F v i j) := by
  rw [interchange]
  unfold average
  refine sum_congr rfl fun i _ => congrArg (a.pmf i * ·) ?_
  simp only [Fintype.sum_prod_type,ProbDist.prod,mul_sum,mul_assoc]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j x =>
    ∑ y, b.pmf j * (p.pmf x * (q.pmf y * F (x,y) i j)))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by ring

theorem fresh_pair {p : ProbDist (Record M A n)} {q : ProbDist (Record N B n)}
    {a : ProbDist A} {b : ProbDist B} {i : Fin n} (hp : Fresh i p a) (hq : Fresh i q b)
    (f : Record M A n → X) (g : Record N B n → Y)
    (hf : ∀ x t, f (put i x t) = f x) (hg : ∀ y t, g (put i y t) = g y)
    (F : X × Y → A → B → ℝ) :
    average p q (fun x y => F (f x,g y) (x.1 i) (y.1 i)) =
      average a b (fun t u => ∑ v, ((p.map f).prod (q.map g)).pmf v * F v t u) := by
  rw [← exchange_order]
  unfold average
  have h (x : X) (t : A) := symbol_input i hq g hg (fun y j => F (x,y) t j)
  simp_rw [h]
  exact symbol_input i hp f hf (fun x t => ∑ y, (q.map g).pmf y * ∑ u, b.pmf u * F (x,y) t u)

open Lean in
run_cmd do
  for n in #[``exchange_order, ``fresh_pair] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
