import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferMarginal
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferFloor
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

variable {M N K : Type} [Fintype M] [Fintype N] [Fintype K] [Nonempty M] [Nonempty N] [Nonempty K]


lemma mean3_formula (f : M → N → K → ℝ) :
    mean3 f = (1 / ((Fintype.card M * Fintype.card N * Fintype.card K : ℕ) : ℝ)) *
      ∑ i, ∑ j, ∑ k, f i j k := by
  have h : mean3 f = unif (fun i => unif (fun j => unif (fun k => f i j k))) := by
    unfold mean3
    calc
      _ = unif (fun k => unif (fun i => unif (fun j => f i j k))) :=
        congrArg unif (funext fun k => unif_comm (fun j i => f i j k))
      _ = unif (fun i => unif (fun k => unif (fun j => f i j k))) :=
        unif_comm (fun k i => unif (fun j => f i j k))
      _ = _ := congrArg unif (funext fun i => unif_comm (fun k j => f i j k))
  rw [h]
  simp only [unif,ProbDist.uniform,← Finset.mul_sum,Nat.cast_mul]
  ring

variable (A : DMC X Y) (B : DMC X Z) (C : DMC X T) {n : ℕ}
    (enc : M → N → K → Fin n → X)
    (d₁ : (Fin n → Y) → M) (d₂ : (Fin n → Z) → N) (d₃ : (Fin n → T) → K)

def event (i : M) (j : N) (k : K) :=
  error ((product A B C).power n) (enc i j k) (fun y =>
    d₁ (fun u => (y u).1) = i ∧ d₂ (fun u => (y u).2.1) = j ∧ d₃ (fun u => (y u).2.2) = k)

lemma event_eq (i : M) (j : N) (k : K) :
    event A B C enc d₁ d₂ d₃ i j k =
      ∑ y : Fin n → Y × Z × T,
        if d₁ (fun u => (y u).1) ≠ i ∨ d₂ (fun u => (y u).2.1) ≠ j ∨
          d₃ (fun u => (y u).2.2) ≠ k
        then ((product A B C).power n).trans (enc i j k) y else 0 := by
  unfold event error
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> first | rfl | tauto

lemma orders_of_error {a b c e : ℝ} (ha : a ≤ safe M e) (hb : b ≤ safe N e)
    (hc : c ≤ safe K e) (h : mean3 (event A B C enc d₁ d₂ d₃) ≤ e) :
    Orders (A.power n) (B.power n) (C.power n) (branch enc).outer.mix a b c := by
  have step (i : M) (j : N) (k : K) := marginal_errors A B C (enc i j k)
    (fun y => d₁ y = i) (fun z => d₂ z = j) (fun w => d₃ w = k)
  apply Reliable.orders (e:=e)
  exact ⟨ha,hb,hc,⟨d₁,(mean3_congr fun i j k => (step i j k).1).trans h⟩,
    ⟨d₂,(mean3_congr fun i j k => (step i j k).2.1).trans h⟩,
    ⟨d₃,(mean3_congr fun i j k => (step i j k).2.2).trans h⟩⟩

open Lean in
run_cmd do
  for n in #[``mean3_formula, ``event, ``event_eq, ``orders_of_error] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
