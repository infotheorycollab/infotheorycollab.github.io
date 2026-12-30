import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RecordLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Record
open Bridge
variable {n : ℕ} {M : Type} [Fintype M] (i : Fin n)

def put (x : Record M A n) (t : A) : Record M A n := (Function.update x.1 i t,x.2)

def exchange (v : Record M A n × A) := (put i v.1 v.2, v.1.1 i)

theorem exchange_twice : Function.Involutive (exchange (A:=A) (M:=M) i) := by
  rintro ⟨⟨x,m⟩,t⟩
  simp [exchange,put,Function.update_idem]

theorem exchange_mass (a : ProbDist A) (m : ProbDist M) (x : Record M A n) (t : A) :
    (source a n m).pmf (put i x t) * a.pmf (x.1 i) = (source a n m).pmf x * a.pmf t := by
  simp only [source,ProbDist.prod,iidDist,put]
  rw [← mul_prod_erase univ (fun j => a.pmf (Function.update x.1 i t j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => a.pmf (x.1 j)) (mem_univ i)]
  have h : ∏ j ∈ univ.erase i, a.pmf (Function.update x.1 i t j) =
      ∏ j ∈ univ.erase i, a.pmf (x.1 j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h,Function.update_self]
  ring

def Fresh (p : ProbDist (Record M A n)) (a : ProbDist A) :=
  ∀ F : Record M A n → A → ℝ, (∀ x t b, F (put i x t) b = F x b) →
    ∑ x, p.pmf x * F x (x.1 i) = ∑ x, p.pmf x * ∑ t, a.pmf t * F x t

theorem fresh_source (a : ProbDist A) (m : ProbDist M) : Fresh i (source a n m) a := by
  intro F hF
  let p := source a n m
  let G := fun v : Record M A n × A => p.pmf v.1 * (a.pmf v.2 * F v.1 v.2)
  have h := Fintype.sum_equiv (Equiv.ofBijective (exchange i) (exchange_twice i).bijective)
    (fun v : Record M A n × A => p.pmf v.1 * a.pmf v.2 * F v.1 (v.1.1 i)) G (by
      rintro ⟨x,t⟩
      change p.pmf x * a.pmf t * F x (x.1 i) =
        p.pmf (put i x t) * (a.pmf (x.1 i) * F (put i x t) (x.1 i))
      rw [hF,← mul_assoc,exchange_mass])
  simp only [G,Fintype.sum_prod_type,← sum_mul,← mul_sum,ProbDist.sum_one,mul_one] at h
  simp only [Fintype.sum_prod_type]
  exact h
end Record
open Lean in
run_cmd do
  for n in #[``Record.put, ``Record.exchange, ``Record.exchange_twice, ``Record.exchange_mass, ``Record.Fresh, ``Record.fresh_source] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
