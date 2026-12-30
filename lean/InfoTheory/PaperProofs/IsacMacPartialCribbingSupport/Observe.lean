import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Conversation
import InfoTheory.Bridge.ChannelCoding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Observe
variable {n : ℕ} (p : ProbDist X) (f : X → Fin n)

theorem obs_pmf (i : Fin n) :
    (p.map f).pmf i = ∑ x, if f x = i then p.pmf x else 0 := by
  unfold ProbDist.map
  apply sum_congr rfl
  intro x _
  split <;> simp_all

def posterior (i : Fin n) : ProbDist X where
  pmf x := if (p.map f).pmf i = 0 then p.pmf x else
    (if f x = i then p.pmf x else 0) / (p.map f).pmf i
  nonneg x := by
    split
    · exact p.nonneg x
    exact div_nonneg (by split <;> simp [p.nonneg]) ((p.map f).nonneg i)
  sum_one := by
    by_cases h : (p.map f).pmf i = 0
    · simp only [h,ite_true,p.sum_one]
    simp only [h,ite_false,← sum_div]
    rw [← obs_pmf, div_self h]

theorem mass (i : Fin n) (x : X) :
    (p.map f).pmf i * (posterior p f i).pmf x = if f x = i then p.pmf x else 0 := by
  by_cases h : (p.map f).pmf i = 0
  · rw [h,zero_mul]
    symm
    rw [obs_pmf] at h
    exact (sum_eq_zero_iff_of_nonneg (s:=univ)
      (f:=fun y => if f y = i then p.pmf y else 0)
      (fun y _ => by split <;> simp [p.nonneg])).mp h x (mem_univ x)
  simp only [posterior,h,ite_false,mul_div_cancel₀ _ h]

def split : Split p where
  n := n
  w := p.map f
  row := posterior p f
  mean x := by simp [mass]

theorem chain :
    shannonEntropy p = shannonEntropy (p.map f) +
      ∑ i, (p.map f).pmf i * shannonEntropy (posterior p f i) := by
  let a := p.map f
  calc
    _ = ∑ i, ∑ x, negPLogP (a.pmf i * (posterior p f i).pmf x) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp [a,mass,apply_ite negPLogP,show negPLogP 0 = 0 by simp [negPLogP]]
    _ = _ := by
      simp_rw [Bridge.negPLogP_mul (a.nonneg _) ((posterior p f _).nonneg _)]
      simp only [sum_add_distrib,← mul_sum,← sum_mul,ProbDist.sum_one,one_mul]
      rw [add_comm]
      rfl
end Observe
open Lean in
run_cmd do
  for n in #[``Observe.obs_pmf, ``Observe.posterior, ``Observe.mass, ``Observe.split, ``Observe.chain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
