import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertInnerFiber
import InfoTheory.Bridge.CoverThomas
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
open Finset StrictLinearIipUndecidability
open Real Filter Topology
open scoped Classical
variable {n k : ℕ} {D : System n} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

namespace Samples
open InfoTheory.Bridge
lemma prob_ext {P Q : ProbDist X} (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P; cases Q; congr; exact funext h

variable [DecidableEq X]
def tensor (p : X → ProbDist Y) : ProbDist (X → Y) where
  pmf x := ∏ i, (p i).pmf (x i)
  nonneg x := prod_nonneg fun i _ => (p i).nonneg _
  sum_one := by
    rw [← Fintype.piFinset_univ,← prod_univ_sum]
    simp [ProbDist.sum_one]

lemma tensor_map (p : X → ProbDist Y) (f : X → Y → Z) :
    (tensor p).map (fun u i => f i (u i)) = tensor (fun i => (p i).map (f i)) := by
  apply prob_ext
  intro x
  simp only [ProbDist.map,tensor]
  rw [prod_univ_sum,Fintype.piFinset_univ]
  apply sum_congr rfl
  intro u _
  split_ifs with h
  · exact prod_congr rfl fun i _ => (if_pos (congrFun h i)).symm
  rw [funext_iff] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  symm
  apply prod_eq_zero (mem_univ i)
  exact if_neg hi

lemma marginal (p : X → ProbDist Y) (i : X) : (tensor p).map (fun u => u i) = p i := by
  apply prob_ext
  intro y
  let a (j : X) (z : Y) := if j = i then if z = y then (p j).pmf z else 0 else (p j).pmf z
  have eq : ∏ j, ∑ z, a j z = (p i).pmf y := by
    rw [prod_eq_single i]
    · simp [a]
    · intro j _ h; simp [a,h,ProbDist.sum_one]
    simp
  rw [← eq,prod_univ_sum,Fintype.piFinset_univ]
  change (∑ u : X → Y, if u i = y then ∏ j, (p j).pmf (u j) else 0) = _
  apply sum_congr rfl
  intro u _
  split_ifs with h
  · apply prod_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j; simp [a,h]
    simp [a,hj]
  exact (prod_eq_zero (mem_univ i) (by simp [a,h])).symm

lemma product_iff (P : ProbDist (X → Y)) :
    shannonEntropy P = ∑ i, shannonEntropy (P.map (fun u => u i)) ↔
      P = tensor (fun i => P.map (fun u => u i)) := by
  let Q := tensor (fun i => P.map (fun u => u i))
  have hpos (x : X → Y) (hx : 0 < P.pmf x) (i : X) :
      0 < mass P (fun u => u i) x := hx.trans_le (le_mass P _ _)
  have hp (x : X → Y) (hx : 0 < P.pmf x) : 0 < Q.pmf x :=
    prod_pos fun i _ => hpos x hx i
  have hac : AbsCont P Q := by
    intro x hx
    exact le_antisymm (le_of_not_gt fun e => (hp x e).ne' hx) (P.nonneg _)
  rw [← klDivergence_eq_zero_iff P Q hac]
  have eq : klDivergence P Q =
      (∑ i, shannonEntropy (P.map (fun u => u i))) - shannonEntropy P := by
    simp_rw [entropy P]
    rw [sum_comm,shannonEntropy,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rcases (P.nonneg x).eq_or_lt with h|h
    · simp [← h,negPLogP]
    rw [negPLogP,if_neg h.not_ge,if_neg h.not_ge,← mul_sum,sum_neg_distrib]
    unfold log2
    rw [Real.log_div h.ne' (hp x h).ne',← Finset.sum_div]
    have hq : Real.log (Q.pmf x) = ∑ i, Real.log (mass P (fun u => u i) x) :=
      Real.log_prod (fun i _ => (hpos x h i).ne')
    rw [hq]
    ring
  rw [eq,sub_eq_zero,eq_comm]

def take (S : Finset (Fin n)) (x : Fin n → Fin k) (i : S) := x i.val

lemma product_src (P : ProbDist (Fin n → Fin k)) :
    D.independent (subsetEntropyVec P) ↔
      P.map (take D.src) = tensor (fun i : D.src => P.map (fun x => x i.val)) := by
  have hm (i : Fin n) : subsetEntropyVec P {i} = shannonEntropy (P.map (fun x => x i)) := by
    apply Known.MapEntropy.entropy_map_eq_of_ker
    intro x y
    simp [funext_iff]
  rw [System.independent,← sum_attach D.src]
  change shannonEntropy (P.map (take D.src)) = ∑ i : D.src, subsetEntropyVec P {i.val} ↔ _
  simp_rw [hm]
  have h := product_iff (P.map (take D.src))
  simp_rw [map_comp_eq] at h
  exact h
end Samples

open Lean in
run_cmd do
  for n in #[``Samples.prob_ext, ``Samples.tensor, ``Samples.tensor_map, ``Samples.marginal, ``Samples.product_iff, ``Samples.take, ``Samples.product_src] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Screening
end
