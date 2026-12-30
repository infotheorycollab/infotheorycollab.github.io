import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Known.EntropyRegion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open scoped Classical
open Finset
variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]

def fiber (P : ProbDist Ω) (f : Ω → I) (i : I) : ProbDist Ω :=
  if hz : (P.map f).pmf i = 0 then P else
    { pmf := fun x => (if f x = i then P.pmf x else 0) / (P.map f).pmf i
      nonneg := fun x => div_nonneg (by split;exact P.nonneg _;exact le_rfl) ((P.map f).nonneg _)
      sum_one := by
        rw [← sum_div]
        exact div_self hz }

lemma fiber_weight (P : ProbDist Ω) (f : Ω → I) (i : I) (x : Ω) :
    (P.map f).pmf i * (fiber P f i).pmf x = if f x = i then P.pmf x else 0 := by
  unfold fiber
  split
  · rename_i hz
    rw [hz,zero_mul]
    have hn (y : Ω) (_ : y ∈ univ) : 0 ≤ if f y = i then P.pmf y else 0 := by
      split; exact P.nonneg _; exact le_rfl
    exact le_antisymm (hn x (mem_univ _)) ((single_le_sum hn (mem_univ x)).trans hz.le)
  · rename_i hn
    exact mul_div_cancel₀ _ hn

lemma fiber_pair (P : ProbDist Ω) (f : Ω → I) (g : Ω → J) (i : I) (j : J) :
    (P.map (fun x => (f x,g x))).pmf (i,j) =
      (P.map f).pmf i * ((fiber P f i).map g).pmf j := by
  simp only [ProbDist.map, Prod.mk.injEq]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  have h := fiber_weight P f i x
  simp only [ProbDist.map] at h
  rw [mul_ite,h]
  by_cases he : f x = i <;> simp [he]

lemma fiber_entropy (P : ProbDist Ω) (f : Ω → I) (g : Ω → J) :
    shannonEntropy (P.map (fun x => (f x,g x))) - shannonEntropy (P.map f) =
      ∑ i, (P.map f).pmf i * shannonEntropy ((fiber P f i).map g) := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [fiber_pair P f g i,Bridge.negPLogP_mul ((P.map f).nonneg i)
    (((fiber P f i).map g).nonneg _)]
  rw [sum_add_distrib,← mul_sum,← sum_mul,ProbDist.sum_one,one_mul,add_sub_cancel_right]

open Lean in
run_cmd do
  for n in #[``fiber, ``fiber_weight, ``fiber_pair, ``fiber_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
