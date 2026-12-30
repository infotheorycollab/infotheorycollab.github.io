import InfoTheory.Known.Operational
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Conditional

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Known.Operational
namespace Frontier
variable {G Ω A B : Type} [Fintype G] [AddCommGroup G] [Fintype Ω] [Fintype A] [Fintype B]

def cost (ν P : ProbDist G) := H (ν.prod P) (fun z => z.2 + z.1)
def vector (ν P : ProbDist G) : ℝ × ℝ := (cost ν P,cost ν P - shannonEntropy P)
def hull (ν : ProbDist G) := convexHull ℝ (Set.range (vector ν))

lemma map_right (N : ProbDist A) (P : ProbDist Ω) (x : Ω → B) :
    (N.prod P).map (fun z => (z.1,x z.2)) = N.prod (P.map x) := by
  apply probDist_eq_of_pmf
  rintro ⟨a,b⟩
  simp [ProbDist.map,ProbDist.prod,Fintype.sum_prod_type,Prod.mk.injEq,
    ite_and,Finset.mul_sum,mul_ite]

lemma map_second (N : ProbDist A) (P : ProbDist Ω) (x : Ω → B) :
    (N.prod P).map (x ∘ Prod.snd) = P.map x := by
  rw [← map_comp_eq,map_snd_eq_snd]
  have e : (N.prod P).snd = P := by
    refine probDist_eq_of_pmf fun b => ?_
    change (∑ a,N.pmf a * P.pmf b) = _
    rw [← Finset.sum_mul,N.sum_one,one_mul]
  rw [e]

lemma entropy_cost (ν : ProbDist G) (P : ProbDist Ω) (t : Ω → G) :
    H (ν.prod P) (fun z => t z.2 + z.1) = cost ν (P.map t) := by
  unfold cost H
  rw [← map_right,map_comp_eq]
  rfl

lemma sliced (N : ProbDist A) (P : ProbDist Ω) (b : Ω → B)
    (i : B) (hi : (P.map b).pmf i ≠ 0) :
    slice (N.prod P) (b ∘ Prod.snd) i = N.prod (slice P b i) := by
  refine probDist_eq_of_pmf fun z => ?_
  apply mul_left_cancel₀ hi
  conv_lhs => lhs; rw [← map_second N P b]
  rw [slice_weight]
  change (if b z.2 = i then N.pmf z.1 * P.pmf z.2 else 0) =
    (P.map b).pmf i * (N.pmf z.1 * (slice P b i).pmf z.2)
  rw [mul_left_comm,slice_weight,mul_ite,mul_zero]

theorem hull_letter (ν : ProbDist G) (P : ProbDist Ω) (t : Ω → G) (b : Ω → B) :
    let f := given (ν.prod P) (fun z => t z.2 + z.1) (b ∘ Prod.snd)
    (f,f - given P t b) ∈ hull ν := by
  let M := fun i => (slice P b i).map t
  let w := (P.map b).pmf
  let x := fun i => vector ν (M i)
  have hm : ∑ i, w i • x i ∈ hull ν :=
    (convex_convexHull ℝ _).sum_mem (fun i _ => (P.map b).nonneg i) (P.map b).sum_one
      (fun i _ => subset_convexHull ℝ _ ⟨M i,rfl⟩)
  have hf : given (ν.prod P) (fun z => t z.2 + z.1) (b ∘ Prod.snd) =
      ∑ i, w i * cost ν (M i) := by
    rw [disintegrate,map_second]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (P.map b).pmf i = 0
    · simp [w,hi]
    rw [sliced _ _ _ _ hi,entropy_cost]
  dsimp only
  rw [hf,disintegrate P t b]
  convert hm using 1
  ext <;> simp [x,vector,Prod.fst_sum,Prod.snd_sum,mul_sub,Finset.sum_sub_distrib,w,M,H]

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.map_right, ``Frontier.sliced, ``Frontier.hull_letter] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
