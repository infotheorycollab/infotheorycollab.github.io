import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.CompactLaw
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.FiniteMap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open scoped Classical
variable {α β γ G : Type} [Fintype α] [Fintype β]

def groupLaw (P : ProbDist α) : GroupPMF α where
  pmf := P.pmf
  nonneg := P.nonneg
  summable := hasSum_fintype _ |>.summable
  tsum_one := by rw [tsum_fintype]; exact P.sum_one

def pushLaw (P : ProbDist α) (e : α → G) := (groupLaw P).map e

theorem push_mass (P : ProbDist α) (e : α → G) (z : G) :
    (pushLaw P e).pmf z = ∑ i, if e i = z then P.pmf i else 0 :=
  tsum_fintype _

theorem push_entropy (P : ProbDist α) {e : α → G} (he : Function.Injective e) :
    (pushLaw P e).entropy = nats P := by
  rw [pushLaw,GroupPMF.entropy_map_of_injOn _ _ he.injOn,nats_formula,
    GroupPMF.entropy,tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => GroupPMF.entTerm_eq_negMulLog (P.nonneg i)

theorem push_comp (P : ProbDist α) (e : α → G) (f : G → γ) :
    (pushLaw P e).map f = pushLaw P (f ∘ e) := by
  have hs : (groupLaw P).support ⊆ (Finset.univ : Finset α) :=
    fun i _ => Finset.mem_univ i
  apply GroupPMF.ext
  intro z
  unfold pushLaw
  rw [map_mass (map_supp hs e)]
  have h := map_expect hs e (fun x => if f x = z then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [h]
  exact (push_mass P _ z).symm

theorem push_finite_map (P : ProbDist α) (f : α → β) (e : β → G) :
    pushLaw (P.map f) e = pushLaw P (e ∘ f) := by
  rw [← push_comp]
  have h : groupLaw (P.map f) = pushLaw P f := by
    apply GroupPMF.ext
    intro z
    exact (push_mass P _ z).symm
  exact congrArg (GroupPMF.map e) h

open Lean in
run_cmd do
  for n in #[``groupLaw, ``pushLaw, ``push_mass, ``push_entropy, ``push_comp, ``push_finite_map] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
