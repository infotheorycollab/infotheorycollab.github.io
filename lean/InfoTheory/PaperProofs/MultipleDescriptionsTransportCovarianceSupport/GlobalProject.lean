import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalTriple
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.GlobalBase
import InfoTheory.Known.Operational
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Real Set Filter Topology

open Structure InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

open InfoTheory.Bridge InfoTheory.Known.Operational

def proj (i : Bits) : Triple := (src i,fst i,snd i)
def triple (t : Atom) := (law t).map proj

theorem project_src (t : Atom) : (triple t).fst = (law t).map src := by
  rw [← map_fst_eq_fst,triple,map_comp_eq];rfl

theorem project_mi (t : Atom) :
    mutualInfo (triple t).snd = H (law t) fst + H (law t) snd - H (law t) (pair fst snd) := by
  rw [mutualInfo,← map_fst_eq_fst,← map_snd_eq_snd (triple t).snd,
    ← map_snd_eq_snd (triple t),triple]
  simp only [map_comp_eq]
  rfl

theorem project_cost (t : Atom) :
    cost (triple t) = costs dHam fair t 3 + costs dHam fair t 4 := by
  let a := fun i : Triple => ham i.1 i.2.1
  let b := fun i : Triple => ham i.1 i.2.2
  have hm (f : Triple → ℝ) : expCost (triple t) f = expCost (law t) (f ∘ proj) := by
    simp only [expCost,triple,ProbDist.map,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [ite_mul,Function.comp]
  change _ = expCost (law t) (a ∘ proj) + expCost (law t) (b ∘ proj)
  rw [← hm,← hm]
  simp [a,b,ham,expCost,cost,Fintype.sum_prod_type]
  ring

lemma lossless (t : Atom) (he : costs dHam fair t 2 = 0) :
    given (law t) src Prod.snd = 0 := by
  change (∑ i, (law t).pmf i * ham (src i) (ctr i)) = 0 at he
  have h (i : Bits) (hi : (law t).pmf i ≠ 0) : src i = ctr i := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun j : Bits => (law t).pmf j * ham (src j) (ctr j))
      (fun j _ => mul_nonneg ((law t).nonneg j) (by unfold ham;split <;> norm_num))).mp he i
        (Finset.mem_univ i)
    by_contra hn
    simp [ham,hn,hi] at hz
  have eq : (law t).map (pair src Prod.snd) = (law t).map (pair ctr Prod.snd) := by
    exact map_congr_of_support _ (fun i hi => Prod.ext (h i hi) rfl)
  rw [given,sub_eq_zero]
  change shannonEntropy ((law t).map (pair src Prod.snd)) = _
  rw [eq]
  change H (law t) (pair ctr Prod.snd) = H (law t) Prod.snd
  apply H_eq
  intro i j
  change (ctr i,i.2) = (ctr j,j.2) ↔ i.2 = j.2
  rw [Prod.mk.injEq]
  exact and_iff_right_of_imp (fun e => congrArg (fun x : Bool × Bool × Bool => x.2.2) e)

theorem project_sum (t : Atom) (he : costs dHam fair t 2 = 0) :
    costs dHam fair t 5 = 2 - binaryEntropy (bias (triple t)) + mutualInfo (triple t).snd := by
  rw [← bias_entropy,project_src,project_mi]
  simp [costs,fair_entropy,lossless t he,H]

open Lean in
run_cmd do
  for n in #[``proj, ``triple, ``project_src, ``project_mi, ``project_cost, ``lossless, ``project_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
