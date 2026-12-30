import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.OrLaw
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Block

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
open Structure OrLaw
open scoped Classical

namespace OrLaw
variable {p d : ℝ}
def triple (h : Params p d) : ProbDist Triple := (rho h).map (fun i => (join i,i))

lemma triple_fst (h : Params p d) : (triple h).fst.pmf true = p := by
  simp [triple,ProbDist.fst,ProbDist.map,join,rho,Fintype.sum_prod_type]
  ring

lemma triple_snd (h : Params p d) : (triple h).snd = rho h := by
  unfold triple ProbDist.snd
  congr 1
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [ProbDist.map,join,Fintype.sum_prod_type] <;> rfl

lemma triple_cost (h : Params p d) : cost (triple h) = 2*d := by
  simp [cost,triple,ProbDist.map,join,rho,Fintype.sum_prod_type]
  ring

lemma rho_mi (h : Params p d) : mutualInfo (rho h) =
    2*binaryEntropy (p-d) - (negPLogP (1-p)+negPLogP d+negPLogP d+negPLogP (p-2*d)) := by
  have ha : (rho h).fst.pmf true = p-d := by simp [ProbDist.fst,rho];ring
  have hb : (rho h).snd.pmf true = p-d := by simp [ProbDist.snd,rho];ring
  rw [mutualInfo,H_bool,H_bool,ha,hb]
  simp [shannonEntropy,rho,Fintype.sum_prod_type]
  ring
end OrLaw

theorem or_phi {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/4) :
    ∃ P : ProbDist Triple, P.fst.pmf true = 1/2 ∧
      mutualInfo P.snd = 2*binaryEntropy (1/2-d) -
        (negPLogP (1/2) + negPLogP d + negPLogP d + negPLogP (1/2-2*d)) ∧
      cost P = 2*d := by
  have h : Params (1/2) d := ⟨by linarith,le_rfl,hd⟩
  refine ⟨triple h,triple_fst h,?_,triple_cost h⟩
  rw [triple_snd,rho_mi,show 1-(1:ℝ)/2 = 1/2 by norm_num]

open Lean in
run_cmd do
  for n in #[``or_phi] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Global
end
