import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Conditioning
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Realization
import InfoTheory.Bridge.CoverThomas
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset Bridge
namespace Posterior
variable {X Z I : Type} [Fintype X] [Fintype Z] [Fintype I]

theorem same {P Q : ProbDist X} (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  have he := funext h
  cases P; cases Q; cases he; rfl

theorem drop (P : ProbDist (X × Z)) : P.snd = P.map Prod.snd := by
  classical
  apply same
  intro z
  simp [ProbDist.snd,ProbDist.map,Fintype.sum_prod_type]

theorem cmi (P : ProbDist (X × I × Z)) :
    condMutualInfo P = condEntropy (P.map (fun t => (t.1,t.2.2))) - condEntropy P := by
  unfold condMutualInfo condEntropy
  simp only [drop,map_comp_eq,Function.comp_def]
  ring

theorem marginal (P : ProbDist (X × I × Z)) (x : X) (z : Z) :
    (P.map (fun t => (t.1,t.2.2))).pmf (x,z) = ∑ i, P.pmf (x,i,z) := by
  classical
  simp [ProbDist.map,Fintype.sum_prod_type,ite_and]

theorem info_average (P : ProbDist (X × I × Z)) (W : X → ProbDist Z)
    {q : X → ℝ} (hq : q ∈ simplex X)
    (w : I → ℝ) (r : I → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, r i ∈ simplex X)
    (hm : ∀ x, ∑ i, w i * r i x = q x)
    (h : ∀ x i z, P.pmf (x,i,z) = w i * (r i x * (W x).pmf z)) :
    condMutualInfo P = entropy W q - ∑ i, w i * entropy W (r i) := by
  have he : P.map (fun t => (t.1,t.2.2)) = joint W hq := by
    apply same
    rintro ⟨x,z⟩
    rw [marginal]
    simp only [h,← mul_assoc,← sum_mul,hm,joint]
  rw [cmi,he,given P W w r hw hr h,entropy_joint W hq]

end Posterior

open Lean in
run_cmd do
  for n in #[``Posterior.drop, ``Posterior.cmi, ``Posterior.marginal, ``Posterior.info_average] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
