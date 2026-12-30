import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Surrogate

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Known.Operational
namespace Coupling
variable {G : Type} [Fintype G] [AddCommGroup G]

/-- The variables are ordered Z,X,T at input and Z,T,A at output. -/
def relabel (G : Type) [AddCommGroup G] : (G × G × G) ≃ (G × G × G) where
  toFun p := (p.1,p.2.2,p.2.1 + (p.2.2 + p.1))
  invFun p := (p.1,p.2.2 - (p.2.1 + p.1),p.2.1)
  left_inv p := by simp
  right_inv p := by simp

def joint (X N : ProbDist G) :=
  (N.prod (X.prod (ProbDist.uniform : ProbDist G))).map (relabel G)

lemma noise_marginal (X N : ProbDist G) : (joint X N).fst = N := by
  rw [joint,← map_fst_eq_fst,map_comp_eq]
  change (N.prod (X.prod (ProbDist.uniform : ProbDist G))).map Prod.fst = N
  rw [map_fst_eq_fst]
  refine probDist_eq_of_pmf fun z => ?_
  change (∑ y, N.pmf z * (X.prod (ProbDist.uniform : ProbDist G)).pmf y) = _
  rw [← Finset.mul_sum,ProbDist.sum_one,mul_one]

theorem information_deficit (X N : ProbDist G) :
    mutualInfo (joint X N) ≤ log2 (Fintype.card G) - shannonEntropy X := by
  have hs := shannonEntropy_le_log2_card (joint X N).snd
  have hl : log2 (Fintype.card (G × G)) = 2 * log2 (Fintype.card G) := by
    rw [Fintype.card_prod,Nat.cast_mul,← sq]
    unfold log2
    rw [Real.log_pow]
    push_cast
    ring
  rw [hl] at hs
  have hj : shannonEntropy (joint X N) =
      shannonEntropy N + (shannonEntropy X + log2 (Fintype.card G)) := by
    rw [joint,shannonEntropy_map_equiv,shannonEntropy_prod,shannonEntropy_prod,
      shannonEntropy_uniform]
  rw [mutualInfo,noise_marginal,hj]
  linarith

end Coupling

open Lean in
run_cmd do
  for n in #[``Coupling.noise_marginal, ``Coupling.information_deficit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
