import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Quantitative
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Rational

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity
open MultiReceiverWiretapXorEve.Shearer
namespace Binary
open Frontier

abbrev Alphabet := Fin 2

theorem complement (P : ProbDist Alphabet) : P.pmf 0 = 1-P.pmf 1 := by
  have h := P.sum_one
  rw [Fin.sum_univ_two] at h
  linarith

theorem entropy (P : ProbDist Alphabet) : shannonEntropy P = binaryEntropy (P.pmf 1) := by
  rw [shannonEntropy,Fin.sum_univ_two,complement,binaryEntropy,add_comm]

lemma convolve (ν P : ProbDist Alphabet) :
    cost ν P = mglFun (ν.pmf 1) (shannonEntropy P) := by
  have he : P.pmf 1 ≤ 1 := by linarith [complement P,P.nonneg 0]
  unfold cost H
  rw [entropy,entropy P,mglFun_binaryEntropy _ (P.nonneg _) he]
  congr 1
  simp [ProbDist.map,ProbDist.prod,Fintype.sum_prod_type,Fin.sum_univ_two,
    show (1:Alphabet)+1=0 by decide,complement P,complement ν,binaryConv]
  ring

theorem hull_eq (ν : ProbDist Alphabet) : hull ν = binaryHull (ν.pmf 1) := by
  unfold hull binaryHull
  congr 1
  ext z
  constructor
  · rintro ⟨P,rfl⟩
    refine ⟨shannonEntropy P,⟨shannonEntropy_nonneg _,?_⟩,?_⟩
    · rw [entropy]
      exact binaryEntropy_le_one (P.nonneg _) (by linarith [complement P,P.nonneg 0])
    unfold vector
    rw [convolve]
  rintro ⟨u,hu,rfl⟩
  let p := invBinaryEntropy u
  have hp : 0 ≤ p := (invBinaryEntropy_mem_Icc hu.1 hu.2).1
  have hp' : p ≤ 1 := by unfold p; linarith [(invBinaryEntropy_mem_Icc hu.1 hu.2).2]
  let P : ProbDist Alphabet := ⟨fun a => if a=1 then p else 1-p,
    fun i => by split <;> linarith,by rw [Fin.sum_univ_two];norm_num⟩
  have he : shannonEntropy P = u := by
    rw [entropy]
    change binaryEntropy p = u
    exact binaryEntropy_invBinaryEntropy hu.1 hu.2
  exact ⟨P,by unfold vector;rw [convolve,he]⟩

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.hull_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
