import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TieData

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open Filter



variable (b c d : ℝ)

lemma receiver_score (i : Four) :
    prob (amps b c d) (direction b c d) i =
      prob (amps b c d) (center b c d) i * score b c d i := by
  fin_cases i <;> simp [prob,amps,center,score,direction,mass,even,odd] <;> ring

set_option maxHeartbeats 3000000 in
lemma env_score (i j : Four) :
    (∑ k, (entry (amps b c d) (center b c d) i k * scoreEnv b c d k j +
      scoreEnv b c d i k * entry (amps b c d) (center b c d) k j)) =
        2 * entry (amps b c d) (direction b c d) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [entry,scoreEnv,Fin.sum_univ_four,chi,amps,center,score,direction,mass,even,odd] <;>
    ring

set_option maxHeartbeats 1500000 in
lemma equal_score :
    2 * (∑ i, ∑ j, entry (amps b c d) (direction b c d) j i * scoreEnv b c d j i) =
      ∑ i, prob (amps b c d) (direction b c d) i * score b c d i := by
  simp [entry,prob,scoreEnv,Fin.sum_univ_four,chi,amps,score,direction,mass,odd]
  ring

open Lean in
run_cmd do
  for n in #[``receiver_score, ``env_score, ``equal_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Tie
end
