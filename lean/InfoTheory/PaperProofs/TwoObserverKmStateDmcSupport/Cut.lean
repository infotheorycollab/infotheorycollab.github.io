import InfoTheory.Bridge.UniversalCoding
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Fano

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer
open InfoTheory.Problems.TwoObserverDmcCapacity

variable {G : Type} [Fintype G] [AddCommGroup G] {n M K L : ℕ}

theorem message_entropy {A : Type} [Fintype A] [Nonempty A] (ν : ProbDist G) :
    H (sampleLaw (ProbDist.uniform : ProbDist A) ν) input = log2 (Fintype.card A) := by
  let P := (ProbDist.uniform : ProbDist A)
  let T := (ProbDist.uniform : ProbDist G)
  change shannonEntropy (((P.prod ν).prod T).map (Prod.fst ∘ Prod.fst)) = _
  rw [← map_comp_eq, Known.Operational.map_fst_eq_fst]
  have e : ((P.prod ν).prod T).fst = P.prod ν := by
    apply Known.Operational.probDist_eq_of_pmf
    intro a
    simp [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, T.sum_one]
  rw [Known.Operational.map_fst_eq_fst, e, shannonEntropy_prod_fst, shannonEntropy_uniform]

theorem finite_cut [NeZero M] [NeZero K] [NeZero L] (ν : ProbDist G)
    (enc : Fin M → Word G n) (obs₁ : Word G n → Fin K) (obs₂ : Word (G × G) n → Fin L)
    (dec : Fin K × Fin L → Fin M) :
    log2 M - 1 - twoObserverAvgError (km ν) n M K L enc obs₁ obs₂ dec * log2 M ≤
      min (log2 L) (n * (log2 (Fintype.card G) - shannonEntropy ν) + log2 K) := by
  let P := (ProbDist.uniform : ProbDist (Fin M))
  let N := iidDist ν n
  let R := sampleLaw P N
  let Y := received enc obs₁ obs₂
  have hf := fano R input Y dec
  rw [message_entropy, Fintype.card_fin, ← error_identity] at hf
  have he := channel_state P N enc obs₁ (unzipObs obs₂)
  let u : Sample (Fin M) (Word G n) → Fin K := obs₁ ∘ (pad + noise)
  let v : Sample (Fin M) (Word G n) → Fin L := unzipObs obs₂ ∘ pair pad ((enc ∘ input) + noise)
  have hu : H R u ≤ log2 K := by
    simpa only [H,Fintype.card_fin] using shannonEntropy_le_log2_card (R.map u)
  have hv : H R v ≤ log2 L := by
    simpa only [H,Fintype.card_fin] using shannonEntropy_le_log2_card (R.map v)
  obtain ⟨h₁,h₂,_⟩ := cuts he
  refine hf.trans (le_min (h₁.trans hv) ?_)
  rw [he.additive, noise_entropy, shannonEntropy_iidDist] at h₂
  have hb := H_word (G := G) (n := n) R ((enc ∘ input) + noise)
  refine h₂.trans ?_
  rw [mul_sub]
  exact add_le_add (sub_le_sub hb le_rfl) ((given_le_H _ _ _).trans hu)

open Lean in
run_cmd do
  for n in #[``message_entropy, ``finite_cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
