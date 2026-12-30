import InfoTheory.Known.Operational
import InfoTheory.Problems.TwoObserverDmcCapacity
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Block

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer
open InfoTheory.Problems.TwoObserverDmcCapacity

variable {Ω A B G : Type} [Fintype Ω] [Fintype A] [Fintype B]
  [Fintype G] [AddCommGroup G] {n M K L : ℕ}

def err (P : ProbDist Ω) (m : Ω → A) (y : Ω → B) (g : B → A) :=
  ∑ i, if g (y i) ≠ m i then P.pmf i else 0

private theorem err_push (P : ProbDist Ω) (m : Ω → A) (y : Ω → B) (g : B → A) :
    estErrorProb (P.map (pair m y)) g = err P m y g := by
  let bad : A × B → ℝ := fun z => if g z.2 ≠ z.1 then 1 else 0
  have h : estErrorProb (P.map (pair m y)) g =
      ∑ z, (P.map (pair m y)).pmf z * bad z := by simp [bad, estErrorProb, mul_ite]
  rw [h, ← sum_pmf_mul_comp]
  simp [err, bad, pair, mul_ite]

theorem fano [Nonempty A] (P : ProbDist Ω) (m : Ω → A) (y : Ω → B) (g : B → A) :
    H P m - 1 - err P m y g * log2 (Fintype.card A) ≤ info P m y := by
  let Q := P.map (pair m y)
  have h := fano_inequality_card Q g
  have hb := binaryEntropy_le_one (estErrorProb_nonneg Q g) (estErrorProb_le_one Q g)
  have he : condEntropy Q = given P m y := by
    unfold condEntropy given H
    rw [← Known.Operational.map_snd_eq_snd]
    dsimp only [Q]
    rw [map_comp_eq]
    rfl
  rw [he, show estErrorProb Q g = err P m y g from err_push P m y g] at h
  rw [show estErrorProb Q g = err P m y g from err_push P m y g] at hb
  rw [info_eq]
  linarith

def unzipObs (obs : Word (G × G) n → Fin L) (w : Word G n × Word G n) :=
  obs (fun i => (w.1 i,w.2 i))

def received (enc : Fin M → Word G n) (obs₁ : Word G n → Fin K)
    (obs₂ : Word (G × G) n → Fin L) : Sample (Fin M) (Word G n) → Fin K × Fin L :=
  pair (obs₁ ∘ (pad + noise)) (unzipObs obs₂ ∘ pair pad ((enc ∘ input) + noise))

theorem error_identity [NeZero M] (ν : ProbDist G) (enc : Fin M → Word G n)
    (obs₁ : Word G n → Fin K) (obs₂ : Word (G × G) n → Fin L)
    (dec : Fin K × Fin L → Fin M) :
    twoObserverAvgError (km ν) n M K L enc obs₁ obs₂ dec =
      err (sampleLaw (ProbDist.uniform : ProbDist (Fin M)) (iidDist ν n))
        input (received enc obs₁ obs₂) dec := by
  rw [twoObserverAvgError, if_neg (NeZero.ne M)]
  unfold err
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  let test (y : Word (G × G × G) n) : ℝ :=
    if dec (obs₁ (fun i => (y i).1),obs₂ (fun i => (y i).2)) ≠ m then 1 else 0
  have h := block_expectation ν (enc m) test
  simp only [test, mul_ite, mul_one, mul_zero] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [sampleLaw, ProbDist.prod, input, received, noise, pad, pair,
    Function.comp_apply, unzipObs, Pi.add_apply, observed, mul_ite, mul_zero, mul_assoc]
  simp [ProbDist.uniform]
  rfl

open Lean in
run_cmd do
  for n in #[``fano, ``error_identity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
