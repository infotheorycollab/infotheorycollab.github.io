import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Capable
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Layers
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Known Bridge Set
namespace Binary

def mismatch (x y : Bool) : ℝ := if x = y then 0 else 1

def law (x : ℝ) (b : Bool) := if b then x else 1-x

theorem law_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : law x ∈ simplex Bool := by
  constructor
  · intro b
    cases b
    · exact sub_nonneg.mpr hx.2
    · exact hx.1
  · simp [law]

def E {e : ℝ} (h : e ∈ Icc (0:ℝ) 1) := Layer.ofChannel (dmcRow (bec e h.1 h.2)) mismatch
def S {p : ℝ} (h : p ∈ Icc (0:ℝ) 1) := Layer.ofChannel (dmcRow (bsc p h.1 h.2)) mismatch

theorem conditional {Z : Type} [Fintype Z] (K : DMC Bool Z) (P : ProbDist Bool) :
    Posterior.entropy (dmcRow K) P.pmf = binaryEntropy (P.pmf true) - K.mutualInfo P := by
  change condEntropy (K.joint P) = _
  unfold condEntropy DMC.mutualInfo mutualInfo
  rw [shannonEntropy_joint_fst,entropy P]
  ring

variable {p e x : ℝ} (he : e ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1)

include hx in
theorem erasure_H : (E he).H (law x) = e*binaryEntropy x := by
  let P : ProbDist Bool := ⟨law x,(law_mem hx).1,(law_mem hx).2⟩
  change Posterior.entropy (dmcRow (bec e he.1 he.2)) P.pmf = _
  rw [conditional,bec_mutualInfo,entropy]
  change binaryEntropy x - (1-e)*binaryEntropy x = _
  ring

include hx in
theorem crossover_H : (S hp).H (law x) =
    binaryEntropy x + binaryEntropy p - binaryEntropy (mix p x) := by
  let P : ProbDist Bool := ⟨law x,(law_mem hx).1,(law_mem hx).2⟩
  change Posterior.entropy (dmcRow (bsc p hp.1 hp.2)) P.pmf = _
  rw [conditional,bsc_mutualInfo,entropy,through_bsc]
  change binaryEntropy x - (binaryEntropy (mix p x) - binaryEntropy p) = _
  ring

theorem erasure_cost (b : Bool) :
    (E he).e (law x) ≤ e * law x (!b) := by
  refine (Posterior.bayes_le (dmcRow (bec e he.1 he.2)) mismatch (law x)
    (fun z => z.getD b)).trans ?_
  cases b <;> simp [Posterior.risk,Posterior.loss,Fintype.sum_option,
    dmcRow,bec,mismatch,law] <;> linarith

theorem crossover_cost (b : Bool) :
    (S hp).e (law x) ≤ law x (!b) := by
  refine (Posterior.bayes_le (dmcRow (bsc p hp.1 hp.2)) mismatch (law x)
    (fun _ => b)).trans ?_
  cases b <;> simp [Posterior.risk,Posterior.loss,dmcRow,bsc,mismatch,law] <;> linarith

theorem crossover_side : (S hp).e (law x) ≤ p := by
  refine (Posterior.bayes_le (dmcRow (bsc p hp.1 hp.2)) mismatch (law x) id).trans ?_
  simp [Posterior.risk,Posterior.loss,dmcRow,bsc,mismatch,law]
  linarith

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.law_mem, ``Binary.conditional, ``Binary.erasure_H, ``Binary.crossover_H, ``Binary.erasure_cost, ``Binary.crossover_cost, ``Binary.crossover_side] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
