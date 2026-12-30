import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.GapPositive
import InfoTheory.Known.Channels
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Known
namespace Binary
theorem other (P : ProbDist Bool) : P.pmf false = 1 - P.pmf true := by
  have h := P.sum_one
  simp at h
  linarith

theorem entropy (P : ProbDist Bool) : shannonEntropy P = binaryEntropy (P.pmf true) := by
  simp [shannonEntropy,binaryEntropy,other P]

theorem through_bsc {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (P : ProbDist Bool) :
    ((bsc p hp hp').joint P).snd.pmf true = mix p (P.pmf true) := by
  rw [joint_snd_pmf]
  simp [bsc,other P,mix]
  ring

def bits (e p x : ℝ) := (1-e)*binaryEntropy x - binaryEntropy (mix p x) + binaryEntropy p

theorem difference {e p : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : ProbDist Bool) :
    (bec e he he').mutualInfo P - (bsc p hp hp').mutualInfo P = bits e p (P.pmf true) := by
  rw [bec_mutualInfo,bsc_mutualInfo,entropy,entropy,through_bsc]
  unfold bits
  ring

theorem more_capable {e p : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (hp : p ∈ Ioo (0:ℝ) (1/2)) (ht : 4*p*(1-p) < e) (hb : e < binaryEntropy p)
    (P : ProbDist Bool) (hP : P.pmf true ∈ Ioo (0:ℝ) 1) :
    (bsc p hp.1.le (by linarith [hp.2])).mutualInfo P <
    (bec e he he'.le).mutualInfo P := by
  have h₁ : p ≤ 1 := by linarith [hp.2]
  have h₂ := mix_mem hp hP
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [binaryEntropy_eq_binEntropy_div hp.1.le h₁,lt_div_iff₀ hl] at hb
  have ht' := div_pos (gap_positive hp ht he' hb _ hP) hl
  rw [← sub_pos,difference]
  unfold bits
  rw [binaryEntropy_eq_binEntropy_div hp.1.le h₁,
    binaryEntropy_eq_binEntropy_div hP.1.le hP.2.le,binaryEntropy_eq_binEntropy_div h₂.1.le h₂.2.le]
  unfold gap at ht'
  convert ht' using 1
  ring

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.other, ``Binary.entropy, ``Binary.through_bsc, ``Binary.difference, ``Binary.more_capable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
