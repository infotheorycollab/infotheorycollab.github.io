import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Capable
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PrefixInformation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Known Bridge Set
namespace Binary

theorem reflect (e p x : ℝ) : bits e p (1-x) = bits e p x := by
  have h (t : ℝ) : binaryEntropy (1-t) = binaryEntropy t := by
    simp [binaryEntropy,add_comm]
  unfold bits
  rw [show mix p (1-x) = 1-mix p x by unfold mix; ring,h,h]

theorem split {e p t : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (dmcComp (bsc t ht ht') (bec e he he')).mutualInfo ProbDist.uniform -
    (dmcComp (bsc t ht ht') (bsc p hp hp')).mutualInfo ProbDist.uniform =
      bits e p (1/2) - bits e p t := by
  rw [prefix_information,prefix_information,sub_sub_sub_comm,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,difference,bsc_joint_uniform_snd_pmf]
  simp [dmcRow,bsc,ProbDist.uniform,reflect]
  ring

/-- Every auxiliary input inducing the uniform source is a test for
the less-noisy comparison at this fixed prior. -/
def lessNoisy {Y Z : Type} [Fintype Y] [Fintype Z] (W : DMC Bool Y) (V : DMC Bool Z) :=
  ∀ (A : Type) [Fintype A] (P : ProbDist A) (K : DMC A Bool),
    (∀ x, (K.joint P).snd.pmf x = 1/2) →
    (dmcComp K V).mutualInfo P ≤ (dmcComp K W).mutualInfo P

theorem incomparable {e p : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h₀ : 0 < bits e p (1/2)) (h₁ : bits e p (1/2) - bits e p (2/5) < 0) :
    ¬ lessNoisy (bec e he he') (bsc p hp hp') ∧
    ¬ lessNoisy (bsc p hp hp') (bec e he he') := by
  constructor
  · intro h
    have ht : (0:ℝ) ≤ 2/5 := by norm_num
    have hs : (2:ℝ)/5 ≤ 1 := by norm_num
    have hk := h Bool ProbDist.uniform (bsc (2/5) ht hs) (bsc_joint_uniform_snd_pmf ht hs)
    exact h₁.not_ge ((split he he' hp hp' ht hs) ▸ sub_nonneg.mpr hk)
  · intro h
    have hk := h Bool ProbDist.uniform (bsc 0 le_rfl zero_le_one)
      (bsc_joint_uniform_snd_pmf le_rfl zero_le_one)
    have hz : bits e p 0 = 0 := by
      simp [bits,mix,binaryEntropy,negPLogP,log2]
    have hu := sub_nonpos.mpr hk
    rw [split,hz,sub_zero] at hu
    exact h₀.not_ge hu

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.reflect, ``Binary.split, ``Binary.incomparable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
