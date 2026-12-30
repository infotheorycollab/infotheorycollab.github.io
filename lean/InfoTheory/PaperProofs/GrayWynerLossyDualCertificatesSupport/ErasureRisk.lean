import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.TimeShare
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.DiagonalWeights
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Known Bridge
namespace Binary

def err (r : Bool → ℝ) := min (r true) (r false)

theorem err_properties {r : Bool → ℝ} (hr : r ∈ simplex Bool) :
    err r ∈ Icc (0:ℝ) (1/2) ∧ (r = law (err r) ∨ r = law (1-err r)) := by
  have hs := hr.2
  simp at hs
  refine ⟨⟨le_min (hr.1 _) (hr.1 _),?_⟩,?_⟩
  · unfold err
    rcases le_total (r true) (r false) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · unfold err
    rcases le_total (r true) (r false) with h|h
    · rw [min_eq_left h]
      left
      funext b
      cases b <;> simp [law] <;> linarith
    · rw [min_eq_right h]
      right
      funext b
      cases b <;> simp [law] <;> linarith

variable {e : ℝ} (he : e ∈ Icc (0:ℝ) 1)

theorem risk_lower {r : Bool → ℝ} (hr : r ∈ simplex Bool) :
    e * err r ≤ (E he).e r := by
  obtain ⟨g,hg⟩ := Posterior.attained (dmcRow (bec e he.1 he.2)) mismatch r
  change _ ≤ Posterior.bayes (dmcRow (bec e he.1 he.2)) mismatch r
  rw [hg]
  let f := fun z => Posterior.loss (dmcRow (bec e he.1 he.2)) mismatch r z (g z)
  have hnn (z) : 0 ≤ f z := by
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg (mul_nonneg (hr.1 x) ((dmcRow (bec e he.1 he.2) x).nonneg z))
    unfold mismatch
    split <;> norm_num
  apply le_trans _ (Finset.single_le_sum (f := f) (fun z _ => hnn z) (Finset.mem_univ none))
  unfold f Posterior.loss
  cases h : g none
  · simpa [err,dmcRow,bec,mismatch,mul_comm] using
      mul_le_mul_of_nonneg_left (min_le_left (r true) (r false)) he.1
  · simpa [err,dmcRow,bec,mismatch,mul_comm] using
      mul_le_mul_of_nonneg_left (min_le_right (r true) (r false)) he.1

theorem erasure_err {r : Bool → ℝ} (hr : r ∈ simplex Bool) :
    (E he).H r = e*binaryEntropy (err r) := by
  obtain ⟨hx,h⟩ := err_properties hr
  have hu : err r ∈ Icc (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2]⟩
  rcases h with h|h
  · exact (congrArg (E he).H h).trans (erasure_H he hu)
  · rw [binaryEntropy_symm (err r)]
    exact (congrArg (E he).H h).trans (erasure_H he (flip hu))

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.err_properties, ``Binary.risk_lower, ``Binary.erasure_err] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
