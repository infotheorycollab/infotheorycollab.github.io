import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ErasureConverse
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.DiagonalLow
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.TangentRoot
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.OperationalSandwich
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Known Bridge Operational
namespace Binary

def fair : ProbDist Bool := ⟨law (1/2),(law_mem half).1,(law_mem half).2⟩
variable {p e c D : ℝ} (he : e ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)

abbrev erasure (he : e ∈ Icc (0:ℝ) 1) := dmcRow (bec e he.1 he.2)
abbrev crossover (hp : p ∈ Icc (0:ℝ) 1) := dmcRow (bsc p hp.1 hp.2)

def result (he : e ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) (D R : ℝ) :=
  sInf (rates fair (erasure he) (crossover hp) mismatch mismatch D D) = R ∧
  sInf (innerRates fair (erasure he) (crossover hp) mismatch mismatch D D) = R

/-- Wyner–Ziv, Section II, equations (25)–(27), specialized to the
doubly symmetric binary source and Hamming distortion. -/
def WZBinary (hp : p ∈ Icc (0:ℝ) 1) := ∀ c ∈ Ioo 0 p, tangent p c = 0 → ∀ D ∈ Icc 0 p,
  sInf (one fair (crossover hp) mismatch D) = low p c D

variable (ach : Achievability fair (erasure he) (crossover hp) mismatch mismatch)

include ach in
theorem small_distortion (hw : WZBinary hp) (h₀ : p ∈ Ioo (0:ℝ) (1/2))
    (h : p < e/2) (h₁ : e < 1) (hc : c ∈ Ioo 0 p) (ht : tangent p c = 0)
    (hD : D ∈ Icc 0 (threshold e p c))
    (hk : 1-binaryEntropy p ≤ (1-e)*(1-binaryEntropy c)) :
    result he hp D (sInf (one fair (crossover hp) mismatch D)) := by
  rw [hw c hc ht D ⟨hD.1,hD.2.trans (thresholds hc h h₁).2.1.2.le⟩]
  apply exact_point _ _ _ _ _ ach (low_point he hp h₀ h h₁ hc hD hk)
  intro R hR
  have hV := (project _ _ _ _ _ hR).2
  rw [← hw c hc ht D ⟨hD.1,hD.2.trans (thresholds hc h h₁).2.1.2.le⟩]
  exact csInf_le ⟨0,fun _ hy => hy.1⟩ hV

include ach in
theorem large_distortion (hw : WZConverse fair (erasure he) mismatch)
    (h₀ : 0 < e) (hD : p ≤ D) (h : D ≤ e/2) :
    result he hp D (e*(1-binaryEntropy (D/e))) ∧
    sInf (one fair (erasure he) mismatch D) = e*(1-binaryEntropy (D/e)) := by
  have hl (R) (hr : R ∈ one fair (erasure he) mismatch D) :
      e*(1-binaryEntropy (D/e)) ≤ R := by
    obtain ⟨s,hs,hk⟩ := hw D R hr
    exact (erasure_converse he h₀ h s hs).trans hk
  have ha := high_point he hp h₀ hD h
  have hm := (project _ _ _ _ _ (ach D D ha)).1
  have hc : IsLeast (one fair (erasure he) mismatch D) (e*(1-binaryEntropy (D/e))) :=
    ⟨hm,fun _ hr => hl _ hr⟩
  exact ⟨exact_point _ _ _ _ _ ach ha (fun _ hr => hl _ (project _ _ _ _ _ hr).1),hc.csInf_eq⟩

include ach in
theorem free (hD : p ≤ D) (h : e/2 ≤ D) : result he hp D 0 :=
  exact_point _ _ _ _ _ ach (zero_point he hp hD h) fun _ hr => hr.1

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.small_distortion, ``Binary.large_distortion, ``Binary.free] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
