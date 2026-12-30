import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.DiagonalExact
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Known Bridge Operational
namespace Binary

theorem diagonal {e p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (hlt : 4*p*(1-p) < e)
    (hle : e ≤ binaryEntropy p)
    (he : e ∈ Icc (0:ℝ) 1) (hu : p ∈ Icc (0:ℝ) 1)
    (ach : Achievability fair (erasure he) (crossover hu) mismatch mismatch)
    (ha : WZConverse fair (erasure he) mismatch) (hb : WZBinary hu) :
    p < e/2 ∧ (∃! c, c ∈ Ioo 0 p ∧ tangent p c = 0) ∧
    (∀ c ∈ Ioo 0 p, tangent p c = 0 →
      transitionWeight e p c ∈ Ioo (0:ℝ) 1 ∧ threshold e p c ∈ Ioo c p ∧
      (1-binaryEntropy p ≤ (1-e)*(1-binaryEntropy c) →
        ∀ D ∈ Icc 0 (threshold e p c),
          result he hu D (sInf (one fair (crossover hu) mismatch D)))) ∧
    (∀ D ∈ Icc p (e/2), result he hu D (sInf (one fair (erasure he) mismatch D)) ∧
      sInf (one fair (erasure he) mismatch D) = e*(1-binaryEntropy (D/e))) ∧
    ∀ D, e/2 ≤ D → result he hu D 0 := by
  have h : p < e/2 := by nlinarith [mul_pos hp.1 (sub_pos.mpr hp.2)]
  have h₀ : 0 < e := by linarith [hp.1]
  have h₁ : e < 1 := hle.trans_lt (by
    rw [← binaryEntropy_half]
    exact binaryEntropy_strictMonoOn ⟨hp.1.le,hp.2.le⟩ ⟨half.1,le_rfl⟩ hp.2)
  refine ⟨h,root hp,?_,?_,fun _ hd => free he hu ach (h.le.trans hd) hd⟩
  · intro c hc ht
    obtain ⟨hw,hs,_⟩ := thresholds hc h h₁
    exact ⟨hw,hs,fun hk _ hd => small_distortion he hu ach hb hp h h₁ hc ht hd hk⟩
  · intro D hd
    obtain ⟨hr,heq⟩ := large_distortion he hu ach ha h₀ hd.1 hd.2
    exact ⟨heq.symm ▸ hr,heq⟩

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.diagonal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
