import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianSubsolutionPerturbation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionWiring

/-! Concave secants give the one-sided limit of the coefficient for a fixed subsolution path. -/

noncomputable section

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Along one admissible path, varying bandwidth and distortion cannot lower
the limit inferior of the right derivative below its value at the limit. -/
theorem AdmissibleSubsolution.lam_liminf_ge_of_same_path {c w : ℝ} {p : ℝ × ℝ × ℝ}
    {pSeq : ℕ → ℝ × ℝ × ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hP : Tendsto pSeq atTop (𝓝 p))
    (hDomain : insert p (range pSeq) ⊆ varianceExtremaDomain)
    (sub : AdmissibleSubsolution p.1 c p.2.2 p.2.1 w)
    (v : ∀ n, AdmissibleSubsolution (pSeq n).1 c (pSeq n).2.2 (pSeq n).2.1 w)
    (hPath : ∀ n, (v n).u = sub.u) {s : ℝ} (hs : s ∈ Ioc 0 w) :
    (sub.lam s : EReal) ≤ liminf (fun n => ((v n).lam s : EReal)) atTop := by
  have hp : p ∈ varianceExtremaDomain := hDomain (mem_insert _ _)
  have hpn (n : ℕ) : pSeq n ∈ varianceExtremaDomain := hDomain (Or.inr ⟨n, rfl⟩)
  have hVs (n : ℕ) : dFn (pSeq n).1 c s < sub.u s := by
    rw [← hPath n]
    exact (v n).u_gt_d s hs
  have hAbove (r : ℝ × ℝ × ℝ) (hr : r ∈ insert p (range pSeq))
      (x : ℝ) (hx : x ∈ Icc 0 w) : dFn r.1 c x ≤ sub.u x := by
    rcases hx.1.eq_or_lt with rfl | hPos
    · rw [dFn_zero, sub.u_zero]
    · rcases hr with rfl | ⟨n, rfl⟩
      · exact (sub.u_gt_d x ⟨hPos, hx.2⟩).le
      · rw [← hPath n]
        exact ((v n).u_gt_d x ⟨hPos, hx.2⟩).le
  have hPsi (h : ℝ) (hh : 0 ≤ h) := (compressionDrift_tendstoUniformlyOn hc₁
    (sub.u_cont.add continuousOn_const) hP hDomain
    (fun r hr x hx => (hAbove r hr x hx).trans (le_add_of_nonneg_right hh))).tendsto_at
      (show s ∈ Icc 0 w from ⟨hs.1.le, hs.2⟩)
  have h := liminf_lambdaPsi0_ge hp.1 hp.2.1 hc₀ hc₁ hs.1.le (sub.u_gt_d s hs)
    (Eventually.of_forall fun n => ⟨(hpn n).1, (hpn n).2.1, hVs n⟩) hPsi
  simpa only [AdmissibleSubsolution.lam, hPath] using h

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
