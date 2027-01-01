import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCompressionPerturbation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianGronwallAbsoluteContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CompressionGronwall

/-! Strict subsolutions persist under the bandwidth and distortion approximations. -/

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A small linear tilt of a strict subsolution is an admissible subsolution
for all sufficiently nearby bandwidth and distortion parameters. -/
theorem AdmissibleSubsolution.eventually_linearTilt {p : ℝ × ℝ × ℝ}
    {pSeq : ℕ → ℝ × ℝ × ℝ} {c w η ε : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) (hw : 0 < w)
    (hp : p ∈ varianceExtremaDomain) (hSeq : ∀ᶠ m in atTop, pSeq m ∈ varianceExtremaDomain)
    (hLim : Tendsto pSeq atTop (𝓝 p)) (sub : AdmissibleSubsolution p.1 c p.2.2 p.2.1 w)
    (hSep : ∀ s ∈ Ioc (0 : ℝ) w, η * s ≤ sub.u s - dFn p.1 c s)
    (hε : 0 < ε) (hεη : ε < η) :
    ∀ᶠ m in atTop, ∃ v : AdmissibleSubsolution (pSeq m).1 c (pSeq m).2.2 (pSeq m).2.1 w,
      v.u = fun s => sub.u s - ε * s := by
  classical
  let u (s : ℝ) := sub.u s - ε * s
  let good (m : ℕ) := pSeq m ∈ varianceExtremaDomain ∧ c * |(pSeq m).1 - p.1| ≤ (η - ε) / 2
  let pGood (m : ℕ) := if good m then pSeq m else p
  have hBandwidth : Tendsto (fun m => c * |(pSeq m).1 - p.1|) atTop (𝓝 0) := by
    have hF : Continuous (fun r : ℝ × ℝ × ℝ => c * |r.1 - p.1|) :=
      continuous_const.mul ((continuous_fst.sub continuous_const).abs)
    have h : Tendsto (fun m => c * |(pSeq m).1 - p.1|) atTop
        (𝓝 (c * |p.1 - p.1|)) := hF.continuousAt.tendsto.comp hLim
    rwa [sub_self, abs_zero, mul_zero] at h
  have hNear : ∀ᶠ m in atTop, good m := by
    have hBand := (tendsto_order.mp hBandwidth).2 ((η - ε) / 2) (by linarith)
    exact (hSeq.and hBand).mono fun _ ⟨hm, hb⟩ => ⟨hm, hb.le⟩
  have hPGEq : pSeq =ᶠ[atTop] pGood := hNear.mono fun _ hm => by
    dsimp only [pGood]
    rw [if_pos hm]
  have hPGood := hLim.congr' hPGEq
  have hDomain : insert p (range pGood) ⊆ varianceExtremaDomain := by
    intro r hr
    rcases hr with rfl | ⟨m, rfl⟩
    · exact hp
    · by_cases hm : good m
      · simpa [pGood, hm] using hm.1
      · simpa [pGood, hm] using hp
  have hGap (r : ℝ × ℝ × ℝ) (hr : r ∈ insert p (range pGood)) (s : ℝ) (hs : s ∈ Ioc 0 w) :
      ((η - ε) / 2) * s ≤ u s - dFn r.1 c s := by
    have hBandP : c * |p.1 - p.1| ≤ (η - ε) / 2 := by simp; linarith
    rcases hr with rfl | ⟨m, rfl⟩
    · exact compressionBarrier_separation_of_nearby_bandwidth hp.1.le hp.1.le
        hc₀.le hc₁ hs.1.le hBandP (hSep s hs)
    · by_cases hm : good m
      · simpa only [pGood, if_pos hm] using compressionBarrier_separation_of_nearby_bandwidth hp.1.le
          hm.1.1.le hc₀.le hc₁ hs.1.le hm.2 (hSep s hs)
      · simpa only [pGood, if_neg hm] using compressionBarrier_separation_of_nearby_bandwidth hp.1.le
          hp.1.le hc₀.le hc₁ hs.1.le hBandP (hSep s hs)
  have hUCont : ContinuousOn u (Icc 0 w) := sub.u_cont.sub (continuous_const.mul continuous_id).continuousOn
  have hU0 : u 0 = 1 := by simp [u, sub.u_zero]
  have hAbove (r : ℝ × ℝ × ℝ) (hr : r ∈ insert p (range pGood)) (s : ℝ) (hs : s ∈ Icc 0 w) :
      dFn r.1 c s ≤ u s := by
    rcases hs.1.eq_or_lt with rfl | hPos
    · rw [dFn_zero, hU0]
    · linarith only [hGap r hr s ⟨hPos, hs.2⟩, mul_nonneg (by linarith : 0 ≤ (η - ε) / 2) hPos.le]
  have hUniform := compressionDrift_tendstoUniformlyOn hc₁ hUCont hPGood hDomain hAbove
  have hClose := Metric.tendstoUniformlyOn_iff.mp hUniform ε hε
  have huAc : AbsolutelyContinuousOnInterval sub.u 0 w :=
    absolutelyContinuousOnInterval_of_integral_representation hw.le sub.u_deriv_int
      (fun s hs => sub.u_ftc 0 s le_rfl hs.1 hs.2)
  have hSlope : LipschitzWith ε.toNNReal (fun s : ℝ => ε * s) := by
    intro s t
    simp only [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε, ENNReal.ofReal_mul hε.le]
    exact le_rfl
  have hAc : AbsolutelyContinuousOnInterval u 0 w :=
    huAc.sub hSlope.lipschitzOnWith.absolutelyContinuousOnInterval
  filter_upwards [hNear, hPGEq, hClose] with m hm hEq hmClose
  have hr : pSeq m ∈ insert p (range pGood) := Or.inr ⟨m, hEq.symm⟩
  refine ⟨{ u := u
            u_cont := hUCont
            u_zero := hU0
            u_gt_d := fun s hs => by
              linarith only [hGap (pSeq m) hr s hs, mul_pos (by linarith : 0 < (η - ε) / 2) hs.1]
            u_le_one := fun s hs => sub_le_self _ (mul_nonneg hε.le hs.1) |>.trans (sub.u_le_one s hs)
            sep_linear := ⟨(η - ε) / 2, by linarith, hGap (pSeq m) hr⟩
            knots := sub.knots
            u_diff := fun s hs hn => ((sub.u_diff s hs hn).sub
              ((differentiableAt_id : DifferentiableAt ℝ (id : ℝ → ℝ) s).const_mul ε))
            u_subsol := ?_
            u_ftc := ?_
            u_deriv_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).mp hAc.intervalIntegrable_deriv }, rfl⟩
  · intro s hs hn
    have hs' : s ∈ Icc (0 : ℝ) w := Ioo_subset_Icc_self hs
    have hLinear : HasDerivAt (fun y : ℝ => ε * y) (ε * 1) s :=
      (hasDerivAt_id s).const_mul ε
    rw [mul_one] at hLinear
    have hD : HasDerivAt u (deriv sub.u s - ε) s := (sub.u_diff s hs hn).hasDerivAt.sub hLinear
    have huLe : u s ≤ sub.u s := sub_le_self _ (mul_nonneg hε.le hs.1.le)
    have hMono := (Psi0_div_concaveOn (d1 := p.2.2) (D1 := p.2.1)
      hp.1 hp.2.1 hc₀ hc₁ hs.1.le).1.monotoneOn
      (hAbove p (by simp) s hs') (hAbove p (by simp) s hs' |>.trans huLe) huLe
    have hDiff := hmClose s hs'
    rw [← hEq, Real.dist_eq] at hDiff
    have hOld := sub.u_subsol s hs hn
    change deriv u s ≤ _
    rw [hD.deriv]
    linarith only [hMono, hOld, (abs_lt.mp hDiff).1]
  · intro a b ha hab hb
    have h := (hAc.mono (by
      rw [uIcc_of_le hab, uIcc_of_le hw.le]
      exact Icc_subset_Icc ha hb)).integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le hab] at h
    exact h.symm

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
