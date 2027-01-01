import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianVarianceExtremaContinuity
import Mathlib.Topology.Order.Lattice

/-! Bandwidth perturbation of the strict compression barrier. -/

noncomputable section

open Filter Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Changing the bandwidth ratio perturbs the normalized determinant
floor by at most a constant times the SNR and the bandwidth change. -/
theorem dFn_bandwidth_distance_le {b b' c s : ℝ}
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hs : 0 ≤ s) :
    |dFn b' c s - dFn b c s| ≤ c * s * |b' - b| := by
  let q := (1 + s * (1 - c)) / (1 + s)
  have hDen : 0 < 1 + s := by positivity
  have hNum : 0 < 1 + s * (1 - c) := by positivity
  have hq : 0 < q := div_pos hNum hDen
  have hq₁ : q ≤ 1 := (div_le_one hDen).mpr (by nlinarith only [mul_nonneg hc₀ hs])
  have hLog : |log q| ≤ c * s := calc
    _ = -log q := abs_of_nonpos (Real.log_nonpos hq.le hq₁)
    _ = log q⁻¹ := (Real.log_inv q).symm
    _ ≤ q⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    _ = c * s / (1 + s * (1 - c)) := by
      dsimp only [q]
      rw [inv_div]
      field_simp [hNum.ne']
      ring
    _ ≤ _ := div_le_self (mul_nonneg hc₀ hs)
      (le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr hc₁.le)))
  have hDer (x : ℝ) : HasDerivAt (fun β => q ^ β) (q ^ x * log q) x := by
    simp_rw [Real.rpow_def_of_pos hq]
    simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul (log q)).exp)
  have hUniform (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : ‖q ^ x * log q‖ ≤ c * s := by
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one hq.le hq₁ hx) (abs_nonneg _)).trans
      (by simpa only [one_mul] using hLog)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hDer x).hasDerivWithinAt) hUniform (convex_Ici (0 : ℝ)) hb hb'
  simpa only [Real.norm_eq_abs, dFn_eq_ratio_rpow hc₁ hs, q] using h

/-- Subtracting a small linear tilt leaves a positive linear separation
from all sufficiently nearby compression barriers. -/
theorem compressionBarrier_separation_of_nearby_bandwidth {b b' c η ε s : ℝ}
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hs : 0 ≤ s)
    (hBand : c * |b' - b| ≤ (η - ε) / 2) {u : ℝ} (hGap : η * s ≤ u - dFn b c s) :
    ((η - ε) / 2) * s ≤ (u - ε * s) - dFn b' c s := by
  have hD := (le_abs_self (dFn b' c s - dFn b c s)).trans (dFn_bandwidth_distance_le hb hb' hc₀ hc₁ hs)
  have hBand' := mul_le_mul_of_nonneg_right hBand hs
  nlinarith only [hGap, hD, hBand']

set_option maxHeartbeats 400000 in
/-- Along convergent bandwidth and distortion parameters for which a
continuous path stays above the corresponding barriers, its compression
drift converges uniformly on the whole fixed SNR interval. -/
theorem compressionDrift_tendstoUniformlyOn {c w : ℝ} (hc : c < 1)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 w))
    {p : ℝ × ℝ × ℝ} {pSeq : ℕ → ℝ × ℝ × ℝ} (hP : Tendsto pSeq atTop (𝓝 p))
    (hDomain : insert p (range pSeq) ⊆ varianceExtremaDomain)
    (hAbove : ∀ r ∈ insert p (range pSeq), ∀ s ∈ Icc 0 w, dFn r.1 c s ≤ u s) :
    TendstoUniformlyOn
      (fun m s => Psi0 (pSeq m).1 c (pSeq m).2.2 (pSeq m).2.1 s (u s) / (1 + s))
      (fun s => Psi0 p.1 c p.2.2 p.2.1 s (u s) / (1 + s)) atTop (Icc 0 w) := by
  let K := insert p (range pSeq) ×ˢ Icc 0 w
  let F (r : (ℝ × ℝ × ℝ) × ℝ) := Psi0 r.1.1 c r.1.2.2 r.1.2.1 r.2 (u r.2) / (1 + r.2)
  have hK : IsCompact K := hP.isCompact_insert_range.prod isCompact_Icc
  have hU : ContinuousOn (fun r : (ℝ × ℝ × ℝ) × ℝ => u r.2) K :=
    hu.comp continuous_snd.continuousOn (fun _ hr => hr.2)
  have hB : Continuous (fun r : (ℝ × ℝ × ℝ) × ℝ => r.1.1) := continuous_fst.comp continuous_fst
  have hDFn : ContinuousOn (fun r : (ℝ × ℝ × ℝ) × ℝ => dFn r.1.1 c r.2) K := by
    intro r hr
    have hs : 0 ≤ r.2 := hr.2.1
    have hd : 0 < 1 + r.2 * (1 - c) := by positivity
    have hq : 0 < (1 + r.2 * (1 - c)) / (1 + r.2) := div_pos hd (by positivity)
    let Q (z : (ℝ × ℝ × ℝ) × ℝ) := (1 + z.2 * (1 - c)) / (1 + z.2)
    have hDen : 1 + r.2 ≠ 0 := ne_of_gt (by positivity)
    have hQ : ContinuousAt Q r :=
      ((continuous_const.add (continuous_snd.mul continuous_const)).continuousAt).div
        (continuous_const.add continuous_snd).continuousAt hDen
    have hPowAt : ContinuousAt (fun x : ℝ × ℝ => x.1 ^ x.2) (Q r, r.1.1) :=
      Real.continuousAt_rpow_of_ne (Q r, r.1.1) hq.ne'
    have hPow : ContinuousAt (fun z : (ℝ × ℝ × ℝ) × ℝ => Q z ^ z.1.1) r :=
      hPowAt.comp₂ hQ hB.continuousAt
    refine hPow.continuousWithinAt.congr_of_mem ?_ hr
    intro z hz
    exact dFn_eq_ratio_rpow hc hz.2.1
  have hXp : ContinuousOn (fun r : (ℝ × ℝ × ℝ) × ℝ => xPlus r.1.1 (u r.2) (dFn r.1.1 c r.2)) K := by
    let args (r : (ℝ × ℝ × ℝ) × ℝ) := (r.1.1, u r.2, dFn r.1.1 c r.2)
    have hArgs : ContinuousOn args K := hB.continuousOn.prodMk (hU.prodMk hDFn)
    have hMap : MapsTo args K varianceExtremaDomain := by
      intro r hr
      have hr' := hDomain hr.1
      exact ⟨hr'.1, hr'.2.1, dFn_pos hc hr.2.1, hAbove r.1 hr.1 r.2 hr.2⟩
    let extremizer (p : ℝ × ℝ × ℝ) := xPlus p.1 p.2.1 p.2.2
    have hExt : ContinuousOn extremizer varianceExtremaDomain := xPlus_continuousOn_varianceExtremaDomain
    change ContinuousOn (extremizer ∘ args) K
    exact ContinuousOn.comp (g := extremizer) (f := args) hExt hArgs hMap
  have hXm : ContinuousOn (fun r : (ℝ × ℝ × ℝ) × ℝ => xMinus r.1.1 r.1.2.1 r.1.2.2) K := by
    let extremizer (p : ℝ × ℝ × ℝ) := xMinus p.1 p.2.1 p.2.2
    have hExt : ContinuousOn extremizer varianceExtremaDomain := xMinus_continuousOn_varianceExtremaDomain
    change ContinuousOn (extremizer ∘ Prod.fst) K
    exact ContinuousOn.comp (g := extremizer) (f := Prod.fst) hExt continuous_fst.continuousOn
      (fun _ hr => hDomain hr.1)
  have hFac : ContinuousOn (fun r : (ℝ × ℝ × ℝ) × ℝ => c / (1 + r.2 * (1 - c))) K :=
    continuousOn_const.div (continuous_const.add (continuous_snd.mul continuous_const)).continuousOn
      (fun r hr => by
        have hs : 0 ≤ r.2 := hr.2.1
        exact ne_of_gt (by positivity : 0 < 1 + r.2 * (1 - c)))
  have hF : ContinuousOn F K := by
    unfold F Psi0
    exact ((hB.continuousOn.mul (hXp.sub hXm)).inf' (hFac.mul (hB.continuousOn.mul hXp))).div
      (continuous_const.add continuous_snd).continuousOn
      (fun r hr => by
        have hs : 0 ≤ r.2 := hr.2.1
        exact ne_of_gt (by positivity : 0 < 1 + r.2))
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨η, hη, hUnif⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hF) ε hε
  have hNear := hP.eventually (Metric.ball_mem_nhds p hη)
  filter_upwards [hNear] with m hm s hs
  have hDist : dist (p, s) (pSeq m, s) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact hm
  exact hUnif (p, s) ⟨Or.inl rfl, hs⟩ (pSeq m, s) ⟨Or.inr ⟨m, rfl⟩, hs⟩ hDist

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
