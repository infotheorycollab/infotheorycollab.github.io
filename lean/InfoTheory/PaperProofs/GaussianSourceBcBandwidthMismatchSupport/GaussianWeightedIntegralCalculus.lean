import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-! The improper integral identity for a weighted MMSE deficit. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- A nonnegative integrable deficit has the exact weighted-covariance
integral if the two weighted derivatives are related as in Theorem 1(a). -/
theorem weightedMmseDeficit_integral_eq {L V : ℝ → ℝ}
    (hL0 : ContinuousWithinAt L (Ici 0) 0)
    (hL : ∀ s > 0, 0 ≤ L s) (hInt : IntegrableOn L (Ioi 0))
    (hCont : ∀ s > 0, ContinuousAt L s)
    (hV : ∀ s > 0, 0 ≤ V s)
    (hSquare : ∀ s > 0, HasDerivAt (fun r => (1 + r) ^ 2 * L r) (V s) s)
    (hFirst : ∀ s > 0, HasDerivAt (fun r => (1 + r) * L r) (V s / (1 + s) - L s) s) :
    IntegrableOn (fun s => V s / (1 + s)) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), V s / (1 + s)) = (∫ s in Ioi (0 : ℝ), L s) - L 0 := by
  have hMono : MonotoneOn (fun s => (1 + s) ^ 2 * L s) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun s hs => (hSquare s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      exact (hSquare s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioi] at hs
      rw [(hSquare s hs).deriv]
      exact hV s hs
  have hTail (R : ℝ) (hR : 0 < R) : (1 + R) * L R ≤ ∫ s in Ioi R, L s := by
    let G (s : ℝ) := -(1 + s)⁻¹
    let W (s : ℝ) := ((1 + s) ^ 2)⁻¹
    have hD (s : ℝ) (hs : R ≤ s) : HasDerivAt G (W s) s := by
      have hPos : 0 < 1 + s := by linarith
      have hLin : HasDerivAt (fun r : ℝ => 1 + r) 1 s :=
        (hasDerivAt_id s).const_add (1 : ℝ)
      have hd := (hLin.inv hPos.ne').neg
      change HasDerivAt G (-(-1 / (1 + s) ^ 2)) s at hd
      simpa only [W, neg_div, neg_neg, one_div] using hd
    have hW (s : ℝ) (_ : s ∈ Ioi R) : 0 ≤ W s := inv_nonneg.mpr (sq_nonneg _)
    have hInfinity : Tendsto G atTop (𝓝 0) := by
      have hShift : Tendsto (fun r : ℝ => 1 + r) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_id
      have hInv : Tendsto (fun r : ℝ => (1 + r)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hShift
      have hNeg : Tendsto G atTop (𝓝 (-(0 : ℝ))) := hInv.neg
      rwa [neg_zero] at hNeg
    have hWInt := integrableOn_Ioi_deriv_of_nonneg' (fun s hs => hD s hs) hW hInfinity
    have hWValue : (∫ s in Ioi R, W s) = (1 + R)⁻¹ := by
      simpa only [G, zero_sub, neg_neg] using
        integral_Ioi_of_hasDerivAt_of_nonneg' (fun s hs => hD s hs) hW hInfinity
    let C := (1 + R) ^ 2 * L R
    have hDominated (s : ℝ) (hs : s ∈ Ioi R) : C * W s ≤ L s := by
      have hPos : 0 < s := hR.trans hs
      have hDen : 1 + s ≠ 0 := by linarith
      have h := mul_le_mul_of_nonneg_right (hMono hR hPos hs.le) (hW s hs)
      have hEq : ((1 + s) ^ 2 * L s) * W s = L s := by dsimp only [W]; field_simp
      rwa [hEq] at h
    have h := setIntegral_mono_on (hWInt.const_mul C)
      (hInt.mono_set (Ioi_subset_Ioi hR.le)) measurableSet_Ioi hDominated
    rw [integral_const_mul, hWValue] at h
    have hEq : C * (1 + R)⁻¹ = (1 + R) * L R := by
      dsimp only [C]
      field_simp [show 1 + R ≠ 0 by linarith]
      <;> ring
    rwa [hEq] at h
  have hLI : Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, L s) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), L s)) := intervalIntegral_tendsto_integral_Ioi 0 hInt tendsto_id
  have hTailZero : Tendsto (fun R => (1 + R) * L R) atTop (𝓝 0) := by
    have hSplit : (fun R => ∫ s in Ioi R, L s) =ᶠ[atTop]
        (fun R => (∫ s in Ioi (0 : ℝ), L s) - ∫ s in (0 : ℝ)..R, L s) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [intervalIntegral.integral_of_le hR.le]
      have hSum := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := R)) measurableSet_Ioi
        (hInt.mono_set Ioc_subset_Ioi_self) (hInt.mono_set (Ioi_subset_Ioi hR.le))
      rw [Ioc_union_Ioi_eq_Ioi hR.le] at hSum
      linarith
    have hLim : Tendsto (fun R => ∫ s in Ioi R, L s) atTop (𝓝 0) := by
      apply Tendsto.congr' hSplit.symm
      simpa only [id_eq, sub_self] using (tendsto_const_nhds (x := ∫ s in Ioi (0 : ℝ), L s)).sub hLI
    refine squeeze_zero' ?_ ?_ hLim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact mul_nonneg (by linarith) (hL R hR)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact hTail R hR
  let Lpos := (Ioi (0 : ℝ)).indicator L
  have hWhole : Integrable Lpos := (integrable_indicator_iff measurableSet_Ioi).mpr hInt
  let A (r : ℝ) := ∫ s in (0 : ℝ)..r, Lpos s
  let F (r : ℝ) := (1 + r) * L r + A r
  have hA : Continuous A := intervalIntegral.continuous_primitive (fun _ _ => hWhole.intervalIntegrable) 0
  have hA₀ : A 0 = 0 := intervalIntegral.integral_same
  have hF₀ : F 0 = L 0 := by simp [F, hA₀]
  have hFc : ContinuousWithinAt F (Ici 0) 0 :=
    ((continuousWithinAt_const.add continuousWithinAt_id).mul hL0).add hA.continuousAt.continuousWithinAt
  have hFD (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt F (V s / (1 + s)) s := by
    have hNear : Lpos =ᶠ[𝓝 s] L := by
      filter_upwards [Ioi_mem_nhds (show 0 < s from hs)] with r hr
      exact indicator_of_mem hr L
    have hAc := intervalIntegral.integral_hasDerivAt_right (hWhole.intervalIntegrable (a := 0) (b := s))
      hWhole.aestronglyMeasurable.stronglyMeasurableAtFilter ((hCont s hs).congr hNear.symm)
    have h := (hFirst s hs).add hAc
    change HasDerivAt F (V s / (1 + s) - L s + Lpos s) s at h
    rwa [show Lpos s = L s from indicator_of_mem hs L, sub_add_cancel] at h
  have hALim : Tendsto A atTop (𝓝 (∫ s in Ioi (0 : ℝ), L s)) := by
    refine Tendsto.congr' ?_ hLI
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    unfold A
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => (indicator_of_mem hs.1 L).symm
  have hFLim : Tendsto F atTop (𝓝 (∫ s in Ioi (0 : ℝ), L s)) := by
    simpa only [F, zero_add] using hTailZero.add hALim
  have hV₀ (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 ≤ V s / (1 + s) :=
    div_nonneg (hV s hs) (by linarith [show 0 < s from hs])
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hFc hFD hV₀ hFLim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hFc hFD hV₀ hFLim, hF₀]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
