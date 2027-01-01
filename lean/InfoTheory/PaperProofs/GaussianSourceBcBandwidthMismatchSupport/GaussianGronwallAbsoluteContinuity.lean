import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The weighted fundamental theorem of calculus for the compression subsolution. -/

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The exponential of the primitive of an integrable coefficient is
absolutely continuous on the integration interval. -/
theorem absolutelyContinuousOnInterval_exp_intervalIntegral {lam : ℝ → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hLam : IntegrableOn lam (Ioc 0 w)) :
    AbsolutelyContinuousOnInterval (fun s => exp (∫ u in (0 : ℝ)..s, lam u)) 0 w := by
  let L (s : ℝ) := ∫ u in (0 : ℝ)..s, lam u
  have hInt := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw).mpr hLam
  have hAC : AbsolutelyContinuousOnInterval L 0 w :=
    hInt.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hCont : ContinuousOn L (Icc 0 w) := by simpa [uIcc_of_le hw] using hAC.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  have hMaps : MapsTo L (uIcc 0 w) (Iic B) := by
    intro s hs
    rw [uIcc_of_le hw] at hs
    exact (le_abs_self (L s)).trans (by simpa only [Real.norm_eq_abs] using hB s hs)
  have hLip : LipschitzOnWith (Real.exp B).toNNReal Real.exp (Iic B) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun s _ => (Real.hasDerivAt_exp s).differentiableAt) ?_
      (convex_Iic B)
    intro s hs
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, Real.deriv_exp, Real.norm_eq_abs, abs_exp,
      Real.coe_toNNReal', max_eq_left (Real.exp_pos B).le]
    exact Real.exp_le_exp.mpr hs
  exact hLip.comp_absolutelyContinuousOnInterval hMaps hAC

/-- The product of an absolutely continuous difference and the exponential
of the coefficient primitive has the usual integration-by-parts identity,
including the endpoint where the coefficient is only integrable. -/
theorem gronwall_weightedDifference_ftc {φ lam : ℝ → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hφ : AbsolutelyContinuousOnInterval φ 0 w)
    (hLam : IntegrableOn lam (Ioc 0 w)) :
    let W (s : ℝ) := exp (∫ r in Ioc (0 : ℝ) s, lam r)
    let f (s : ℝ) := W s * (deriv φ s + lam s * φ s)
    IntegrableOn f (Ioc 0 w) ∧ W w * φ w - W 0 * φ 0 = ∫ s in Ioc (0 : ℝ) w, f s := by
  intro W f
  let L (s : ℝ) := ∫ r in (0 : ℝ)..s, lam r
  let G (s : ℝ) := exp (L s) * φ s
  have hInt := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw).mpr hLam
  have hG : AbsolutelyContinuousOnInterval G 0 w :=
    (absolutelyContinuousOnInterval_exp_intervalIntegral hw hLam).mul hφ
  have hWD (s : ℝ) (hs : 0 ≤ s) : exp (L s) = W s := by
    unfold L W
    rw [intervalIntegral.integral_of_le hs]
  have hAE : deriv G =ᵐ[volume.restrict (Ioc 0 w)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hφ.ae_differentiableAt,
      ae_restrict_of_ae hInt.ae_hasDerivAt_integral] with s hs hφs hLs
    have hsu : s ∈ uIcc (0 : ℝ) w := (uIcc_of_le hw).symm ▸ ⟨hs.1.le, hs.2⟩
    have hL'D : HasDerivAt L (lam s) s := hLs hsu 0 (by simp)
    have hG' : HasDerivAt G (exp (L s) * lam s * φ s + exp (L s) * deriv φ s) s :=
      hL'D.exp.mul ((hφs hsu).hasDerivAt)
    change deriv G s = W s * (deriv φ s + lam s * φ s)
    rw [hG'.deriv, ← hWD s hs.1.le]
    simp only [L]
    ring
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw).mp hG.intervalIntegrable_deriv
  have hEq := hG.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hw, integral_congr_ae hAE] at hEq
  rw [show G w = W w * φ w from congrArg (fun z => z * φ w) (hWD w hw),
    show G 0 = W 0 * φ 0 from congrArg (fun z => z * φ 0) (hWD 0 le_rfl)] at hEq
  exact ⟨hI.congr hAE, hEq.symm⟩

/-- A path represented by an indefinite integral of an integrable
function is absolutely continuous on the closed interval. -/
theorem absolutelyContinuousOnInterval_of_integral_representation {f f' : ℝ → ℝ} {w : ℝ}
    (hw : 0 ≤ w) (hInt : IntegrableOn f' (Ioc 0 w))
    (hFTC : ∀ s ∈ Icc (0 : ℝ) w, f s - f 0 = ∫ r in Ioc (0 : ℝ) s, f' r) :
    AbsolutelyContinuousOnInterval f 0 w := by
  have hIntI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw).mpr hInt
  have hPrim : AbsolutelyContinuousOnInterval (fun s => ∫ r in (0 : ℝ)..s, f' r) 0 w :=
    hIntI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hIso : Isometry (fun x : ℝ => f 0 + x) := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [Real.dist_eq]
    congr 1
    ring
  refine (hIso.lipschitzWith.comp_absolutelyContinuousOnInterval hPrim).congr fun s hs => ?_
  rw [uIcc_of_le hw] at hs
  change f 0 + (∫ r in (0 : ℝ)..s, f' r) = f s
  rw [intervalIntegral.integral_of_le hs.1, ← hFTC s hs]
  ring

/-- A continuous path with nonpositive continuous derivative away from
zero is absolutely continuous up to zero. Its derivative has finite
absolute integral because the path has finite endpoint variation. -/
theorem absolutelyContinuousOnInterval_of_nonpos_deriv {f : ℝ → ℝ} {w : ℝ}
    (hw : 0 < w) (hCont : ContinuousOn f (Icc 0 w))
    (hDiff : ∀ s ∈ Ioc 0 w, DifferentiableAt ℝ f s)
    (hDCont : ContinuousOn (deriv f) (Ioc 0 w))
    (hDNonpos : ∀ s ∈ Ioc 0 w, deriv f s ≤ 0) :
    AbsolutelyContinuousOnInterval f 0 w := by
  let a (i : ℕ) := w / ((i : ℝ) + 1)
  have ha (i : ℕ) : a i ∈ Ioc 0 w := by
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
    exact ⟨div_pos hw (by positivity), div_le_self hw.le (by linarith)⟩
  have hLimit : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hEachI (i : ℕ) : IntervalIntegrable (deriv f) volume (a i) w := by
    have hOn : ContinuousOn (deriv f) (Icc (a i) w) :=
      hDCont.mono fun _ hs => ⟨(ha i).1.trans_le hs.1, hs.2⟩
    exact ContinuousOn.intervalIntegrable_of_Icc (ha i).2 hOn
  have hEach (i : ℕ) : IntegrableOn (deriv f) (Ioc (a i) w) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha i).2).mp (hEachI i)
  have hEachEq (i : ℕ) : (∫ s in Ioc (a i) w, deriv f s) = f w - f (a i) := by
    rw [← intervalIntegral.integral_of_le (ha i).2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (ha i).2
      (hCont.mono (fun _ hs => ⟨(ha i).1.le.trans hs.1, hs.2⟩))
      (fun s hs => (hDiff s ⟨(ha i).1.trans hs.1, hs.2.le⟩).hasDerivAt) (hEachI i)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  have hNorm (i : ℕ) : (∫ s in Ioc (a i) w, ‖deriv f s‖) ≤ B - f w := by
    have hEq := setIntegral_congr_fun (μ := volume) measurableSet_Ioc fun s hs =>
      Real.norm_of_nonpos (hDNonpos s ⟨(ha i).1.trans hs.1, hs.2⟩)
    rw [hEq, integral_neg, hEachEq]
    have hVal := hB (a i) ⟨(ha i).1.le, (ha i).2⟩
    rw [Real.norm_eq_abs] at hVal
    linarith only [hVal, le_abs_self (f (a i))]
  have hI : IntegrableOn (deriv f) (Ioc 0 w) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hEach hLimit (Eventually.of_forall hNorm)
  have hW := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).mpr hI
  let F (s : ℝ) := ∫ r in (0 : ℝ)..s, deriv f r
  have hF : AbsolutelyContinuousOnInterval F 0 w :=
    hW.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hIso : Isometry (fun r : ℝ => f 0 + r) := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [Real.dist_eq]
    congr 1
    ring
  refine (hIso.lipschitzWith.comp_absolutelyContinuousOnInterval hF).congr fun s hs => ?_
  rw [uIcc_of_le hw.le] at hs
  have hsI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
    (hI.mono_set (Ioc_subset_Ioc_right hs.2))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hCont.mono (Icc_subset_Icc_right hs.2))
    (fun x hx => (hDiff x ⟨hx.1, hx.2.le.trans hs.2⟩).hasDerivAt) hsI
  change f 0 + F s = f s
  rw [show F s = f s - f 0 from h]
  ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
