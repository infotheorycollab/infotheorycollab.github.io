import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ObstacleLipschitz
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonConditional
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonLowerStrip
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SchwarzDisk

/-! # The Schwarz–Pick potential bound from the printed analytic data -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set

/-- The obstacle minorant and actual half-strip derivative from (H1)(iii).
The proof uses the stated differential and the range of the branch parameter. -/
structure SalmonPotentialData (r : ℝ) (V : ℂ → ℝ) : Prop where
  subharmonic : PlaneSubharmonic V
  below_obstacle : ∀ z, V z ≤ salmonObstacle r z
  maximal : ∀ f : ℂ → ℝ, PlaneSubharmonic f →
    (∀ z, f z ≤ salmonObstacle r z) → ∀ z, f z ≤ V z
  upper : 1 / 2 < r → ∃ c : ℝ, 1 < c ∧
    ∀ z ∈ salmonUpperStrip, 0 < z.re →
      HasFDerivAt V (realDifferentialOfComplex
        (salmonUpperDerivative c (Complex.sinh (2 * z)))) z
  lower : r < 1 / 2 → ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    ∀ z ∈ salmonUpperStrip, 0 < z.re →
      HasFDerivAt V (realDifferentialOfComplex
        (salmonLowerDerivative c (Complex.sinh (2 * z)))) z

private theorem lower_reparam_bounds {c σ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hσ : 0 ≤ σ) :
    0 ≤ salmonLowerReparam c σ - salmonLowerReparam c 0 ∧
      salmonLowerReparam c σ - salmonLowerReparam c 0 ≤ σ := by
  let u := salmonLowerReparam c
  have hU : u = fun t : ℝ => (1 / 2) *
      arsinh (Real.sqrt (Real.sinh (2 * t) ^ 2 + c ^ 2) / Real.sqrt (1 - c ^ 2)) := by
    funext t
    simp only [u, salmonLowerReparam, salmonLowerRadius, Real.arsinh, arsinh, add_comm]
  have hDeriv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt u (Real.sinh (2 * t) / Real.sqrt (Real.sinh (2 * t) ^ 2 + c ^ 2)) t ∧
        Real.sinh (2 * t) / Real.sqrt (Real.sinh (2 * t) ^ 2 + c ^ 2) ≤ 1 := by
    rw [hU]
    exact schwarz_pick_u_deriv_le_one hc0 hc1 ht
  have hCont : ContinuousOn u (Ici 0) := fun t ht => (hDeriv t ht).1.continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ u (Ioi 0) := fun t ht =>
    (hDeriv t ht.le).1.differentiableAt.differentiableWithinAt
  have hMono : MonotoneOn u (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hCont
    · simpa only [interior_Ici] using hDiff
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hDeriv t ht.le).1.deriv]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (by norm_num) ht.le)) (Real.sqrt_nonneg _)
  have hMonoSub : MonotoneOn (fun t : ℝ => t - u t) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_id.sub hCont)
    · rw [interior_Ici]
      exact differentiableOn_id.sub hDiff
    · intro t ht
      rw [interior_Ici] at ht
      rw [((hasDerivAt_id t).sub (hDeriv t ht.le).1).deriv]
      exact sub_nonneg.mpr (hDeriv t ht.le).2
  have hZero : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.mpr le_rfl
  have hMem : σ ∈ Ici 0 := Set.mem_Ici.mpr hσ
  have h₀ := hMono hZero hMem hσ
  have h₁ := hMonoSub hZero hMem hσ
  exact ⟨by linarith, by linarith⟩

/-- Schwarz–Pick for the actual Salmon obstacle potential, using both branches
and the right derivative from (H1)(i). -/
theorem schwarz_pick_potential_bound_of_printed {r s σ : ℝ} {V : ℂ → ℝ} {W : ℝ → ℝ}
    (hV : SalmonPotentialData r V) (hr : r ≠ 1 / 2) (hs : |s| < 1) (hσ : 0 ≤ σ)
    (hW : ∀ t : ℝ, 0 ≤ t → W t = V (t : ℂ))
    (hZero : W 0 = 0) (hRight : HasDerivWithinAt W s (Ici 0) 0) :
    W σ ≤ Real.log (Real.cosh σ + s * Real.sinh σ) := by
  have hLip := salmon_minorant_lipschitz hV.subharmonic hV.below_obstacle hV.maximal
  have hCont : ContinuousOn W (Ici 0) :=
    ((hLip.continuous.comp Complex.continuous_ofReal).continuousOn.congr fun t ht => hW t ht)
  have hMem (t : ℝ) : (t : ℂ) ∈ salmonUpperStrip := by
    simpa [salmonUpperStrip] using (show 0 < Real.pi / 4 by positivity)
  have hPos (t : ℝ) (ht : 0 < t) : 0 < (t : ℂ).re := by simpa using ht
  rcases lt_or_gt_of_ne hr with hLower | hUpper
  · obtain ⟨c, hc0, hc1, hD⟩ := hV.lower hLower
    let f := salmonLowerMap c
    let u := salmonLowerReparam c
    have hAnalytic := salmonLowerMap_analyticOnNhd hc0 hc1
    have hBound : ∀ z ∈ salmonUpperStrip, ‖f z‖ ≤ 1 := fun z hz =>
      salmonLowerMap_norm_le_of_positive_half hc0 hc1
        (fun t ht htp => norm_complexGradient_le_one hLip (hD t ht htp)) hz
    have hDeriv (t : ℝ) (ht : 0 < t) : HasDerivAt W
        (salmonLowerDerivative c (Complex.sinh (2 * (t : ℂ)))).re t :=
      hasDerivAt_realAxis_of_complexGradient ht hW (hD t (hMem t) (hPos t ht))
    have hInitial : f (u 0 : ℂ) = (s : ℂ) :=
      salmonLowerMap_zero_eq_right_derivative hc0 hc1 hRight hDeriv
    apply potential_bound_of_schwarz_pick hs hσ hZero hCont
      (fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    have hReal : f (u t : ℂ) = ((deriv W t : ℝ) : ℂ) := by
      apply Complex.ext
      · change (salmonLowerMap c (salmonLowerReparam c t : ℂ)).re = _
        rw [salmonLowerMap_reparam_eq_derivative hc0 hc1 t, Complex.ofReal_re, (hDeriv t ht).deriv]
      · exact salmonLowerMap_reparam_im_zero hc0 hc1 t
    obtain ⟨hU0, hU1⟩ := lower_reparam_bounds hc0 hc1 ht.le
    obtain ⟨hw, hPick⟩ := strip_schwarz_pick_real hAnalytic.differentiableOn hBound hInitial hReal
      hs (sub_nonneg.mp hU0)
    exact ⟨hw, hPick.trans hU1⟩
  · obtain ⟨c, hc, hD⟩ := hV.upper hUpper
    let f (z : ℂ) := salmonUpperDerivative c (Complex.sinh (2 * z))
    have hAnalytic := salmon_upperStrip_analyticOnNhd hc
    have hBound : ∀ z ∈ salmonUpperStrip, ‖f z‖ ≤ 1 :=
      salmon_upperStrip_norm_le_of_positive_half hc fun z hz hzp =>
        norm_complexGradient_le_one hLip (hD z hz hzp)
    have hDeriv (t : ℝ) (ht : 0 < t) : HasDerivAt W (f (t : ℂ)).re t :=
      hasDerivAt_realAxis_of_complexGradient ht hW (hD t (hMem t) (hPos t ht))
    have hInitial : f (0 : ℂ) = (s : ℂ) := by
      simpa [f] using salmon_upper_zero_eq_right_derivative hc hRight hDeriv
    apply potential_bound_of_schwarz_pick hs hσ hZero hCont
      (fun t ht => (hDeriv t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    have hReal : f (t : ℂ) = ((deriv W t : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re, (hDeriv t ht).deriv]
      · unfold f
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sinh,
          salmon_upperDerivative_ofReal] <;> simp only [Complex.ofReal_im]
    have hPick := strip_schwarz_pick_real hAnalytic.differentiableOn hBound hInitial hReal hs ht.le
    simpa only [sub_zero] using hPick

/-- The potential inequality in Lemma 1 with the stated rate and right-derivative data. -/
theorem salmon_potential_bound (H : SalmonHypothesisH1) {r σ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hr : r ≠ 1 / 2) (hσ : 0 ≤ σ)
    (potential : SalmonPotentialData r (H.V r)) :
    H.W r σ ≤ Real.log (Real.cosh σ + (1 - 2 * H.dInv r) * Real.sinh σ) := by
  have hDistance := H.dInv_mem r hr0 hr1
  have hs : |1 - 2 * H.dInv r| < 1 := abs_lt.mpr ⟨by linarith [hDistance.2], by linarith [hDistance.1]⟩
  exact schwarz_pick_potential_bound_of_printed potential hr hs hσ (H.W_eq r)
    (H.W_zero r hr0 hr1) (H.W_hasDerivAt_zero r hr0 hr1)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``schwarz_pick_potential_bound_of_printed, ``salmon_potential_bound] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
