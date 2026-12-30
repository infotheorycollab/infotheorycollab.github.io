import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCurvatureComparison
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianContactGeometry

/-!
# Uniform value and slope comparison for binary KKT curves

The centered slope and second-derivative comparisons yield the first derivative
and endpoint-relative value comparisons by the mean value theorem.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma symBinaryGaussDiv_center_slope_zero (a : ℝ) :
    deriv (symBinaryGaussDiv a) 0 = 0 := by
  let g := symBinaryGaussDiv a
  have hg : HasDerivAt g (deriv g 0) (-(0 : ℝ)) := by
    rw [neg_zero]
    exact ((symBinaryGaussDiv_contDiff_three a).differentiable (by norm_num) 0).hasDerivAt
  have h := hg.comp 0 (hasDerivAt_neg' 0)
  have heq : (fun x => g (-x)) = g := funext (symBinaryGaussDiv_neg a)
  change HasDerivAt (fun x => g (-x)) (deriv g 0 * -1) 0 at h
  rw [heq] at h
  linarith [h.deriv]

/-- Uniform first-order value and slope comparison for the binary divergence curves. -/
theorem centered_poisson_binary_curve_comparison {a₀ A D : ℝ}
    (ha₀ : 0 < a₀) (haA : a₀ ≤ A) (hD : 0 ≤ D) :
    ∃ C₁ C₀ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₀ ∧
      ∀ {a b p : ℝ}, a ∈ Icc a₀ A → 2 * A + 2 ≤ b →
      p ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p - 1 / 2| ≤ D / b →
      let r := b + a / 2
      let P := 2 * b * a + a ^ 2
      let f := fun t => poissonKL ((r + t / 2) ^ 2) (twoPointQ (b ^ 2) P p)
      ∀ t ∈ Icc (-a) a,
        |deriv f t - deriv (symBinaryGaussDiv a) t| ≤ C₁ / b ∧
        |(f t - f (-a)) - (symBinaryGaussDiv a t - symBinaryGaussDiv a (-a))| ≤ C₀ / b := by
  have hA := ha₀.le.trans haA
  obtain ⟨L, hL, hcenter⟩ := centered_poisson_binary_gap_derivative_rate ha₀ haA hD
  obtain ⟨K, hK, hcurv⟩ := centered_poisson_binary_curvature_comparison hA hD
  let C₁ := L + K * A
  let C₀ := 2 * A * C₁
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  refine ⟨C₁, C₀, hC₁, hC₀, fun {a b p} ha hb hp hnear => ?_⟩
  intro r P f t ht
  let g := symBinaryGaussDiv a
  have ha' := ha₀.trans_le ha.1
  have hb' : 0 < b := by linarith
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : p < 1 := by linarith [hp.2]
  have hg := symBinaryGaussDiv_contDiff_three a
  have hgd : ContDiff ℝ 2 (deriv g) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ ((2 : ℕ) + 1) g from hg)).2.2
  have hPoisson (x : ℝ) (hx : x ∈ Icc (-a) a) :
      HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (deriv (deriv f) x) x := by
    have hx' : 0 < r + x / 2 := by unfold r; linarith [hx.1]
    obtain ⟨h₁, h₂⟩ := centered_poisson_binary_root_derivatives ha' hb' hp₀ hp₁ hx'
    exact ⟨h₁.deriv ▸ h₁, h₂.deriv ▸ h₂⟩
  let d := fun x => deriv f x - deriv g x
  have hd0 : |d 0| ≤ L / b := by
    unfold d g
    rw [symBinaryGaussDiv_center_slope_zero, sub_zero]
    exact hcenter ha hb hp hnear
  have hD (x : ℝ) (hx : x ∈ Icc (-a) a) :
      HasDerivAt d (deriv (deriv f) x - deriv (deriv g) x) x :=
    (hPoisson x hx).2.sub ((hgd.differentiable (by norm_num) x).hasDerivAt)
  have hDbd (x : ℝ) (hx : x ∈ Icc (-a) a) :
      |deriv (deriv f) x - deriv (deriv g) x| ≤ K / b :=
    hcurv ha' ha.2 hb hp hnear (abs_le.mpr hx)
  have hzero : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith, ha'.le⟩
  have hΔ (x : ℝ) (hx : x ∈ Icc (-a) a) : |d x| ≤ C₁ / b := by
    have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := d) (s := Icc (-a) a) (C := K / b)
      (fun x hx => (hD x hx).hasDerivWithinAt)
      (fun x hx => Real.norm_eq_abs _ ▸ hDbd x hx) (convex_Icc _ _) hzero hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hLip
    have hx' : |x| ≤ A := (abs_le.mpr hx).trans ha.2
    have hxBound : |d x - d 0| ≤ (K * A) / b := calc
      _ ≤ (K / b) * |x| := hLip
      _ ≤ (K / b) * A := mul_le_mul_of_nonneg_left hx' (div_nonneg hK hb'.le)
      _ = _ := by ring
    have heq : d x = (d x - d 0) + d 0 := by ring
    rw [heq, show C₁ / b = K * A / b + L / b by unfold C₁; ring]
    exact (abs_add_le _ _).trans (add_le_add hxBound hd0)
  refine ⟨hΔ t ht, ?_⟩
  have hval := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => f x - g x) (s := Icc (-a) a) (C := C₁ / b)
    (fun x hx => ((hPoisson x hx).1.sub ((hg.differentiable (by norm_num) x).hasDerivAt)).hasDerivWithinAt)
    (fun x hx => Real.norm_eq_abs _ ▸ hΔ x hx) (convex_Icc _ _) ⟨le_rfl, by linarith⟩ ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hval
  have harg : |t - -a| ≤ 2 * A := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2, ha.2]
  change |(f t - f (-a)) - (g t - g (-a))| ≤ C₀ / b
  rw [show f t - f (-a) - (g t - g (-a)) = (f t - g t) - (f (-a) - g (-a)) by ring]
  calc
    _ ≤ (C₁ / b) * |t - -a| := hval
    _ ≤ (C₁ / b) * (2 * A) := mul_le_mul_of_nonneg_left harg (div_nonneg hC₁ hb'.le)
    _ = _ := by unfold C₀; ring

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_curve_comparison
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
