import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianContactGeometry

/-!
# Exact contacts at the first Gaussian binary transition

The two endpoints and the center are the only candidates for a maximum.
At equal contact values the endpoint derivatives point outward and the center
has strictly negative second derivative.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma symBinaryGaussDiv_deriv_neg (a t : ℝ) :
    deriv (symBinaryGaussDiv a) (-t) = -deriv (symBinaryGaussDiv a) t := by
  let f := symBinaryGaussDiv a
  have h := ((symBinaryGaussDiv_contDiff_three a).differentiable (by norm_num) (-t)).hasDerivAt
  have hd := h.comp t (hasDerivAt_neg' t)
  have he : (fun x => f (-x)) = f := funext (symBinaryGaussDiv_neg a)
  change HasDerivAt (fun x => f (-x)) (deriv f (-t) * -1) t at hd
  rw [he] at hd
  linarith [hd.deriv]

private lemma symBinaryGaussDiv_deriv_zero (a : ℝ) :
    deriv (symBinaryGaussDiv a) 0 = 0 := by
  have h := symBinaryGaussDiv_deriv_neg a 0
  rw [neg_zero] at h
  linarith

private lemma symBinaryGaussDiv_slope_ratio_lt {a x y : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hxy : x < y) :
    deriv (symBinaryGaussDiv a) x / x < deriv (symBinaryGaussDiv a) y / y := by
  let d := symBinaryGaussDiv a
  let p := deriv d
  have hp : ContDiff ℝ 2 p := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ ((2 : ℕ) + 1) d from symBinaryGaussDiv_contDiff_three a)).2.2
  have hconv : StrictConvexOn ℝ (Ici (0 : ℝ)) p :=
    ((symBinaryGaussDiv_second_deriv_strictMonoOn ha).mono interior_subset).strictConvexOn_of_deriv
      (convex_Ici _) hp.continuous.continuousOn
  have hy := hx.trans hxy
  have hq := div_pos hx hy
  have hqc := sub_pos.mpr ((div_lt_one hy).mpr hxy)
  have hweights : (1 - x / y) + x / y = 1 := by ring
  have h := hconv.2 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    (show y ∈ Ici 0 from mem_Ici.mpr hy.le) hy.ne hqc hq hweights
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
    div_mul_cancel₀ _ hy.ne'] at h
  have h0 : p 0 = 0 := symBinaryGaussDiv_deriv_zero a
  rw [h0, mul_zero, zero_add] at h
  change p x / x < p y / y
  refine (div_lt_iff₀ hx).2 (h.trans_eq ?_)
  ring

/-- The Gaussian binary divergence at a positive interior point lies strictly below
one of its values at the center and the endpoint. -/
theorem symBinaryGaussDiv_lt_max_center_endpoint {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo 0 a) :
    symBinaryGaussDiv a t < max (symBinaryGaussDiv a 0) (symBinaryGaussDiv a a) := by
  let f := symBinaryGaussDiv a
  have hcont := (symBinaryGaussDiv_contDiff_three a).continuous
  by_cases hp : 0 ≤ deriv f t
  · have hmono : StrictMonoOn f (Icc t a) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
      hcont.continuousOn fun x hx => by
        rw [interior_Icc] at hx
        have h := symBinaryGaussDiv_slope_ratio_lt ha ht.1 hx.1
        exact (div_pos_iff_of_pos_right (ht.1.trans hx.1)).mp
          ((div_nonneg hp ht.1.le).trans_lt h)
    exact (hmono ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2).trans_le (le_max_right _ _)
  · have hanti : StrictAntiOn f (Icc 0 t) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
      hcont.continuousOn fun x hx => by
        rw [interior_Icc] at hx
        have h := symBinaryGaussDiv_slope_ratio_lt ha hx.1 hx.2
        simpa only [zero_mul] using (div_lt_iff₀ hx.1).1
          (h.trans (div_neg_of_neg_of_pos (lt_of_not_ge hp) ht.1))
    exact (hanti ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1).trans_le (le_max_left _ _)

/-- The endpoint contact is simple whenever the endpoint value dominates the center. -/
theorem symBinaryGaussDiv_endpoint_deriv_pos {a : ℝ} (ha : 0 < a)
    (hca : symBinaryGaussDiv a 0 ≤ symBinaryGaussDiv a a) :
    0 < deriv (symBinaryGaussDiv a) a := by
  by_contra! h
  have hanti : StrictAntiOn (symBinaryGaussDiv a) (Icc 0 a) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (symBinaryGaussDiv_contDiff_three a).continuous.continuousOn
      fun x hx => by
        rw [interior_Icc] at hx
        simpa only [zero_mul] using (div_lt_iff₀ hx.1).1
          ((symBinaryGaussDiv_slope_ratio_lt ha hx.1 hx.2).trans_le (div_nonpos_of_nonpos_of_nonneg h ha.le))
  exact hca.not_gt (hanti ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha)

/-- Equal center and endpoint values force strictly negative central curvature. -/
theorem symBinaryGaussDiv_curvature_neg_at_equal_contacts {a : ℝ} (ha : 0 < a)
    (hEq : symBinaryGaussDiv a 0 = symBinaryGaussDiv a a) :
    deriv (deriv (symBinaryGaussDiv a)) 0 < 0 := by
  by_contra! h
  let f := symBinaryGaussDiv a
  have hd : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ ((2 : ℕ) + 1) f from symBinaryGaussDiv_contDiff_three a)).2.2
  have hmono : StrictMonoOn (deriv f) (Icc 0 a) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hd.continuous.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      exact h.trans_lt (symBinaryGaussDiv_second_deriv_strictMonoOn ha
        (show (0 : ℝ) ∈ Ici (0 : ℝ) from mem_Ici.mpr le_rfl)
        (show x ∈ Ici (0 : ℝ) from hx.1.le) hx.1)
  have hfmono : StrictMonoOn f (Icc 0 a) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (symBinaryGaussDiv_contDiff_three a).continuous.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      have hh := hmono ⟨le_rfl, ha.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
      rwa [symBinaryGaussDiv_deriv_zero] at hh
  exact hEq.not_lt (hfmono ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha)

/-- At the Gaussian threshold the contacts are exactly the center and two endpoints,
with a strictly quadratic center and simple endpoints. -/
theorem symBinaryGaussDiv_threshold_contacts {a : ℝ} (ha : 0 < a)
    (hroot : symBinaryGaussContrast a = 0) :
    symBinaryGaussDiv a (-a) = symBinaryGaussDiv a a ∧
      symBinaryGaussDiv a 0 = symBinaryGaussDiv a a ∧
      (∀ t ∈ Ioo (-a) a, t ≠ 0 → symBinaryGaussDiv a t < symBinaryGaussDiv a a) ∧
      deriv (symBinaryGaussDiv a) (-a) < 0 ∧
      0 < deriv (symBinaryGaussDiv a) a ∧
      deriv (symBinaryGaussDiv a) 0 = 0 ∧
      deriv (deriv (symBinaryGaussDiv a)) 0 < 0 := by
  have heven := symBinaryGaussDiv_neg a a
  have hEq : symBinaryGaussDiv a 0 = symBinaryGaussDiv a a := by
    unfold symBinaryGaussContrast at hroot
    rw [heven] at hroot
    linarith
  have hp := symBinaryGaussDiv_endpoint_deriv_pos ha hEq.le
  refine ⟨heven, hEq, ?_, ?_, hp, symBinaryGaussDiv_deriv_zero a,
    symBinaryGaussDiv_curvature_neg_at_equal_contacts ha hEq⟩
  · intro t ht ht₀
    have habs : |t| ∈ Ioo 0 a := ⟨abs_pos.mpr ht₀, abs_lt.mpr ht⟩
    have hAbs : symBinaryGaussDiv a |t| = symBinaryGaussDiv a t := by
      by_cases hs : 0 ≤ t
      · rw [abs_of_nonneg hs]
      · rw [abs_of_neg (lt_of_not_ge hs), symBinaryGaussDiv_neg]
    have h := symBinaryGaussDiv_lt_max_center_endpoint ha habs
    rwa [hAbs, hEq, max_self] at h
  · rw [symBinaryGaussDiv_deriv_neg]
    exact neg_neg_of_pos hp

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_lt_max_center_endpoint,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_endpoint_deriv_pos,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_curvature_neg_at_equal_contacts,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.symBinaryGaussDiv_threshold_contacts] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
