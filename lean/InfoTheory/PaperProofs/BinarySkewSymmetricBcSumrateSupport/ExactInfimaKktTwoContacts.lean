import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaCurvatureSwitch

/-! # A convex–concave–convex scalar KKT minorant -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

/-- A convex numerator with positive exterior samples and a negative middle
sample has a positive, nonpositive, positive sign profile. -/
theorem convex_scalar_two_switches (f : ℝ → ℝ) {l m u : ℝ}
    (hl : 0 < l) (hlm : l < m) (hmu : m < u) (hu : u < 1)
    (hConvex : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) f) (hCont : ContinuousOn f (Set.Icc l u))
    (hL : 0 < f l) (hM : f m < 0) (hR : 0 < f u) :
    ∃ a ∈ Set.Ioo l m, ∃ b ∈ Set.Ioo m u,
      (∀ t ∈ Set.Ioo (0 : ℝ) a, 0 < f t) ∧
      (∀ t ∈ Set.Ioo a b, f t ≤ 0) ∧ (∀ t ∈ Set.Ioo b 1, 0 < f t) := by
  have hContL : ContinuousOn f (Set.Icc l m) := hCont.mono (fun _ ht => ⟨ht.1, ht.2.trans hmu.le⟩)
  have hContR : ContinuousOn f (Set.Icc m u) := hCont.mono (fun _ ht => ⟨hlm.le.trans ht.1, ht.2⟩)
  obtain ⟨a, ha, hZa⟩ := intermediate_value_Icc' hlm.le hContL (show 0 ∈ Set.Icc (f m) (f l) from ⟨hM.le, hL.le⟩)
  obtain ⟨b, hb, hZb⟩ := intermediate_value_Icc hmu.le hContR (show 0 ∈ Set.Icc (f m) (f u) from ⟨hM.le, hR.le⟩)
  have hal : l < a := lt_of_le_of_ne ha.1 (by intro h; rw [← h] at hZa; linarith)
  have ham : a < m := lt_of_le_of_ne ha.2 (by intro h; rw [h] at hZa; linarith)
  have hbm : m < b := lt_of_le_of_ne hb.1 (by intro h; rw [← h] at hZb; linarith)
  have hbu : b < u := lt_of_le_of_ne hb.2 (by intro h; rw [h] at hZb; linarith)
  have hmOpen : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl.trans hlm, hmu.trans hu⟩
  refine ⟨a, ⟨hal, ham⟩, b, ⟨hbm, hbu⟩, ?_, ?_, ?_⟩
  · intro t ht
    have hSec := hConvex.secant_mono_aux1 ⟨ht.1, ht.2.trans (ham.trans hmOpen.2)⟩ hmOpen ht.2 ham
    rw [hZa, mul_zero] at hSec
    by_contra! h
    exact (not_lt_of_ge hSec) (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ham.le) h)
      (mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) hM))
  · intro t ht
    have hSub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun _ hx => ⟨(hl.trans hal).trans_le hx.1, hx.2.trans_lt (hbu.trans hu)⟩
    have hV := hConvex.subset hSub (convex_Icc a b)
    have h := convex_le_affine_of_endpoint_bounds f hV (a := 0) (m := 0)
      (by simp [hZa]) (by simp [hZb]) t ⟨ht.1.le, ht.2.le⟩
    simpa only [zero_mul, add_zero] using h
  · intro t ht
    have hSec := hConvex.secant_mono_aux1 hmOpen ⟨(hmOpen.1.trans hbm).trans ht.1, ht.2⟩ hbm ht.1
    rw [hZb, mul_zero] at hSec
    by_contra! h
    exact (not_lt_of_ge hSec) (add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sub_pos.mpr ht.1) hM)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbm.le) h))

/-- If two exact stationary contacts lie in the outer convex branches, the
middle concave branch lies strictly above their common tangent as well. -/
theorem strict_affine_minorant_of_two_curvature_switches (f : ℝ → ℝ)
    {a b k₀ k₁ m c : ℝ} (hOrder : k₀ ≤ k₁)
    (ha : a ∈ Set.Ioo (0 : ℝ) k₀) (hb : b ∈ Set.Ioo k₁ 1)
    (he₀ : f a = c + m * a) (he₁ : f b = c + m * b)
    (hD₀ : HasDerivAt f m a) (hD₁ : HasDerivAt f m b)
    (hCont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f t)
    {f'' : ℝ → ℝ} (hf'' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv f) (f'' t) t)
    (hFirst : ∀ t ∈ Set.Ioo (0 : ℝ) k₀, 0 < f'' t)
    (hMiddle : ∀ t ∈ Set.Ioo k₀ k₁, f'' t ≤ 0)
    (hLast : ∀ t ∈ Set.Ioo k₁ 1, 0 < f'' t) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (m + c) * t + c * (1 - t) ≤ f t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ a → t ≠ b → (m + c) * t + c * (1 - t) < f t := by
  have hk₀ : 0 ≤ k₀ := (ha.1.trans ha.2).le
  have hk₁ : k₁ ≤ 1 := (hb.1.trans hb.2).le
  have hC₀ : ContinuousOn f (Set.Icc (0 : ℝ) k₀) := hCont.mono (fun _ ht => ⟨ht.1, ht.2.trans (hOrder.trans hk₁)⟩)
  have hC₁ : ContinuousOn f (Set.Icc k₁ 1) := hCont.mono (fun _ ht => ⟨(hk₀.trans hOrder).trans ht.1, ht.2⟩)
  have hOpenL : Set.Ioo (0 : ℝ) k₀ ⊆ Set.Ioo 0 1 := fun _ ht => ⟨ht.1, ht.2.trans_le (hOrder.trans hk₁)⟩
  have hOpenR : Set.Ioo k₁ 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ht => ⟨(hk₀.trans hOrder).trans_lt ht.1, ht.2⟩
  have hOpenM : Set.Ioo k₀ k₁ ⊆ Set.Ioo (0 : ℝ) 1 := fun _ ht => ⟨hk₀.trans_lt ht.1, ht.2.trans_le hk₁⟩
  have hDiff₀ : DifferentiableOn ℝ f (Set.Ioo (0 : ℝ) k₀) := fun _ ht => (hf' _ (hOpenL ht)).differentiableWithinAt
  have hDiff₁ : DifferentiableOn ℝ f (Set.Ioo k₁ 1) := fun _ ht => (hf' _ (hOpenR ht)).differentiableWithinAt
  have hMono₀ : StrictMonoOn (deriv f) (Set.Ioo (0 : ℝ) k₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ ht => (hf'' _ (hOpenL ht)).continuousAt.continuousWithinAt)
    rw [interior_Ioo]
    intro t ht
    rw [(hf'' _ (hOpenL ht)).deriv]
    exact hFirst t ht
  have hMono₁ : StrictMonoOn (deriv f) (Set.Ioo k₁ 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ ht => (hf'' _ (hOpenR ht)).continuousAt.continuousWithinAt)
    rw [interior_Ioo]
    intro t ht
    rw [(hf'' _ (hOpenR ht)).deriv]
    exact hLast t ht
  have hCM : ConcaveOn ℝ (Set.Icc k₀ k₁) f := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
      (hCont.mono (fun _ ht => ⟨hk₀.trans ht.1, ht.2.trans hk₁⟩)) ?_ ?_ ?_
    · rw [interior_Icc]
      exact fun _ ht => (hf' _ (hOpenM ht)).differentiableWithinAt
    · rw [interior_Icc]
      exact fun _ ht => (hf'' _ (hOpenM ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      change deriv (deriv f) t ≤ 0
      rw [(hf'' _ (hOpenM ht)).deriv]
      exact hMiddle t ht
  have h₀ : c + m * k₀ < f k₀ := by
    have h := strict_tangent_on_of_deriv_strictMono ha ⟨hk₀, le_rfl⟩ (ne_of_gt ha.2) hC₀ hDiff₀ hMono₀
    rw [he₀, hD₀.deriv] at h
    nlinarith only [h]
  have h₁ : c + m * k₁ < f k₁ := by
    have h := strict_tangent_on_of_deriv_strictMono hb ⟨le_rfl, hk₁⟩ (ne_of_lt hb.1) hC₁ hDiff₁ hMono₁
    rw [he₁, hD₁.deriv] at h
    nlinarith only [h]
  let e := min (f k₀ - (c + m * k₀)) (f k₁ - (c + m * k₁))
  have he : 0 < e := lt_min (sub_pos.mpr h₀) (sub_pos.mpr h₁)
  have hEL : -f k₀ ≤ -(c + e) + (-m) * k₀ := by
    have h := min_le_left (f k₀ - (c + m * k₀)) (f k₁ - (c + m * k₁))
    change e ≤ f k₀ - (c + m * k₀) at h
    linarith only [h]
  have hER : -f k₁ ≤ -(c + e) + (-m) * k₁ := by
    have h := min_le_right (f k₀ - (c + m * k₀)) (f k₁ - (c + m * k₁))
    change e ≤ f k₁ - (c + m * k₁) at h
    linarith only [h]
  refine strict_affine_minorant_of_contact_intervals f ha hb he₀ he₁ hD₀ hD₁ hC₀ hC₁ hDiff₀ hDiff₁ hMono₀ hMono₁ ?_
  intro t ht htL htR
  have ht₀ : k₀ < t := lt_of_not_ge (fun h => htL ⟨ht.1, h⟩)
  have ht₁ : t < k₁ := lt_of_not_ge (fun h => htR ⟨h, ht.2⟩)
  have h := convex_le_affine_of_endpoint_bounds (-f) hCM.neg hEL hER t ⟨ht₀.le, ht₁.le⟩
  change -f t ≤ -(c + e) + (-m) * t at h
  linarith only [h, he]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.convex_scalar_two_switches,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.strict_affine_minorant_of_two_curvature_switches] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
