import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianThreshold

/-!
# Scalar crossing of the optimized local binary contrast

The central location is handled by the maximum property. For monotonicity it
suffices to control the variation in the binary weight and the fixed-weight
width derivative.
-/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- A fixed-weight width gain which dominates the variation of the binary
weight is inherited by the maximized central contrast. -/
theorem strictMonoOn_contrast_of_width_gain {S U : Set ℝ} {F : ℝ → ℝ → ℝ → ℝ} {p t : ℝ → ℝ}
    {m L ε : ℝ} (hε : 0 ≤ ε) (hgain : ε * L < m)
    (ht : ∀ a ∈ S, t a ∈ U)
    (hopt : ∀ a ∈ S, ∀ x ∈ U, F a (p a) x ≤ F a (p a) (t a))
    (hwidth : ∀ x ∈ S, ∀ y ∈ S, x < y →
      m * (y - x) ≤ F y (p x) (t x) - F x (p x) (t x))
    (hweight : ∀ x ∈ S, ∀ y ∈ S, x < y → |p y - p x| ≤ L * (y - x))
    (hvariation : ∀ x ∈ S, ∀ y ∈ S, x < y →
      |F y (p y) (t x) - F y (p x) (t x)| ≤ ε * |p y - p x|) :
    StrictMonoOn (fun a => F a (p a) (t a)) S := by
  intro x hx y hy hxy
  have hopt' := hopt y hy (t x) (ht x hx)
  have hw := hwidth x hx y hy hxy
  have hv := (hvariation x hx y hy hxy).trans
    (mul_le_mul_of_nonneg_left (hweight x hx y hy hxy) hε)
  have hv' := (abs_le.mp hv).1
  have hgt := mul_lt_mul_of_pos_right hgain (sub_pos.mpr hxy)
  linarith

/-- A strictly increasing local Poisson contrast with a uniform vanishing
distance to the Gaussian contrast has a unique interior crossing for large dark current. -/
theorem existsUnique_local_contrast_crossing {aStar δ K : ℝ}
    (haStar : 0 < aStar) (hδ : 0 < δ) (hpos : 0 < aStar - δ) (hK : 0 ≤ K)
    (hroot : symBinaryGaussContrast aStar = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ {b : ℝ} {g : ℝ → ℝ}, B ≤ b →
      ContinuousOn g (Icc (aStar - δ) (aStar + δ)) →
      StrictMonoOn g (Icc (aStar - δ) (aStar + δ)) →
      (∀ a ∈ Icc (aStar - δ) (aStar + δ), |g a - symBinaryGaussContrast a| ≤ K / b ^ 2) →
      ∃! a : ℝ, a ∈ Ioo (aStar - δ) (aStar + δ) ∧ g a = 0 := by
  let l := aStar - δ
  let r := aStar + δ
  let H := symBinaryGaussContrast
  have hl : 0 < l := hpos
  have hr : 0 < r := by unfold r; linarith
  have hleft : H l < 0 := ((symBinaryGaussContrast_sign_of_root haStar hl hroot).1).2
    (by unfold l; linarith)
  have hright : 0 < H r := ((symBinaryGaussContrast_sign_of_root haStar hr hroot).2).2
    (by unfold r; linarith)
  let ε := min (-H l) (H r) / 2
  have hε : 0 < ε := div_pos (lt_min (neg_pos.mpr hleft) hright) (by norm_num)
  have hεL : ε < -H l := by
    have h := min_le_left (-H l) (H r)
    unfold ε
    linarith
  have hεR : ε < H r := by
    have h := min_le_right (-H l) (H r)
    unfold ε
    linarith
  let B := 1 + K / ε
  have hB : 0 < B := by unfold B; positivity
  have hlr : l ≤ r := by unfold l r; linarith
  refine ⟨B, hB, fun {b g} hb hg hm hdiff => ?_⟩
  have hb' : 0 < b := hB.trans_le hb
  have hbr : b ≤ b ^ 2 := by
    have hB₁ : 1 ≤ B := by unfold B; exact le_add_of_nonneg_right (div_nonneg hK hε.le)
    nlinarith [mul_nonneg (sub_nonneg.mpr (hB₁.trans hb)) hb'.le]
  have hKsmall : K / b ^ 2 < ε := calc
    _ ≤ K / b := div_le_div_of_nonneg_left hK hb' hbr
    _ < ε := (div_lt_iff₀ hb').2 (by
      have h := (div_lt_iff₀ hε).1 (show K / ε < b by unfold B at hb; linarith)
      linarith)
  have hgl : g l < 0 := by
    have hh := (hdiff l ⟨le_rfl, hlr⟩).trans_lt hKsmall
    linarith [le_abs_self (g l - H l)]
  have hgr : 0 < g r := by
    have hh := (hdiff r ⟨hlr, le_rfl⟩).trans_lt hKsmall
    linarith [neg_abs_le (g r - H r)]
  obtain ⟨a, ha, hazero⟩ := intermediate_value_Icc hlr hg
    (show (0 : ℝ) ∈ Icc (g l) (g r) from ⟨hgl.le, hgr.le⟩)
  have ha' : a ∈ Ioo l r := by
    refine ⟨lt_of_le_of_ne ha.1 ?_, lt_of_le_of_ne ha.2 ?_⟩
    · intro h
      rw [← h] at hazero
      exact hgl.ne hazero
    · intro h
      rw [h] at hazero
      exact hgr.ne' hazero
  exact ⟨a, ⟨ha', hazero⟩, fun x hx =>
    hm.injOn (Ioo_subset_Icc_self hx.1) ha (hx.2.trans hazero.symm)⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.strictMonoOn_contrast_of_width_gain,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.existsUnique_local_contrast_crossing] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
