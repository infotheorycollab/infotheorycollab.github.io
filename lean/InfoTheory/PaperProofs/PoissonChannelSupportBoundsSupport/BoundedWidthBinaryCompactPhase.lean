import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianSubthresholdMargins
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryCurveComparison
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinarySupportCriterion
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWeightUniform

/-! # Poisson binary optimality away from the Gaussian threshold -/

open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

set_option maxHeartbeats 1000000 in
/-- Binary optimality transfers uniformly on every fixed compact width
interval strictly below the Gaussian crossing. -/
theorem centered_poisson_binary_below_gaussian_compact {l r aStar : ℝ}
    (hl : 0 < l) (hlr : l ≤ r) (hr : r < aStar) (hroot : symBinaryGaussContrast aStar = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ {a b : ℝ}, a ∈ Icc l r → B ≤ b →
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2), opt.k = 2 := by
  obtain ⟨η, m, e, hη, hη', hm, he, hG⟩ := symBinaryGaussDiv_subthreshold_margins hl hlr hr hroot
  obtain ⟨Bw, D, hBw, hD, hw⟩ := centered_poisson_binary_stationary_weight_rate hl hlr
  obtain ⟨C₁, C₀, hC₁, hC₀, hcomp⟩ := centered_poisson_binary_curve_comparison hl hlr hD
  let B := max (max Bw (2 * r + 2)) (max (C₁ / m + 1) (C₀ / e))
  have hB : 0 < B := hBw.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨B, hB, fun {a b} ha hb opt => ?_⟩
  have hb' := hB.trans_le hb
  have hba : 2 * r + 2 ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hbw : Bw ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have ha' := hl.trans_le ha.1
  have hC1 : C₁ / b < m := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
    exact (div_lt_iff₀ hb').mpr (by
      have h' := (div_lt_iff₀ hm).mp (show C₁ / m < b by linarith)
      linarith only [h'])
  have hC0 : C₀ / b ≤ e := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
    exact (div_le_iff₀ hb').mpr (by linarith only [(div_le_iff₀ he).mp h])
  obtain ⟨p, hp, hstat, hpnear, _⟩ := hw hbw ha
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hp₁ : p < 1 := by linarith only [hp.2]
  let P := 2 * b * a + a ^ 2
  let Q := twoPointQ (b ^ 2) P p
  let f := fun s => poissonKL ((b + a / 2 + s / 2) ^ 2) Q
  have hEnds : f a = f (-a) := by
    unfold f Q P
    rw [show b + a / 2 + a / 2 = b + a by ring,
      show b + a / 2 + -a / 2 = b by ring]
    exact sub_eq_zero.mp hstat
  apply (centered_shamaiOptimizer_binary_iff_curve ha' hb' hp₀ hp₁ hstat opt).2
  change ∀ t ∈ Icc (-a) a, f t ≤ f (-a)
  let left := a * (-1 + η)
  let right := a * (1 - η)
  have hleft₁ : -a ≤ left := by unfold left; nlinarith [mul_pos ha' hη]
  have hleft₂ : left ≤ a := by unfold left; nlinarith [mul_le_mul_of_nonneg_left hη' ha'.le]
  have hright₁ : -a ≤ right := by unfold right; nlinarith [mul_le_mul_of_nonneg_left hη' ha'.le]
  have hright₂ : right ≤ a := by unfold right; nlinarith [mul_pos ha' hη]
  have hdiff (s : ℝ) (hs : s ∈ Icc (-a) a) : HasDerivAt f (deriv f s) s := by
    have hpos : 0 < b + a / 2 + s / 2 := by linarith only [hb', hs.1]
    have h := (centered_poisson_binary_root_derivatives ha' hb' hp₀ hp₁ hpos).1
    exact h.deriv ▸ h
  have hratio (s : ℝ) : a * (s / a) = s := mul_div_cancel₀ _ ha'.ne'
  have hLeft : StrictAntiOn f (Icc (-a) left) := by
    have hsub : Icc (-a) left ⊆ Icc (-a) a := Icc_subset_Icc le_rfl hleft₂
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs => (hdiff s (hsub hs)).continuousAt.continuousWithinAt) ?_
    intro s hs
    have hs' : s ∈ Icc (-a) left := interior_subset hs
    have hsQ : s / a ∈ Icc (-1 : ℝ) (-1 + η) := by
      constructor
      · exact (le_div_iff₀ ha').mpr (by linarith only [hs'.1])
      · exact (div_le_iff₀ ha').mpr (by simpa only [left, mul_comm] using hs'.2)
    have hg := (hG a ha).2.1 (s / a) hsQ
    rw [hratio] at hg
    have hc := (abs_le.mp (hcomp ha hba hp hpnear s (hsub hs')).1).2
    change deriv f s - deriv (symBinaryGaussDiv a) s ≤ C₁ / b at hc
    linarith only [hg, hc, hC1]
  have hRight : StrictMonoOn f (Icc right a) := by
    have hsub := Icc_subset_Icc hright₁ (le_refl a)
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hdiff s (hsub hs)).continuousAt.continuousWithinAt) ?_
    intro s hs
    have hs' : s ∈ Icc right a := interior_subset hs
    have hsQ : s / a ∈ Icc (1 - η) 1 := by
      exact ⟨(le_div_iff₀ ha').mpr (by simpa only [right, mul_comm] using hs'.1),
        (div_le_iff₀ ha').mpr (by simpa only [one_mul] using hs'.2)⟩
    have hg := (hG a ha).1 (s / a) hsQ
    rw [hratio] at hg
    have hc := (abs_le.mp (hcomp ha hba hp hpnear s (hsub hs')).1).1
    change -(C₁ / b) ≤ deriv f s - deriv (symBinaryGaussDiv a) s at hc
    linarith only [hg, hc, hC1]
  intro t ht
  by_cases hL : t ≤ left
  · exact hLeft.antitoneOn ⟨le_rfl, hleft₁⟩ ⟨ht.1, hL⟩ ht.1
  by_cases hR : right ≤ t
  · rw [← hEnds]
    exact hRight.monotoneOn ⟨hR, ht.2⟩ ⟨hright₂, le_rfl⟩ ht.2
  have hmid : t / a ∈ Icc (-1 + η) (1 - η) := by
    exact ⟨(le_div_iff₀ ha').mpr (by simpa only [left, mul_comm] using (lt_of_not_ge hL).le),
      (div_le_iff₀ ha').mpr (by simpa only [right, mul_comm] using (lt_of_not_ge hR).le)⟩
  have hg := (hG a ha).2.2 (t / a) hmid
  rw [hratio, ← symBinaryGaussDiv_neg a a] at hg
  have hc := (abs_le.mp (hcomp ha hba hp hpnear t ht).2).2
  change (f t - f (-a)) - (symBinaryGaussDiv a t - symBinaryGaussDiv a (-a)) ≤ C₀ / b at hc
  linarith only [hg, hc, hC0]

set_option maxHeartbeats 1000000 in
/-- Strictly above the Gaussian crossing on a compact width interval, the
Poisson central row excludes binary optimality for large dark current. -/
theorem centered_poisson_binary_above_gaussian_compact {l r aStar : ℝ}
    (haStar : 0 < aStar) (hl : aStar < l) (hlr : l ≤ r) (hroot : symBinaryGaussContrast aStar = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ {a b : ℝ}, a ∈ Icc l r → B ≤ b →
      ∀ opt : ShamaiOptimizer (b ^ 2) (2 * b * a + a ^ 2), opt.k ≠ 2 := by
  let H := symBinaryGaussContrast
  let W := fun x : ℝ × ℝ => symBinaryGaussDiv x.1 x.2
  let center := fun a : ℝ => (a, (0 : ℝ))
  let right := fun a : ℝ => (a, a)
  let left := fun a : ℝ => (a, -a)
  have hW : Continuous W := symBinaryGaussDiv_joint_continuous
  have hCenter : Continuous center := continuous_id.prodMk continuous_const
  have hRight : Continuous right := continuous_id.prodMk continuous_id
  have hLeft : Continuous left := continuous_id.prodMk continuous_id.neg
  have hH : Continuous H := by
    change Continuous ((W ∘ center) - fun a => (1 / 2 : ℝ) * ((W ∘ right) a + (W ∘ left) a))
    exact (hW.comp hCenter).sub (((hW.comp hRight).add (hW.comp hLeft)).const_mul (1 / 2))
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc l r).Nonempty from ⟨l, le_rfl, hlr⟩) hH.continuousOn
  have h0 : 0 < l := haStar.trans hl
  have hPos : 0 < H x := ((symBinaryGaussContrast_sign_of_root haStar
    (h0.trans_le hx.1) hroot).2).2 (hl.trans_le hx.1)
  obtain ⟨Bw, D, hBw, hD, hw⟩ := centered_poisson_binary_stationary_weight_rate h0 hlr
  obtain ⟨C₁, C₀, _, hC₀, hcomp⟩ := centered_poisson_binary_curve_comparison h0 hlr hD
  let B := max (max Bw (2 * r + 2)) (C₀ / H x + 1)
  have hB : 0 < B := hBw.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨B, hB, fun {a b} ha hb opt hbin => ?_⟩
  have hb' := hB.trans_le hb
  have hba : 2 * r + 2 ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hbw : Bw ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hsmall : C₀ / b < H x := by
    have h := (le_max_right _ _).trans hb
    exact (div_lt_iff₀ hb').mpr (by
      have h' := (div_lt_iff₀ hPos).mp (show C₀ / H x < b by linarith)
      linarith only [h'])
  have ha' := h0.trans_le ha.1
  obtain ⟨p, hp, hstat, hpnear, _⟩ := hw hbw ha
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hp₁ : p < 1 := by linarith only [hp.2]
  have hzero : (0 : ℝ) ∈ Icc (-a) a := ⟨by linarith only [ha'], ha'.le⟩
  have he := (centered_shamaiOptimizer_binary_iff_curve ha' hb' hp₀ hp₁ hstat opt).1 hbin 0 hzero
  have h := (abs_le.mp (hcomp ha hba hp hpnear 0 hzero).2).1
  have hH' : symBinaryGaussDiv a 0 - symBinaryGaussDiv a (-a) = H a := by
    unfold H symBinaryGaussContrast
    rw [symBinaryGaussDiv_neg]
    ring
  rw [hH'] at h
  have hHle : H x ≤ H a := hmin ha
  linarith only [h, he, hsmall, hHle]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_below_gaussian_compact,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_above_gaussian_compact] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
