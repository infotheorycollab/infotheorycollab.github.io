import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityPrice
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Differentiability of capacity at a unique supporting power price. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Filter Set
open scoped Topology

variable {n r : ℕ}

theorem gaussianMimoSupergradient_nonneg (H : Fin r → Fin n → ℝ) {P p : ℝ}
    (hP : 0 ≤ P) (hp : GaussianPowerSupergradient H P p) : 0 ≤ p := by
  have hQ : 0 ≤ P + 1 := by linarith only [hP]
  have hm := monotoneOn_gaussianMimoCapacity H hP hQ (show P ≤ P + 1 by linarith)
  have hs := hp (P + 1) hQ
  linarith only [hm, hs]

theorem gaussianMimoCapacity_hasDerivAt_of_unique_price (H : Fin r → Fin n → ℝ)
    {P p : ℝ} (hP : 0 < P)
    (hu : ∀ q ≥ 0, GaussianPowerSupergradient H P q → q = p) :
    HasDerivAt (gaussianMimoCapacity H) p P := by
  let g := fun Q => -gaussianMimoCapacity H Q
  let D := Ici (0 : ℝ)
  let left := derivWithin g (Iio P) P
  let right := derivWithin g (Ioi P) P
  have hg : ConvexOn ℝ D g := (concaveOn_gaussianMimoCapacity H).neg
  have hPint : P ∈ interior D := by simpa [D, interior_Ici] using hP
  have hleft : HasDerivWithinAt g left (Iio P) P := hg.hasDerivWithinAt_leftDeriv_of_mem_interior hPint
  have hright : HasDerivWithinAt g right (Ioi P) P := hg.hasDerivWithinAt_rightDeriv_of_mem_interior hPint
  have horder : left ≤ right := hg.leftDeriv_le_rightDeriv_of_mem_interior hPint
  have hsupp (d : ℝ) (hl : left ≤ d) (hr : d ≤ right) :
      GaussianPowerSupergradient H P (-d) := by
    intro Q hQ
    rcases lt_trichotomy Q P with hlt | rfl | hgt
    · have hslope := (hg.slope_le_of_hasDerivWithinAt_Iio hQ hP.le hlt hleft).trans hl
      rw [slope_def_field] at hslope
      have hs := (div_le_iff₀ (sub_pos.mpr hlt)).mp hslope
      change -gaussianMimoCapacity H P - -gaussianMimoCapacity H Q ≤ d * (P - Q) at hs
      linarith only [hs]
    · simp
    · have hslope := hr.trans (hg.le_slope_of_hasDerivWithinAt_Ioi hP.le hQ hgt hright)
      rw [slope_def_field] at hslope
      have hs := (le_div_iff₀ (sub_pos.mpr hgt)).mp hslope
      change d * (Q - P) ≤ -gaussianMimoCapacity H Q - -gaussianMimoCapacity H P at hs
      linarith only [hs]
  have hls := hsupp left le_rfl horder
  have hrs := hsupp right horder le_rfl
  have hl := hu (-left) (gaussianMimoSupergradient_nonneg H hP.le hls) hls
  have hr := hu (-right) (gaussianMimoSupergradient_nonneg H hP.le hrs) hrs
  have hneg : -g = gaussianMimoCapacity H := by
    funext Q
    exact neg_neg _
  have hl' : HasDerivWithinAt (gaussianMimoCapacity H) p (Iio P) P := by
    simpa only [hneg, hl] using hleft.neg
  have hr' : HasDerivWithinAt (gaussianMimoCapacity H) p (Ioi P) P := by
    simpa only [hneg, hr] using hright.neg
  exact hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hl',
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hr'⟩

/-- A capacity curve with a unique supporting price at every positive budget
has continuous first derivative there. -/
theorem gaussianMimoCapacity_contDiffOn_of_unique_price (H : Fin r → Fin n → ℝ)
    (hprice : ∀ P > 0, ∃ p, GaussianPowerSupergradient H P p ∧
      ∀ q ≥ 0, GaussianPowerSupergradient H P q → q = p) :
    ContDiffOn ℝ 1 (gaussianMimoCapacity H) (Ioi 0) := by
  let C := gaussianMimoCapacity H
  have hD (P : ℝ) (hP : 0 < P) : HasDerivAt C (deriv C P) P := by
    obtain ⟨p, _, hu⟩ := hprice P hP
    have h := gaussianMimoCapacity_hasDerivAt_of_unique_price H hP hu
    change HasDerivAt (gaussianMimoCapacity H) _ _
    rwa [h.deriv]
  have hS (P : ℝ) (hP : 0 < P) : GaussianPowerSupergradient H P (deriv C P) := by
    obtain ⟨p, hp, hu⟩ := hprice P hP
    have h := gaussianMimoCapacity_hasDerivAt_of_unique_price H hP hu
    change GaussianPowerSupergradient H P (deriv (gaussianMimoCapacity H) P)
    rwa [h.deriv]
  have hcont : ContinuousOn (deriv C) (Ioi 0) := by
    intro P hP
    have hP₀ : 0 < P := hP
    have hdiff := hD P hP₀
    obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hdiff
    apply tendsto_order.mpr
    constructor
    · intro l hl
      have hmem : ∀ᶠ B in 𝓝[>] P, P < B := self_mem_nhdsWithin
      obtain ⟨B, hB, hlB⟩ := (hmem.and (hright.eventually_const_lt hl)).exists
      let F := fun Q => (C B - C Q) / (B - Q)
      have hF : ContinuousAt F P :=
        (continuousAt_const.sub hdiff.continuousAt).div (continuousAt_const.sub continuousAt_id)
          (sub_ne_zero.mpr hB.ne')
      have hFl : l < F P := by simpa only [F, slope_def_field] using hlB
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hF.tendsto.eventually_const_lt hFl),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB),
        (self_mem_nhdsWithin : ∀ᶠ Q in 𝓝[Ioi (0 : ℝ)] P, Q ∈ Ioi 0)] with Q hQL hQB hQ
      have h := hS Q hQ B (hP₀.trans hB).le
      exact hQL.trans_le ((div_le_iff₀ (sub_pos.mpr hQB)).mpr (by linarith only [h]))
    · intro u hu
      have hmem : ∀ᶠ A in 𝓝[<] P, A < P := self_mem_nhdsWithin
      have hpos : ∀ᶠ A in 𝓝[<] P, 0 < A := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hP₀)
      obtain ⟨A, hA₀, hA, hAu⟩ := (hpos.and (hmem.and (hleft.eventually_lt_const hu))).exists
      let F := fun Q => (C Q - C A) / (Q - A)
      have hF : ContinuousAt F P :=
        (hdiff.continuousAt.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
          (sub_ne_zero.mpr hA.ne')
      have hFu : F P < u := by
        rw [slope_comm C P A, slope_def_field] at hAu
        exact hAu
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hF.tendsto.eventually_lt_const hFu),
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hA),
        (self_mem_nhdsWithin : ∀ᶠ Q in 𝓝[Ioi (0 : ℝ)] P, Q ∈ Ioi 0)] with Q hQU hAQ hQ
      have h := hS Q hQ A hA₀.le
      exact ((le_div_iff₀ (sub_pos.mpr hAQ)).mpr (by linarith only [h])).trans_lt hQU
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
  exact ⟨fun P hP => (hD P hP).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr hcont⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``gaussianMimoSupergradient_nonneg, ``gaussianMimoCapacity_hasDerivAt_of_unique_price,
      ``gaussianMimoCapacity_contDiffOn_of_unique_price] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
