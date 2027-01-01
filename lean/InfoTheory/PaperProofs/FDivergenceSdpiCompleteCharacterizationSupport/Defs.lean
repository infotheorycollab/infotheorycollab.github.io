import Mathlib

/-!
# Core Definitions for Contraction Coefficients of f-Divergences

Definitions matching Section II of `main.tex`:
- `FPlus`: convex generators `f : (0, ∞) → ℝ` with `f(1) = 0`, twice differentiable at `1`, `f''(1) > 0`.
- `f0`, `gbar`, `gbarExt`, `Wf`, `wf`, `divDiff2`, `rightDeriv`, `leftDeriv`, `divDiff2Left`, `divDiff2Right`.
- `fDiv` (`D_f(P ‖ Q)`), `etaF` (`η_f(W)`), `inUClass` (`f ∈ U`), `inUClass2xm` (`f ∈ U_{2×m}`).
- `PhiF` (`Φ_f(c)`), `Kf` (`K_f`), `Lf` (`L_f`), `fChiSq`, `fTiltedChiSq`, `fMax`, `fAlpha`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization

/-- The class `F_+` of convex generators `f : (0, ∞) → ℝ` with `f(1) = 0` and twice
differentiable at `1` with `f''(1) > 0`. -/
structure FPlus where
  f : ℝ → ℝ
  convex : ConvexOn ℝ (Ioi (0 : ℝ)) f
  val_one : f 1 = 0
  f'1 : ℝ
  f''1 : ℝ
  f''1_pos : 0 < f''1
  diff_near_one : ∀ᶠ t in 𝓝 (1 : ℝ), DifferentiableAt ℝ f t
  hasDerivAt_one : HasDerivAt f f'1 1
  hasSecondDerivAt_one : HasDerivAt (deriv f) f''1 1

namespace FPlus

/-- Normalized nonnegative generator `f_0(t) = f(t) - f'(1)(t - 1)`. -/
def f0 (F : FPlus) (t : ℝ) : ℝ := F.f t - F.f'1 * (t - 1)

lemma f0_one (F : FPlus) : F.f0 1 = 0 := by
  simp [f0, F.val_one]

lemma f0_convex (F : FPlus) : ConvexOn ℝ (Ioi (0 : ℝ)) F.f0 := by
  have hlin : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ => -F.f'1 * (t - 1)) := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
      calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
        _ = a * (x - 1) + b * (y - 1) := by ring
    rw [this]
    ring_nf
    exact le_rfl
  convert F.convex.add hlin using 1
  ext t; simp [f0]; ring

lemma f0_hasDerivAt_one (F : FPlus) : HasDerivAt F.f0 0 1 := by
  have h1 := F.hasDerivAt_one
  have h2 : HasDerivAt (fun t : ℝ => F.f'1 * (t - 1)) F.f'1 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul F.f'1
  have h3 : HasDerivAt (fun t => F.f t - F.f'1 * (t - 1)) (F.f'1 - F.f'1) 1 := h1.sub h2
  rw [sub_self] at h3
  exact h3

lemma f0_hasSecondDerivAt_one (F : FPlus) : HasDerivAt (deriv F.f0) F.f''1 1 := by
  have h_eq : deriv F.f0 =ᶠ[𝓝 (1 : ℝ)] (fun t => deriv F.f t - F.f'1) := by
    filter_upwards [F.diff_near_one] with t ht
    have h2 : HasDerivAt (fun s : ℝ => F.f'1 * (s - 1)) F.f'1 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul F.f'1
    exact (ht.hasDerivAt.sub h2).deriv
  exact (F.hasSecondDerivAt_one.sub_const F.f'1).congr_of_eventuallyEq h_eq

lemma f0_nonneg (F : FPlus) {t : ℝ} (ht : 0 < t) : 0 ≤ F.f0 t := by
  by_cases h1 : t = 1
  · subst h1; simp [f0_one]
  · have hslope : 0 ≤ (F.f0 t - F.f0 1) / (t - 1) * (t - 1) := by
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hle : (F.f0 t - F.f0 1) / (t - 1) ≤ 0 := by
          have hlim : Tendsto (slope F.f0 1) (𝓝[<] 1) (𝓝 0) := by
            have hsub : Iio (1 : ℝ) ⊆ ({1}ᶜ : Set ℝ) := fun x hx => ne_of_lt hx
            exact (hasDerivAt_iff_tendsto_slope.mp F.f0_hasDerivAt_one).mono_left
              (nhdsWithin_mono (1 : ℝ) hsub)
          refine ge_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
          have hmono := F.f0_convex.secant_mono (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
            (mem_Ioi.mpr ht) (mem_Ioi.mpr (lt_trans ht hs.1))
            (ne_of_lt hlt) (ne_of_lt hs.2) (le_of_lt hs.1)
          rw [slope_def_field]
          exact hmono
        nlinarith
      · have hge : 0 ≤ (F.f0 t - F.f0 1) / (t - 1) := by
          have hlim : Tendsto (slope F.f0 1) (𝓝[>] 1) (𝓝 0) := by
            have hsub : Ioi (1 : ℝ) ⊆ ({1}ᶜ : Set ℝ) := fun x hx => ne_of_gt hx
            exact (hasDerivAt_iff_tendsto_slope.mp F.f0_hasDerivAt_one).mono_left
              (nhdsWithin_mono (1 : ℝ) hsub)
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsGT hgt] with s hs
          have hmono := F.f0_convex.secant_mono (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
            (mem_Ioi.mpr (lt_trans (by norm_num : (0 : ℝ) < 1) hs.1)) (mem_Ioi.mpr ht)
            (ne_of_gt hs.1) (ne_of_gt hgt) (le_of_lt hs.2)
          rw [slope_def_field]
          exact hmono
        nlinarith
    have hne : t - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [div_mul_cancel₀ _ hne, F.f0_one, sub_zero] at hslope
    exact hslope

lemma f0_pos (F : FPlus) {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) : 0 < F.f0 t := by
  by_contra hle
  push Not at hle
  have hzero : F.f0 t = 0 := le_antisymm hle (F.f0_nonneg ht)
  have hderiv_zero : ∀ s ∈ Ioo (min t 1) (max t 1), deriv F.f0 s = 0 := by
    intro s hs
    have hseg : F.f0 =ᶠ[𝓝 s] 0 := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      have hu_pos : 0 < u := lt_of_le_of_lt (le_min (le_of_lt ht) (by norm_num)) hu.1
      have hle0 : F.f0 u ≤ 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hu
          have ha : 0 ≤ (1 - u) / (1 - t) := div_nonneg (by linarith [hu.2]) (by linarith)
          have hb : 0 ≤ (u - t) / (1 - t) := div_nonneg (by linarith [hu.1]) (by linarith)
          have hab : (1 - u) / (1 - t) + (u - t) / (1 - t) = 1 := by field_simp; ring
          have hu_eq : (1 - u) / (1 - t) * t + (u - t) / (1 - t) * 1 = u := by field_simp; ring
          have hconv := F.f0_convex.2 (mem_Ioi.mpr ht) (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1)) ha hb hab
          simp only [smul_eq_mul, hu_eq, hzero, F.f0_one, mul_zero, add_zero] at hconv
          exact hconv
        · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] at hu
          have ha : 0 ≤ (t - u) / (t - 1) := div_nonneg (by linarith [hu.2]) (by linarith)
          have hb : 0 ≤ (u - 1) / (t - 1) := div_nonneg (by linarith [hu.1]) (by linarith)
          have hab : (t - u) / (t - 1) + (u - 1) / (t - 1) = 1 := by field_simp; ring
          have hu_eq : (t - u) / (t - 1) * 1 + (u - 1) / (t - 1) * t = u := by field_simp; ring
          have hconv := F.f0_convex.2 (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1)) (mem_Ioi.mpr ht) ha hb hab
          simp only [smul_eq_mul, hu_eq, hzero, F.f0_one, mul_zero, add_zero] at hconv
          exact hconv
      exact le_antisymm hle0 (F.f0_nonneg hu_pos)
    exact (hseg.deriv_eq.trans (by simp)).symm.symm
  have h2 := F.f0_hasSecondDerivAt_one
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlim : Tendsto (slope (deriv F.f0) 1) (𝓝[<] 1) (𝓝 F.f''1) := by
      have hsub : Iio (1 : ℝ) ⊆ ({1}ᶜ : Set ℝ) := fun x hx => ne_of_lt hx
      exact (hasDerivAt_iff_tendsto_slope.mp h2).mono_left (nhdsWithin_mono (1 : ℝ) hsub)
    have hlim0 : Tendsto (slope (deriv F.f0) 1) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
      have hds : deriv F.f0 s = 0 := hderiv_zero s (by rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact hs)
      have hd1 : deriv F.f0 1 = 0 := F.f0_hasDerivAt_one.deriv
      simp [slope_def_field, hds, hd1]
    have : F.f''1 = 0 := tendsto_nhds_unique hlim hlim0
    linarith [F.f''1_pos]
  · have hlim : Tendsto (slope (deriv F.f0) 1) (𝓝[>] 1) (𝓝 F.f''1) := by
      have hsub : Ioi (1 : ℝ) ⊆ ({1}ᶜ : Set ℝ) := fun x hx => ne_of_gt hx
      exact (hasDerivAt_iff_tendsto_slope.mp h2).mono_left (nhdsWithin_mono (1 : ℝ) hsub)
    have hlim0 : Tendsto (slope (deriv F.f0) 1) (𝓝[>] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hgt] with s hs
      have hds : deriv F.f0 s = 0 := hderiv_zero s (by rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact hs)
      have hd1 : deriv F.f0 1 = 0 := F.f0_hasDerivAt_one.deriv
      simp [slope_def_field, hds, hd1]
    have : F.f''1 = 0 := tendsto_nhds_unique hlim hlim0
    linarith [F.f''1_pos]

/-- Normalized midpoint generator `ḡ(x) = (1 - x) f_0((1+x)/(1-x)) / (2 f''(1))` on `(-1, 1)`. -/
def gbar (F : FPlus) (x : ℝ) : ℝ :=
  (1 - x) * F.f0 ((1 + x) / (1 - x)) / (2 * F.f''1)

lemma gbar_zero (F : FPlus) : F.gbar 0 = 0 := by
  simp [gbar, F.f0_one]

lemma gbar_nonneg (F : FPlus) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 ≤ F.gbar x := by
  unfold gbar
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have ht : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
  exact div_nonneg (mul_nonneg (le_of_lt h1mx) (F.f0_nonneg ht)) (by linarith [F.f''1_pos])

lemma gbar_pos (F : FPlus) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hne : x ≠ 0) : 0 < F.gbar x := by
  unfold gbar
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have ht : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
  have ht1 : (1 + x) / (1 - x) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq (ne_of_gt h1mx)] at h
    exact hne (by linarith)
  exact div_pos (mul_pos h1mx (F.f0_pos ht ht1)) (by linarith [F.f''1_pos])

lemma gbar_convex (F : FPlus) : ConvexOn ℝ (Ioo (-1 : ℝ) 1) F.gbar := by
  refine ⟨convex_Ioo (-1) 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have h1my : 0 < 1 - y := by linarith [hy.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have h1py : 0 < 1 + y := by linarith [hy.1]
  have hcomb : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
      _ = a * (1 - x) + b * (1 - y) := by ring
  have h1mxy : 0 < 1 - (a * x + b * y) := by
    rw [hcomb]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1mx) (mul_nonneg hb (le_of_lt h1my))
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
  let α := a * (1 - x) / (1 - (a * x + b * y))
  let β := b * (1 - y) / (1 - (a * x + b * y))
  have hα : 0 ≤ α := div_nonneg (mul_nonneg ha (le_of_lt h1mx)) (le_of_lt h1mxy)
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb (le_of_lt h1my)) (le_of_lt h1mxy)
  have hαβ : α + β = 1 := by
    dsimp only [α, β]
    rw [← add_div, ← hcomb, div_self (ne_of_gt h1mxy)]
  have harg : α * ((1 + x) / (1 - x)) + β * ((1 + y) / (1 - y)) =
      (1 + (a * x + b * y)) / (1 - (a * x + b * y)) := by
    dsimp only [α, β]
    have h1mx_ne : 1 - x ≠ 0 := ne_of_gt h1mx
    have h1my_ne : 1 - y ≠ 0 := ne_of_gt h1my
    have h1mxy_ne : 1 - (a * x + b * y) ≠ 0 := ne_of_gt h1mxy
    field_simp
    calc a * (1 + x) + b * (1 + y) = (a + b) + (a * x + b * y) := by ring
      _ = 1 + (a * x + b * y) := by rw [hab]
  have hconv := F.f0_convex.2 (mem_Ioi.mpr (div_pos h1px h1mx)) (mem_Ioi.mpr (div_pos h1py h1my))
    hα hβ hαβ
  simp only [smul_eq_mul, harg] at hconv
  simp only [smul_eq_mul, gbar]
  have h2f : 0 < 2 * F.f''1 := by linarith [F.f''1_pos]
  have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt h1mxy)
  have hsimp : (1 - (a * x + b * y)) * (α * F.f0 ((1 + x) / (1 - x)) + β * F.f0 ((1 + y) / (1 - y))) =
      a * ((1 - x) * F.f0 ((1 + x) / (1 - x))) + b * ((1 - y) * F.f0 ((1 + y) / (1 - y))) := by
    dsimp only [α, β]
    field_simp [ne_of_gt h1mxy]
  rw [hsimp] at hmul
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt h2f)
  linarith [add_div (a * ((1 - x) * F.f0 ((1 + x) / (1 - x)))) (b * ((1 - y) * F.f0 ((1 + y) / (1 - y)))) (2 * F.f''1),
    mul_div_assoc a ((1 - x) * F.f0 ((1 + x) / (1 - x))) (2 * F.f''1),
    mul_div_assoc b ((1 - y) * F.f0 ((1 + y) / (1 - y))) (2 * F.f''1)]

/-- Characteristic function `W_f(t) = (t+1)/(t-1) - f''(1)(t-1)/f_0(t)`. -/
def Wf (F : FPlus) (t : ℝ) : ℝ :=
  (t + 1) / (t - 1) - F.f''1 * (t - 1) / F.f0 t

/-- Midpoint characteristic function `w_f(x) = (1 - x^2 / ḡ(x)) / x`. -/
def wf (F : FPlus) (x : ℝ) : ℝ :=
  (1 - x ^ 2 / F.gbar x) / x

lemma wf_eq_Wf (F : FPlus) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hne : x ≠ 0) :
    F.wf x = F.Wf ((1 + x) / (1 - x)) := by
  have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have ht : 0 < (1 + x) / (1 - x) := div_pos h1px (by linarith [hx.2])
  have ht1 : (1 + x) / (1 - x) ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq h1mx] at h; exact hne (by linarith)
  have hf0_ne : F.f0 ((1 + x) / (1 - x)) ≠ 0 := ne_of_gt (F.f0_pos ht ht1)
  have hf''_ne : F.f''1 ≠ 0 := ne_of_gt F.f''1_pos
  have htm1 : (1 + x) / (1 - x) - 1 = 2 * x / (1 - x) := by field_simp; ring
  have htp1 : (1 + x) / (1 - x) + 1 = 2 / (1 - x) := by field_simp; ring
  unfold wf Wf gbar
  rw [htm1, htp1]
  field_simp [hne, h1mx, hf0_ne, hf''_ne]

lemma gbar_eq_of_wf (F : FPlus) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hne : x ≠ 0) :
    F.gbar x = x ^ 2 / (1 - x * F.wf x) := by
  have hg : F.gbar x ≠ 0 := ne_of_gt (F.gbar_pos hx hne)
  unfold wf
  rw [mul_div_cancel₀ _ hne]
  field_simp [hg]
  ring

/-- Extended midpoint generator on `[-1, 1]` taking values in `[0, ∞]`. -/
def gbarExt (F : FPlus) (x : ℝ) : ℝ≥0∞ :=
  if x = -1 then ⨆ t ∈ Ioo (-1 : ℝ) 0, ENNReal.ofReal (F.gbar t)
  else if x = 1 then ⨆ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (F.gbar t)
  else ENNReal.ofReal (F.gbar x)

end FPlus

/-- Second divided difference `φ[x₀, x₁, x₂]`. -/
def divDiff2 (φ : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) : ℝ :=
  ((φ x₂ - φ x₁) / (x₂ - x₁) - (φ x₁ - φ x₀) / (x₁ - x₀)) / (x₂ - x₀)

/-- Right derivative `φ'_+(x)`. -/
def rightDeriv (φ : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin φ (Ioi x) x

/-- Left derivative `φ'_-(x)`. -/
def leftDeriv (φ : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin φ (Iio x) x

/-- Confluent second divided difference `φ[x₀, x₀, x₂]`. -/
def divDiff2Left (φ : ℝ → ℝ) (x₀ x₂ : ℝ) : ℝ :=
  ((φ x₂ - φ x₀) / (x₂ - x₀) - rightDeriv φ x₀) / (x₂ - x₀)

/-- Confluent second divided difference `φ[x₀, x₂, x₂]`. -/
def divDiff2Right (φ : ℝ → ℝ) (x₀ x₂ : ℝ) : ℝ :=
  (leftDeriv φ x₂ - (φ x₂ - φ x₀) / (x₂ - x₀)) / (x₂ - x₀)

/-- Csiszár `f`-divergence `D_f(P ‖ Q)` on an arbitrary measurable space, defined via
midpoint Radon–Nikodym coordinates `M = (P + Q)/2` and `X = (dP/dM - dQ/dM)/2 ∈ [-1, 1]`. -/
def fDiv {𝒳 : Type*} [MeasurableSpace 𝒳] (F : FPlus) (P Q : Measure 𝒳) : ℝ≥0∞ :=
  let M : Measure 𝒳 := (1 / 2 : ℝ≥0∞) • P + (1 / 2 : ℝ≥0∞) • Q
  let X : 𝒳 → ℝ := fun x => ((P.rnDeriv M x).toReal - (Q.rnDeriv M x).toReal) / 2
  ENNReal.ofReal (2 * F.f''1) * ∫⁻ x, F.gbarExt (X x) ∂M

/-- Global contraction coefficient `η_f(W)` of a Markov kernel `W : Kernel 𝒳 𝒴`. -/
def etaF {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (F : FPlus) (W : Kernel 𝒳 𝒴) : ℝ :=
  sSup { r : ℝ | ∃ (P Q : Measure 𝒳), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
    P ≠ Q ∧ 0 < fDiv F P Q ∧ fDiv F P Q < ⊤ ∧
    r = (fDiv F (P.bind W) (Q.bind W) / fDiv F P Q).toReal }

/-- Pearson `χ²` generator `f(t) = (t - 1)^2`. -/
def fChiSq : FPlus where
  f t := (t - 1) ^ 2
  convex := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have h1 : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
      calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
        _ = a * (x - 1) + b * (y - 1) := by ring
    rw [h1]
    have : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * (x - 1) + b * (y - 1)) ^ 2 =
        a * b * (x - y) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      subst ha1; ring
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  val_one := by norm_num
  f'1 := 0
  f''1 := 2
  f''1_pos := by norm_num
  diff_near_one := Filter.Eventually.of_forall fun t => ((differentiableAt_id.sub_const 1).pow 2)
  hasDerivAt_one := by
    have h : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (1 - 1) ^ 1 * 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2
    simpa using h
  hasSecondDerivAt_one := by
    have h_eq : deriv (fun t : ℝ => (t - 1) ^ 2) = fun t : ℝ => 2 * (t - 1) := by
      ext t
      have h : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t :=
        ((hasDerivAt_id t).sub_const 1).pow 2
      simp [h.deriv]
    rw [h_eq]
    simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (2 : ℝ)

/-- Universal collapse class `U`: `η_f(W) = η_{χ²}(W)` for all Markov kernels `W` on
measurable spaces (universe-polymorphic over `Type`). -/
def inUClass (F : FPlus) : Prop :=
  ∀ (𝒳 𝒴 : Type) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (W : Kernel 𝒳 𝒴)
    [IsMarkovKernel W], etaF F W = etaF fChiSq W

/-- Binary-input `m`-output collapse class `U_{2×m}`: `η_f(W) = η_{χ²}(W)` for all
Markov kernels `W : Kernel (Fin 2) (Fin m)`. -/
def inUClass2xm (F : FPlus) (m : ℕ) : Prop :=
  ∀ (W : Kernel (Fin 2) (Fin m)) [IsMarkovKernel W], etaF F W = etaF fChiSq W

/-- Sharp contraction envelope `Φ_f(c) = sup { η_f(W) : η_{χ²}(W) = c }`. -/
def PhiF (F : FPlus) (c : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (𝒳 𝒴 : Type) (_ : MeasurableSpace 𝒳) (_ : MeasurableSpace 𝒴)
    (W : Kernel 𝒳 𝒴) (_ : IsMarkovKernel W),
    etaF fChiSq W = c ∧ r = etaF F W }

/-- Dual endpoint slope `K_f = sup_{W : η_{χ²}(W) > 0} η_f(W) / η_{χ²}(W)`. -/
def Kf (F : FPlus) : ℝ :=
  sSup { r : ℝ | ∃ (𝒳 𝒴 : Type) (_ : MeasurableSpace 𝒳) (_ : MeasurableSpace 𝒴)
    (W : Kernel 𝒳 𝒴) (_ : IsMarkovKernel W),
    0 < etaF fChiSq W ∧ r = etaF F W / etaF fChiSq W }

/-- Dual endpoint slope `L_f = inf_{W : η_{χ²}(W) < 1} (1 - η_f(W)) / (1 - η_{χ²}(W))`. -/
def Lf (F : FPlus) : ℝ :=
  sInf { r : ℝ | ∃ (𝒳 𝒴 : Type) (_ : MeasurableSpace 𝒳) (_ : MeasurableSpace 𝒴)
    (W : Kernel 𝒳 𝒴) (_ : IsMarkovKernel W),
    etaF fChiSq W < 1 ∧ r = (1 - etaF F W) / (1 - etaF fChiSq W) }

end InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization
