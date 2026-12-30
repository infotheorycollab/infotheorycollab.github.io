import InfoTheory.PaperProofs.DelsarteLpAirySecondOrderSupport.AiryZeros
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Completeness of the Dirichlet Airy Eigenfunctions in `L²(0, ∞)`

This module constructs the explicit Green's function `G(t, r) = φ(min t r) * Ai(max t r)` of
the Dirichlet Airy operator `-d²/dt² + t` on `(0, ∞)` where `φ(t) = Ai(t) ∫_0^t Ai(s)⁻² ds`,
proves it is Hilbert–Schmidt, compact, self-adjoint, and injective on `L²(0, ∞)`, classifies its
nonzero eigenvectors as scalar multiples of `airyEig k`, and deduces completeness of
`{airyEig k}` in `L²(0, ∞)`.
-/

open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### Part 1: Second solution `airyPhi` and Green's kernel `airyGreen` -/

/-- `Ai` is strictly decreasing (antitone) on `[0, ∞)`. -/
lemma Ai_antitoneOn_Ici : AntitoneOn Ai (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_Ai.continuousOn
  · exact fun t _ => (hasDerivAt_Ai t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_Ai t).deriv]
    exact (Ai'_neg_of_nonneg ht.le).le

/-- Exponential decay ratio: for `0 ≤ r ≤ t`, `Ai t / Ai r ≤ exp(-(2/3) * (t * √t - r * √r))`. -/
lemma Ai_div_le_exp {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    Ai t / Ai r ≤ Real.exp (-(2 / 3 : ℝ) * (t * Real.sqrt t - r * Real.sqrt r)) := by
  let g : ℝ → ℝ := fun s => Real.log (Ai s) + (2 / 3 : ℝ) * (s * Real.sqrt s)
  have hg_cont : ContinuousOn g (Ici 0) := by
    refine ContinuousOn.add ?_ ?_
    · exact ContinuousOn.log continuous_Ai.continuousOn fun s hs => (Ai_pos_of_nonneg hs).ne'
    · exact (continuous_const.mul (continuous_id.mul Real.continuous_sqrt)).continuousOn
  have hg_deriv : ∀ s ∈ interior (Ici (0 : ℝ)), HasDerivAt g (Ai' s / Ai s + Real.sqrt s) s := by
    intro s hs
    rw [interior_Ici] at hs
    have h1 : HasDerivAt (fun u => Real.log (Ai u)) (Ai' s / Ai s) s :=
      (hasDerivAt_Ai s).log (Ai_pos_of_nonneg hs.le).ne'
    have h2 : HasDerivAt (fun u => u * Real.sqrt u) ((3 / 2 : ℝ) * Real.sqrt s) s := by
      have hsr := Real.hasDerivAt_sqrt hs.ne'
      have hm := (hasDerivAt_id s).mul hsr
      refine hm.congr_deriv ?_
      have hne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
      have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
      dsimp only [id]
      field_simp [hne]; nlinarith [hsq]
    exact (h1.add (h2.const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont
    · exact fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg_deriv s hs).deriv]
      rw [interior_Ici] at hs
      have hpos := Ai_pos_of_nonneg hs.le
      have hge := neg_Ai'_ge_sqrt_mul_Ai hs.le
      rw [div_add' _ _ _ hpos.ne', div_nonpos_iff]
      right
      exact ⟨by linarith, hpos.le⟩
  have hle : g t ≤ g r := hg_anti hr (le_trans hr hrt) hrt
  have hlog : Real.log (Ai t / Ai r) ≤ -(2 / 3 : ℝ) * (t * Real.sqrt t - r * Real.sqrt r) := by
    rw [Real.log_div (Ai_pos_of_nonneg (le_trans hr hrt)).ne' (Ai_pos_of_nonneg hr).ne']
    dsimp only [g] at hle
    linarith
  have hpos_div : 0 < Ai t / Ai r := div_pos (Ai_pos_of_nonneg (le_trans hr hrt)) (Ai_pos_of_nonneg hr)
  calc Ai t / Ai r = Real.exp (Real.log (Ai t / Ai r)) := (Real.exp_log hpos_div).symm
    _ ≤ Real.exp (-(2 / 3 : ℝ) * (t * Real.sqrt t - r * Real.sqrt r)) := Real.exp_le_exp.mpr hlog

/-- The second linearly independent solution of `y'' = t y` on `[0, ∞)` with `φ(0) = 0`. -/
noncomputable def airyPhi (t : ℝ) : ℝ :=
  Ai t * ∫ s in (0 : ℝ)..t, (Ai s ^ 2)⁻¹

/-- Derivative of `airyPhi` on `[0, ∞)`. -/
noncomputable def airyPhi' (t : ℝ) : ℝ :=
  Ai' t * (∫ s in (0 : ℝ)..t, (Ai s ^ 2)⁻¹) + (Ai t)⁻¹

lemma airyPhi_zero : airyPhi 0 = 0 := by simp [airyPhi]

lemma airyPhi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ airyPhi t := by
  unfold airyPhi
  refine mul_nonneg (Ai_pos_of_nonneg ht).le ?_
  exact intervalIntegral.integral_nonneg ht fun s hs => inv_nonneg.mpr (sq_nonneg _)

lemma hasDerivAt_airyPhi {t : ℝ} (ht : 0 < t) : HasDerivAt airyPhi (airyPhi' t) t := by
  have hcont : ContinuousOn (fun s => (Ai s ^ 2)⁻¹) (Ici 0) :=
    (continuous_Ai.pow 2).continuousOn.inv₀ fun s hs => pow_ne_zero 2 (Ai_pos_of_nonneg hs).ne'
  have hint_deriv : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, (Ai s ^ 2)⁻¹) ((Ai t ^ 2)⁻¹) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hcont.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self) |>.intervalIntegrable
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hcont.mono Ioi_subset_Ici_self) t ht
    · exact hcont.continuousAt (Ici_mem_nhds ht)
  have hm := (hasDerivAt_Ai t).mul hint_deriv
  refine hm.congr_deriv ?_
  unfold airyPhi'
  have hne : Ai t ≠ 0 := (Ai_pos_of_nonneg ht.le).ne'
  field_simp [hne]

lemma continuousOn_airyPhi : ContinuousOn airyPhi (Ici 0) := by
  have hcont_inv : ContinuousOn (fun s => (Ai s ^ 2)⁻¹) (Ici 0) :=
    (continuous_Ai.pow 2).continuousOn.inv₀ fun s hs => pow_ne_zero 2 (Ai_pos_of_nonneg hs).ne'
  have hint : ContinuousOn (fun u => ∫ s in (0 : ℝ)..u, (Ai s ^ 2)⁻¹) (Ici 0) := by
    intro t ht
    apply ContinuousWithinAt.mono
      (f := fun u => ∫ s in (0 : ℝ)..u, (Ai s ^ 2)⁻¹)
      (s := Ici 0) (t := Ici 0) _ subset_rfl
    -- Use `intervalIntegral.continuousOn_primitive_interval` on `[0, t + 1]`
    have hprim := intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := (0 : ℝ)) (b := t + 1)
      (by rw [uIcc_of_le (by linarith [Set.mem_Ici.mp ht])]; exact (hcont_inv.mono Icc_subset_Ici_self).integrableOn_Icc)
    have hmem : t ∈ uIcc (0 : ℝ) (t + 1) := by
      rw [uIcc_of_le (by linarith [Set.mem_Ici.mp ht])]
      exact ⟨ht, by linarith⟩
    have hsub : Icc (0 : ℝ) (t + 1) ∈ nhdsWithin t (Ici 0) := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith, fun x hx => ⟨hx.2, hx.1.le⟩⟩
    exact (hprim t hmem).mono_of_mem_nhdsWithin (by rwa [uIcc_of_le (by linarith [Set.mem_Ici.mp ht])])
  exact continuous_Ai.continuousOn.mul hint

lemma hasDerivAt_airyPhi' {t : ℝ} (ht : 0 < t) : HasDerivAt airyPhi' (t * airyPhi t) t := by
  have hcont : ContinuousOn (fun s => (Ai s ^ 2)⁻¹) (Ici 0) :=
    (continuous_Ai.pow 2).continuousOn.inv₀ fun s hs => pow_ne_zero 2 (Ai_pos_of_nonneg hs).ne'
  have hint_deriv : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, (Ai s ^ 2)⁻¹) ((Ai t ^ 2)⁻¹) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hcont.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self) |>.intervalIntegrable
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hcont.mono Ioi_subset_Ici_self) t ht
    · exact hcont.continuousAt (Ici_mem_nhds ht)
  have h1 := (hasDerivAt_Ai' t).mul hint_deriv
  have h2 := (hasDerivAt_Ai t).inv (Ai_pos_of_nonneg ht.le).ne'
  exact (h1.add h2).congr_deriv (by unfold airyPhi; ring)

lemma airy_wronskian_phi (t : ℝ) (ht : 0 ≤ t) :
    Ai' t * airyPhi t - airyPhi' t * Ai t = -1 := by
  unfold airyPhi airyPhi'
  have hne : Ai t ≠ 0 := (Ai_pos_of_nonneg ht).ne'
  field_simp [hne]; ring

/-- Fundamental integral bound: for `0 < a ≤ b`, `∫_a^b (Ai s ^ 2)⁻¹ ds ≤ (2 √a)⁻¹ * (Ai b ^ 2)⁻¹`. -/
lemma integral_inv_Ai_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, (Ai s ^ 2)⁻¹ ≤ (2 * Real.sqrt a)⁻¹ * (Ai b ^ 2)⁻¹ := by
  have hcont_inv : ContinuousOn (fun s => (Ai s ^ 2)⁻¹) (Icc a b) :=
    (continuous_Ai.pow 2).continuousOn.inv₀ fun s hs => pow_ne_zero 2 (Ai_pos_of_nonneg (le_trans ha.le hs.1)).ne'
  have hderiv : ∀ s ∈ Icc a b,
      HasDerivAt (fun u => (Ai u ^ 2)⁻¹) (-2 * Ai' s / Ai s ^ 3) s := by
    intro s hs
    have hpos := Ai_pos_of_nonneg (le_trans ha.le hs.1)
    have h1 : HasDerivAt (fun u => (Ai u ^ 2)⁻¹)
        (-(2 * Ai s ^ 1 * Ai' s) / (Ai s ^ 2) ^ 2) s :=
      ((hasDerivAt_Ai s).pow 2).inv (pow_ne_zero 2 hpos.ne')
    refine h1.congr_deriv ?_
    have hne : Ai s ≠ 0 := hpos.ne'
    field_simp [hne]
  have hcont_d : ContinuousOn (fun s => -2 * Ai' s / Ai s ^ 3) (Icc a b) :=
    (continuous_const.mul continuous_Ai').continuousOn.div
      (continuous_Ai.pow 3).continuousOn fun s hs => pow_ne_zero 3 (Ai_pos_of_nonneg (le_trans ha.le hs.1)).ne'
  have hftc : ∫ s in a..b, (-2 * Ai' s / Ai s ^ 3) = (Ai b ^ 2)⁻¹ - (Ai a ^ 2)⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s (by rwa [uIcc_of_le hab] at hs))
      (hcont_d.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hle_pt : ∀ s ∈ Icc a b, (Ai s ^ 2)⁻¹ ≤ (2 * Real.sqrt a)⁻¹ * (-2 * Ai' s / Ai s ^ 3) := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans ha.le hs.1
    have hAi := Ai_pos_of_nonneg hs0
    have hge := neg_Ai'_ge_sqrt_mul_Ai hs0
    have hsr : Real.sqrt a ≤ Real.sqrt s := Real.sqrt_le_sqrt hs.1
    have hsr_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have h1 : 2 * Real.sqrt a * Ai s ≤ -2 * Ai' s := by nlinarith
    have h2 : 2 * Real.sqrt a * (Ai s ^ 2)⁻¹ ≤ -2 * Ai' s / Ai s ^ 3 := by
      rw [le_div_iff₀ (pow_pos hAi 3)]
      have hne : Ai s ≠ 0 := hAi.ne'
      calc 2 * Real.sqrt a * (Ai s ^ 2)⁻¹ * Ai s ^ 3
          = 2 * Real.sqrt a * Ai s := by field_simp [hne]
        _ ≤ -2 * Ai' s := h1
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hint1 : IntervalIntegrable (fun s => (Ai s ^ 2)⁻¹) volume a b :=
    (hcont_inv.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s => (2 * Real.sqrt a)⁻¹ * (-2 * Ai' s / Ai s ^ 3)) volume a b :=
    ((hcont_d.mono (by rw [uIcc_of_le hab])).const_mul _).intervalIntegrable
  calc ∫ s in a..b, (Ai s ^ 2)⁻¹
      ≤ ∫ s in a..b, (2 * Real.sqrt a)⁻¹ * (-2 * Ai' s / Ai s ^ 3) :=
        intervalIntegral.integral_mono_on hab hint1 hint2 hle_pt
    _ = (2 * Real.sqrt a)⁻¹ * ((Ai b ^ 2)⁻¹ - (Ai a ^ 2)⁻¹) := by
        rw [intervalIntegral.integral_const_mul, hftc]
    _ ≤ (2 * Real.sqrt a)⁻¹ * (Ai b ^ 2)⁻¹ := by
        have : 0 ≤ (Ai a ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
        nlinarith [inv_nonneg.mpr (show 0 ≤ 2 * Real.sqrt a by positivity)]

/-- Global bound: `airyPhi r ≤ (3 / 2) * (Ai r)⁻¹` for all `r ≥ 0`. -/
lemma airyPhi_le_global {r : ℝ} (hr : 0 ≤ r) : airyPhi r ≤ (3 / 2 : ℝ) * (Ai r)⁻¹ := by
  unfold airyPhi
  have hAi_r : 0 < Ai r := Ai_pos_of_nonneg hr
  have hcont : ContinuousOn (fun s => (Ai s ^ 2)⁻¹) (Ici 0) :=
    (continuous_Ai.pow 2).continuousOn.inv₀ fun s hs => pow_ne_zero 2 (Ai_pos_of_nonneg hs).ne'
  by_cases hr1 : r ≤ 1
  · have hle : ∫ s in (0 : ℝ)..r, (Ai s ^ 2)⁻¹ ≤ r * (Ai r ^ 2)⁻¹ := by
      have hint1 : IntervalIntegrable (fun s => (Ai s ^ 2)⁻¹) volume 0 r :=
        (hcont.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)).intervalIntegrable
      calc ∫ s in (0 : ℝ)..r, (Ai s ^ 2)⁻¹
          ≤ ∫ _ in (0 : ℝ)..r, (Ai r ^ 2)⁻¹ := by
            apply intervalIntegral.integral_mono_on hr hint1 intervalIntegrable_const
            intro s hs
            have hAi_s := Ai_pos_of_nonneg hs.1
            have hanti := Ai_antitoneOn_Ici hs.1 hr hs.2
            exact inv_anti₀ (sq_pos_of_pos hAi_r) (pow_le_pow_left₀ hAi_r.le hanti 2)
        _ = r * (Ai r ^ 2)⁻¹ := by simp
    have h1 : ∫ s in (0 : ℝ)..r, (Ai s ^ 2)⁻¹ ≤ (3 / 2 : ℝ) * (Ai r ^ 2)⁻¹ :=
      le_trans hle (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (sq_nonneg _)))
    calc Ai r * ∫ s in (0 : ℝ)..r, (Ai s ^ 2)⁻¹
        ≤ Ai r * ((3 / 2 : ℝ) * (Ai r ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 hAi_r.le
      _ = (3 / 2 : ℝ) * (Ai r)⁻¹ := by field_simp [hAi_r.ne']
  · push Not at hr1
    have hint01 : IntervalIntegrable (fun s => (Ai s ^ 2)⁻¹) volume 0 1 :=
      (hcont.mono (by rw [uIcc_of_le zero_le_one]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hint1r : IntervalIntegrable (fun s => (Ai s ^ 2)⁻¹) volume 1 r :=
      (hcont.mono (by rw [uIcc_of_le hr1.le]; exact fun x hx => le_trans zero_le_one hx.1)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint1r]
    have h01 : ∫ s in (0 : ℝ)..1, (Ai s ^ 2)⁻¹ ≤ (Ai r ^ 2)⁻¹ := by
      have hAi1 := Ai_pos_of_nonneg zero_le_one
      calc ∫ s in (0 : ℝ)..1, (Ai s ^ 2)⁻¹
          ≤ ∫ _ in (0 : ℝ)..1, (Ai 1 ^ 2)⁻¹ := by
            apply intervalIntegral.integral_mono_on zero_le_one hint01 intervalIntegrable_const
            intro s hs
            exact inv_anti₀ (sq_pos_of_pos hAi1)
              (pow_le_pow_left₀ hAi1.le (Ai_antitoneOn_Ici hs.1 (Set.mem_Ici.mpr zero_le_one) hs.2) 2)
        _ = (Ai 1 ^ 2)⁻¹ := by simp
        _ ≤ (Ai r ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hAi_r)
              (pow_le_pow_left₀ hAi_r.le (Ai_antitoneOn_Ici (Set.mem_Ici.mpr zero_le_one) hr hr1.le) 2)
    have h1r : ∫ s in (1 : ℝ)..r, (Ai s ^ 2)⁻¹ ≤ (1 / 2 : ℝ) * (Ai r ^ 2)⁻¹ := by
      have := integral_inv_Ai_sq_le zero_lt_one hr1.le
      simpa using this
    calc Ai r * ((∫ s in (0 : ℝ)..1, (Ai s ^ 2)⁻¹) + ∫ s in (1 : ℝ)..r, (Ai s ^ 2)⁻¹)
        ≤ Ai r * ((3 / 2 : ℝ) * (Ai r ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hAi_r.le
      _ = (3 / 2 : ℝ) * (Ai r)⁻¹ := by field_simp [hAi_r.ne']

/-- Refined bound for `r ≥ 1`: `airyPhi r ≤ 4 / (√r * Ai r)`. -/
lemma airyPhi_le_refined {r : ℝ} (hr : 1 ≤ r) :
    airyPhi r ≤ 4 / (Real.sqrt r * Ai r) := by
  unfold airyPhi
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  have hr2 : 0 < r / 2 := by linarith
  have hAi_r : 0 < Ai r := Ai_pos_of_nonneg hr0
  have hAi_half : 0 < Ai (r / 2) := Ai_pos_of_nonneg hr2.le
  have hcont : ContinuousOn (fun s => (Ai s ^ 2)⁻¹) (Ici 0) :=
    (continuous_Ai.pow 2).continuousOn.inv₀ fun s hs => pow_ne_zero 2 (Ai_pos_of_nonneg hs).ne'
  have hint1 : IntervalIntegrable (fun s => (Ai s ^ 2)⁻¹) volume 0 (r / 2) :=
    (hcont.mono (by rw [uIcc_of_le hr2.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s => (Ai s ^ 2)⁻¹) volume (r / 2) r :=
    (hcont.mono (by rw [uIcc_of_le (by linarith)]; exact fun x hx => le_trans hr2.le hx.1)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add]
  -- Part 1: `Ai r * ∫_0^{r/2} (Ai s ^ 2)⁻¹ ds = (Ai r / Ai (r/2)) * airyPhi (r/2) ≤ (3/2) * (Ai r / Ai(r/2))^2 * (Ai r)⁻¹`
  have hpart1 : Ai r * ∫ s in (0 : ℝ)..(r / 2), (Ai s ^ 2)⁻¹ ≤ 3 / (Real.sqrt r * Ai r) := by
    have hphi_half := airyPhi_le_global hr2.le
    unfold airyPhi at hphi_half
    have hint_half : ∫ s in (0 : ℝ)..(r / 2), (Ai s ^ 2)⁻¹ ≤ (3 / 2 : ℝ) * (Ai (r / 2) ^ 2)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hphi_half (inv_nonneg.mpr hAi_half.le)
      have hne : Ai (r / 2) ≠ 0 := hAi_half.ne'
      convert this using 1 <;> field_simp [hne]
    have hrat := Ai_div_le_exp hr2.le (by linarith : r / 2 ≤ r)
    have hdiff : (1 / 2 : ℝ) * (r * Real.sqrt r) ≤ r * Real.sqrt r - (r / 2) * Real.sqrt (r / 2) := by
      have hsr_le : Real.sqrt (r / 2) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hrat2 : (Ai r / Ai (r / 2)) ^ 2 ≤ Real.exp (-(2 / 3 : ℝ) * (r * Real.sqrt r)) := by
      calc (Ai r / Ai (r / 2)) ^ 2
          ≤ Real.exp (-(2 / 3 : ℝ) * (r * Real.sqrt r - (r / 2) * Real.sqrt (r / 2))) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hAi_r.le hAi_half.le) hrat 2
        _ = Real.exp (-(4 / 3 : ℝ) * (r * Real.sqrt r - (r / 2) * Real.sqrt (r / 2))) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(2 / 3 : ℝ) * (r * Real.sqrt r)) := Real.exp_le_exp.mpr (by linarith)
    have hexp_le : Real.exp (-(2 / 3 : ℝ) * (r * Real.sqrt r)) ≤ 2 / Real.sqrt r := by
      have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
      have hsr1 : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr
      have h1 : (2 / 3 : ℝ) * (r * Real.sqrt r) + 1 ≤ Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)) :=
        Real.add_one_le_exp _
      have h2 : (1 / 2 : ℝ) * Real.sqrt r ≤ Real.exp ((2 / 3 : ℝ) * (r * Real.sqrt r)) := by
        nlinarith
      rw [show -(2 / 3 : ℝ) * (r * Real.sqrt r) = -((2 / 3 : ℝ) * (r * Real.sqrt r)) by ring,
        Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hsr_pos]
      linarith
    calc Ai r * ∫ s in (0 : ℝ)..(r / 2), (Ai s ^ 2)⁻¹
        ≤ Ai r * ((3 / 2 : ℝ) * (Ai (r / 2) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hint_half hAi_r.le
      _ = (3 / 2 : ℝ) * (Ai r / Ai (r / 2)) ^ 2 * (Ai r)⁻¹ := by
          field_simp [hAi_r.ne', hAi_half.ne']
      _ ≤ (3 / 2 : ℝ) * (2 / Real.sqrt r) * (Ai r)⁻¹ := by
          have := le_trans hrat2 hexp_le
          have hinv := inv_nonneg.mpr hAi_r.le
          nlinarith
      _ = 3 / (Real.sqrt r * Ai r) := by ring
  -- Part 2: `Ai r * ∫_{r/2}^r (Ai s ^ 2)⁻¹ ds ≤ (2 √(r/2))⁻¹ * (Ai r)⁻¹ ≤ 1 / (√r * Ai r)`
  have hpart2 : Ai r * ∫ s in (r / 2)..r, (Ai s ^ 2)⁻¹ ≤ 1 / (Real.sqrt r * Ai r) := by
    have hle := integral_inv_Ai_sq_le hr2 (by linarith : r / 2 ≤ r)
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
    have hsr_half : Real.sqrt r ≤ 2 * Real.sqrt (r / 2) := by
      have hsq : Real.sqrt r ^ 2 ≤ (2 * Real.sqrt (r / 2)) ^ 2 := by
        rw [Real.sq_sqrt hr0, mul_pow, Real.sq_sqrt hr2.le]; linarith
      nlinarith [Real.sqrt_nonneg (r / 2)]
    have hinv_le : (2 * Real.sqrt (r / 2))⁻¹ ≤ (Real.sqrt r)⁻¹ :=
      inv_anti₀ hsr_pos hsr_half
    calc Ai r * ∫ s in (r / 2)..r, (Ai s ^ 2)⁻¹
        ≤ Ai r * ((2 * Real.sqrt (r / 2))⁻¹ * (Ai r ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hle hAi_r.le
      _ = (2 * Real.sqrt (r / 2))⁻¹ * (Ai r)⁻¹ := by field_simp [hAi_r.ne']
      _ ≤ (Real.sqrt r)⁻¹ * (Ai r)⁻¹ := mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hAi_r.le)
      _ = 1 / (Real.sqrt r * Ai r) := by rw [← mul_inv, one_div]
  calc (Ai r * ∫ s in (0 : ℝ)..(r / 2), (Ai s ^ 2)⁻¹) + (Ai r * ∫ s in (r / 2)..r, (Ai s ^ 2)⁻¹)
      ≤ 3 / (Real.sqrt r * Ai r) + 1 / (Real.sqrt r * Ai r) := add_le_add hpart1 hpart2
    _ = 4 / (Real.sqrt r * Ai r) := by ring

/-- Symmetric Green's kernel `G(t, r) = φ(min t r) * Ai(max t r)` on `[0, ∞) × [0, ∞)`. -/
noncomputable def airyGreen (t r : ℝ) : ℝ :=
  airyPhi (min t r) * Ai (max t r)

lemma airyGreen_symm (t r : ℝ) : airyGreen t r = airyGreen r t := by
  simp [airyGreen, min_comm, max_comm]

lemma airyGreen_nonneg {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) : 0 ≤ airyGreen t r :=
  mul_nonneg (airyPhi_nonneg (le_min ht hr)) (Ai_pos_of_nonneg (le_max_of_le_left ht)).le

/-- Elementary algebraic inequality: for `0 ≤ a ≤ b`, `√b * (b - a) ≤ b √b - a √a`. -/
lemma sqrt_mul_sub_le_sub_mul_sqrt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt b * (b - a) ≤ b * Real.sqrt b - a * Real.sqrt a := by
  have hsr : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  nlinarith

/-- Uniform `L²` row-norm bound: there exists `C > 0` such that for all `t ≥ 0`,
`∫ r in Ioi 0, airyGreen t r ^ 2 ≤ C / (1 + t)^(3/2)`. -/
lemma exists_airyGreen_L2_row_bound :
    ∃ C > 0, ∀ t ≥ (0 : ℝ),
      IntegrableOn (fun r => airyGreen t r ^ 2) (Ioi 0) volume ∧
      ∫ r in Ioi (0 : ℝ), airyGreen t r ^ 2 ≤ C / ((1 + t) * Real.sqrt (1 + t)) := by
  -- First prove pointwise bound on `airyGreen t r`:
  -- For `t ≥ 0`, `airyGreen t r ≤ 3/2` always, and for `r ≥ t`, `airyGreen t r ≤ (3/2) exp(-(2/3) √r (r - t))`.
  -- For `t ≥ 2`:
  --   on `[0, t/2]`, `airyGreen t r ≤ (3/2) exp(-(1/3) t √t)`
  --   on `[t/2, t]`, `airyGreen t r ≤ (4 √2 / √t) exp(-(2/3) √t (t - r))`
  --   on `[t, ∞)`, `airyGreen t r ≤ (4 / √t) exp(-(2/3) √t (r - t))`
  have hcont_G : ∀ t ≥ (0 : ℝ), ContinuousOn (fun r => airyGreen t r) (Ici 0) := by
    intro t ht
    have hmin : ContinuousOn (fun r => min t r) (Ici 0) :=
      (continuous_const.min continuous_id).continuousOn
    have hmax : ContinuousOn (fun r => max t r) (Ici 0) :=
      (continuous_const.max continuous_id).continuousOn
    exact (continuousOn_airyPhi.comp hmin fun r hr => le_min ht hr).mul
      (continuous_Ai.continuousOn.comp hmax fun r _ => Set.mem_univ _)
  have hG_le_half : ∀ t ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
      airyGreen t r ≤ (3 / 2 : ℝ) * Real.exp (-(2 / 3 : ℝ) * (max t r * Real.sqrt (max t r) - min t r * Real.sqrt (min t r))) := by
    intro t ht r hr
    unfold airyGreen
    have hmin0 : 0 ≤ min t r := le_min ht hr
    have hle : min t r ≤ max t r := min_le_max
    have hphi := airyPhi_le_global hmin0
    have hAi_min := Ai_pos_of_nonneg hmin0
    have hAi_max := Ai_pos_of_nonneg (le_trans hmin0 hle)
    have hrat := Ai_div_le_exp hmin0 hle
    calc airyPhi (min t r) * Ai (max t r)
        ≤ ((3 / 2 : ℝ) * (Ai (min t r))⁻¹) * Ai (max t r) := mul_le_mul_of_nonneg_right hphi hAi_max.le
      _ = (3 / 2 : ℝ) * (Ai (max t r) / Ai (min t r)) := by ring
      _ ≤ (3 / 2 : ℝ) * Real.exp (-(2 / 3 : ℝ) * (max t r * Real.sqrt (max t r) - min t r * Real.sqrt (min t r))) :=
          mul_le_mul_of_nonneg_left hrat (by norm_num)
  -- Integrability for every `t ≥ 0`:
  have hint_G : ∀ t ≥ (0 : ℝ), IntegrableOn (fun r => airyGreen t r ^ 2) (Ioi 0) volume := by
    intro t ht
    let M := max t 1
    have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_right t 1)
    have hM1 : 1 ≤ M := le_max_right t 1
    have hcomp : IntegrableOn (fun r => airyGreen t r ^ 2) (Ioc 0 M) volume :=
      ((hcont_G t ht).pow 2).mono (Icc_subset_Ici_self) |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have htail : IntegrableOn (fun r => airyGreen t r ^ 2) (Ioi M) volume := by
      have hdom : IntegrableOn (fun r : ℝ => (9 / 4 : ℝ) * Real.exp (-(4 / 3 : ℝ) * (r - t))) (Ioi M) volume := by
        have h1 : IntegrableOn (fun r : ℝ => Real.exp (-(4 / 3 : ℝ) * r)) (Ioi M) volume := by
          simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -(4 / 3 : ℝ)) (by norm_num) M
        have h2 : IntegrableOn (fun r : ℝ => ((9 / 4 : ℝ) * Real.exp ((4 / 3 : ℝ) * t)) * Real.exp (-(4 / 3 : ℝ) * r)) (Ioi M) volume :=
          h1.const_mul ((9 / 4 : ℝ) * Real.exp ((4 / 3 : ℝ) * t))
        refine h2.congr_fun (fun r _ => ?_) measurableSet_Ioi
        dsimp only; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      refine hdom.mono' (((hcont_G t ht).pow 2).aestronglyMeasurable measurableSet_Ici |>.mono_set
        (fun r hr => le_trans hM0 hr.le)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hrM : M < r := hr
      have htr : t ≤ r := le_trans (le_max_left t 1) hrM.le
      have hr1 : 1 ≤ r := le_trans hM1 hrM.le
      have hr0 : 0 ≤ r := le_trans zero_le_one hr1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hG_le_half t ht r hr0
      rw [max_eq_right htr, min_eq_left htr] at h1
      have h2 : r - t ≤ r * Real.sqrt r - t * Real.sqrt t := by
        have hsr1 : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr1
        have hsub := sqrt_mul_sub_le_sub_mul_sqrt ht htr
        nlinarith [sub_nonneg.mpr htr]
      have h3 : airyGreen t r ≤ (3 / 2 : ℝ) * Real.exp (-(2 / 3 : ℝ) * (r - t)) :=
        le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
      calc airyGreen t r ^ 2
          ≤ ((3 / 2 : ℝ) * Real.exp (-(2 / 3 : ℝ) * (r - t))) ^ 2 :=
            pow_le_pow_left₀ (airyGreen_nonneg ht hr0) h3 2
        _ = (9 / 4 : ℝ) * Real.exp (-(4 / 3 : ℝ) * (r - t)) := by
            rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
            have h1 : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by norm_num
            rw [h1]; congr 2; ring
    have hunion : Ioi (0 : ℝ) = Ioc 0 M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi hM0).symm
    rw [hunion]
    exact hcomp.union htail
  -- Now prove the quantitative decay bound `C / ((1 + t) * √(1 + t))`:
  -- For `t ∈ [0, 2]`: split `Ioi 0 = Ioc 0 2 ∪ Ioi 2`.
  --   On `[0, 2]`, `airyGreen t r ≤ 3/2`, so `∫_0^2 ≤ 9/2`.
  --   On `(2, ∞)`, `airyGreen t r ≤ (3/2) exp(-(2/3) (r - 2))`, so `∫_2^∞ ≤ 9/4 * 3/4 = 27/16`.
  --   Total `≤ 7`, while `(1 + t) √(1 + t) ≤ 3 √3 ≤ 6`, so `C ≥ 42` covers `t ∈ [0, 2]`.
  -- For `t ≥ 2`: split `Ioi 0 = Ioc 0 (t/2) ∪ Ioc (t/2) t ∪ Ioi t`.
  --   (i) On `(0, t/2]`: `t √t - r √r ≥ (1/2) t √t`, so `G^2 ≤ (9/4) exp(-(2/3) t √t)`.
  --       Integral `≤ (9/8) t exp(-(2/3) t √t)`. Since `e^u ≥ u^2/2`, `t * exp(-(2/3) t √t) ≤ ... ≤ 20 / (t √t)`.
  --   (ii) On `(t/2, t]`: `r ≥ 1`, `airyPhi r ≤ 4/(√r Ai r) ≤ 4 √2 / (√t Ai r)`, so
  --        `G^2 ≤ (32 / t) exp(-(4/3) √t (t - r))`. Integral `≤ (32 / t) * (3 / (4 √t)) = 24 / (t √t)`.
  --   (iii) On `(t, ∞)`: `t ≥ 1`, `airyPhi t ≤ 4/(√t Ai t)`, so
  --        `G^2 ≤ (16 / t) exp(-(4/3) √t (r - t))`. Integral `≤ (16 / t) * (3 / (4 √t)) = 12 / (t √t)`.
  --   Total for `t ≥ 2`: `≤ 60 / (t √t) ≤ 60 * 3 / ((1 + t) √(1 + t)) = 180 / ((1 + t) √(1 + t))`!
  refine ⟨200, by norm_num, fun t ht => ⟨hint_G t ht, ?_⟩⟩
  by_cases ht2 : t ≤ 2
  · have hunion : Ioi (0 : ℝ) = Ioc 0 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
    have hint02 : IntegrableOn (fun r => airyGreen t r ^ 2) (Ioc 0 2) volume :=
      (hint_G t ht).mono_set Ioc_subset_Ioi_self
    have hint2i : IntegrableOn (fun r => airyGreen t r ^ 2) (Ioi 2) volume :=
      (hint_G t ht).mono_set (Ioi_subset_Ioi (by norm_num))
    rw [hunion, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hint02 hint2i]
    have hpart1 : ∫ r in Ioc (0 : ℝ) 2, airyGreen t r ^ 2 ≤ 9 / 2 := by
      have hle : ∫ r in Ioc (0 : ℝ) 2, airyGreen t r ^ 2 ≤ ∫ _ in Ioc (0 : ℝ) 2, (9 / 4 : ℝ) := by
        refine setIntegral_mono_on hint02 (integrableOn_const (by simp)) measurableSet_Ioc fun r hr => ?_
        have h1 := hG_le_half t ht r hr.1.le
        have hdiff_nonneg : 0 ≤ max t r * Real.sqrt (max t r) - min t r * Real.sqrt (min t r) := by
          have h1' : min t r ≤ max t r := min_le_max
          have h2' : Real.sqrt (min t r) ≤ Real.sqrt (max t r) := Real.sqrt_le_sqrt h1'
          nlinarith [le_min ht hr.1.le, Real.sqrt_nonneg (min t r)]
        have hle1 : Real.exp (-(2 / 3 : ℝ) * (max t r * Real.sqrt (max t r) - min t r * Real.sqrt (min t r))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have h2 : airyGreen t r ≤ 3 / 2 := le_trans h1 (by nlinarith)
        calc airyGreen t r ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (airyGreen_nonneg ht hr.1.le) h2 2
          _ = 9 / 4 := by norm_num
      have hconst : ∫ _ in Ioc (0 : ℝ) 2, (9 / 4 : ℝ) = 9 / 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc]
        norm_num
      linarith
    have hpart2 : ∫ r in Ioi (2 : ℝ), airyGreen t r ^ 2 ≤ 2 := by
      have hdom : IntegrableOn (fun r : ℝ => (9 / 4 : ℝ) * Real.exp (-(4 / 3 : ℝ) * (r - 2))) (Ioi 2) volume := by
        have h1 : IntegrableOn (fun r : ℝ => Real.exp (-(4 / 3 : ℝ) * r)) (Ioi 2) volume := by
          simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -(4 / 3 : ℝ)) (by norm_num) 2
        have h2 : IntegrableOn (fun r : ℝ => ((9 / 4 : ℝ) * Real.exp (8 / 3 : ℝ)) * Real.exp (-(4 / 3 : ℝ) * r)) (Ioi 2) volume :=
          h1.const_mul ((9 / 4 : ℝ) * Real.exp (8 / 3 : ℝ))
        refine h2.congr_fun (fun r _ => ?_) measurableSet_Ioi
        dsimp only; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hle : ∫ r in Ioi (2 : ℝ), airyGreen t r ^ 2 ≤
          ∫ r in Ioi (2 : ℝ), (9 / 4 : ℝ) * Real.exp (-(4 / 3 : ℝ) * (r - 2)) := by
        refine setIntegral_mono_on hint2i hdom measurableSet_Ioi fun r hr => ?_
        have hr2 : 2 < r := Set.mem_Ioi.mp hr
        have htr : t ≤ r := le_trans ht2 hr2.le
        have h1 := hG_le_half t ht r (by linarith)
        rw [max_eq_right htr, min_eq_left htr] at h1
        have h2 : r - 2 ≤ r * Real.sqrt r - t * Real.sqrt t := by
          have hsr1 : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ r)
          have hsub := sqrt_mul_sub_le_sub_mul_sqrt ht htr
          nlinarith [sub_nonneg.mpr htr]
        have h3 : airyGreen t r ≤ (3 / 2 : ℝ) * Real.exp (-(2 / 3 : ℝ) * (r - 2)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
        calc airyGreen t r ^ 2 ≤ ((3 / 2 : ℝ) * Real.exp (-(2 / 3 : ℝ) * (r - 2))) ^ 2 :=
              pow_le_pow_left₀ (airyGreen_nonneg ht (by linarith)) h3 2
          _ = (9 / 4 : ℝ) * Real.exp (-(4 / 3 : ℝ) * (r - 2)) := by
              rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
              have h1 : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by norm_num
              rw [h1]; congr 2; ring
      have heval : ∫ r in Ioi (2 : ℝ), (9 / 4 : ℝ) * Real.exp (-(4 / 3 : ℝ) * (r - 2)) = 27 / 16 := by
        have hrew : (fun r : ℝ => (9 / 4 : ℝ) * Real.exp (-(4 / 3 : ℝ) * (r - 2))) =
            fun r => ((9 / 4 : ℝ) * Real.exp (8 / 3 : ℝ)) * Real.exp (-(4 / 3 : ℝ) * r) := by
          ext r; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hrew, integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(4 / 3 : ℝ) < 0) 2]
        have : Real.exp (8 / 3 : ℝ) * Real.exp (-(4 / 3 : ℝ) * 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        calc (9 / 4 : ℝ) * Real.exp (8 / 3 : ℝ) * (-Real.exp (-(4 / 3 : ℝ) * 2) / -(4 / 3 : ℝ))
            = (27 / 16 : ℝ) * (Real.exp (8 / 3 : ℝ) * Real.exp (-(4 / 3 : ℝ) * 2)) := by ring
          _ = 27 / 16 := by rw [this, mul_one]
      linarith
    have hden : (1 + t) * Real.sqrt (1 + t) ≤ 6 := by
      have hsr : Real.sqrt (1 + t) ≤ 2 := by
        calc Real.sqrt (1 + t) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
          _ = 2 := by norm_num
      nlinarith
    have hsum : (∫ r in Ioc (0 : ℝ) 2, airyGreen t r ^ 2) + ∫ r in Ioi (2 : ℝ), airyGreen t r ^ 2 ≤ 13 / 2 := by
      linarith
    have hpos_den : 0 < (1 + t) * Real.sqrt (1 + t) := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    rw [le_div_iff₀ hpos_den]
    nlinarith
  · push Not at ht2
    have hsr_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    have hunion1 : Ioi (0 : ℝ) = Ioc 0 (t / 2) ∪ Ioi (t / 2) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hunion2 : Ioi (t / 2) = Ioc (t / 2) t ∪ Ioi t :=
      (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    have hint1 : IntegrableOn (fun r => airyGreen t r ^ 2) (Ioc 0 (t / 2)) volume :=
      (hint_G t ht).mono_set Ioc_subset_Ioi_self
    have hint2 : IntegrableOn (fun r => airyGreen t r ^ 2) (Ioc (t / 2) t) volume :=
      (hint_G t ht).mono_set (fun r hr => show (0 : ℝ) < r by linarith [hr.1])
    have hint3 : IntegrableOn (fun r => airyGreen t r ^ 2) (Ioi t) volume :=
      (hint_G t ht).mono_set (Ioi_subset_Ioi ht)
    have hint23 : IntegrableOn (fun r => airyGreen t r ^ 2) (Ioi (t / 2)) volume :=
      (hint_G t ht).mono_set (Ioi_subset_Ioi (by linarith))
    rw [hunion1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint23,
      hunion2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint2 hint3]
    -- Part 1: `∫_0^{t/2} G^2 ≤ 20 / (t √t)`
    have hpart1 : ∫ r in Ioc (0 : ℝ) (t / 2), airyGreen t r ^ 2 ≤ 20 / (t * Real.sqrt t) := by
      have hle : ∫ r in Ioc (0 : ℝ) (t / 2), airyGreen t r ^ 2 ≤
          ∫ _ in Ioc (0 : ℝ) (t / 2), (9 / 4 : ℝ) * Real.exp (-(2 / 3 : ℝ) * (t * Real.sqrt t)) := by
        refine setIntegral_mono_on hint1 (integrableOn_const (by simp)) measurableSet_Ioc fun r hr => ?_
        have h1 := hG_le_half t ht r hr.1.le
        rw [max_eq_left (by linarith [hr.2]), min_eq_right (by linarith [hr.2])] at h1
        have hdiff : (1 / 2 : ℝ) * (t * Real.sqrt t) ≤ t * Real.sqrt t - r * Real.sqrt r := by
          have hsr : Real.sqrt r ≤ Real.sqrt t := Real.sqrt_le_sqrt (by linarith [hr.2])
          nlinarith [hr.1.le, hr.2, Real.sqrt_nonneg r, hsr_t]
        have h2 : airyGreen t r ≤ (3 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ) * (t * Real.sqrt t)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
        calc airyGreen t r ^ 2 ≤ ((3 / 2 : ℝ) * Real.exp (-(1 / 3 : ℝ) * (t * Real.sqrt t))) ^ 2 :=
              pow_le_pow_left₀ (airyGreen_nonneg ht hr.1.le) h2 2
          _ = (9 / 4 : ℝ) * Real.exp (-(2 / 3 : ℝ) * (t * Real.sqrt t)) := by
              rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
              have h1 : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by norm_num
              rw [h1]; congr 2; ring
      have hconst : ∫ _ in Ioc (0 : ℝ) (t / 2), (9 / 4 : ℝ) * Real.exp (-(2 / 3 : ℝ) * (t * Real.sqrt t)) =
          (9 / 8 : ℝ) * t * Real.exp (-(2 / 3 : ℝ) * (t * Real.sqrt t)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      -- Use `exp(u) ≥ u^2 / 2` for `u = (2/3) t √t > 0`!
      let u := (2 / 3 : ℝ) * (t * Real.sqrt t)
      have hu : 0 < u := by positivity
      have hexp_sq : u ^ 2 / 2 ≤ Real.exp u := by
        have := Real.sum_le_exp_of_nonneg hu.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have hbound : (9 / 8 : ℝ) * t * Real.exp (-u) ≤ 20 / (t * Real.sqrt t) := by
        rw [Real.exp_neg, le_div_iff₀ (mul_pos (by linarith) hsr_t)]
        have h1 : (9 / 8 : ℝ) * t * (Real.exp u)⁻¹ * (t * Real.sqrt t) ≤
            (9 / 8 : ℝ) * t * (2 / u ^ 2) * (t * Real.sqrt t) := by
          have hinv : (Real.exp u)⁻¹ ≤ 2 / u ^ 2 := by
            rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (sq_pos_of_pos hu)]
            linarith
          have hpos_m : 0 ≤ (9 / 8 : ℝ) * t * (t * Real.sqrt t) := by positivity
          nlinarith
        have h2 : (9 / 8 : ℝ) * t * (2 / u ^ 2) * (t * Real.sqrt t) = (81 / 16 : ℝ) / Real.sqrt t := by
          unfold u
          have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
          have htne : t ≠ 0 := by linarith
          field_simp [htne, hsr_t.ne']
          nlinarith [hsq]
        have h3 : (81 / 16 : ℝ) / Real.sqrt t ≤ 20 := by
          have hsr1 : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ t)
          rw [div_le_iff₀ hsr_t]; linarith
        linarith
      have hbound' : (9 / 8 : ℝ) * t * Real.exp (-(2 / 3 : ℝ) * (t * Real.sqrt t)) ≤ 20 / (t * Real.sqrt t) := by
        convert hbound using 2; unfold u; ring
      linarith
    -- Part 2: `∫_{t/2}^t G^2 ≤ 24 / (t √t)`
    have hpart2 : ∫ r in Ioc (t / 2) t, airyGreen t r ^ 2 ≤ 24 / (t * Real.sqrt t) := by
      have hdom : IntegrableOn (fun r : ℝ => (32 / t) * Real.exp (-(4 / 3 : ℝ) * Real.sqrt t * (t - r))) (Ioc (t / 2) t) volume :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hle : ∫ r in Ioc (t / 2) t, airyGreen t r ^ 2 ≤
          ∫ r in Ioc (t / 2) t, (32 / t) * Real.exp (-(4 / 3 : ℝ) * Real.sqrt t * (t - r)) := by
        refine setIntegral_mono_on hint2 hdom measurableSet_Ioc fun r hr => ?_
        have hr1 : 1 ≤ r := by linarith [hr.1]
        have hAi_r := Ai_pos_of_nonneg (by linarith)
        have hAi_t := Ai_pos_of_nonneg ht
        have hphi := airyPhi_le_refined hr1
        have hrat := Ai_div_le_exp (by linarith : 0 ≤ r) hr.2
        have hsub := sqrt_mul_sub_le_sub_mul_sqrt (by linarith : 0 ≤ r) hr.2
        have hsr_r : Real.sqrt t / Real.sqrt 2 ≤ Real.sqrt r := by
          rw [← Real.sqrt_div ht]; exact Real.sqrt_le_sqrt hr.1.le
        have hG : airyGreen t r ≤ (4 * Real.sqrt 2 / Real.sqrt t) * Real.exp (-(2 / 3 : ℝ) * Real.sqrt t * (t - r)) := by
          unfold airyGreen
          rw [min_eq_right hr.2, max_eq_left hr.2]
          calc airyPhi r * Ai t
              ≤ (4 / (Real.sqrt r * Ai r)) * Ai t := mul_le_mul_of_nonneg_right hphi hAi_t.le
            _ = (4 / Real.sqrt r) * (Ai t / Ai r) := by ring
            _ ≤ (4 * Real.sqrt 2 / Real.sqrt t) * Real.exp (-(2 / 3 : ℝ) * Real.sqrt t * (t - r)) := by
                have h1 : 4 / Real.sqrt r ≤ 4 * Real.sqrt 2 / Real.sqrt t := by
                  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) hsr_t]
                  have hsr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
                  have := (div_le_iff₀ hsr2).mp hsr_r
                  linarith
                have h2 : Ai t / Ai r ≤ Real.exp (-(2 / 3 : ℝ) * Real.sqrt t * (t - r)) :=
                  le_trans hrat (Real.exp_le_exp.mpr (by linarith))
                exact mul_le_mul h1 h2 (div_nonneg hAi_t.le hAi_r.le) (by positivity)
        calc airyGreen t r ^ 2
            ≤ ((4 * Real.sqrt 2 / Real.sqrt t) * Real.exp (-(2 / 3 : ℝ) * Real.sqrt t * (t - r))) ^ 2 :=
              pow_le_pow_left₀ (airyGreen_nonneg ht (by linarith)) hG 2
          _ = (32 / t) * Real.exp (-(4 / 3 : ℝ) * Real.sqrt t * (t - r)) := by
              rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt ht,
                ← Real.exp_nat_mul, Nat.cast_ofNat]
              have h1 : (4 : ℝ) ^ 2 * 2 / t = 32 / t := by ring
              rw [h1]; congr 2; ring
      have heval : ∫ r in Ioc (t / 2) t, (32 / t) * Real.exp (-(4 / 3 : ℝ) * Real.sqrt t * (t - r)) ≤
          24 / (t * Real.sqrt t) := by
        rw [← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ t), intervalIntegral.integral_const_mul]
        let a := (4 / 3 : ℝ) * Real.sqrt t
        have ha : 0 < a := by positivity
        have hftc : ∫ r in (t / 2)..t, Real.exp (-a * (t - r)) =
            (1 - Real.exp (-a * (t / 2))) / a := by
          have hd : ∀ r, HasDerivAt (fun u => Real.exp (-a * (t - u)) / a) (Real.exp (-a * (t - r))) r := by
            intro r
            have h1 : HasDerivAt (fun u => -a * (t - u)) a r := by
              have := ((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul (-a)
              exact this.congr_deriv (by ring)
            exact (h1.exp.div_const a).congr_deriv (by field_simp [ha.ne'])
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t / 2) (b := t) (fun r _ => hd r)
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable (t / 2) t)
          rw [h]; simp only [sub_self, mul_zero, Real.exp_zero]; ring_nf
        have hrew : (fun r => Real.exp (-(4 / 3 : ℝ) * Real.sqrt t * (t - r))) =
            fun r => Real.exp (-a * (t - r)) := by ext r; unfold a; ring_nf
        rw [hrew, hftc]
        have hexp_pos : 0 < Real.exp (-a * (t / 2)) := Real.exp_pos _
        have h1 : (1 - Real.exp (-a * (t / 2))) / a ≤ 1 / a :=
          div_le_div_of_nonneg_right (by linarith) ha.le
        calc (32 / t) * ((1 - Real.exp (-a * (t / 2))) / a)
            ≤ (32 / t) * (1 / a) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 24 / (t * Real.sqrt t) := by unfold a; field_simp [hsr_t.ne', (show t ≠ 0 by linarith)]; ring
      linarith
    -- Part 3: `∫_t^∞ G^2 ≤ 12 / (t √t)`
    have hpart3 : ∫ r in Ioi t, airyGreen t r ^ 2 ≤ 12 / (t * Real.sqrt t) := by
      let a := (4 / 3 : ℝ) * Real.sqrt t
      have ha : 0 < a := by positivity
      have hdom : IntegrableOn (fun r : ℝ => (16 / t) * Real.exp (-a * (r - t))) (Ioi t) volume := by
        have h1 : IntegrableOn (fun r : ℝ => Real.exp (-a * r)) (Ioi t) volume := by
          simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -a) (by linarith) t
        have h2 : IntegrableOn (fun r : ℝ => ((16 / t) * Real.exp (a * t)) * Real.exp (-a * r)) (Ioi t) volume :=
          h1.const_mul ((16 / t) * Real.exp (a * t))
        refine h2.congr_fun (fun r _ => ?_) measurableSet_Ioi
        dsimp only; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hle : ∫ r in Ioi t, airyGreen t r ^ 2 ≤ ∫ r in Ioi t, (16 / t) * Real.exp (-a * (r - t)) := by
        refine setIntegral_mono_on hint3 hdom measurableSet_Ioi fun r hr => ?_
        have htr : t ≤ r := hr.le
        have hAi_t := Ai_pos_of_nonneg ht
        have hAi_r := Ai_pos_of_nonneg (le_trans ht htr)
        have hphi := airyPhi_le_refined (by linarith : 1 ≤ t)
        have hrat := Ai_div_le_exp ht htr
        have hsub : Real.sqrt t * (r - t) ≤ r * Real.sqrt r - t * Real.sqrt t := by
          have hsr : Real.sqrt t ≤ Real.sqrt r := Real.sqrt_le_sqrt htr
          nlinarith [le_trans ht htr]
        have hG : airyGreen t r ≤ (4 / Real.sqrt t) * Real.exp (-(2 / 3 : ℝ) * Real.sqrt t * (r - t)) := by
          unfold airyGreen
          rw [min_eq_left htr, max_eq_right htr]
          calc airyPhi t * Ai r
              ≤ (4 / (Real.sqrt t * Ai t)) * Ai r := mul_le_mul_of_nonneg_right hphi hAi_r.le
            _ = (4 / Real.sqrt t) * (Ai r / Ai t) := by ring
            _ ≤ (4 / Real.sqrt t) * Real.exp (-(2 / 3 : ℝ) * Real.sqrt t * (r - t)) :=
                mul_le_mul_of_nonneg_left (le_trans hrat (Real.exp_le_exp.mpr (by linarith))) (by positivity)
        calc airyGreen t r ^ 2
            ≤ ((4 / Real.sqrt t) * Real.exp (-(2 / 3 : ℝ) * Real.sqrt t * (r - t))) ^ 2 :=
              pow_le_pow_left₀ (airyGreen_nonneg ht (le_trans ht htr)) hG 2
          _ = (16 / t) * Real.exp (-a * (r - t)) := by
              rw [mul_pow, div_pow, Real.sq_sqrt ht, ← Real.exp_nat_mul, Nat.cast_ofNat]
              have h1 : (4 : ℝ) ^ 2 / t = 16 / t := by ring
              rw [h1]; congr 2; unfold a; ring
      have heval : ∫ r in Ioi t, (16 / t) * Real.exp (-a * (r - t)) = 12 / (t * Real.sqrt t) := by
        have hrew : (fun r : ℝ => (16 / t) * Real.exp (-a * (r - t))) =
            fun r => ((16 / t) * Real.exp (a * t)) * Real.exp (-a * r) := by
          ext r; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hrew, integral_const_mul, integral_exp_mul_Ioi (by linarith : -a < 0) t]
        have hexp1 : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
          rw [← Real.exp_add]; simp
        calc (16 / t) * Real.exp (a * t) * (-Real.exp (-a * t) / -a)
            = (16 / (t * a)) * (Real.exp (a * t) * Real.exp (-a * t)) := by field_simp [ha.ne', (show t ≠ 0 by linarith)]
          _ = 12 / (t * Real.sqrt t) := by
              rw [hexp1, mul_one]; unfold a; field_simp [hsr_t.ne', (show t ≠ 0 by linarith)]; ring
      linarith
    -- Combine Parts 1, 2, 3: `56 / (t √t) ≤ 200 / ((1 + t) √(1 + t))` since `1 + t ≤ (3/2) t` for `t > 2`!
    have hratio : (1 + t) * Real.sqrt (1 + t) ≤ 3 * (t * Real.sqrt t) := by
      have h1 : 1 + t ≤ (3 / 2 : ℝ) * t := by linarith
      have hsr : Real.sqrt (1 + t) ≤ 2 * Real.sqrt t := by
        have h2 : 2 * Real.sqrt t = Real.sqrt (4 * t) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
        rw [h2]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [ht, hsr_t]
    have hcomb : (56 : ℝ) / (t * Real.sqrt t) ≤ 200 / ((1 + t) * Real.sqrt (1 + t)) := by
      rw [div_le_div_iff₀ (mul_pos (by linarith) hsr_t)
        (mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith)))]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < t) hsr_t]
    have hsum : (∫ r in Ioc (0 : ℝ) (t / 2), airyGreen t r ^ 2) +
        ((∫ r in Ioc (t / 2) t, airyGreen t r ^ 2) + ∫ r in Ioi t, airyGreen t r ^ 2) ≤
        56 / (t * Real.sqrt t) := by
      calc (∫ r in Ioc (0 : ℝ) (t / 2), airyGreen t r ^ 2) +
            ((∫ r in Ioc (t / 2) t, airyGreen t r ^ 2) + ∫ r in Ioi t, airyGreen t r ^ 2)
          ≤ 20 / (t * Real.sqrt t) + (24 / (t * Real.sqrt t) + 12 / (t * Real.sqrt t)) := by linarith
        _ = 56 / (t * Real.sqrt t) := by ring
    linarith

/-! ### Part 2: The Hilbert–Schmidt resolvent operator `airyResolvent` on `L²(0, ∞)` -/

/-- Shorthand for the measure on `(0, ∞)`. -/
noncomputable abbrev halfLineVol : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

/-- Pointwise integral operator `(T f)(t) = ∫_0^∞ G(t, r) f(r) dr`. -/
noncomputable def airyResolventFun (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), airyGreen t r * f r

/-- Elementary `L¹` integrability of `(1 + t)^{-3/2}` on `(0, ∞)`. -/
lemma integrableOn_inv_one_add_mul_sqrt :
    IntegrableOn (fun t : ℝ => ((1 + t) * Real.sqrt (1 + t))⁻¹) (Ioi 0) volume := by
  have hrpow : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have h1 : Integrable ((Ioi (1 : ℝ)).indicator (fun u : ℝ => u ^ (-(3 / 2 : ℝ)))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hrpow
  have h2 := h1.comp_add_left (1 : ℝ)
  refine h2.congr (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : 0 < t
  · have ht1 : 1 < 1 + t := by linarith
    simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr ht1)]
    have hpos : 0 < 1 + t := by linarith
    rw [Real.rpow_neg hpos.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpos.le (by norm_num)]
    norm_num
  · have ht1 : ¬ (1 < 1 + t) := by linarith
    simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
      Set.indicator_of_notMem (show 1 + t ∉ Ioi (1 : ℝ) from ht1)]

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder
