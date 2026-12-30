/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorFrequency
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorConjugationRate
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorGammaEnvelope

/-!
# Uniform count and Fourier parameters at cubic peak scale
-/

open Filter Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- At peak size `t³`, the rounded gamma order and a linear squared
frequency cutoff meet the matched count and Hermite norm requirements,
uniformly over the fractional center `θ ∈ [a,p]`. -/
theorem fractional_count_fourier_parameters {a d d₀ p α M κ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hd₀ : 0 < d₀) (hp : 0 < p)
    (hα : 0 < α) (hM : 1 ≤ M) (hκ : 0 < κ) :
    let K := p / a
    let CΩ := 640 + 8 * Real.log M + 8 * K * α
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ θ : ℝ, a ≤ θ → θ ≤ p →
      let B := t ^ 3
      let k := Nat.floor (α * t)
      let γ := fractionalGammaScale θ B k
      let Ωsq := gammaFrequencyCutoffSq M K B k
      1 ≤ B ∧ 0 < k ∧ (k : ℝ) ≤ α * t ∧ 0 < γ ∧ γ ≤ 1 / 10 ∧ 400 ≤ Ωsq ∧ Ωsq ≤ CΩ * t ∧
      2 * (k : ℝ) * (p / θ) ≤ d₀ * B / 1200 ∧
      Real.log 2 + 2 * (k : ℝ) * (p / θ) ≤ κ * B ∧
      (∀ y : ℕ, d * B ≤ (y : ℝ) → (y : ℝ) ≤ 4 * B →
        2 * k ≤ y ∧ 0 < y ∧ gammaConjugationAmplitude γ k y ^ 2 ≤ 21 / 20 ∧
        (2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1) + ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) +
          (y : ℝ) * γ ^ 2 ≤ Real.log 2) ∧
      (∀ s ∈ ({1 - γ / 2, 1 + γ / 2} : Set ℝ),
        0 < s ∧ s ≤ 2 ∧ Real.exp (max 0 (1 - s⁻¹) * Ωsq) ≤ 21 / 20 ∧
          (21 / 20 : ℝ) * ((21 / 20 : ℝ) / Real.sqrt s) ≤ 5 / 4) ∧
      (∀ m : ℝ, 0 ≤ m → m ≤ M * B * Real.exp (K * (k : ℝ)) →
        (∀ s ∈ ({1 - γ / 2, 1 + γ / 2} : Set ℝ),
          m ^ 2 * Real.exp (-Ωsq / (2 * s)) ≤ 1) ∧
        m ^ 2 * Real.exp (-(97 / 100 : ℝ) * Ωsq) ≤ 1 / 10) := by
  intro K CΩ
  let E := (3 * α + α ^ 2) / d + 16 * α ^ 2 / a ^ 2
  let δ : ℝ := 21 / 20
  have hlogδ : 0 < Real.log δ := Real.log_pos (by dsimp only [δ]; norm_num)
  have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := div_nonneg hp.le ha.le
  have hbounds : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ 1 / α ≤ t ∧ 20 * α / a ≤ t ∧ 2 * α / d ≤ t ∧
      2400 * K * α / d₀ ≤ t ∧ (Real.log 2 + 2 * K * α) / κ ≤ t ∧ E / Real.log 2 ≤ t ∧
      (2 * (E + α ^ 2 / a)) / Real.log δ ≤ t ∧ (CΩ * (α / a)) / Real.log δ ≤ t := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / α),
      eventually_ge_atTop (20 * α / a), eventually_ge_atTop (2 * α / d),
      eventually_ge_atTop (2400 * K * α / d₀),
      eventually_ge_atTop ((Real.log 2 + 2 * K * α) / κ),
      eventually_ge_atTop (E / Real.log 2),
      eventually_ge_atTop (2 * (E + α ^ 2 / a) / Real.log δ),
      eventually_ge_atTop (CΩ * (α / a) / Real.log δ)] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 hbounds
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro t ht θ hθa hθp B k γ Ωsq
  obtain ⟨ht₁, hround, hscale, hcount, hsmall, hbulk, hlog, hamp, hfourier⟩ :=
    hT t ((le_max_right _ _).trans ht)
  have ht₀ := zero_lt_one.trans_le ht₁
  have ht₂ : t ≤ t ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right ht₁ ht₀.le
  have hB : 1 ≤ B := one_le_pow₀ ht₁
  have hB₀ := zero_lt_one.trans_le hB
  have hθ := ha.trans_le hθa
  have hk : (k : ℝ) ≤ α * t := Nat.floor_le (by positivity)
  have hk₁ : 1 ≤ k := Nat.le_floor (by
    simpa only [Nat.cast_one, mul_comm t α] using (div_le_iff₀ hα).mp hround)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk₁
  have hγ₀ : 0 < γ := by
    dsimp only [γ, fractionalGammaScale]
    have hkp : (0 : ℝ) < k := Nat.cast_pos.mpr hk₀
    positivity
  have hγref : γ ≤ 2 * α / (a * t ^ 2) := by
    dsimp only [γ, fractionalGammaScale]
    calc
      _ ≤ 2 * (α * t) / (θ * B) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (by positivity)
      _ ≤ 2 * (α * t) / (a * B) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos ha hB₀)
          (mul_le_mul_of_nonneg_right hθa hB₀.le)
      _ = _ := by dsimp only [B]; field_simp [ha.ne', ht₀.ne']
  have hγSmall : γ ≤ 1 / 10 := hγref.trans <| (div_le_iff₀ (by positivity)).mpr (by
    have h₁ := (div_le_iff₀ ha).mp hscale
    have h₂ := mul_le_mul_of_nonneg_left ht₂ ha.le
    linarith only [h₁, h₂])
  have hγ₁ : γ ≤ 1 := hγSmall.trans (by norm_num)
  have hkγ : 2 * (k : ℝ) * (p / θ) ≤ 2 * K * α * t := by
    have hθratio := div_le_div_of_nonneg_left hp.le ha hθa
    calc
      _ ≤ 2 * (α * t) * K := mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num))
        hθratio (by positivity) (by positivity)
      _ = _ := by ring
  have hsmallB : 2 * (k : ℝ) * (p / θ) ≤ d₀ * B / 1200 := hkγ.trans (by
    have h₁ := (div_le_iff₀ hd₀).mp hsmall
    have h₂ := mul_le_mul_of_nonneg_left ht₂ hd₀.le
    have h₃ := mul_le_mul_of_nonneg_right
      (show 2400 * K * α ≤ d₀ * t ^ 2 by linarith only [h₁, h₂]) ht₀.le
    dsimp only [B]
    linarith only [h₃])
  have hbulkB : Real.log 2 + 2 * (k : ℝ) * (p / θ) ≤ κ * B := by
    have h₁ := (div_le_iff₀ hκ).mp hbulk
    have h₂ := mul_le_mul_of_nonneg_left ht₂ hκ.le
    have h₃ := mul_le_mul_of_nonneg_right
      (show Real.log 2 + 2 * K * α ≤ κ * t ^ 2 by linarith only [h₁, h₂]) ht₀.le
    have h₄ := mul_le_mul_of_nonneg_left ht₁ hlog₂.le
    dsimp only [B]
    linarith only [hkγ, h₃, h₄]
  have hΩ400 : 400 ≤ Ωsq := (gammaFrequencyCutoff_tail hM hK hB
    (M := 0) (s := 2) le_rfl (by norm_num) le_rfl
    (mul_nonneg (mul_nonneg (zero_le_one.trans hM) hB₀.le) (Real.exp_nonneg _))).1
  have hΩ₀ : 0 ≤ Ωsq := (by norm_num : (0 : ℝ) ≤ 400).trans hΩ400
  have hΩC : Ωsq ≤ CΩ * t := gammaFrequencyCutoff_le_scale hM hK ht₁ hk
  have hwindow (y : ℕ) (hy : d * B ≤ (y : ℝ)) (hy₄ : (y : ℝ) ≤ 4 * B) :
      2 * k ≤ y ∧ 0 < y ∧ gammaConjugationAmplitude γ k y ^ 2 ≤ 21 / 20 ∧
      (2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1) + ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) +
        (y : ℝ) * γ ^ 2 ≤ Real.log 2 := by
    have h₁ := (div_le_iff₀ hd).mp hcount
    have h₂ := mul_le_mul_of_nonneg_left ht₂ hd.le
    have h₃ := mul_le_mul_of_nonneg_right (show 2 * α ≤ d * t ^ 2 by linarith only [h₁, h₂]) ht₀.le
    have hkyR : 2 * (k : ℝ) ≤ (y : ℝ) := by dsimp only [B] at hy; linarith only [hk, h₃, hy]
    have hky : 2 * k ≤ y := by exact_mod_cast hkyR
    have hy₀ : 0 < y := by exact_mod_cast (mul_pos hd hB₀).trans_le hy
    have hAmp := gammaConjugationAmplitude_sq_le_at_scale ha hd hα ht₁ hγ₀.le hγ₁ hγref hky hk hy hy₄
    have hlogAmp : 2 * (E + α ^ 2 / a) / t ≤ Real.log δ :=
      (div_le_iff₀ ht₀).mpr (by linarith only [(div_le_iff₀ hlogδ).mp hamp])
    have hAmpδ := (Real.exp_le_exp.mpr hlogAmp).trans_eq (Real.exp_log (by dsimp only [δ]; norm_num))
    have herr := gammaOutputWeight_error_le_inv_scale ha hd hα ht₁ hγ₀.le hγref hky hk hy hy₄
    have hlogE : E / t ≤ Real.log (2 : ℝ) :=
      (div_le_iff₀ ht₀).mpr (by linarith only [(div_le_iff₀ hlog₂).mp hlog])
    exact ⟨hky, hy₀, hAmp.trans (by simpa only [E, δ] using hAmpδ), herr.trans hlogE⟩
  have hsRange (s : ℝ) (hs : s ∈ ({1 - γ / 2, 1 + γ / 2} : Set ℝ)) :
      19 / 20 ≤ s ∧ s ≤ 2 ∧ |s - 1| = γ / 2 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · refine ⟨by linarith only [hγSmall], by linarith only [hγ₀], ?_⟩
      rw [show 1 - γ / 2 - 1 = -(γ / 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
    · refine ⟨by linarith only [hγ₀], by linarith only [hγSmall], ?_⟩
      rw [show 1 + γ / 2 - 1 = γ / 2 by ring, abs_of_nonneg (by positivity)]
  refine ⟨hB, hk₀, hk, hγ₀, hγSmall, hΩ400, hΩC, hsmallB, hbulkB, hwindow, ?_, ?_⟩
  · intro s hs
    obtain ⟨hslo, hshi, hsdev⟩ := hsRange s hs
    have hs₀ := (by norm_num : (0 : ℝ) < 19 / 20).trans_le hslo
    have hsδ : |s - 1| ≤ (α / a) / t ^ 2 := by
      rw [hsdev]
      calc γ / 2 ≤ (2 * α / (a * t ^ 2)) / 2 := by linarith only [hγref]
        _ = _ := by field_simp [ha.ne', ht₀.ne']
    have hBand := scaled_poisson_frequency_exponent_le hs₀ ht₀ hΩ₀ hΩC hsδ
    have hBandδ : CΩ * (α / a) / t ≤ Real.log δ :=
      (div_le_iff₀ ht₀).mpr (by linarith only [(div_le_iff₀ hlogδ).mp hfourier])
    have hroot : (19 / 20 : ℝ) ≤ Real.sqrt s :=
      Real.le_sqrt_of_sq_le ((by norm_num : ((19 / 20 : ℝ) ^ 2) ≤ 19 / 20).trans hslo)
    have hcoef : (21 / 20 : ℝ) * ((21 / 20 : ℝ) / Real.sqrt s) ≤ 5 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos_of_pos hs₀)]
      linarith only [hroot]
    exact ⟨hs₀, hshi, (Real.exp_le_exp.mpr (hBand.trans hBandδ)).trans_eq
      (Real.exp_log (by dsimp only [δ]; norm_num)), hcoef⟩
  · intro m hm hmass
    constructor
    · intro s hs
      obtain ⟨hslo, hshi, _⟩ := hsRange s hs
      exact (gammaFrequencyCutoff_tail hM hK hB hm
        ((by norm_num : (0 : ℝ) < 19 / 20).trans_le hslo) hshi hmass).2
    · have htail := (gammaFrequencyCutoff_tail hM hK hB hm
        (s := 2) (by norm_num) le_rfl hmass).2
      have he : Real.exp (-Ωsq / 2) ≤ 1 / 10 := calc
        _ ≤ Real.exp (-Real.log 10) := Real.exp_le_exp.mpr (by
          linarith only [hΩ400, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)])
        _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      calc
        _ ≤ m ^ 2 * Real.exp (-Ωsq / (2 * 2) + -Ωsq / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hΩ₀])) (sq_nonneg _)
        _ = (m ^ 2 * Real.exp (-Ωsq / (2 * 2))) * Real.exp (-Ωsq / 2) := by rw [Real.exp_add, mul_assoc]
        _ ≤ 1 * (1 / 10) := mul_le_mul htail he (Real.exp_nonneg _) zero_le_one
        _ = _ := one_mul _

run_cmd do
  let declaration := ``fractional_count_fourier_parameters
  let extra := (← Lean.collectAxioms declaration).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
