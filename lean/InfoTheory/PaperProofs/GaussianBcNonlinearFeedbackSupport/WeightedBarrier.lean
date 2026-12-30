import InfoTheory.PaperProofs.GaussianBcFbLinearClosedForm

/-!
# Lemma 1 (Weighted Barrier) and Cubic Root Uniqueness

Proves Lemma 1 of *Nonlinear Feedback Beats Linear Feedback on the Gaussian Broadcast Channel
at Low SNR*:

For all `σ₁² > 0`, `σ₂² > 0` (with channel gains `h_k = 1 / √(σ_k²)`, i.e., `σ_k² = h_k⁻²`)
and `P > 0`:
1. Every `(R₁, R₂) ∈ InLinearFbRegion h₁ h₂ P` satisfies
   `(σ₁² * R₁ + σ₂² * R₂) * Real.log 2 ≤ P / 2`,
   with strict inequality unless `R₁ = 0 ∧ R₂ = 0`.
2. The linear-feedback region `{(R₁, R₂) | InLinearFbRegion h₁ h₂ P R₁ R₂}` is compact,
   so the weighted sum `σ₁² * R₁ + σ₂² * R₂` attains its maximum on it and satisfies
   `sSup {σ₁² * R₁ + σ₂² * R₂ | InLinearFbRegion h₁ h₂ P R₁ R₂} < P / (2 * Real.log 2)`.
3. Uniqueness of the root `t > 1` of `(t + 1)² (t - 1) = 2 a t` for `a > 0` (Proposition 1).
-/

namespace InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport

open InfoTheory InfoTheory.Problems.GaussianBcFeedbackSumCapacity
open InfoTheory.Known.Certificates.GaussianBcFeedbackSumCapacity

/-- Uniqueness of the root `t > 1` of `(t + 1)²(t - 1) = 2 a t` for `a > 0`. -/
theorem cubic_root_unique {a t₁ t₂ : ℝ} (_ha : 0 < a) (ht₁ : 1 < t₁) (ht₂ : 1 < t₂)
    (hc₁ : (t₁ + 1) ^ 2 * (t₁ - 1) = 2 * a * t₁)
    (hc₂ : (t₂ + 1) ^ 2 * (t₂ - 1) = 2 * a * t₂) : t₁ = t₂ := by
  have hkey : t₂ * ((t₁ + 1) ^ 2 * (t₁ - 1) - 2 * a * t₁) -
      t₁ * ((t₂ + 1) ^ 2 * (t₂ - 1) - 2 * a * t₂) =
      (t₁ - t₂) * (t₁ * t₂ * (t₁ + t₂ + 1) + 1) := by ring
  simp only [hc₁, hc₂, sub_self, mul_zero] at hkey
  have hpos : 0 < t₁ * t₂ * (t₁ + t₂ + 1) + 1 := by positivity
  have hzero : t₁ - t₂ = 0 := by
    rcases mul_eq_zero.mp hkey.symm with h | h
    · exact h
    · linarith
  linarith

/-- **Lemma 1 (pointwise inequality, gain form).**
    For `h₁ ≠ 0`, `h₂ ≠ 0`, `P > 0`, every `(R₁, R₂) ∈ InLinearFbRegion h₁ h₂ P` satisfies
    `(h₁⁻² * R₁ + h₂⁻² * R₂) * log 2 ≤ P / 2`. -/
theorem weighted_barrier_le {h₁ h₂ P R₁ R₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hR : InLinearFbRegion h₁ h₂ P R₁ R₂) :
    ((h₁ ^ 2)⁻¹ * R₁ + (h₂ ^ 2)⁻¹ * R₂) * Real.log 2 ≤ P / 2 := by
  obtain ⟨-, -, P₁, P₂, ρ, hP₁, hP₂, hsum, hρ0, hρ1, hr1, hr2, -⟩ := hR
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hh₁2 : 0 < h₁ ^ 2 := by positivity
  have hh₂2 : 0 < h₂ ^ 2 := by positivity
  have hw0 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hw1 : 1 - ρ ^ 2 ≤ 1 := by nlinarith
  have step : ∀ {h Pk Rk : ℝ}, h ≠ 0 → 0 ≤ Pk →
      Rk ≤ (1 / 2 : ℝ) * log2 (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) →
      (h ^ 2)⁻¹ * Rk * Real.log 2 ≤ (1 / 2 : ℝ) * Pk * (1 - ρ ^ 2) := by
    intro h Pk Rk hh hPk hrk
    have hh2 : 0 < h ^ 2 := by positivity
    have hx : 0 ≤ h ^ 2 * Pk * (1 - ρ ^ 2) := by positivity
    have hlog : Real.log (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) ≤ h ^ 2 * Pk * (1 - ρ ^ 2) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + h ^ 2 * Pk * (1 - ρ ^ 2))
      linarith
    have h1 : Rk * Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) := by
      have hm := mul_le_mul_of_nonneg_right hrk hl2.le
      unfold log2 at hm
      rwa [show (1 / 2 : ℝ) * (Real.log (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) / Real.log 2) * Real.log 2 =
        (1 / 2 : ℝ) * Real.log (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) by field_simp] at hm
    have h2 : Rk * Real.log 2 ≤ (1 / 2 : ℝ) * (h ^ 2 * Pk * (1 - ρ ^ 2)) := by linarith
    calc (h ^ 2)⁻¹ * Rk * Real.log 2 = (h ^ 2)⁻¹ * (Rk * Real.log 2) := by ring
      _ ≤ (h ^ 2)⁻¹ * ((1 / 2 : ℝ) * (h ^ 2 * Pk * (1 - ρ ^ 2))) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hh2.le)
      _ = (1 / 2 : ℝ) * Pk * (1 - ρ ^ 2) := by field_simp
  have h1 := step hh₁ hP₁ hr1
  have h2 := step hh₂ hP₂ hr2
  have hcomb : ((h₁ ^ 2)⁻¹ * R₁ + (h₂ ^ 2)⁻¹ * R₂) * Real.log 2 ≤
      (1 / 2 : ℝ) * (P₁ + P₂) * (1 - ρ ^ 2) := by linarith
  rw [hsum] at hcomb
  have hP0 : 0 ≤ P := by linarith
  nlinarith

/-- **Lemma 1 (strict inequality for nonzero rate pairs, gain form).** -/
theorem weighted_barrier_lt_of_ne_zero {h₁ h₂ P R₁ R₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hR : InLinearFbRegion h₁ h₂ P R₁ R₂) (hne : R₁ ≠ 0 ∨ R₂ ≠ 0) :
    ((h₁ ^ 2)⁻¹ * R₁ + (h₂ ^ 2)⁻¹ * R₂) * Real.log 2 < P / 2 := by
  obtain ⟨hR₁0, hR₂0, P₁, P₂, ρ, hP₁, hP₂, hsum, hρ0, hρ1, hr1, hr2, -⟩ := hR
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hw0 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hw1 : 1 - ρ ^ 2 ≤ 1 := by nlinarith
  have hP0 : 0 ≤ P := by linarith
  have step_le : ∀ {h Pk Rk : ℝ}, h ≠ 0 → 0 ≤ Pk →
      Rk ≤ (1 / 2 : ℝ) * log2 (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) →
      (h ^ 2)⁻¹ * Rk * Real.log 2 ≤ (1 / 2 : ℝ) * Pk * (1 - ρ ^ 2) := by
    intro h Pk Rk hh hPk hrk
    have hh2 : 0 < h ^ 2 := by positivity
    have hlog : Real.log (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) ≤ h ^ 2 * Pk * (1 - ρ ^ 2) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + h ^ 2 * Pk * (1 - ρ ^ 2))
      linarith
    have h1 : Rk * Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) := by
      have hm := mul_le_mul_of_nonneg_right hrk hl2.le
      unfold log2 at hm
      rwa [show (1 / 2 : ℝ) * (Real.log (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) / Real.log 2) * Real.log 2 =
        (1 / 2 : ℝ) * Real.log (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) by field_simp] at hm
    calc (h ^ 2)⁻¹ * Rk * Real.log 2 = (h ^ 2)⁻¹ * (Rk * Real.log 2) := by ring
      _ ≤ (h ^ 2)⁻¹ * ((1 / 2 : ℝ) * (h ^ 2 * Pk * (1 - ρ ^ 2))) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hh2.le)
      _ = (1 / 2 : ℝ) * Pk * (1 - ρ ^ 2) := by field_simp
  have step_lt : ∀ {h Pk Rk : ℝ}, h ≠ 0 → 0 ≤ Pk → 0 < Rk →
      Rk ≤ (1 / 2 : ℝ) * log2 (1 + h ^ 2 * Pk * (1 - ρ ^ 2)) →
      (h ^ 2)⁻¹ * Rk * Real.log 2 < (1 / 2 : ℝ) * Pk * (1 - ρ ^ 2) := by
    intro h Pk Rk hh hPk hRkpos hrk
    have hh2 : 0 < h ^ 2 := by positivity
    set x := h ^ 2 * Pk * (1 - ρ ^ 2) with hxdef
    have hx0 : 0 ≤ x := by positivity
    have hxpos : 0 < x := by
      rcases hx0.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        rw [← heq] at hrk
        simp [log2] at hrk
        linarith
    have hlog : Real.log (1 + x) < x := by
      have := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x) (by linarith)
      linarith
    have h1 : Rk * Real.log 2 ≤ (1 / 2 : ℝ) * Real.log (1 + x) := by
      have hm := mul_le_mul_of_nonneg_right hrk hl2.le
      unfold log2 at hm
      rwa [show (1 / 2 : ℝ) * (Real.log (1 + x) / Real.log 2) * Real.log 2 =
        (1 / 2 : ℝ) * Real.log (1 + x) by field_simp] at hm
    have h2 : Rk * Real.log 2 < (1 / 2 : ℝ) * x := by linarith
    calc (h ^ 2)⁻¹ * Rk * Real.log 2 = (h ^ 2)⁻¹ * (Rk * Real.log 2) := by ring
      _ < (h ^ 2)⁻¹ * ((1 / 2 : ℝ) * x) :=
          mul_lt_mul_of_pos_left h2 (inv_pos.mpr hh2)
      _ = (1 / 2 : ℝ) * Pk * (1 - ρ ^ 2) := by rw [hxdef]; field_simp
  have h1le := step_le hh₁ hP₁ hr1
  have h2le := step_le hh₂ hP₂ hr2
  have hstrict : ((h₁ ^ 2)⁻¹ * R₁ + (h₂ ^ 2)⁻¹ * R₂) * Real.log 2 <
      (1 / 2 : ℝ) * (P₁ + P₂) * (1 - ρ ^ 2) := by
    rcases hne with hne1 | hne2
    · have h1lt := step_lt hh₁ hP₁ (lt_of_le_of_ne hR₁0 hne1.symm) hr1
      linarith
    · have h2lt := step_lt hh₂ hP₂ (lt_of_le_of_ne hR₂0 hne2.symm) hr2
      linarith
  rw [hsum] at hstrict
  nlinarith

/-- **Compactness of the linear-feedback region** `{(R₁, R₂) | InLinearFbRegion h₁ h₂ P R₁ R₂}`. -/
theorem isCompact_linearFbRegion {h₁ h₂ P : ℝ} (hP : 0 ≤ P) :
    IsCompact {p : ℝ × ℝ | InLinearFbRegion h₁ h₂ P p.1 p.2} := by
  let M : ℝ := (1 / 2 : ℝ) * log2 (1 + (|h₁| + |h₂|) ^ 2 * P)
  let B : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    (Set.Icc 0 M ×ˢ Set.Icc 0 M) ×ˢ (Set.Icc 0 P ×ˢ Set.Icc 0 P ×ˢ Set.Icc 0 1)
  have hB : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hB_closed : IsClosed B := hB.isClosed
  have hlog2_cont : ∀ {g : ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) → ℝ},
      ContinuousOn g B → (∀ q ∈ B, g q ≠ 0) →
      ContinuousOn (fun q => (1 / 2 : ℝ) * log2 (g q)) B := by
    intro g hg hne
    unfold log2
    exact continuousOn_const.mul ((hg.log hne).div_const (Real.log 2))
  have hcR1 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.1) := continuous_fst.comp continuous_fst
  have hcR2 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.2) := continuous_snd.comp continuous_fst
  have hcP1 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.2.1) := continuous_fst.comp continuous_snd
  have hcP2 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hcρ : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hS1 : IsClosed {q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) | q ∈ B ∧ q.2.1 + q.2.2.1 = P} :=
    hB_closed.inter (isClosed_eq (hcP1.add hcP2) continuous_const)
  have hS2 : IsClosed {q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) | q ∈ B ∧
      q.1.1 ≤ (1 / 2 : ℝ) * log2 (1 + h₁ ^ 2 * q.2.1 * (1 - q.2.2.2 ^ 2))} := by
    have hg : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        1 + h₁ ^ 2 * q.2.1 * (1 - q.2.2.2 ^ 2)) :=
      continuous_const.add ((continuous_const.mul hcP1).mul (continuous_const.sub (hcρ.pow 2)))
    have hcont : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        (1 / 2 : ℝ) * log2 (1 + h₁ ^ 2 * q.2.1 * (1 - q.2.2.2 ^ 2)) - q.1.1) B := by
      refine (hlog2_cont hg.continuousOn fun q hq => ?_).sub hcR1.continuousOn
      have hP1 : 0 ≤ q.2.1 := hq.2.1.1
      have hρ0 : 0 ≤ q.2.2.2 := hq.2.2.2.1
      have hρ1 : q.2.2.2 ≤ 1 := hq.2.2.2.2
      have hw : 0 ≤ 1 - q.2.2.2 ^ 2 := by nlinarith
      have : 0 ≤ h₁ ^ 2 * q.2.1 * (1 - q.2.2.2 ^ 2) := by positivity
      linarith
    have := hcont.preimage_isClosed_of_isClosed hB_closed (isClosed_Ici (a := (0 : ℝ)))
    convert this using 1
    ext q; simp [sub_nonneg]
  have hS3 : IsClosed {q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) | q ∈ B ∧
      q.1.2 ≤ (1 / 2 : ℝ) * log2 (1 + h₂ ^ 2 * q.2.2.1 * (1 - q.2.2.2 ^ 2))} := by
    have hg : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        1 + h₂ ^ 2 * q.2.2.1 * (1 - q.2.2.2 ^ 2)) :=
      continuous_const.add ((continuous_const.mul hcP2).mul (continuous_const.sub (hcρ.pow 2)))
    have hcont : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        (1 / 2 : ℝ) * log2 (1 + h₂ ^ 2 * q.2.2.1 * (1 - q.2.2.2 ^ 2)) - q.1.2) B := by
      refine (hlog2_cont hg.continuousOn fun q hq => ?_).sub hcR2.continuousOn
      have hP2 : 0 ≤ q.2.2.1 := hq.2.2.1.1
      have hρ0 : 0 ≤ q.2.2.2 := hq.2.2.2.1
      have hρ1 : q.2.2.2 ≤ 1 := hq.2.2.2.2
      have hw : 0 ≤ 1 - q.2.2.2 ^ 2 := by nlinarith
      have : 0 ≤ h₂ ^ 2 * q.2.2.1 * (1 - q.2.2.2 ^ 2) := by positivity
      linarith
    have := hcont.preimage_isClosed_of_isClosed hB_closed (isClosed_Ici (a := (0 : ℝ)))
    convert this using 1
    ext q; simp [sub_nonneg]
  have hS4 : IsClosed {q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) | q ∈ B ∧
      q.1.1 + q.1.2 ≤ (1 / 2 : ℝ) * log2 (1 + h₁ ^ 2 * q.2.1 + h₂ ^ 2 * q.2.2.1 +
        2 * |h₁ * h₂| * Real.sqrt (q.2.1 * q.2.2.1) * q.2.2.2)} := by
    have hg : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        1 + h₁ ^ 2 * q.2.1 + h₂ ^ 2 * q.2.2.1 +
          2 * |h₁ * h₂| * Real.sqrt (q.2.1 * q.2.2.1) * q.2.2.2) :=
      ((continuous_const.add (continuous_const.mul hcP1)).add (continuous_const.mul hcP2)).add
        ((continuous_const.mul (Real.continuous_sqrt.comp (hcP1.mul hcP2))).mul hcρ)
    have hcont : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        (1 / 2 : ℝ) * log2 (1 + h₁ ^ 2 * q.2.1 + h₂ ^ 2 * q.2.2.1 +
          2 * |h₁ * h₂| * Real.sqrt (q.2.1 * q.2.2.1) * q.2.2.2) - (q.1.1 + q.1.2)) B := by
      refine (hlog2_cont hg.continuousOn fun q hq => ?_).sub (hcR1.add hcR2).continuousOn
      have hP1 : 0 ≤ q.2.1 := hq.2.1.1
      have hP2 : 0 ≤ q.2.2.1 := hq.2.2.1.1
      have hρ0 : 0 ≤ q.2.2.2 := hq.2.2.2.1
      have hterm : 0 ≤ 2 * |h₁ * h₂| * Real.sqrt (q.2.1 * q.2.2.1) * q.2.2.2 := by positivity
      nlinarith [sq_nonneg h₁, sq_nonneg h₂]
    have := hcont.preimage_isClosed_of_isClosed hB_closed (isClosed_Ici (a := (0 : ℝ)))
    convert this using 1
    ext q; simp [sub_nonneg]
  let S := {q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) | q ∈ B ∧ q.2.1 + q.2.2.1 = P} ∩
    {q | q ∈ B ∧ q.1.1 ≤ (1 / 2 : ℝ) * log2 (1 + h₁ ^ 2 * q.2.1 * (1 - q.2.2.2 ^ 2))} ∩
    {q | q ∈ B ∧ q.1.2 ≤ (1 / 2 : ℝ) * log2 (1 + h₂ ^ 2 * q.2.2.1 * (1 - q.2.2.2 ^ 2))} ∩
    {q | q ∈ B ∧ q.1.1 + q.1.2 ≤ (1 / 2 : ℝ) * log2 (1 + h₁ ^ 2 * q.2.1 + h₂ ^ 2 * q.2.2.1 +
      2 * |h₁ * h₂| * Real.sqrt (q.2.1 * q.2.2.1) * q.2.2.2)}
  have hS_compact : IsCompact S :=
    hB.of_isClosed_subset (((hS1.inter hS2).inter hS3).inter hS4) (fun q hq => hq.1.1.1.1)
  have himg : Prod.fst '' S = {p : ℝ × ℝ | InLinearFbRegion h₁ h₂ P p.1 p.2} := by
    ext ⟨R₁, R₂⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨r₁, r₂⟩, ⟨P₁, P₂, ρ⟩⟩, ⟨⟨⟨⟨hBmem, hsum⟩, ⟨_, hr1⟩⟩, ⟨_, hr2⟩⟩, ⟨_, hr12⟩⟩, heq⟩
      have h1 : r₁ = R₁ := congrArg Prod.fst heq
      have h2 : r₂ = R₂ := congrArg Prod.snd heq
      subst h1; subst h2
      exact ⟨hBmem.1.1.1, hBmem.1.2.1, P₁, P₂, ρ, hBmem.2.1.1, hBmem.2.2.1.1, hsum,
        hBmem.2.2.2.1, hBmem.2.2.2.2, hr1, hr2, hr12⟩
    · intro hR
      have hsumM : R₁ + R₂ ≤ M := linearFbRegion_sum_le hR
      obtain ⟨hR₁, hR₂, P₁, P₂, ρ, hP₁, hP₂, hsum, hρ0, hρ1, hr1, hr2, hr12⟩ := hR
      have hBmem : ((R₁, R₂), (P₁, P₂, ρ)) ∈ B :=
        ⟨⟨⟨hR₁, by linarith⟩, ⟨hR₂, by linarith⟩⟩,
         ⟨⟨hP₁, by linarith⟩, ⟨hP₂, by linarith⟩, ⟨hρ0, hρ1⟩⟩⟩
      exact ⟨((R₁, R₂), (P₁, P₂, ρ)), ⟨⟨⟨⟨hBmem, hsum⟩, ⟨hBmem, hr1⟩⟩, ⟨hBmem, hr2⟩⟩, ⟨hBmem, hr12⟩⟩, rfl⟩
  rw [← himg]
  exact hS_compact.image continuous_fst

/-- **Lemma 1 (`lem:barrier`), attainment and strict maximum bound.**
    For all `h₁ ≠ 0`, `h₂ ≠ 0`, `P > 0`, the weighted sum `(h₁⁻² * R₁ + h₂⁻² * R₂)` attains its
    maximum on `InLinearFbRegion h₁ h₂ P`, and this maximum is strictly less than `P / (2 ln 2)`. -/
theorem weighted_barrier_max_lt {h₁ h₂ P : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hP : 0 < P) :
    ∃ R₁ R₂ : ℝ, InLinearFbRegion h₁ h₂ P R₁ R₂ ∧
      (∀ r₁ r₂ : ℝ, InLinearFbRegion h₁ h₂ P r₁ r₂ →
        (h₁ ^ 2)⁻¹ * r₁ + (h₂ ^ 2)⁻¹ * r₂ ≤ (h₁ ^ 2)⁻¹ * R₁ + (h₂ ^ 2)⁻¹ * R₂) ∧
      (h₁ ^ 2)⁻¹ * R₁ + (h₂ ^ 2)⁻¹ * R₂ < P / (2 * Real.log 2) := by
  have hcomp := isCompact_linearFbRegion (h₁ := h₁) (h₂ := h₂) hP.le
  have hne : {p : ℝ × ℝ | InLinearFbRegion h₁ h₂ P p.1 p.2}.Nonempty :=
    ⟨(0, 0), zero_mem_linearFbRegion hP.le⟩
  let f : ℝ × ℝ → ℝ := fun p => (h₁ ^ 2)⁻¹ * p.1 + (h₂ ^ 2)⁻¹ * p.2
  have hf : ContinuousOn f {p : ℝ × ℝ | InLinearFbRegion h₁ h₂ P p.1 p.2} := by
    fun_prop
  obtain ⟨⟨R₁, R₂⟩, hmem, hmax⟩ := hcomp.exists_isMaxOn hne hf
  refine ⟨R₁, R₂, hmem, fun r₁ r₂ hr => hmax (show (r₁, r₂) ∈ {p : ℝ × ℝ | InLinearFbRegion h₁ h₂ P p.1 p.2} from hr), ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.log 2)]
  by_cases hz : R₁ = 0 ∧ R₂ = 0
  · rw [hz.1, hz.2]; ring_nf; exact hP
  · have hne' : R₁ ≠ 0 ∨ R₂ ≠ 0 := by
      by_contra h; push Not at h; exact hz h
    have hlt := weighted_barrier_lt_of_ne_zero hh₁ hh₂ hmem hne'
    linarith

/-- **Lemma 1 (`lem:barrier`), `sSup` form.** -/
theorem weighted_barrier_sSup_lt {h₁ h₂ P : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hP : 0 < P) :
    sSup {s : ℝ | ∃ R₁ R₂ : ℝ, InLinearFbRegion h₁ h₂ P R₁ R₂ ∧
      s = (h₁ ^ 2)⁻¹ * R₁ + (h₂ ^ 2)⁻¹ * R₂} < P / (2 * Real.log 2) := by
  obtain ⟨R₁, R₂, hmem, hmax, hlt⟩ := weighted_barrier_max_lt hh₁ hh₂ hP
  have hne : {s : ℝ | ∃ r₁ r₂ : ℝ, InLinearFbRegion h₁ h₂ P r₁ r₂ ∧
      s = (h₁ ^ 2)⁻¹ * r₁ + (h₂ ^ 2)⁻¹ * r₂}.Nonempty :=
    ⟨_, R₁, R₂, hmem, rfl⟩
  have hle : sSup {s : ℝ | ∃ r₁ r₂ : ℝ, InLinearFbRegion h₁ h₂ P r₁ r₂ ∧
      s = (h₁ ^ 2)⁻¹ * r₁ + (h₂ ^ 2)⁻¹ * r₂} ≤ (h₁ ^ 2)⁻¹ * R₁ + (h₂ ^ 2)⁻¹ * R₂ :=
    csSup_le hne fun s ⟨r₁, r₂, hr, hs⟩ => hs ▸ hmax r₁ r₂ hr
  linarith

end InfoTheory.PaperProofs.GaussianBcNonlinearFeedbackSupport
