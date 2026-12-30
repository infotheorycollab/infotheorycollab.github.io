import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.MglCore
import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateBranches

open scoped BigOperators
open Set InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-- The scalar root in the Mrs. Gerber–Fano converse exists and is unique on `[0, 1]`. -/
theorem mgl_fano_root_existsUnique {p D₁ D₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hD₁ : D₁ ∈ Icc 0 (1 / 2)) (hD₂ : D₂ ∈ Icc 0 (1 / 2)) :
    ∃! r, r ∈ Icc (0 : ℝ) 1 ∧
      r + mglGain p r = 1 - (binaryEntropy D₁ + binaryEntropy D₂) / 2 := by
  let f : ℝ → ℝ := fun r => r + mglGain p r
  let c := 1 - (binaryEntropy D₁ + binaryEntropy D₂) / 2
  have hf : ContinuousOn f (Icc 0 1) := continuousOn_id.add (mglGain_continuousOn hp0 hp1)
  have hmono : StrictMonoOn f (Icc 0 1) := by
    intro x hx y hy hxy
    exact add_lt_add_of_lt_of_le hxy (mglGain_mono hp0 hp1 hx hy hxy.le)
  have h₁ : binaryEntropy D₁ ≤ 1 := binaryEntropy_le_one hD₁.1 (by linarith [hD₁.2])
  have h₂ : binaryEntropy D₂ ≤ 1 := binaryEntropy_le_one hD₂.1 (by linarith [hD₂.2])
  have hc : c ∈ Icc (f 0) (f 1) := by
    constructor
    · dsimp only [f, c]; rw [mglGain_zero hp0 hp1]; linarith
    · dsimp only [f, c]; rw [mglGain_one hp0 hp1]
      linarith [binaryEntropy_nonneg hD₁.1 (by linarith [hD₁.2]),
        binaryEntropy_nonneg hD₂.1 (by linarith [hD₂.2]), binaryEntropy_le_one hp0 (by linarith)]
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc (by norm_num) hf hc
  exact ⟨r, ⟨hr, heq⟩, fun s hs => hmono.injOn hs.1 hr (hs.2.trans heq.symm)⟩

/-- The operational converse at its unique scalar root, including strict dominance over
its linear SDPI counterpart away from two distortions equal to one half. -/
theorem mgl_fano_converse_unique_root {p R₁ R₂ D₁ D₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD₁ : D₁ ∈ Icc 0 (1 / 2)) (hD₂ : D₂ ∈ Icc 0 (1 / 2))
    (hach : IsBergerTungAchievable (dsbsDist p hp0.le (by linarith))
      binHamming binHamming R₁ R₂ D₁ D₂) :
    ∃! r, r ∈ Icc (0 : ℝ) 1 ∧
      r + mglGain p r = 1 - (binaryEntropy D₁ + binaryEntropy D₂) / 2 ∧
      2 * r ≤ R₁ + R₂ ∧
      (min D₁ D₂ < 1 / 2 →
        (2 / (1 + rho p ^ 2)) * (1 - (binaryEntropy D₁ + binaryEntropy D₂) / 2) < 2 * r) := by
  obtain ⟨r, ⟨hr, heq⟩, hu⟩ := mgl_fano_root_existsUnique hp0.le hp1.le hD₁ hD₂
  refine ⟨r, ⟨hr, heq, ?_⟩, fun s hs => hu s ⟨hs.1, hs.2.1⟩⟩
  exact mgl_fano_converse hp0 hp1 hD₁.1 hD₁.2 hD₂.1 hD₂.2 hr.1 hr.2 heq hach

/-- The minimum of the low-rate coefficient ratio occurs at `√2 - 1`. -/
theorem worst_converse_ratio_minimized_at_rho_star {ρ : ℝ} (hρ : ρ ∈ Icc 0 1) :
    kappa rhoStar / kappaOut rhoStar ≤ kappa ρ / kappaOut ρ := by
  have ht0 : 0 ≤ rhoStar := by
    unfold rhoStar
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    rw [Real.sqrt_one] at h
    linarith
  have ht1 : rhoStar ≤ 1 := by
    unfold rhoStar
    have h : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have ht2 : (1 + rhoStar) ^ 2 / 4 = (1 / 2 : ℝ) := by rw [one_add_rhoStar_sq]; norm_num
  have hκt : kappa rhoStar = 1 / 2 := by unfold kappa; rw [ht2, max_self]
  have hden (r : ℝ) : 0 < kappaOut r := by unfold kappaOut; positivity
  rcases le_total ρ rhoStar with h | h
  · have hdenle : kappaOut ρ ≤ kappaOut rhoStar := by
      unfold kappaOut
      have hsq := pow_le_pow_left₀ hρ.1 h 2
      linarith
    calc
      _ = (1 / 2) / kappaOut rhoStar := by rw [hκt]
      _ ≤ (1 / 2) / kappaOut ρ := div_le_div_of_nonneg_left (by norm_num) (hden _) hdenle
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) (hden _).le
  · have hbranch (r : ℝ) : ((1 + r) ^ 2 / 4) / kappaOut r = 1 / 2 + r / (1 + r ^ 2) := by
      unfold kappaOut
      have hn : 1 + r ^ 2 ≠ 0 := by positivity
      field_simp [hn]
      ring
    have hprod : rhoStar * ρ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hρ.2 ht0).trans (by simpa using ht1)
    have hfrac : rhoStar / (1 + rhoStar ^ 2) ≤ ρ / (1 + ρ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hprod)]
    calc
      _ = ((1 + rhoStar) ^ 2 / 4) / kappaOut rhoStar := by rw [hκt, ht2]
      _ ≤ ((1 + ρ) ^ 2 / 4) / kappaOut ρ := by simp_rw [hbranch]; linarith
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (hden _).le

private theorem phiNats_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ phiNats x - x ^ 2 / 2 ∧ phiNats x - x ^ 2 / 2 ≤ 3 * x ^ 4 := by
  refine ⟨sub_nonneg.mpr (phiNats_ge_half_sq (by linarith) (by linarith)), ?_⟩
  have hu := phiNats_le_fourth_plus_sixth (show -1 / 2 ≤ x by linarith) hx1
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    have hh := pow_le_pow_left₀ hx0 hx1 2
    norm_num at hh
    exact hh
  have hx6 : x ^ 6 ≤ x ^ 4 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hx2 (show 0 ≤ x ^ 4 by positivity)]
  nlinarith [show 0 ≤ x ^ 4 by positivity]

/-- The gain at rate `r` differs from its linear SDPI approximation by at most a quadratic
remainder near zero. Rates are in bits. -/
theorem mgl_gain_quadratic_error {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hr : r ∈ Icc 0 1) (hsmall : Real.log 2 * r ≤ 1 / 8) :
    0 ≤ rho p ^ 2 * r - mglGain p r ∧
      rho p ^ 2 * r - mglGain p r ≤ 12 * Real.log 2 * r ^ 2 := by
  have hρ : rho p ∈ Icc 0 1 := by unfold rho; exact ⟨by linarith, by linarith⟩
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  let α := invBinaryEntropy (1 - r)
  have hα : 0 ≤ α ∧ α ≤ 1 / 2 := invBinaryEntropy_mem_Icc (by linarith [hr.2]) (by linarith [hr.1])
  have hhα : binaryEntropy α = 1 - r := binaryEntropy_invBinaryEntropy (by linarith [hr.2]) (by linarith [hr.1])
  let x := 1 - 2 * α
  have hx0 : 0 ≤ x := by dsimp [x]; linarith [hα.2]
  have hx1 : x ≤ 1 := by dsimp [x]; linarith [hα.1]
  have hphi_x : phiBits x = r := by
    unfold phiBits; rw [show (1 + x) / 2 = 1 - α by dsimp only [x]; ring, ← binaryEntropy_symm, hhα]; ring
  have hphi_rx : phiBits (rho p * x) = mglGain p r := by
    unfold phiBits mglGain
    rw [show (1 + rho p * x) / 2 = 1 - binaryConv p α by dsimp [x]; unfold rho binaryConv; ring,
      ← binaryEntropy_symm]
  have hx_sq := phiNats_ge_half_sq (by linarith) hx1
  rw [phiNats, hphi_x] at hx_sq
  have hx_small : x ≤ 1 / 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hupper := (phiNats_quartic hx0 hx_small).2
  have hlower := phiNats_ge_half_sq (x := rho p * x)
    (by linarith [mul_nonneg hρ.1 hx0]) (by linarith [mul_le_mul_of_nonneg_right hρ.2 hx0, hx1])
  have hρ₂ : rho p ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hρ.1 hρ.2 2
  have hdiff : Real.log 2 * (rho p ^ 2 * r - mglGain p r) ≤ 3 * x ^ 4 := by
    calc
      _ = rho p ^ 2 * phiNats x - phiNats (rho p * x) := by unfold phiNats; rw [hphi_x, hphi_rx]; ring
      _ ≤ rho p ^ 2 * (phiNats x - x ^ 2 / 2) := by
        rw [mul_pow] at hlower
        nlinarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left hupper (sq_nonneg _)).trans
        (mul_le_of_le_one_left (by positivity) hρ₂)
  have hx_fourth : x ^ 4 ≤ (2 * Real.log 2 * r) ^ 2 := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg x) (show x ^ 2 ≤ 2 * Real.log 2 * r by linarith) 2
  refine ⟨sub_nonneg.mpr (mglGain_le_sq_rho_mul hp0 hp1 hr.1 hr.2), ?_⟩
  apply le_of_mul_le_mul_left _ hlog
  nlinarith [hdiff, hx_fourth]

/-- Quartic error bounds for both analytic converses in Theorem 7(2). -/
theorem mgl_and_linear_fano_quartic {p ε r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hε : ε ∈ Icc 0 (1 / 8)) (hr : r ∈ Icc 0 1)
    (hroot : r + mglGain p r = 1 - binaryEntropy (1 / 2 - ε)) :
    let L := Real.log 2
    let A := 1 + rho p ^ 2
    let leading := (4 / (A * L)) * ε ^ 2
    let linear := (2 / A) * (1 - binaryEntropy (1 / 2 - ε))
    0 ≤ linear - leading ∧ linear - leading ≤ (96 / L) * ε ^ 4 ∧
    0 ≤ 2 * r - leading ∧ 2 * r - leading ≤ (1296 / L) * ε ^ 4 := by
  intro L A leading linear
  have hL : 0 < L := Real.log_pos one_lt_two
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg (rho p)]
  have hAp : 0 < A := by linarith
  let c := 1 - binaryEntropy (1 / 2 - ε)
  have hc : phiBits (2 * ε) = c := by
    unfold phiBits c
    rw [show (1 + 2 * ε) / 2 = 1 - (1 / 2 - ε) by ring, ← binaryEntropy_symm]
  have hpquart := phiNats_quartic (x := 2 * ε) (by linarith [hε.1]) (by linarith [hε.2])
  rw [phiNats, hc] at hpquart
  have hcl : 2 * ε ^ 2 ≤ L * c := by dsimp [L]; nlinarith [hpquart.1]
  have hcu : L * c - 2 * ε ^ 2 ≤ 48 * ε ^ 4 := by dsimp [L]; nlinarith [hpquart.2]
  have hG : 0 ≤ mglGain p r := by
    rw [← mglGain_zero hp0 hp1]
    exact mglGain_mono hp0 hp1 (by norm_num) hr hr.1
  have hrc : r ≤ c := by dsimp only [c] at *; linarith
  have hεsq : ε ^ 2 ≤ 1 / 64 := by
    have hh := pow_le_pow_left₀ hε.1 hε.2 2
    norm_num at hh
    exact hh
  have hεfourth : ε ^ 4 ≤ ε ^ 2 * (1 / 64) := by nlinarith [mul_le_mul_of_nonneg_left hεsq (sq_nonneg ε)]
  have hcr : L * r ≤ 5 * ε ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hrc hL.le]
  have hGquad := mgl_gain_quadratic_error hp0 hp1 hr (by change L * r ≤ _; linarith)
  have hcr_sq : (L * r) ^ 2 ≤ 25 * ε ^ 4 := by
    nlinarith [pow_le_pow_left₀ (mul_nonneg hL.le hr.1) hcr 2]
  have hlin : A * L * (linear - leading) = 2 * (L * c - 2 * ε ^ 2) := by
    dsimp [linear, leading, c]; field_simp [hAp.ne', hL.ne']; ring
  have hquad : A * L * (2 * r - leading) =
      2 * (L * (rho p ^ 2 * r - mglGain p r) + (L * c - 2 * ε ^ 2)) := by
    have hc' : r + mglGain p r = c := hroot
    rw [← hc']
    dsimp [leading]
    field_simp [hAp.ne', hL.ne']; dsimp [A]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply nonneg_of_mul_nonneg_right _ (mul_pos hAp hL)
    rw [hlin]
    linarith
  · apply le_of_mul_le_mul_left _ (mul_pos hAp hL)
    rw [hlin]
    have heq : A * L * (96 / L * ε ^ 4) = 96 * A * ε ^ 4 := by field_simp [hL.ne']
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ ε ^ 4 by positivity)]
  · apply nonneg_of_mul_nonneg_right _ (mul_pos hAp hL)
    rw [hquad]
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hL.le hGquad.1) (sub_nonneg.mpr hcl))
  · apply le_of_mul_le_mul_left _ (mul_pos hAp hL)
    rw [hquad]
    have heq : A * L * (1296 / L * ε ^ 4) = 1296 * A * ε ^ 4 := by field_simp [hL.ne']
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left hGquad.2 hL.le
    change L * (rho p ^ 2 * r - mglGain p r) ≤ L * (12 * L * r ^ 2) at hh
    nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ ε ^ 4 by positivity)]

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
