import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianConeShellBounds
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianSphereMeasure
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianShellCounting

/-! Uniform control of single-cap and lens probabilities on a cone shell. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

private theorem abs_sq_sub_sq_le {a b B ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haB : a ≤ B) (hbB : b ≤ B) (h : |a - b| ≤ ε) :
    |a ^ 2 - b ^ 2| ≤ 2 * B * ε := by
  have hB : 0 ≤ B := ha.trans haB
  have hε : 0 ≤ ε := (abs_nonneg _).trans h
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
    abs_of_nonneg (add_nonneg ha hb)]
  calc
    _ ≤ ε * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ ε * (2 * B) := mul_le_mul_of_nonneg_left (by linarith only [haB, hbB]) hε
    _ = _ := by ring

/-- If the shell coordinate, axial component and transverse radius each
move by at most `ε`, the squared cap threshold moves by at most a fixed
multiple of `ε` on any compact shell range. -/
theorem gaussian_shell_sq_cap_threshold_stable {δ b β ε x x' y y' r r' : ℝ}
    (hδ : 0 < δ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2 - δ)
    (hx₀' : 0 ≤ x') (hx₁' : x' ≤ 2 - δ)
    (hy₀ : 0 ≤ y) (hy₁ : y ≤ b) (hy₀' : 0 ≤ y') (hy₁' : y' ≤ b)
    (hr₀ : 1 ≤ r) (hr₁ : r ≤ β) (hr₀' : 1 ≤ r') (hr₁' : r' ≤ β)
    (hx : |x - x'| ≤ ε) (hy : |y - y'| ≤ ε) (hr : |r - r'| ≤ ε) :
    |x * y ^ 2 / ((2 - x) * r ^ 2) - x' * y' ^ 2 / ((2 - x') * r' ^ 2)| ≤
      ((b ^ 2 + 4 * b) / δ + (2 * b ^ 2) * (β ^ 2 + 4 * β) / δ ^ 2) * ε := by
  let N := x * y ^ 2
  let N' := x' * y' ^ 2
  let D := (2 - x) * r ^ 2
  let D' := (2 - x') * r' ^ 2
  have hb : 0 ≤ b := hy₀.trans hy₁
  have hβ : 0 ≤ β := (zero_le_one.trans hr₀).trans hr₁
  have hε : 0 ≤ ε := (abs_nonneg _).trans hx
  have hx₂ : x ≤ 2 := by linarith only [hδ, hx₁]
  have hx₂' : x' ≤ 2 := by linarith only [hδ, hx₁']
  have hyB : y ^ 2 ≤ b ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hy₁) (add_nonneg hb hy₀)]
  have hyB' : y' ^ 2 ≤ b ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hy₁') (add_nonneg hb hy₀')]
  have hrB : r ^ 2 ≤ β ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr₁) (add_nonneg hβ (zero_le_one.trans hr₀))]
  have hN' : |N'| ≤ 2 * b ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg hx₀' (sq_nonneg _))]
    exact mul_le_mul hx₂' hyB' (sq_nonneg _) (by norm_num)
  have hD : δ ≤ D :=
    (le_mul_of_one_le_right hδ.le (by nlinarith only [hr₀, sq_nonneg (r - 1)])).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hx₁]) (sq_nonneg _))
  have hD' : δ ≤ D' :=
    (le_mul_of_one_le_right hδ.le (by nlinarith only [hr₀', sq_nonneg (r' - 1)])).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hx₁']) (sq_nonneg _))
  have hNdiff : |N - N'| ≤ (b ^ 2 + 4 * b) * ε := by
    calc
      _ = |(x - x') * y ^ 2 + x' * (y ^ 2 - y' ^ 2)| := by congr 1; unfold N N'; ring
      _ ≤ |(x - x') * y ^ 2| + |x' * (y ^ 2 - y' ^ 2)| :=
        abs_add_le _ _
      _ = |x - x'| * y ^ 2 + x' * |y ^ 2 - y' ^ 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y), abs_of_nonneg hx₀']
      _ ≤ ε * b ^ 2 + 2 * (2 * b * ε) :=
        add_le_add (mul_le_mul hx hyB (sq_nonneg _) hε)
          (mul_le_mul hx₂' (abs_sq_sub_sq_le hy₀ hy₀' hy₁ hy₁' hy) (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hDdiff : |D - D'| ≤ (β ^ 2 + 4 * β) * ε := by
    calc
      _ = |(x' - x) * r ^ 2 + (2 - x') * (r ^ 2 - r' ^ 2)| := by
        congr 1
        unfold D D'
        ring
      _ ≤ |(x' - x) * r ^ 2| + |(2 - x') * (r ^ 2 - r' ^ 2)| :=
        abs_add_le _ _
      _ = |x - x'| * r ^ 2 + (2 - x') * |r ^ 2 - r' ^ 2| := by
        rw [abs_mul, abs_mul, abs_sub_comm x' x, abs_of_nonneg (sq_nonneg r),
          abs_of_nonneg (sub_nonneg.mpr hx₂')]
      _ ≤ ε * β ^ 2 + 2 * (2 * β * ε) :=
        add_le_add (mul_le_mul hx hrB (sq_nonneg _) hε)
          (mul_le_mul (by linarith only [hx₀'])
            (abs_sq_sub_sq_le (zero_le_one.trans hr₀) (zero_le_one.trans hr₀') hr₁ hr₁' hr)
            (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hProd : δ ^ 2 ≤ D * D' := by
    rw [pow_two]
    exact mul_le_mul hD hD' hδ.le (hδ.le.trans hD)
  change |N / D - N' / D'| ≤ _
  calc
    _ ≤ |N - N'| / D + |N'| * |D - D'| / (D * D') :=
      shell_abs_div_sub_div_le (hδ.trans_le hD) (hδ.trans_le hD')
    _ ≤ (b ^ 2 + 4 * b) * ε / δ + (2 * b ^ 2) * ((β ^ 2 + 4 * β) * ε) / δ ^ 2 := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hNdiff (hδ.le.trans hD)).trans
          (div_le_div_of_nonneg_left (by positivity) hδ hD)
      · exact (div_le_div_of_nonneg_right
          (mul_le_mul hN' hDdiff (abs_nonneg _) (by positivity))
          (mul_nonneg (hδ.le.trans hD) (hδ.le.trans hD'))).trans
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ _) hProd)
    _ = _ := by ring

/-- Only an upper estimate for the observed squared midpoint cosine is
needed to control the perturbed lens cap. -/
theorem gaussian_shell_lens_base_stable {a b x y δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hb : δ ≤ b)
    (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) (hx : 0 ≤ x) (hy : 0 < y)
    (hx' : a - ε ≤ x) (hy' : y ≤ b + ε) :
    1 - x / y ≤ (1 - a / b) + 2 * ε / δ ^ 2 := by
  have hb₀ : 0 < b := hδ.trans_le hb
  have hbε : 0 < b + ε := add_pos_of_pos_of_nonneg hb₀ hε
  have hD : δ ^ 2 ≤ b * (b + ε) := by
    rw [pow_two]
    exact mul_le_mul hb (hb.trans (le_add_of_nonneg_right hε)) hδ.le hb₀.le
  have hN : a * ε + b * ε ≤ 2 * ε := by
    linarith only [mul_le_mul_of_nonneg_right ha₁ hε, mul_le_mul_of_nonneg_right hb₁ hε]
  have hDelta :
      1 - (a - ε) / (b + ε) = (1 - a / b) + (a * ε + b * ε) / (b * (b + ε)) := by
    field_simp [hb₀.ne', hbε.ne'] <;> ring
  calc
    _ ≤ 1 - x / (b + ε) :=
      sub_le_sub_left (div_le_div_of_nonneg_left hx hy hy') 1
    _ ≤ 1 - (a - ε) / (b + ε) :=
      sub_le_sub_left (div_le_div_of_nonneg_right hx' hbε.le) 1
    _ = _ + (a * ε + b * ε) / (b * (b + ε)) := hDelta
    _ ≤ _ := add_le_add le_rfl
      ((div_le_div_of_nonneg_right hN (mul_nonneg hb₀.le hbε.le)).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ _) hD))

/-- When the observed cap base is within `C/n` of the saddle cap base,
the lower cap bound retains the saddle power up to a fixed prefactor. -/
theorem gaussian_shell_cap_probability_stable {n : ℕ} (hn : 6 ≤ n)
    (μ : Measure (Fin n → ℝ)) {u : Fin n → ℝ}
    (hDensity : μ.map (fun w => innerProd w u) = sphereCoordinateDensity n)
    {t s c C : ℝ} (ht : 0 < t) (hc : 0 < c) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hObs : c ≤ 1 - t ^ 2) (hS : s ≤ 1 - t ^ 2 + C / (n : ℝ)) :
    Real.exp (-3 - C / c) / (2 * (n : ℝ)) * s ^ (((n : ℝ) - 1) / 2) ≤
      μ.real {w | t ≤ innerProd w u} := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hBase := hc.trans_le hObs
  have hT₁ : t < 1 := by nlinarith only [ht, hBase]
  let q := ((n : ℝ) - 1) / 2
  have hq₀ : 0 ≤ q := by dsimp [q]; linarith
  have hq₁ : q ≤ (n : ℝ) := by dsimp [q]; linarith
  have hCompare : s ^ q ≤ Real.exp (C / c) * (1 - t ^ 2) ^ q := by
    have hPower := shell_power_le_of_additive_error hs hBase hC hn' hq₀ hq₁ hS
    exact hPower.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hC hc hObs))
      (Real.rpow_nonneg hBase.le _))
  have hMass := (lemma1_spherical_cap_probability hn μ hDensity ht hT₁).1
  calc
    _ ≤ Real.exp (-3 - C / c) / (2 * (n : ℝ)) *
        (Real.exp (C / c) * (1 - t ^ 2) ^ q) :=
      mul_le_mul_of_nonneg_left hCompare (by positivity)
    _ = Real.exp (-3) / (2 * (n : ℝ)) * (1 - t ^ 2) ^ q := by
      have hExp : Real.exp (-3 - C / c) * Real.exp (C / c) = Real.exp (-3) := by
        rw [← Real.exp_add, sub_add_cancel]
      calc
        _ = (Real.exp (-3 - C / c) * Real.exp (C / c)) / (2 * (n : ℝ)) *
            (1 - t ^ 2) ^ q := by ring
        _ = _ := by rw [hExp]
    _ ≤ _ := hMass

/-- Bound the lens by the positive part of a cap base computed from any
admissible upper midpoint bound. The hypothesis uses only the pairwise
inner product of the transverse directions. -/
theorem gaussian_shell_lens_squared_midpoint_le {n : ℕ} (hn : 6 ≤ n)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hUnit : ∀ᵐ w ∂μ, OnUnitSphere w)
    (hDensity : ∀ e : Fin n → ℝ, OnUnitSphere e →
      μ.map (fun w => innerProd w e) = sphereCoordinateDensity n)
    {u v : Fin n → ℝ} (hu : OnUnitSphere u) (hv : OnUnitSphere v)
    {t b : ℝ} (ht : 0 < t) (hb₀ : 0 < b) (hb₁ : b < 1)
    (hMid : 1 + innerProd u v ≤ 2 * b) :
    μ.real {w | t ≤ innerProd w u ∧ t ≤ innerProd w v} ≤
      (1 / t) * max 0 (1 - t ^ 2 / b) ^ (((n : ℝ) - 1) / 2) := by
  let c := Real.sqrt b
  let ψ := 2 * Real.arccos c
  have hc : 0 < c := Real.sqrt_pos.mpr hb₀
  have hc₁ : c < 1 := (Real.sqrt_lt hb₀.le (by norm_num : (0 : ℝ) ≤ 1)).mpr (by simpa using hb₁)
  have hC : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith only [hc]) hc₁.le
  have hψ : 0 < ψ := mul_pos (by norm_num) (Real.arccos_pos.mpr hc₁)
  have hψπ : ψ ≤ Real.pi := by
    have := Real.arccos_le_pi_div_two.mpr hc.le
    unfold ψ
    linarith
  have hHalf : Real.cos (ψ / 2) = c := by
    rw [show ψ / 2 = Real.arccos c by unfold ψ; ring, hC]
  have hSq : c ^ 2 = b := Real.sq_sqrt hb₀.le
  have hIp : innerProd u v ≤ Real.cos ψ := by
    unfold ψ
    rw [Real.cos_two_mul, hC, hSq]
    linarith only [hMid]
  by_cases htC : t ≤ c
  · have hBound := lemma1_two_cap_lens_probability hn μ hUnit hDensity hu hv hψ hψπ hIp
      ht (by simpa only [hHalf] using htC)
    rw [hHalf, hSq] at hBound
    have hBase : 0 ≤ 1 - t ^ 2 / b := by
      rw [sub_nonneg, div_le_one hb₀, ← hSq]
      exact pow_le_pow_left₀ ht.le htC _
    rw [max_eq_right hBase]
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hc₁.le ht.le) (Real.rpow_nonneg hBase _))
  · have hEmpty := lemma1_two_cap_lens_empty hu hv hψ hψπ hIp ht
      (by simpa only [hHalf] using lt_of_not_ge htC)
    have hNull : μ {w | t ≤ innerProd w u ∧ t ≤ innerProd w v} = 0 := by
      apply le_antisymm _ zero_le
      have hZero : μ (∅ : Set (Fin n → ℝ)) = 0 := measure_empty
      rw [← hZero]
      apply measure_mono_ae
      filter_upwards [hUnit] with w hw hw'
      have hIn : w ∈ {z | OnUnitSphere z ∧ t ≤ innerProd z u ∧ t ≤ innerProd z v} := ⟨hw, hw'⟩
      rwa [hEmpty] at hIn
    rw [Measure.real, hNull, ENNReal.toReal_zero]
    exact mul_nonneg (one_div_nonneg.mpr ht.le) (Real.rpow_nonneg (le_max_left _ _) _)

/-- The shell truncation bounds the squared transverse radius by the
worst-shell quantity used in the curvature-aware penalty. -/
theorem gaussian_shell_sine_sq_le_sMax {P R F x : ℝ} (hP : 0 < P)
    (hx : 0 ≤ x) (hCut : x ≤ 4 * (F + R) / P) :
    x * (2 - x) ≤ sMax F R P := by
  unfold sMax
  split_ifs with h
  · let b := 4 * (F + R) / P
    have hb : b ≤ 1 := (div_le_one hP).mpr h
    have hGap : 0 ≤ (b - x) * (2 - b - x) :=
      mul_nonneg (sub_nonneg.mpr hCut) (by linarith only [hCut, hb])
    change x * (2 - x) ≤ b * (2 - b)
    nlinarith only [hGap]
  · nlinarith only [sq_nonneg (x - 1)]

/-- The ideal lens factor and the positive regularizer are both dominated
by the worst-shell overlap multiplier times the saddle cap base. -/
theorem gaussian_shell_ideal_lens_base_le {P R F s τ : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hF₀ : 0 ≤ F) (hF₁ : F ≤ P / 4) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hsMax : s ≤ sMax F R P) (hτ : 0 < τ)
    (hDen : 0 < 2 * s - 4 * F / P) :
    let d := 4 * F / P
    let base := 1 / (1 + P / 4 * s)
    let γ := 1 - (P / 4 * s * base) / ((2 * s - d) / (2 * s))
    let lam := max (1 - muP F R P) ((1 + P / 4) * τ)
    max γ τ ≤ lam * base := by
  intro d base γ lam
  have hd : 0 ≤ d := by positivity
  have hDen' : 0 < 2 * sMax F R P - d := cone_denom_pos hP hR hF₀ hF₁
  have hBase : 0 < base := by unfold base; positivity
  have hRatio : muP F R P ≤ F * s / (2 * s - d) := by
    unfold muP
    change F * sMax F R P / (2 * sMax F R P - d) ≤ F * s / (2 * s - d)
    rw [div_le_div_iff₀ hDen' hDen]
    have h := mul_nonneg (mul_nonneg hF₀ hd) (sub_nonneg.mpr hsMax)
    nlinarith only [h]
  have hF : P / 4 * d = F := by unfold d; field_simp [hP.ne'] <;> ring
  have hIdentity : γ / base = 1 - F * s / (2 * s - d) := by
    have h := gamma0_exact_identity hP hs (show 2 * s - d ≠ 0 from hDen.ne')
    change γ / base = 1 - (P / 4 * d) * s / (2 * s - d) at h
    rwa [hF] at h
  refine max_le ?_ ?_
  · apply (div_le_iff₀ hBase).mp
    rw [hIdentity]
    exact (sub_le_sub_left hRatio 1).trans (le_max_left _ _)
  · have hLevel : (1 + P / 4 * s) * τ ≤ lam := by
      have hBound : 1 + P / 4 * s ≤ 1 + P / 4 := by
        linarith only [mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ P / 4 by positivity)]
      exact (mul_le_mul_of_nonneg_right hBound hτ.le).trans (le_max_right _ _)
    apply (div_le_iff₀ hBase).mp
    change τ / (1 / (1 + P / 4 * s)) ≤ lam
    rw [div_div_eq_mul_div, div_one, mul_comm]
    exact hLevel


/-- A regularized upper bound retains the ideal saddle cap power in the
lens estimate, with a constant independent of the blocklength. -/
theorem gaussian_shell_lens_probability_stable {n : ℕ} (hn : 6 ≤ n)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hUnit : ∀ᵐ w ∂μ, OnUnitSphere w)
    (hDensity : ∀ e : Fin n → ℝ, OnUnitSphere e →
      μ.map (fun w => innerProd w e) = sphereCoordinateDensity n)
    {u v : Fin n → ℝ} (hu : OnUnitSphere u) (hv : OnUnitSphere v)
    {t b c γ base lam τ C : ℝ} (hc : 0 < c) (hct : c ≤ t)
    (hb₀ : 0 < b) (hb₁ : b < 1) (hMid : 1 + innerProd u v ≤ 2 * b)
    (hτ : 0 < τ) (hC : 0 ≤ C)
    (hBase : max γ τ ≤ lam * base) (hApprox : 1 - t ^ 2 / b ≤ γ + C / (n : ℝ)) :
    μ.real {w | t ≤ innerProd w u ∧ t ≤ innerProd w v} ≤
      Real.exp (C / τ) / c * (lam * base) ^ (((n : ℝ) - 1) / 2) := by
  let T := ((n : ℝ) - 1) / 2
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hT₀ : 0 ≤ T := by unfold T; linarith
  have hT₁ : T ≤ (n : ℝ) := by unfold T; linarith
  have ht : 0 < t := hc.trans_le hct
  have hReg : τ ≤ lam * base := (le_max_right _ _).trans hBase
  have hPos := hτ.trans_le hReg
  have hClamped : max 0 (1 - t ^ 2 / b) ≤ lam * base + C / (n : ℝ) :=
    max_le (add_nonneg hPos.le (div_nonneg hC hn'.le))
      (hApprox.trans (add_le_add ((le_max_left _ _).trans hBase) le_rfl))
  have hPow : max 0 (1 - t ^ 2 / b) ^ T ≤ Real.exp (C / τ) * (lam * base) ^ T :=
    (shell_power_le_of_additive_error (le_max_left _ _) hPos hC hn' hT₀ hT₁ hClamped).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hC hτ hReg))
        (Real.rpow_nonneg hPos.le _))
  have hLens := gaussian_shell_lens_squared_midpoint_le hn μ hUnit hDensity hu hv ht hb₀ hb₁ hMid
  calc
    _ ≤ (1 / t) * max 0 (1 - t ^ 2 / b) ^ T := hLens
    _ ≤ (1 / c) * (Real.exp (C / τ) * (lam * base) ^ T) :=
      mul_le_mul (div_le_div_of_nonneg_left zero_le_one hc hct) hPow
        (Real.rpow_nonneg (le_max_left _ _) _) (one_div_nonneg.mpr hc.le)
    _ = _ := by ring


/-- Replacing the two shell coordinates by one anchor perturbs the
transverse midpoint estimate by at most a fixed multiple of the mesh. -/
theorem gaussian_shell_midpoint_upper {δ ε x y z d g : ℝ}
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (hx₀ : δ ≤ x) (hx₁ : x ≤ 2 - δ) (hy₀ : δ ≤ y) (hy₁ : y ≤ 2 - δ)
    (hz₀ : δ ≤ z) (hz₁ : z ≤ 2 - δ) (hx : |x - z| ≤ ε) (hy : |y - z| ≤ ε)
    (hg : g ≤ 1 - d) :
    let s := z * (2 - z)
    (1 + (g - (1 - x) * (1 - y)) /
      (Real.sqrt (x * (2 - x)) * Real.sqrt (y * (2 - y)))) / 2 ≤
      (2 * s - d) / (2 * s) + (1 / δ ^ 2 + 1 / δ ^ 5) * ε := by
  intro s
  let A := 1 - d - (1 - x) * (1 - y)
  let A₀ := 1 - d - (1 - z) ^ 2
  let r (t : ℝ) := Real.sqrt (t * (2 - t))
  let B := r x * r y
  have hRange {t : ℝ} (ht₀ : δ ≤ t) (ht₁ : t ≤ 2 - δ) :
      δ ^ 2 ≤ t * (2 - t) ∧ t * (2 - t) ≤ 1 ∧ |1 - t| ≤ 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_two]
      exact mul_le_mul ht₀ (by linarith only [ht₁]) hδ.le (hδ.le.trans ht₀)
    · nlinarith only [sq_nonneg (t - 1)]
    · rw [abs_le]
      constructor <;> linarith only [ht₀, ht₁, hδ]
  have hRoot {t : ℝ} (ht₀ : δ ≤ t) (ht₁ : t ≤ 2 - δ) : δ ≤ r t ∧ r t ≤ 1 := by
    have h := hRange ht₀ ht₁
    refine ⟨?_, ?_⟩
    · simpa only [r, Real.sqrt_sq_eq_abs, abs_of_pos hδ] using Real.sqrt_le_sqrt h.1
    · simpa only [r, Real.sqrt_one] using Real.sqrt_le_sqrt h.2.1
  have hX := hRoot hx₀ hx₁
  have hY := hRoot hy₀ hy₁
  have hZ := hRoot hz₀ hz₁
  have hS := hRange hz₀ hz₁
  have hB : δ ^ 2 ≤ B := by rw [pow_two]; exact mul_le_mul hX.1 hY.1 hδ.le (hδ.le.trans hX.1)
  have hs : 0 < s := (pow_pos hδ 2).trans_le hS.1
  have hb : 0 < B := (pow_pos hδ 2).trans_le hB
  have hDiff {t : ℝ} (ht₀ : δ ≤ t) (ht₁ : t ≤ 2 - δ) (ht : |t - z| ≤ ε) :
      |r t - r z| ≤ ε / δ := by
    have hTerm : |t * (2 - t) - z * (2 - z)| ≤ 2 * ε := by
      rw [show t * (2 - t) - z * (2 - z) = (t - z) * (2 - t - z) by ring, abs_mul]
      have hSize : |2 - t - z| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith only [ht₀, ht₁, hz₀, hz₁, hδ]
      simpa only [mul_comm ε 2] using mul_le_mul ht hSize (abs_nonneg _) hε
    have h := shell_sqrt_sub_le (pow_pos hδ 2) (hRange ht₀ ht₁).1 hS.1
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hδ] at h
    exact h.trans ((div_le_div_of_nonneg_right hTerm (by positivity)).trans_eq
      (by field_simp [hδ.ne'] <;> ring))
  have hNum : |A - A₀| ≤ 2 * ε := by
    unfold A A₀
    rw [show (1 - d - (1 - x) * (1 - y)) - (1 - d - (1 - z) ^ 2) =
      (x - z) * (1 - y) + (1 - z) * (y - z) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul hx (hRange hy₀ hy₁).2.2 (abs_nonneg (1 - y)) hε
    have h₂ := mul_le_mul hS.2.2 hy (abs_nonneg (y - z)) zero_le_one
    linarith only [h₁, h₂]
  have hA₀ : |A₀| ≤ 1 := by
    rw [abs_le]
    have hZsq : (1 - z) ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg (1 - z)) hS.2.2 2
    unfold A₀
    constructor <;> nlinarith only [hd₀, hd₁, sq_nonneg (1 - z), hZsq]
  have hDen : |B - s| ≤ 2 * ε / δ := by
    have hEq : r z ^ 2 = s := Real.sq_sqrt ((sq_nonneg δ).trans hS.1)
    rw [← hEq, show B - r z ^ 2 = (r x - r z) * r y + r z * (r y - r z) by unfold B; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hδ.le.trans hY.1), abs_of_nonneg (hδ.le.trans hZ.1)]
    have h₁ := mul_le_mul (hDiff hx₀ hx₁ hx) hY.2 (hδ.le.trans hY.1) (div_nonneg hε hδ.le)
    have h₂ := mul_le_mul hZ.2 (hDiff hy₀ hy₁ hy) (abs_nonneg (r y - r z)) zero_le_one
    rw [mul_one] at h₁
    rw [one_mul] at h₂
    calc
      _ ≤ ε / δ + ε / δ := add_le_add h₁ h₂
      _ = _ := by ring
  have hRatio : |A / B - A₀ / s| ≤ (2 / δ ^ 2 + 2 / δ ^ 5) * ε := by
    have hProd : δ ^ 4 ≤ B * s := by
      simpa only [← pow_add] using mul_le_mul hB hS.1 (sq_nonneg δ) hb.le
    calc
      _ ≤ |A - A₀| / B + |A₀| * |B - s| / (B * s) := shell_abs_div_sub_div_le hb hs
      _ ≤ (2 * ε) / δ ^ 2 + (1 * (2 * ε / δ)) / δ ^ 4 := by
        apply add_le_add
        · exact (div_le_div_of_nonneg_right hNum hb.le).trans
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ _) hB)
        · exact (div_le_div_of_nonneg_right
            (mul_le_mul hA₀ hDen (abs_nonneg _) zero_le_one) (mul_nonneg hb.le hs.le)).trans
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hδ _) hProd)
      _ = _ := by field_simp [hδ.ne'] <;> ring
  have hUp : (g - (1 - x) * (1 - y)) / B ≤ A / B :=
    div_le_div_of_nonneg_right (sub_le_sub_right hg _) hb.le
  have hIdeal : (1 + A₀ / s) / 2 = (2 * s - d) / (2 * s) := by
    rw [show A₀ = s - d by unfold A₀ s; ring]
    field_simp [hs.ne'] <;> ring
  change (1 + (g - (1 - x) * (1 - y)) / B) / 2 ≤ _
  rw [← hIdeal]
  have hR := (le_abs_self (A / B - A₀ / s)).trans hRatio
  rw [show (2 / δ ^ 2 + 2 / δ ^ 5) * ε = 2 * ((1 / δ ^ 2 + 1 / δ ^ 5) * ε) by ring] at hR
  linarith only [hUp, hR]


/-- Uniform lens comparison in the two midpoint regimes. For a small
ideal midpoint bound the perturbed cap lens has zero probability. -/
theorem gaussian_shell_lens_probability_of_ideal_midpoint {n : ℕ} (hn : 6 ≤ n)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hUnit : ∀ᵐ w ∂μ, OnUnitSphere w)
    (hDensity : ∀ e : Fin n → ℝ, OnUnitSphere e →
      μ.map (fun w => innerProd w e) = sphereCoordinateDensity n)
    {u v : Fin n → ℝ} (hu : OnUnitSphere u) (hv : OnUnitSphere v)
    {t a b base lam τ C δ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (hAlo : δ ≤ a) (hAhi : a ≤ 1)
    (hτ : 0 < τ) (hC : 0 ≤ C) (hCsmall : C / (n : ℝ) ≤ δ / 4)
    (hTlo : a - C / (n : ℝ) ≤ t ^ 2)
    (hMid : 1 + innerProd u v ≤ 2 * (b + C / (n : ℝ)))
    (hMidhi : b + C / (n : ℝ) < 1)
    (hIdeal : max (1 - a / b) τ ≤ lam * base) :
    μ.real {w | t ≤ innerProd w u ∧ t ≤ innerProd w v} ≤
      Real.exp ((2 * C / (δ / 4) ^ 2) / τ) / Real.sqrt (δ / 2) *
        (lam * base) ^ (((n : ℝ) - 1) / 2) := by
  have hnR : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hε : 0 ≤ C / (n : ℝ) := div_nonneg hC hn'.le
  have hδ₁ : δ ≤ 1 := hAlo.trans hAhi
  have htSq : δ / 2 < t ^ 2 := by linarith only [hTlo, hCsmall, hAlo, hδ]
  have hReg := (le_max_right (1 - a / b) τ).trans hIdeal
  have hConst : 0 < Real.sqrt (δ / 2) := Real.sqrt_pos.mpr (by positivity)
  have hMinT : Real.sqrt (δ / 2) ≤ t := (Real.sqrt_le_left ht.le).mpr htSq.le
  by_cases hb : b ≤ δ / 4
  · have hMid' : 1 + innerProd u v ≤ 2 * (δ / 2) := by linarith only [hMid, hb, hCsmall]
    have hBound := gaussian_shell_lens_squared_midpoint_le hn μ hUnit hDensity hu hv ht
      (show 0 < δ / 2 by positivity) (show δ / 2 < 1 by linarith only [hδ₁]) hMid'
    have hBase : 1 - t ^ 2 / (δ / 2) < 0 := by
      rw [sub_neg, lt_div_iff₀ (by positivity : 0 < δ / 2), one_mul]
      exact htSq
    rw [max_eq_left hBase.le, Real.zero_rpow (by linarith : ((n : ℝ) - 1) / 2 ≠ 0),
      mul_zero] at hBound
    exact hBound.trans (mul_nonneg (div_nonneg (Real.exp_pos _).le hConst.le)
      (Real.rpow_nonneg (hτ.le.trans hReg) _))
  · have hbLo : δ / 4 ≤ b := (lt_of_not_ge hb).le
    have hbHi : b ≤ 1 := (le_add_of_nonneg_right hε).trans hMidhi.le
    have hbPos : 0 < b + C / (n : ℝ) :=
      add_pos_of_pos_of_nonneg ((show 0 < δ / 4 by positivity).trans_le hbLo) hε
    have hPert := gaussian_shell_lens_base_stable (show 0 < δ / 4 by positivity)
      hε hbLo hAhi hbHi (sq_nonneg t) hbPos hTlo (le_refl _)
    have hNormalize : 2 * (C / (n : ℝ)) / (δ / 4) ^ 2 = (2 * C / (δ / 4) ^ 2) / (n : ℝ) := by
      field_simp [hn'.ne', hδ.ne'] <;> ring
    rw [hNormalize] at hPert
    exact gaussian_shell_lens_probability_stable hn μ hUnit hDensity hu hv hConst hMinT
      hbPos hMidhi hMid hτ (by positivity) hIdeal hPert

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
