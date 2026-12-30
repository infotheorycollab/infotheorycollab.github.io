import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelDepthAsymptotics
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelNecessaryMass
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelSufficientMass

/-! Sample the two MDS prefix transitions at rounded logarithmic depths. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem mdsVariance_nonneg (l : ℕ) : 0 ≤ mdsDigitVariance l := by
  unfold mdsDigitVariance
  positivity

private theorem mdsReflectedVariance_nonneg (l : ℕ) : 0 ≤ mdsReflectedDigitVariance l := by
  unfold mdsReflectedDigitVariance
  positivity

private theorem kernel_rpow_scaled_logb {l : ℕ} (hl : 2 ≤ l) {x : ℝ} (hx : 0 < x) (a : ℝ) :
    (l : ℝ) ^ (a * Real.logb (l : ℝ) x) = x ^ a := by
  have hL₁ : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hL₀ := zero_lt_one.trans hL₁
  rw [mul_comm a, Real.rpow_mul hL₀.le, Real.rpow_logb hL₀ hL₁.ne' hx]

private theorem mdsPureFraction_reindex {l j t m : ℕ} (h : j + t = m) (hm : j ≤ m) (z f : ℝ) :
    kernelPureFraction (mdsThresholdSet (l := l) (m := j + t) z f) (Nat.le_add_right j t) =
      kernelPureFraction (mdsThresholdSet (l := l) (m := m) z f) hm := by subst m; rfl

private theorem mdsPureComplement_reindex {l j t m : ℕ} (h : j + t = m) (hm : j ≤ m) (z f : ℝ) :
    kernelPureFraction (fun w : KernelWord l (j + t) => ¬mdsThresholdSet z f w) (Nat.le_add_right j t) =
      kernelPureFraction (fun w : KernelWord l m => ¬mdsThresholdSet z f w) hm := by subst m; rfl

private theorem kernelPureFraction_cast_prefix {l j k m : ℕ} (p : KernelWord l m → Prop)
    (he : j = k) (hj : j ≤ m) (hk : k ≤ m) : kernelPureFraction p hj = kernelPureFraction p hk := by
  subst k
  rfl

/-- A sufficient cut uses (1+eta) times the logarithmic depth
    associated with the requested endpoint. -/
theorem mdsKernel_sufficient_cutoffs {l : ℕ} (hl : 2 ≤ l) (z : MdsInterior) {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ M : ℝ, ∀ {m : ℕ} {f : ℝ}, 2 ≤ m → 1 ≤ f → M ≤ Real.logb (l : ℝ) (m : ℝ) →
      let A := Real.logb (l : ℝ) (m : ℝ)
      let B := Real.logb (l : ℝ) ((m : ℝ) + f)
      let E := mdsKernelExponent l
      let s₀ := ⌈(1 + η) / E * A⌉₊
      let s₁ := ⌈(1 + η) / E * B⌉₊
      let p := mdsThresholdSet (l := l) (m := m) z.val f
      (∀ hs₀ : s₀ ≤ m, z.val - 4 * η ≤ kernelPureFraction (fun w => ¬p w) hs₀) ∧
      (∀ hs₁ : s₁ ≤ m, 1 - z.val - 4 * η ≤ kernelPureFraction p hs₁) := by
  obtain ⟨s, hWarmup⟩ := mdsKernel_sufficient_pure_masses hl z hη
  let E := mdsKernelExponent l
  let v := mdsDigitVariance l
  have hE : 0 < E := mdsKernelExponent_pos hl
  have hv : 0 ≤ v := mdsVariance_nonneg l
  refine ⟨max 1 (max (4 * (s : ℝ) * E / η) (16 * v / (η ^ 3 * E))), ?_⟩
  intro m f hm hf hLarge
  dsimp only
  let A := Real.logb (l : ℝ) (m : ℝ)
  let B := Real.logb (l : ℝ) ((m : ℝ) + f)
  have hL₁ : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hL₀ := zero_lt_one.trans hL₁
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith only [hm₂]
  have hAB : A ≤ B := Real.logb_le_logb_of_le hL₁ hm₀ (by linarith only [hf])
  have hSample {X : ℝ} (hX : A ≤ X) {j : ℕ} (hj : j = ⌈(1 + η) / E * X⌉₊) :
      let n := j - s
      let t := m - j
      let d := η * (n : ℝ) * E / 4
      ∃ hs : s + n = j,
        0 < d ∧ (n : ℝ) * v / d ^ 2 ≤ η ∧ (l : ℝ) ^ X ≤ (l : ℝ) ^ ((n : ℝ) * E - d) := by
    dsimp only
    have hX₀ : 0 < X := zero_lt_one.trans_le ((le_max_left _ _).trans (hLarge.trans hX))
    have hW := (div_le_iff₀ hη).mp ((le_max_left _ _).trans ((le_max_right _ _).trans (hLarge.trans hX)))
    have hWarm : (s : ℝ) * E ≤ η * X / 4 := by linarith only [hW, mul_comm X η]
    have hCeil : (1 + η) / E * X ≤ (j : ℝ) := by rw [hj]; exact Nat.le_ceil _
    have hJ : (1 + η) * X ≤ (j : ℝ) * E := by
      have h := mul_le_mul_of_nonneg_right hCeil hE.le
      convert h using 1
      field_simp [hE.ne']
    have hSJ : s ≤ j := by
      apply (Nat.cast_le (α := ℝ)).mp
      apply (mul_le_mul_iff_left₀ hE).mp
      nlinarith only [hWarm, hJ, hX₀, mul_nonneg hη.le hX₀.le]
    have he : s + (j - s) = j := Nat.add_sub_of_le hSJ
    have hN : X ≤ ((j - s : ℕ) : ℝ) * E := by
      rw [Nat.cast_sub hSJ, sub_mul]
      nlinarith only [hWarm, hJ, mul_nonneg hη.le hX₀.le]
    have hLarge' := (div_le_iff₀ (show 0 < η ^ 3 * E by positivity)).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans (hLarge.trans hX)))
    have hV : 16 * v ≤ η ^ 3 * ((j - s : ℕ) : ℝ) * E ^ 2 := by
      nlinarith only [hLarge', mul_le_mul_of_nonneg_right hN (show 0 ≤ η ^ 3 * E by positivity)]
    have hDepth : ⌈(1 + η) / E * X⌉₊ ≤ s + (j - s) := by rw [he, hj]
    exact ⟨he, kernel_depth_sufficient_margin hl hE hX₀ hη hη₁ hWarm hDepth hV⟩
  constructor
  · intro hEarly
    let j := ⌈(1 + η) / E * A⌉₊
    let n := j - s
    let t := m - j
    obtain ⟨he, hd, hVar, hPower⟩ := hSample (le_refl A) (rfl : j = _)
    have ht : s + n + t = m := by rw [he]; exact Nat.add_sub_of_le hEarly
    have hPrime : (l : ℝ) ^ A = (m : ℝ) := Real.rpow_logb hL₀ hL₁.ne' hm₀
    have hTarget : (t : ℝ) + 1 < 2 * (l : ℝ) ^ ((n : ℝ) * E - η * (n : ℝ) * E / 4) := by
      rw [hPrime] at hPower
      have htm : (t : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m j
      linarith only [hPower, htm, hm₂]
    have h := (hWarmup (n := n) (t := t) hd hf hVar).2 hTarget
    let hsm : s + n ≤ m := he.le.trans hEarly
    exact h.trans_eq ((mdsPureComplement_reindex ht hsm z.val f).trans
      (kernelPureFraction_cast_prefix _ he hsm hEarly))
  · intro hLate
    let j := ⌈(1 + η) / E * B⌉₊
    let n := j - s
    let t := m - j
    obtain ⟨he, hd, hVar, hPower⟩ := hSample hAB (rfl : j = _)
    have ht : s + n + t = m := by rw [he]; exact Nat.add_sub_of_le hLate
    have hPrime : (l : ℝ) ^ B = (m : ℝ) + f := Real.rpow_logb hL₀ hL₁.ne' (by linarith only [hm₀, hf])
    have hTarget : (t : ℝ) + f < 2 * (l : ℝ) ^ ((n : ℝ) * E - η * (n : ℝ) * E / 4) := by
      rw [hPrime] at hPower
      have htm : (t : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m j
      linarith only [hPower, htm, hm₂, hf]
    have h := (hWarmup (n := n) (t := t) hd hf hVar).1 hTarget
    let hsm : s + n ≤ m := he.le.trans hLate
    exact h.trans_eq ((mdsPureFraction_reindex ht hsm z.val f).trans
      (kernelPureFraction_cast_prefix _ he hsm hLate))

private theorem scaled_sublinear_power_eventually_le (g : ℕ → ℝ) (hT : Tendsto g atTop atTop)
    {d c k : ℝ} (hd : 0 < d) (hc : 0 < c) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, g m ^ (1 - d) * k ≤ c * g m := by
  have hRatio : 0 < k / c := div_pos hk hc
  filter_upwards [hT.eventually_gt_atTop 0, hT.eventually_ge_atTop ((k / c) ^ (1 / d))] with m hm hLarge
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hRatio.le _) hLarge hd.le
  rw [← Real.rpow_mul hRatio.le, show 1 / d * d = 1 by field_simp [hd.ne'], Real.rpow_one] at h
  calc
    _ ≤ g m ^ (1 - d) * (g m ^ d * c) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp h) (Real.rpow_nonneg hm.le _)
    _ = (g m ^ (1 - d) * g m ^ d) * c := by ring
    _ = _ := by rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_one, mul_comm]

/-- At the two earlier rounded depths only a small variance fraction can
    already be pure. The admissible exponential range keeps the remaining
    length linear at the later necessary depth. -/
theorem mdsKernel_necessary_cutoffs {l : ℕ} (hl : 2 ≤ l) (z : MdsInterior) (f : ℕ → ℝ)
    {β β' η : ℝ} (hβ : 0 < β) (hβ' : β < β') (hβ'E : β' < mdsKernelExponent l)
    (hη : 0 < η) (hη₁ : η < 1)
    (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ (l : ℝ) ^ (β * (m : ℝ))) :
    ∀ᶠ m : ℕ in atTop,
      let A := Real.logb (l : ℝ) (m : ℝ)
      let B := Real.logb (l : ℝ) ((m : ℝ) + f m)
      let E := mdsKernelExponent l
      let e₀ := ⌊(1 - η) / E * A⌋₊
      let e₁ := ⌊(1 - η) / E * B⌋₊
      let p := mdsThresholdSet (l := l) (m := m) z.val (f m)
      (∀ he₀ : e₀ ≤ m, kernelPureFraction (fun w => ¬p w) he₀ ≤ η) ∧
      (∀ he₁ : e₁ ≤ m, kernelPureFraction p he₁ ≤ η) := by
  let L : ℝ := l
  let E := mdsKernelExponent l
  let v := mdsDigitVariance l
  let v' := mdsReflectedDigitVariance l
  let V := max v v'
  let γ := (1 - β) / 2
  let κ := 1 - β' / E
  let cG := min (κ * Real.log L / 2) (Real.log 2 / 2)
  let cB := γ * Real.log L
  have hL₂ : 2 ≤ L := by dsimp [L]; exact_mod_cast hl
  have hL₁ : 1 < L := by linarith only [hL₂]
  have hL₀ := zero_lt_one.trans hL₁
  have hLn := Real.log_pos hL₁
  have hLn₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE : 0 < E := mdsKernelExponent_pos hl
  have hβ₁ : β < 1 := hβ'.trans (hβ'E.trans_le (mdsKernelExponent_le_one hl))
  have hγ : 0 < γ := by dsimp [γ]; linarith only [hβ₁]
  have hκ : 0 < κ := sub_pos.mpr ((div_lt_iff₀ hE).mpr (by simpa using hβ'E))
  have hcG : 0 < cG := lt_min (by positivity) (by positivity)
  have hcB : 0 < cB := mul_pos hγ hLn
  have hzG : 0 < -Real.log z.val := neg_pos.mpr (Real.log_neg z.property.1 z.property.2)
  have hzB : 0 < -Real.log (1 - z.val) := neg_pos.mpr (Real.log_neg (sub_pos.mpr z.property.2) (sub_lt_self _ z.property.1))
  have hLog₂ : Real.log (Real.log 2) ≤ 0 :=
    Real.log_nonpos hLn₂.le (by linarith only [Real.log_two_lt_d9])
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_logb_atTop hL₁).comp hNat
  have hSlow := (Real.isLittleO_logb_id_atTop (b := L)).tendsto_div_nhds_zero.comp hNat
  have hTotal : Tendsto (fun m : ℕ => (m : ℝ) + f m) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [hf, hNat.eventually_ge_atTop r] with m hfm hr
    linarith only [hr, hfm.1]
  have hδ : 0 < η / 2 := by positivity
  filter_upwards [hf, kernelLogScale_eventually_bounds hL₂ f hβ hβ' hf,
    hLog.eventually_ge_atTop (4 * V / (E * η ^ 3)),
    (tendsto_order.1 hSlow).2 (γ * E) (by positivity),
    hNat.eventually_ge_atTop (2 * Real.log 2 / (κ * Real.log L)),
    scaled_sublinear_power_eventually_le _ hTotal hδ hcG hzG,
    scaled_sublinear_power_eventually_le _ hNat hδ hcB hzB, eventually_ge_atTop (2 : ℕ)] with
      m hfm hScale hLarge hEarly hAbsorb hPowG hPowB hm
  dsimp only
  let A := Real.logb L (m : ℝ)
  let B := Real.logb L ((m : ℝ) + f m)
  have hA : 0 < A := zero_lt_one.trans_le hScale.1
  have hAB : A ≤ B := hScale.2.1
  have hB : 0 < B := hA.trans_le hAB
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith only [hm₂]
  have hVariance {w X : ℝ} (hw : w ≤ V) (hX : A ≤ X) : 4 * w / E ≤ η ^ 3 * X := by
    apply (div_le_iff₀ hE).mpr
    have h₁ := (div_le_iff₀ (show 0 < E * η ^ 3 by positivity)).mp hLarge
    change 4 * V ≤ A * (E * η ^ 3) at h₁
    calc
      4 * w ≤ 4 * V := mul_le_mul_of_nonneg_left hw (by norm_num)
      _ ≤ A * (E * η ^ 3) := h₁
      _ ≤ X * (E * η ^ 3) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = _ := by ring
  have hCoeff : 0 ≤ (1 - η) / E := div_nonneg (sub_nonneg.mpr hη₁.le) hE.le
  have hLen {X : ℝ} (hX : 0 ≤ X) {j : ℕ} (hj : j = ⌊(1 - η) / E * X⌋₊) : (j : ℝ) * E ≤ X := by
    have hJ : (j : ℝ) ≤ (1 - η) / E * X := by rw [hj]; exact Nat.floor_le (mul_nonneg hCoeff hX)
    have h := mul_le_mul_of_nonneg_right hJ hE.le
    rw [show (1 - η) / E * X * E = (1 - η) * X by field_simp [hE.ne']] at h
    nlinarith only [h, mul_nonneg hη.le hX]
  constructor
  · intro he
    let j := ⌊(1 - η) / E * A⌋₊
    let t := m - j
    have hM : j + t = m := Nat.add_sub_of_le he
    have hMR : (j : ℝ) + t = m := by exact_mod_cast hM
    have hJ := hLen hA.le (rfl : j = _)
    have hEarl : A ≤ (γ * E) * (m : ℝ) := ((div_lt_iff₀ hm₀).mp hEarly).le
    have hTime : (1 - γ) * (m : ℝ) ≤ t := by
      have hj : (j : ℝ) ≤ γ * (m : ℝ) := (mul_le_mul_iff_left₀ hE).mp (by
        have h := hJ.trans hEarl
        rwa [show γ * (m : ℝ) * E = γ * E * (m : ℝ) by ring])
      linarith only [hj, hMR]
    have hFlog := Real.log_le_log (zero_lt_one.trans_le hfm.1) hfm.2
    rw [Real.log_rpow hL₀] at hFlog
    obtain ⟨hd, hVar, hPow⟩ := kernel_depth_necessary_margin hl hE hA hη hη₁.le (mdsReflectedVariance_nonneg l)
      (le_refl j) (hVariance (le_max_right _ _) (le_refl A))
    have hBound : (L : ℝ) ^ ((j : ℝ) * E + η * A / 2) * (-Real.log (1 - z.val)) ≤
        (t : ℝ) * Real.log L - Real.log (f m) - Real.log (Real.log 2) := calc
      _ ≤ L ^ ((1 - η / 2) * A) * (-Real.log (1 - z.val)) := mul_le_mul_of_nonneg_right hPow hzB.le
      _ = (m : ℝ) ^ (1 - η / 2) * (-Real.log (1 - z.val)) := by rw [kernel_rpow_scaled_logb hl hm₀]
      _ ≤ cB * (m : ℝ) := hPowB
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hTime hLn.le
        dsimp [cB, γ] at h ⊢
        nlinarith only [h, hFlog, hLog₂]
    have h := (mdsKernel_pureBad_mass_le hl z.property (zero_lt_one.trans_le hfm.1) hd hBound).trans hVar
    rwa [mdsPureComplement_reindex hM he z.val (f m)] at h
  · intro he
    let j := ⌊(1 - η) / E * B⌋₊
    let t := m - j
    have hM : j + t = m := Nat.add_sub_of_le he
    have hMR : (j : ℝ) + t = m := by exact_mod_cast hM
    have hJ := hLen hB.le (rfl : j = _)
    have hTime : κ * (m : ℝ) ≤ t := by
      have hj : (j : ℝ) ≤ (β' / E) * (m : ℝ) := by
        apply (mul_le_mul_iff_left₀ hE).mp
        have heq : β' / E * (m : ℝ) * E = β' * (m : ℝ) := by field_simp [hE.ne']
        rw [heq]
        exact hJ.trans hScale.2.2
      dsimp [κ]
      linarith only [hj, hMR]
    obtain ⟨hd, hVar, hPow⟩ := kernel_depth_necessary_margin hl hE hB hη hη₁.le (mdsVariance_nonneg l)
      (le_refl j) (hVariance (le_max_left _ _) hAB)
    have hBound : L ^ ((j : ℝ) * E + η * B / 2) * (-Real.log z.val) ≤
        (t : ℝ) * Real.log L + f m * Real.log 2 - Real.log 2 := calc
      _ ≤ L ^ ((1 - η / 2) * B) * (-Real.log z.val) := mul_le_mul_of_nonneg_right hPow hzG.le
      _ = ((m : ℝ) + f m) ^ (1 - η / 2) * (-Real.log z.val) := by
        rw [kernel_rpow_scaled_logb hl (show 0 < (m : ℝ) + f m by linarith only [hm₀, hfm.1])]
      _ ≤ cG * ((m : ℝ) + f m) := hPowG
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right (min_le_left (κ * Real.log L / 2) (Real.log 2 / 2)) hm₀.le
        have h₂ := mul_le_mul_of_nonneg_right (min_le_right (κ * Real.log L / 2) (Real.log 2 / 2)) (zero_le_one.trans hfm.1)
        have h₃ := mul_le_mul_of_nonneg_right hTime hLn.le
        have h₄ := (div_le_iff₀ (show 0 < κ * Real.log L by positivity)).mp hAbsorb
        nlinarith only [h₁, h₂, h₃, h₄, mul_nonneg (zero_le_one.trans hfm.1) hLn₂.le]
    have h := (mdsKernel_pureGood_mass_le hl z.property hfm.1 hd hBound).trans hVar
    rwa [mdsPureFraction_reindex hM he z.val (f m)] at h

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
