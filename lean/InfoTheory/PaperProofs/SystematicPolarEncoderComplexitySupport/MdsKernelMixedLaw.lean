import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelOccupancyWindows
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelActualCode
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MdsKernelCutoffEstimates

/-! The MDS mixed-prefix sum has the exact two-weighted-window coefficient. -/

open Matrix Filter Asymptotics
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem kernel_log_two_compare {L x y : ℝ} (hL : 1 < L) (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ (Real.log L / Real.log 2) * Real.logb L y := by
  have hLn := Real.log_pos hL
  calc
    _ ≤ Real.logb 2 y := Real.logb_le_logb_of_le (by norm_num) hx hxy
    _ = _ := by unfold Real.logb; field_simp [hLn.ne']

/-- With the actual kernel observation model, the weighted depth sum has
    little-o error on the larger logarithmic scale. -/
theorem mdsKernel_mixedSum_law {F : Type*} [Field F] {l : ℕ} (hl : 2 ≤ l)
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (hMds : kernelMdsTailDistance G)
    (z : MdsInterior) (f : ℕ → ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 (mdsKernelExponent l))
    (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ (l : ℝ) ^ (β * (m : ℝ))) :
    (fun m : ℕ => (∑ j ∈ Finset.range m, kernelMixedDensity (kernelErasureInformation G z.val (f m)
      : KernelWord l m → Prop) j) - (z.val * Real.logb (l : ℝ) (m : ℝ) +
        (1 - z.val) * Real.logb (l : ℝ) ((m : ℝ) + f m)) / mdsKernelExponent l) =o[atTop]
      fun m : ℕ => Real.logb (l : ℝ) ((m : ℝ) + f m) := by
  let L : ℝ := l
  let E := mdsKernelExponent l
  let I := 1 - z.val
  let β' := (β + E) / 2
  have hL₂ : 2 ≤ L := by dsimp [L]; exact_mod_cast hl
  have hL₁ : 1 < L := by linarith only [hL₂]
  have hLogL := Real.log_pos hL₁
  have hLn₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE : 0 < E := mdsKernelExponent_pos hl
  have hβ' : β < β' := by dsimp [β']; linarith only [hβ.2]
  have hβ'E : β' < E := by dsimp [β']; linarith only [hβ.2]
  have hβ'₀ : 0 < β' := hβ.1.trans hβ'
  have hI : I ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr z.property.2.le, sub_le_self _ z.property.1.le⟩
  obtain ⟨C, hC, hTail⟩ := mdsKernel_logarithmic_tail hl G hG hMds
  let K := 1 + 2 / E + 2 * C * (Real.log L / Real.log 2)
  let R := 9 / E + 8 * K
  have hK : 0 < K := by dsimp [K]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let A (m : ℕ) := Real.logb L (m : ℝ)
  let B (m : ℕ) := Real.logb L ((m : ℝ) + f m)
  have hLog := (Real.tendsto_logb_atTop hL₁).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hScale := kernelLogScale_eventually_bounds hL₂ f hβ.1 hβ' hf
  have hLargeB : Tendsto B atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hLog.eventually_ge_atTop b, hScale] with m hm hS
    exact hm.trans hS.2.1
  apply IsLittleO.of_bound
  intro c hc
  let η := min (1 / 2) (min ((E - β') / (2 * β')) (c / (2 * R)))
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity : 0 < (E - β') / (2 * β')) (by positivity))
  have hηHalf : η ≤ 1 / 2 := min_le_left _ _
  have hη₁ : η < 1 := hηHalf.trans_lt (by norm_num)
  have hηβ' : η ≤ (E - β') / (2 * β') :=
    (min_le_right (1 / 2 : ℝ) _).trans (min_le_left _ _)
  have hηc : η ≤ c / (2 * R) :=
    (min_le_right (1 / 2 : ℝ) _).trans (min_le_right _ _)
  have hGrowth : (1 + η) / E * β' ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 2 * β' by positivity)).mp hηβ'
    apply (mul_le_mul_iff_left₀ hE).mp
    rw [show (1 + η) / E * β' * E = (1 + η) * β' by field_simp [hE.ne'], one_mul]
    nlinarith only [h, hβ'E]
  have hRη : R * η ≤ c / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * R by positivity)).mp hηc
    nlinarith only [h]
  obtain ⟨M, hSuff⟩ := mdsKernel_sufficient_cutoffs hl z hη hη₁.le
  filter_upwards [hf, hScale, hLog.eventually_ge_atTop M, hLargeB.eventually_ge_atTop (4 / c),
    eventually_ge_atTop (2 : ℕ), mdsKernel_necessary_cutoffs hl z f hβ.1 hβ' hβ'E hη hη₁ hf] with
      m hfm hS hM hBbig hm hNeed
  let p := mdsThresholdSet (l := l) (m := m) z.val (f m)
  let e₀ := ⌊(1 - η) / E * A m⌋₊
  let e₁ := ⌊(1 - η) / E * B m⌋₊
  let s₀ := ⌈(1 + η) / E * A m⌉₊
  let s₁ := ⌈(1 + η) / E * B m⌉₊
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith only [hm₂]
  have hA : 1 ≤ A m := hS.1
  have hAB : A m ≤ B m := hS.2.1
  have hB : 1 ≤ B m := hA.trans hAB
  have hA₀ := zero_le_one.trans hA
  have hB₀ := zero_le_one.trans hB
  have hCoeff₀ : 0 ≤ (1 - η) / E := div_nonneg (sub_nonneg.mpr hη₁.le) hE.le
  have hCoeff₁ : 0 ≤ (1 + η) / E := by positivity
  have he : e₀ ≤ e₁ := Nat.floor_mono (mul_le_mul_of_nonneg_left hAB hCoeff₀)
  have hs : s₀ ≤ s₁ := Nat.ceil_mono (mul_le_mul_of_nonneg_left hAB hCoeff₁)
  have hs₁ : s₁ ≤ m := by
    apply Nat.ceil_le.mpr
    calc
      _ ≤ ((1 + η) / E) * (β' * (m : ℝ)) := mul_le_mul_of_nonneg_left hS.2.2 hCoeff₁
      _ = (((1 + η) / E) * β') * (m : ℝ) := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hGrowth hm₀.le
  have he₁ : e₁ ≤ m := by
    apply Nat.floor_le_of_le
    have h := (Nat.ceil_le.mp hs₁ : (1 + η) / E * B m ≤ (m : ℝ))
    have hCoeffs : (1 - η) / E ≤ (1 + η) / E := div_le_div_of_nonneg_right (by linarith only [hη]) hE.le
    exact (mul_le_mul_of_nonneg_right hCoeffs hB₀).trans h
  obtain ⟨s₂, hs₂, hTailLength, hTailDensity⟩ := hTail hm ⟨z.property.1.le, z.property.2.le⟩ hfm.1
  let tail := max s₁ s₂
  have htm : tail ≤ m := max_le hs₁ hs₂
  have hst : s₁ ≤ tail := le_max_left _ _
  have hτ : 0 ≤ 1 / (2 * (m : ℝ) ^ 2) := by positivity
  have hAtTail : kernelMixedDensity p tail ≤ 1 / (2 * (m : ℝ) ^ 2) :=
    (kernelMixedDensity_antitone (show 0 < l by omega) p (le_max_right _ _)).trans hTailDensity
  have hSuffHere := hSuff hm hfm.1 hM
  have hNEarly : kernelPureFraction (fun w => ¬p w) (he.trans he₁) ≤ 4 * η := by
    exact (hNeed.1 (he.trans he₁)).trans (by linarith only [hη])
  have hNLate : kernelPureFraction p he₁ ≤ 4 * η := (hNeed.2 he₁).trans (by linarith only [hη])
  have hSEarly : 1 - I - 4 * η ≤ kernelPureFraction (fun w => ¬p w) (hs.trans (hst.trans htm)) := by
    simpa only [I, sub_sub_cancel] using hSuffHere.1 (hs.trans hs₁)
  have hSLate : I - 4 * η ≤ kernelPureFraction p (hst.trans htm) := hSuffHere.2 hs₁
  obtain ⟨hLow, hUp⟩ := kernelMixed_sum_windows (show 0 < l by omega) p
    (show 0 ≤ 4 * η by positivity) hτ he he₁ hs htm hst hNEarly hNLate hSEarly hSLate hAtTail
  have hLead : (1 - I) * A m + I * B m ≤ B m := by
    have h := mul_le_mul_of_nonneg_left hAB (sub_nonneg.mpr hI.2)
    nlinarith only [h]
  have hClip : (tail : ℝ) ≤ K * B m := by
    change ((max s₁ s₂ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    apply max_le
    · have h : (s₁ : ℝ) ≤ (1 + η) / E * B m + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hCoeff₁ hB₀)).le
      have hA' : (1 + η) / E ≤ 2 / E := div_le_div_of_nonneg_right (by linarith only [hη₁]) hE.le
      have hX := mul_le_mul_of_nonneg_right hA' hB₀
      change (s₁ : ℝ) ≤ K * B m
      dsimp only [K]
      nlinarith only [h, hX, hB, mul_nonneg (show 0 ≤ 2 * C * (Real.log L / Real.log 2) by positivity) hB₀]
    · have h₁ := kernel_log_two_compare hL₁ hm₀ (show (m : ℝ) ≤ (m : ℝ) + f m by linarith only [hfm.1])
      have h₂ := kernel_log_two_compare hL₁ (zero_lt_one.trans_le hfm.1) (show f m ≤ (m : ℝ) + f m by linarith only [hm₀])
      have hX : (s₂ : ℝ) ≤ 2 * C * (Real.log L / Real.log 2) * B m := by
        have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC.le
        change _ ≤ C * ((Real.log L / Real.log 2) * B m + (Real.log L / Real.log 2) * B m) at h
        linarith only [h, hTailLength, show C * ((Real.log L / Real.log 2) * B m + (Real.log L / Real.log 2) * B m) =
          2 * C * (Real.log L / Real.log 2) * B m by ring]
      exact hX.trans (by dsimp [K]; nlinarith only [mul_nonneg (show 0 ≤ 1 + 2 / E by positivity) hB₀])
  have hRoundLo₀ : (1 - η) / E * A m ≤ (e₀ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hRoundLo₁ : (1 - η) / E * B m ≤ (e₁ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hRoundHi₀ : (s₀ : ℝ) ≤ (1 + η) / E * A m + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hCoeff₁ hA₀)).le
  have hRoundHi₁ : (s₁ : ℝ) ≤ (1 + η) / E * B m + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hCoeff₁ hB₀)).le
  have hLowLoss : (e₁ : ℝ) ≤ B m / E := by
    have h := Nat.floor_le (mul_nonneg hCoeff₀ hB₀)
    have h' := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (show 1 - η ≤ 1 by linarith only [hη]) hE.le) hB₀
    exact h.trans (h'.trans_eq (by ring))
  have hProdA := mul_le_mul_of_nonneg_left hRoundLo₀ (sub_nonneg.mpr hI.2)
  have hProdB := mul_le_mul_of_nonneg_left hRoundLo₁ hI.1
  have hProdC := mul_le_mul_of_nonneg_left hRoundHi₀ (sub_nonneg.mpr hI.2)
  have hProdD := mul_le_mul_of_nonneg_left hRoundHi₁ hI.1
  have hLoss₀ := mul_le_mul_of_nonneg_right hLowLoss (show 0 ≤ 8 * η by positivity)
  have hLoss₁ := mul_le_mul_of_nonneg_right hClip (show 0 ≤ 8 * η by positivity)
  have hLoss₂ := mul_le_mul_of_nonneg_left hLead (show 0 ≤ η / E by positivity)
  have hTailLoss : (m : ℝ) * (1 / (2 * (m : ℝ) ^ 2)) ≤ 1 := by
    rw [mul_one_div, div_le_iff₀ (show 0 < 2 * (m : ℝ) ^ 2 by positivity)]
    nlinarith only [hm₂, mul_nonneg hm₀.le (show 0 ≤ 2 * (m : ℝ) - 1 by linarith only [hm₂])]
  let weighted := (1 - I) * A m + I * B m
  let lead := weighted / E
  let S := ∑ j ∈ Finset.range m, kernelMixedDensity p j
  change η / E * weighted ≤ η / E * B m at hLoss₂
  change _ ≤ S at hLow
  change S ≤ _ at hUp
  rw [show (2 : ℝ) * (4 * η) = 8 * η by ring] at hLow hUp
  have hLoRounds : lead - η / E * weighted ≤ (e₀ : ℝ) * (1 - I) + (e₁ : ℝ) * I + 1 := by
    rw [show lead - η / E * weighted =
        (1 - I) * ((1 - η) / E * A m) + I * ((1 - η) / E * B m) by
        dsimp only [lead, weighted]; ring,
      show (e₀ : ℝ) * (1 - I) + (e₁ : ℝ) * I + 1 =
        (1 - I) * ((e₀ : ℝ) + 1) + I * ((e₁ : ℝ) + 1) by ring]
    exact add_le_add hProdA hProdB
  have hHiRounds : (s₀ : ℝ) * (1 - I) + (s₁ : ℝ) * I ≤ lead + η / E * weighted + 1 := by
    rw [show (s₀ : ℝ) * (1 - I) + (s₁ : ℝ) * I = (1 - I) * (s₀ : ℝ) + I * (s₁ : ℝ) by ring,
      show lead + η / E * weighted + 1 =
        (1 - I) * ((1 + η) / E * A m + 1) + I * ((1 + η) / E * B m + 1) by
        dsimp only [lead, weighted]; ring]
    exact add_le_add hProdC hProdD
  have hLoBudget : B m / E * (8 * η) + η / E * B m ≤ R * η * B m := by
    have h : 9 / E ≤ R := le_add_of_nonneg_right (by positivity : 0 ≤ 8 * K)
    calc
      _ = (9 / E) * η * B m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hη.le) hB₀
  have hHiBudget : K * B m * (8 * η) + η / E * B m ≤ R * η * B m := by
    have h : 1 / E + 8 * K ≤ R :=
      add_le_add (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 9) hE.le) le_rfl
    calc
      _ = (1 / E + 8 * K) * η * B m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hη.le) hB₀
  have hlo : lead - R * η * B m - 1 ≤ S := by
    linarith only [hLow, hLoRounds, hLoss₀, hLoss₂, hLoBudget]
  have hup : S ≤ lead + R * η * B m + 2 := by
    linarith only [hUp, hHiRounds, hLoss₁, hLoss₂, hTailLoss, hHiBudget]
  have hLarge' := (div_le_iff₀ hc).mp hBbig
  have hErr := mul_le_mul_of_nonneg_right hRη hB₀
  change ‖(∑ j ∈ Finset.range m, kernelMixedDensity (kernelErasureInformation G z.val (f m) : KernelWord l m → Prop) j) - _‖ ≤ c * ‖B m‖
  simp_rw [kernelErasureInformation_mds G hMds]
  have hLeading : (z.val * A m + (1 - z.val) * B m) / E = lead := by
    dsimp only [lead, weighted, I]
    ring
  change ‖S - (z.val * A m + (1 - z.val) * B m) / E‖ ≤ c * ‖B m‖
  rw [hLeading, Real.norm_eq_abs, Real.norm_of_nonneg hB₀]
  exact abs_le.mpr ⟨by nlinarith only [hlo, hLarge', hErr], by nlinarith only [hup, hLarge', hErr]⟩

/-- The normalization of the mixed functional is exactly the actual
    blocklength (N = ell^m). -/
theorem mdsKernel_mixedFunctional_law {F : Type*} [Field F] {l : ℕ} (hl : 2 ≤ l)
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (hMds : kernelMdsTailDistance G)
    (z : MdsInterior) (f : ℕ → ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 (mdsKernelExponent l))
    (hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ (l : ℝ) ^ (β * (m : ℝ))) :
    ∃ r : ℕ → ℝ, (r =o[atTop] fun m : ℕ => Real.logb (l : ℝ) ((m : ℝ) + f m)) ∧
      ∀ m : ℕ, kernelMixedFunctional (kernelErasureInformation G z.val (f m) : KernelWord l m → Prop) =
        (l : ℝ) ^ m * ((z.val * Real.logb (l : ℝ) (m : ℝ) +
          (1 - z.val) * Real.logb (l : ℝ) ((m : ℝ) + f m)) / mdsKernelExponent l + r m) := by
  refine ⟨_, mdsKernel_mixedSum_law hl G hG hMds z f hβ hf, ?_⟩
  intro m
  unfold kernelMixedFunctional kernelMixedDensity
  ring

/-- The stretched-exponential threshold gives the printed coefficient for
    the mixed functional normalized by (N log_ell N). -/
theorem mdsKernel_mixedFunctional_stretched_limit {F : Type*} [Field F] {l : ℕ} (hl : 2 ≤ l)
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (hMds : kernelMdsTailDistance G)
    (z : MdsInterior) {β : ℝ} (hβ : β ∈ Set.Ioo 0 (mdsKernelExponent l)) :
    Tendsto (fun m : ℕ => kernelMixedFunctional (kernelErasureInformation G z.val
      ((l : ℝ) ^ (β * (m : ℝ))) : KernelWord l m → Prop) / ((l : ℝ) ^ m * m))
      atTop (𝓝 (β / mdsKernelExponent l * (1 - z.val))) := by
  let L : ℝ := l
  let E := mdsKernelExponent l
  let f (m : ℕ) := L ^ (β * (m : ℝ))
  let A (m : ℕ) := Real.logb L (m : ℝ)
  let B (m : ℕ) := Real.logb L ((m : ℝ) + f m)
  have hL₂ : 2 ≤ L := by dsimp [L]; exact_mod_cast hl
  have hL₁ : 1 < L := by linarith only [hL₂]
  have hL₀ := zero_lt_one.trans hL₁
  have hf : ∀ᶠ m : ℕ in atTop, 1 ≤ f m ∧ f m ≤ L ^ (β * (m : ℝ)) :=
    Eventually.of_forall fun m => ⟨Real.one_le_rpow hL₁.le (mul_nonneg hβ.1.le (Nat.cast_nonneg m)), le_rfl⟩
  have hA : Tendsto (fun m : ℕ => A m / (m : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_logb_id_atTop (b := L)).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hB : Tendsto (fun m : ℕ => B m / (m : ℝ)) atTop (𝓝 β) := by
    apply tendsto_order.2
    constructor
    · intro c hc
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
      have h := Real.logb_le_logb_of_le hL₁ (Real.rpow_pos_of_pos hL₀ (β * (m : ℝ)))
        (le_add_of_nonneg_left hm₀.le : f m ≤ (m : ℝ) + f m)
      change Real.logb L (L ^ (β * (m : ℝ))) ≤ B m at h
      rw [Real.logb_rpow hL₀ hL₁.ne'] at h
      exact hc.trans_le ((le_div_iff₀ hm₀).mpr h)
    · intro c hc
      let q := (β + c) / 2
      have hq : β < q := by dsimp [q]; linarith only [hc]
      have hq' : q < c := by dsimp [q]; linarith only [hc]
      filter_upwards [kernelLogScale_eventually_bounds hL₂ f hβ.1 hq hf,
        eventually_gt_atTop (0 : ℕ)] with m hScale hm
      exact ((div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr hScale.2.2).trans_lt hq'
  obtain ⟨r, hr, hGates⟩ := mdsKernel_mixedFunctional_law hl G hG hMds z f hβ hf
  have hRem : Tendsto (fun m : ℕ => r m / (m : ℝ)) atTop (𝓝 0) := by
    have h := hr.tendsto_div_nhds_zero.mul hB
    rw [zero_mul] at h
    apply h.congr'
    let β' := β + 1
    filter_upwards [kernelLogScale_eventually_bounds hL₂ f hβ.1 (show β < β' by dsimp [β']; linarith) hf,
      eventually_gt_atTop (0 : ℕ)] with m hScale hm
    have hB₀ : B m ≠ 0 := (zero_lt_one.trans_le (hScale.1.trans hScale.2.1)).ne'
    change r m / B m * (B m / (m : ℝ)) = r m / (m : ℝ)
    field_simp [hB₀, Nat.cast_ne_zero.mpr hm.ne']
  have hLimit := (((hA.const_mul z.val).add (hB.const_mul (1 - z.val))).div_const E).add hRem
  rw [mul_zero, zero_add, add_zero, show (1 - z.val) * β / E = β / E * (1 - z.val) by ring] at hLimit
  apply hLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  change (z.val * (A m / m) + (1 - z.val) * (B m / m)) / E + r m / m =
    kernelMixedFunctional (kernelErasureInformation G z.val (f m) : KernelWord l m → Prop) / (L ^ m * m)
  rw [hGates, mul_div_mul_left _ _ (pow_ne_zero _ hL₀.ne')]
  change (z.val * (A m / m) + (1 - z.val) * (B m / m)) / E + r m / m =
    ((z.val * A m + (1 - z.val) * B m) / E + r m) / m
  have hE : E ≠ 0 := (mdsKernelExponent_pos hl).ne'
  field_simp [hE, Nat.cast_ne_zero.mpr hm.ne']

/-- Express the same limit with the threshold and normalization in terms
    of blocklength, as in the manuscript. -/
theorem mdsKernel_mixedFunctional_blocklength_limit {F : Type*} [Field F] {l : ℕ} (hl : 2 ≤ l)
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (hMds : kernelMdsTailDistance G)
    (z : MdsInterior) {β : ℝ} (hβ : β ∈ Set.Ioo 0 (mdsKernelExponent l)) :
    Tendsto (fun m : ℕ =>
      let N := (l : ℝ) ^ m
      kernelMixedFunctional (kernelErasureInformation G z.val (N ^ β) : KernelWord l m → Prop) /
        (N * Real.logb (l : ℝ) N)) atTop (𝓝 (β / mdsKernelExponent l * (1 - z.val))) := by
  have hL₁ : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have h := mdsKernel_mixedFunctional_stretched_limit hl G hG hMds z hβ
  apply h.congr
  intro m
  have hPower : ((l : ℝ) ^ m) ^ β = (l : ℝ) ^ (β * (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hL₁.le), mul_comm (m : ℝ)]
  have hLog : Real.logb (l : ℝ) ((l : ℝ) ^ m) = (m : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one hL₁, mul_one]
  dsimp only
  rw [hPower, hLog]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
