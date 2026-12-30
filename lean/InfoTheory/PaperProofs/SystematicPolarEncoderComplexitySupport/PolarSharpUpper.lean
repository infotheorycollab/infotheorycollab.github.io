import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSharpTailCut
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSufficientCutoff

/-! The two upper purification windows for the unmodified BMS information set. -/

open MeasureTheory Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem purePrefixFraction_nonneg {s t : ℕ} (p : Word (s + t) → Prop) :
    0 ≤ purePrefixFraction p := by unfold purePrefixFraction; positivity

private theorem mixedDensity_unit_interval {m j : ℕ} (p : Word m → Prop) (hj : j ≤ m) :
    (mixedDensity p j : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hCard : mixedCount p j ≤ 2 ^ j := by
    rw [mixedCount_card p hj]
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      (Finset.card_le_univ (Finset.univ.filter fun w : Word j => MixedPrefix p hj w))
  rw [mixedDensity, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast hCard

private theorem mixture_mixedDensity_upper_windows (U : InteriorBms) {η : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ s : ℕ, ∀ {m j : ℕ} {f : ℝ}, 2 ≤ m → s ≤ j → j ≤ m → 1 ≤ f →
      let A := Real.logb 2 (m : ℝ)
      let B := Real.logb 2 ((m : ℝ) + f)
      (s : ℝ) ≤ η * A / 4 → 64 ≤ η ^ 3 * ((j - s : ℕ) : ℝ) →
      (⌈(2 + η) * A⌉₊ ≤ j →
        (mixedDensity (mixtureThresholdInformation U.val f : Word m → Prop) j : ℝ) ≤
          mixtureCapacity U.val + 4 * η) ∧
      (⌈(2 + η) * B⌉₊ ≤ j →
        (mixedDensity (mixtureThresholdInformation U.val f : Word m → Prop) j : ℝ) ≤ 8 * η ∧
        mixtureCapacity U.val - 4 * η ≤ selectedWordFraction (mixtureThresholdInformation U.val f : Word m → Prop)) := by
  obtain ⟨s,hWarm⟩ := mixture_purity_beyond_sufficient_cutoffs U hη hη₁
  refine ⟨s,?_⟩
  intro m j f hm hs hj hf
  dsimp only
  intro hDepth hVariance
  let n := j - s
  let t := m - j
  have hJ : s + n = j := Nat.add_sub_of_le hs
  have hM : s + n + t = m := by rw [hJ]; exact Nat.add_sub_of_le hj
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : Real.logb 2 (m : ℝ) ≤ Real.logb 2 ((m : ℝ) + f) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith only [hmR]) (by linarith only [hf])
  let p : Word (s+n+t) → Prop := mixtureThresholdInformation U.val f
  have hExplicit : (mixedDensity p (s+n) : ℝ) =
      (mixedDensity (mixtureThresholdInformation U.val f : Word m → Prop) j : ℝ) := calc
    _ = (mixedDensity p j : ℝ) := congrArg (fun z => (mixedDensity p z : ℝ)) hJ
    _ = _ := congrArg (fun length =>
      (mixedDensity (mixtureThresholdInformation U.val f : Word length → Prop) j : ℝ)) hM
  have hm' : 2 ≤ s + n + t := by rw [hM]; exact hm
  have ⟨hGood,hBad⟩ := hWarm n t hf hm' hVariance
  have hEarly : ⌈(2 + η) * Real.logb 2 (m : ℝ)⌉₊ ≤ j →
      1 - mixtureCapacity U.val - 4 * η ≤ purePrefixFraction (s := s+n) (t := t) (fun z => ¬p z) := by
    intro hCut
    apply hBad
    · simpa only [hM] using hDepth
    · rwa [hM,hJ]
  have hLate : ⌈(2 + η) * Real.logb 2 ((m : ℝ) + f)⌉₊ ≤ j →
      mixtureCapacity U.val - 4 * η ≤ purePrefixFraction (s := s+n) (t := t) p := by
    intro hCut
    apply hGood
    · rw [hM]
      exact hDepth.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hη.le) (by norm_num))
    · rwa [hM,hJ]
  have hTotal := pureMixed_density_sum (s := s+n) (t := t) p
  rw [hExplicit] at hTotal
  constructor
  · intro h
    linarith only [hTotal,hEarly h,purePrefixFraction_nonneg p]
  · intro h
    have he := (Nat.ceil_mono (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 + η))).trans h
    refine ⟨by linarith only [hTotal,hEarly he,hLate h],?_⟩
    have hRate := (hLate h).trans (purePrefixFraction_le_rate p)
    dsimp [p] at hRate
    rwa [hM] at hRate

/-- The upper half of the universal complexity law, uniformly at every
    admissible threshold and with only logarithmic warmup error. -/
theorem mixtureSharp_upper_sum (U : InteriorBms) (f : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β β' η : ℝ},
      0 < β → β < β' → 0 < η → η ≤ 1 → (2 + η) * β' ≤ 1 →
      (∀ᶠ m in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ))) →
      ∀ᶠ m : ℕ in atTop,
        let A := Real.logb 2 (m : ℝ)
        let B := Real.logb 2 ((m : ℝ) + f m)
        let I := mixtureCapacity U.val
        ((∑ j ∈ Finset.range m,
          (mixedDensity (mixtureThresholdInformation U.val (f m) : Word m → Prop) j : ℝ)) ≤
          2 * ((1 - I) * A + I * B) + C * η * B + 2) ∧
          I - 4 * η ≤ selectedWordFraction (mixtureThresholdInformation U.val (f m) : Word m → Prop) := by
  obtain ⟨D,hD,hTail⟩ := mixture_sharp_tail_cut
  let C := 1 + 8 * (2 * D + 1)
  have hC : 0 < C := by dsimp [C]; linarith only [hD]
  refine ⟨C,hC,?_⟩
  intro β β' η hβ hβ' hη hη₁ hBeta hf
  obtain ⟨s,hWindows⟩ := mixture_mixedDensity_upper_windows U hη hη₁
  have hLog : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hI : mixtureCapacity U.val ∈ Set.Icc 0 1 := by
    have h := mixtureEntropy_mem U.val
    have he := mixtureEntropy_complement_capacity U.val
    exact ⟨by linarith only [h.2,he], by linarith only [h.1,he]⟩
  filter_upwards [hf, eventually_ge_atTop (2 : ℕ), polarLogScale_eventually_bounds f hβ hβ' hf,
    hLog.eventually_ge_atTop (4 * (s : ℝ) / η), hLog.eventually_ge_atTop (64 / η ^ 3)] with
      m hfm hm hScale hWarm hLarge
  dsimp only
  let A := Real.logb 2 (m : ℝ)
  let B := Real.logb 2 ((m : ℝ) + f m)
  let tail := min m ⌈D * Real.logb 2 ((m : ℝ) + f m + 2)⌉₊
  let ε (j : ℕ) := (mixedDensity (mixtureThresholdInformation U.val (f m) : Word m → Prop) j : ℝ)
  let τ := 1 / (2 * (m : ℝ)^2)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA : 1 ≤ A := hScale.1
  have hAB : A ≤ B := hScale.2.1
  have hWarm' : (s : ℝ) ≤ η * A / 4 := by
    have h := (div_le_iff₀ hη).mp hWarm
    change 4 * (s : ℝ) ≤ A * η at h
    linarith only [h, mul_comm A η]
  have hLateM : ⌈(2 + η) * B⌉₊ ≤ m := by
    apply Nat.ceil_le.mpr
    calc
      _ ≤ (2 + η) * (β' * m) :=
        mul_le_mul_of_nonneg_left hScale.2.2 (by positivity)
      _ = ((2 + η) * β') * m := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hBeta (Nat.cast_nonneg m)
  have ⟨hClip,hLateTail,hSmall⟩ := hTail U.val hm hfm.1
  have hLt := hLateTail η hη₁ hLateM
  have hTm : tail ≤ m := min_le_left _ _
  have hInputs {j : ℕ} (h : ⌈(2 + η) * A⌉₊ ≤ j) : s ≤ j ∧ 64 ≤ η ^ 3 * ((j - s : ℕ) : ℝ) := by
    have hR : (2 + η) * A ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have hηA : η * A ≤ A := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hη₁ (zero_le_one.trans hA)
    have hsj : (s : ℝ) ≤ j := by
      nlinarith only [hR,hWarm',hηA,hA,mul_nonneg hη.le (zero_le_one.trans hA)]
    have hs : s ≤ j := by exact_mod_cast hsj
    have hjA : A ≤ ((j - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub hs]
      nlinarith only [hR,hWarm',mul_nonneg hη.le (zero_le_one.trans hA),hA]
    have h64 := (div_le_iff₀ (by positivity : 0 < η ^ 3)).mp hLarge
    exact ⟨hs, (by simpa only [mul_comm] using h64 :
      64 ≤ η ^ 3 * A).trans (mul_le_mul_of_nonneg_left hjA (by positivity))⟩
  have hEarly (j : ℕ) (hj : j < ⌈(2 + η) * A⌉₊) : ε j ≤ 1 := by
    have he : ⌈(2 + η) * A⌉₊ ≤ ⌈(2 + η) * B⌉₊ :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left hAB (by positivity))
    exact (mixedDensity_unit_interval _ (hj.le.trans (he.trans hLateM))).2
  have hMid (j : ℕ) (hj : ⌈(2 + η) * A⌉₊ ≤ j) (hj' : j < ⌈(2 + η) * B⌉₊) :
      ε j ≤ mixtureCapacity U.val + 8 * η := by
    have ⟨hs,hv⟩ := hInputs hj
    exact ((hWindows hm hs (hj'.le.trans hLateM) hfm.1 hWarm' hv).1 hj).trans
      (by linarith only [hη])
  have hLate (j : ℕ) (hj : ⌈(2 + η) * B⌉₊ ≤ j) (hj' : j < tail) : ε j ≤ 8 * η := by
    have hjA := (Nat.ceil_mono (mul_le_mul_of_nonneg_left hAB (by positivity : 0 ≤ 2 + η))).trans hj
    have ⟨hs,hv⟩ := hInputs hjA
    exact ((hWindows hm hs (hj'.le.trans hTm) hfm.1 hWarm' hv).2 hj).1
  have h := polar_depth_rounding_upper ε (zero_le_one.trans hA) hAB hI hη.le
    (show 0 ≤ 8 * η by positivity) (show 0 ≤ τ by dsimp [τ]; positivity)
    hLt hTm hClip hEarly hMid hLate hSmall
  have hTerm : (m : ℝ) * τ ≤ 1 := by
    dsimp [τ]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ)^2)).mpr
    nlinarith only [hmR,mul_nonneg (show (0 : ℝ) ≤ m by positivity)
      (show (0 : ℝ) ≤ 2 * (m : ℝ) - 1 by linarith only [hmR])]
  refine ⟨?_,?_⟩
  · change (∑ j ∈ Finset.range m, ε j) ≤
      2 * ((1 - mixtureCapacity U.val) * A + mixtureCapacity U.val * B) + C * η * B + 2
    have hCoeff : (η + (2 * D + 1) * (8 * η)) * B = C * η * B := by dsimp [C]; ring
    rw [hCoeff] at h
    linarith only [h,hTerm]
  · have he := (Nat.ceil_mono (mul_le_mul_of_nonneg_left hAB (by positivity : 0 ≤ 2 + η))).trans hLateM
    obtain ⟨hs,hv⟩ := hInputs he
    exact ((hWindows hm hs le_rfl hfm.1 hWarm' hv).2 hLateM).2

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
