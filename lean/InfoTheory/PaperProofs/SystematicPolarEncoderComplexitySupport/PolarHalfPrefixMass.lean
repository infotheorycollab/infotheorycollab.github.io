import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSufficientCutoff

/-! The actual pure Rate-1 mass at the half-depth used in the separation. -/

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- With exponent below one quarter, the half-depth split lies past the
    sufficient Rate-1 cutoff and retains a positive capacity fraction. -/
theorem mixturePurePrefix_halfDepth_eventually (U : InteriorBms) (f : ℕ → ℝ)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1 / 4)
    (hf : ∀ᶠ m in atTop, 1 ≤ f m ∧ f m ≤ (2 : ℝ) ^ (β * (m : ℝ))) :
    ∀ᶠ m : ℕ in atTop,
      let t := m / 2
      let s := m - t
      mixtureCapacity U.val / 2 ≤ purePrefixFraction (s := s) (t := t)
        (mixtureThresholdInformation U.val (f m)) := by
  let β' := (β + 1 / 4) / 2
  have hβ' : β < β' := by dsimp [β']; linarith only [hβ₁]
  have hβ'₁ : β' < 1 / 4 := by dsimp [β']; linarith only [hβ₁]
  have hβ'₀ := hβ.trans hβ'
  let I := mixtureCapacity U.val
  let η := min (I / 8) (min 1 ((1 / 2 - 2 * β') / (2 * β')))
  have hI : 0 < I := interiorBms_capacity_pos U
  have hη : 0 < η := by
    refine lt_min (by positivity) (lt_min (by norm_num) ?_)
    exact div_pos (by linarith only [hβ'₁]) (by positivity)
  have hη₁ : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηI : η ≤ I / 8 := min_le_left _ _
  have hSmall : (2 + η) * β' ≤ 1 / 2 := by
    have h := (min_le_right (I / 8) _).trans (min_le_right 1 ((1 / 2 - 2 * β') / (2 * β')))
    have hm := (le_div_iff₀ (show 0 < 2 * β' by positivity)).mp h
    nlinarith only [hm, hβ'₁]
  obtain ⟨w, hWarm⟩ := mixture_purity_beyond_sufficient_cutoffs U hη hη₁
  have hLog : Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  let v := ⌈64 / η ^ 3⌉₊
  filter_upwards [hf, polarLogScale_eventually_bounds f hβ hβ' hf,
    hLog.eventually (eventually_ge_atTop (4 * (w : ℝ) / η)),
    eventually_ge_atTop (2 * (w + v + 2))] with m hfm hLogBound hWarmLog hm
  dsimp only
  let t := m / 2
  let s := m - t
  let n := s - w
  have hws : w ≤ s := by dsimp [s, t]; omega
  have hsn : w + n = s := by dsimp [n]; omega
  have hSum : s + t = m := by dsimp [s, t]; omega
  have hm₂ : 2 ≤ m := by omega
  have hVar : 64 ≤ η ^ 3 * (n : ℝ) := by
    have hvn : v ≤ n := by dsimp [n, s, t]; omega
    have hv : 64 / η ^ 3 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hvn)
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < η ^ 3)).mp hv
  let B := Real.logb 2 ((m : ℝ) + f m)
  have hWarmB : (w : ℝ) ≤ η * B / 4 := by
    have h := hWarmLog.trans hLogBound.2.1
    have h' := (div_le_iff₀ hη).mp h
    linarith only [h']
  have hCut : ⌈(2 + η) * B⌉₊ ≤ s := by
    have hsR : (m : ℝ) ≤ 2 * (s : ℝ) := by
      exact_mod_cast (show m ≤ 2 * s by dsimp [s, t]; omega)
    have hB : B ≤ β' * (m : ℝ) := hLogBound.2.2
    have h₁ := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 + η by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hSmall (show 0 ≤ (m : ℝ) by positivity)
    apply Nat.ceil_le.mpr
    nlinarith only [h₁, h₂, hsR]
  have hM : w + n + t = m := by omega
  have hGood := (hWarm n t hfm.1 (by omega) hVar).1
  have hLower (j : ℕ) (hj : j = w + n) :
      I - 4 * η ≤ purePrefixFraction (s := j) (t := t) (mixtureThresholdInformation U.val (f m)) := by
    subst j
    apply hGood
    · simpa only [hM] using hWarmB
    · rw [hM, hsn]
      exact hCut
  exact (show I / 2 ≤ I - 4 * η by linarith only [hηI]).trans (hLower s hsn.symm)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
