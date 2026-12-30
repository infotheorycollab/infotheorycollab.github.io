import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarWarmupOccupation
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarWarmupMass

/-! The two fixed-depth warmup masses enter the exact logarithmic drift bounds. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem logb_half_pow (n : ℕ) : Real.logb 2 ((1 / 2 : ℝ) ^ n) = -(n : ℝ) := by
  rw [Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

private theorem overlapLogDepth_of_entropyEntrance (U : InteriorBms) (n : ℕ)
    (h : 1 - mixtureCapacity U.val ≤ entropyEntranceThreshold n) :
    (n : ℝ) + 2 ≤ overlapLogDepth U := by
  have hSq : mixtureOverlap U.val ^ 2 ≤ ((1 / 2 : ℝ) ^ (n + 2)) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm (n + 2) 2, ← entropyEntranceThreshold]
    linarith only [(mixtureEntropy_overlapBounds U.val).1, mixtureEntropy_complement_capacity U.val,h]
  have hZ := (sq_le_sq₀ (mixtureOverlap_nonneg U.val) (by positivity)).mp hSq
  have hLog := Real.logb_le_logb_of_le (b := 2) (by norm_num) U.property.1 hZ
  rw [logb_half_pow, Nat.cast_add, Nat.cast_ofNat] at hLog
  unfold overlapLogDepth
  linarith only [hLog]

private theorem capacityLogDepth_of_entropyEntrance (U : InteriorBms) (n : ℕ)
    (h : mixtureCapacity U.val ≤ entropyEntranceThreshold n) :
    (n : ℝ) + 2 ≤ capacityLogDepth U := by
  have hI : 2 * mixtureCapacity U.val ≤ (1 / 2 : ℝ) ^ (n + 2) := by
    have hExp : n + 3 ≤ 2 * (n + 2) := by omega
    calc
      _ ≤ 2 * entropyEntranceThreshold n := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ 2 * (1 / 2 : ℝ) ^ (n + 3) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hExp
      _ = _ := by rw [show n + 3 = n + 2 + 1 by omega, pow_succ]; ring
  have hLog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (mul_pos (by norm_num) (interiorBms_capacity_pos U)) hI
  rw [logb_half_pow, Nat.cast_add, Nat.cast_ofNat] at hLog
  unfold capacityLogDepth
  linarith only [hLog]

/-- The constant warmup length gives both capacity-weighted masses with
    enough starting depth to pay the normalized suffix loss. -/
theorem favorablePolar_warmup_exists (U : InteriorBms) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ,
      mixtureCapacity U.val - 2 * η ≤ wordEventFraction (fun w : Word s =>
        4 / η + 2 ≤ overlapLogDepth (interiorBms_path U w)) ∧
      1 - mixtureCapacity U.val - 2 * η ≤ wordEventFraction (fun w : Word s =>
        4 / η + 2 ≤ capacityLogDepth (interiorBms_path U w)) := by
  let n := ⌈4 / η⌉₊
  let δ := entropyEntranceThreshold n
  have hCeil : 4 / η ≤ (n : ℝ) := Nat.le_ceil _
  have hδ : δ ≤ η := by
    have hPow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
    have hProd : 4 ≤ η * n := by
      have h := (div_le_iff₀ hη).mp hCeil
      linarith only [h, mul_comm (n : ℝ) η]
    calc
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / (2 : ℝ) ^ n := by rw [div_pow, one_pow]
      _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hPow
      _ ≤ η := (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
        (by nlinarith only [hη,hProd])
  obtain ⟨s,hGood,hBad⟩ := mixturePolar_warmup_mass U.val n hη
  have hGood' : mixtureCapacity U.val - 2 * η ≤
      wordEventFraction (fun w : Word s => 1 - mixtureCapacity (mixturePath U.val w) ≤ δ) := by
    have h := (abs_le.mp hGood).1
    linarith only [h,hδ]
  have hBad' : 1 - mixtureCapacity U.val - 2 * η ≤
      wordEventFraction (fun w : Word s => mixtureCapacity (mixturePath U.val w) ≤ δ) := by
    have h := (abs_le.mp hBad).1
    linarith only [h,hδ]
  refine ⟨s,hGood'.trans (wordEventFraction_mono ?_),hBad'.trans (wordEventFraction_mono ?_)⟩
  · intro w hw
    apply (add_le_add_left hCeil 2).trans (overlapLogDepth_of_entropyEntrance _ n ?_)
    rwa [interiorBms_path_val]
  · intro w hw
    apply (add_le_add_left hCeil 2).trans (capacityLogDepth_of_entropyEntrance _ n ?_)
    rwa [interiorBms_path_val]

/-- A constant warmup length gives actual Rate-0 and Rate-1 occupancy
    estimates at every depth where the corresponding branch count suffices. -/
theorem mixturePurePrefix_warmup_bounds (U : InteriorBms) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ n t : ℕ, ∀ {d f : ℝ}, 0 < d → 1 ≤ f → (n : ℝ) / (4 * d ^ 2) ≤ η →
      (((t : ℝ) + f ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2 - d)) →
        mixtureCapacity U.val - 4 * η ≤ purePrefixFraction (s := s+n) (t := t)
          (mixtureThresholdInformation U.val f)) ∧
      (((t : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2 - d)) →
        1 - mixtureCapacity U.val - 4 * η ≤ purePrefixFraction (s := s+n) (t := t)
          (fun z => ¬mixtureThresholdInformation U.val f z)) := by
  obtain ⟨s,hGood,hBad⟩ := favorablePolar_warmup_exists U hη
  refine ⟨s,?_⟩
  intro n t d f hd hf hDeviation
  let q := 1 - η - (n : ℝ) / (4 * d ^ 2)
  have hq : 1 - 2 * η ≤ q := by dsimp [q]; linarith only [hDeviation]
  have hMass (warm : Word s → Prop) :
      wordEventFraction warm - 2 * η ≤ q * wordEventFraction warm := by
    have hNonneg : 0 ≤ wordEventFraction warm := by
      unfold wordEventFraction
      exact div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hLe := wordEventFraction_le_one warm
    have h1 := mul_le_mul_of_nonneg_right hq hNonneg
    have h2 := mul_le_mul_of_nonneg_left hLe (show 0 ≤ 2 * η by positivity)
    nlinarith only [h1,h2]
  constructor
  · intro hDepth
    have h := favorablePolar_pure_mass (s := s) (n := n) (t := t) true U hf hη hd hDepth
    change q * wordEventFraction (fun w : Word s =>
      4 / η + 2 ≤ overlapLogDepth (interiorBms_path U w)) ≤ _ at h
    refine (le_trans ?_ (hMass _)).trans h
    linarith only [hGood]
  · intro hDepth
    have h := favorablePolar_pure_mass (s := s) (n := n) (t := t) false U hf hη hd hDepth
    change q * wordEventFraction (fun w : Word s =>
      4 / η + 2 ≤ capacityLogDepth (interiorBms_path U w)) ≤ _ at h
    refine (le_trans ?_ (hMass _)).trans h
    linarith only [hBad]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
