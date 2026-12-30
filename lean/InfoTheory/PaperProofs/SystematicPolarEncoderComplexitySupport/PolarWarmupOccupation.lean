import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarSharpGrowth
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarBranchConcentration
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarPurityFractions

/-! Uniform occupancy after a polarized warmup prefix. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem wordEventFraction_complement {n : ℕ} (event : Word n → Prop) :
    wordEventFraction (fun w => ¬event w) = 1 - wordEventFraction event := by
  classical
  rw [wordEventFraction_indicator, wordEventFraction_indicator]
  have h (w : Word n) : @ite ℝ (¬event w) (Classical.propDecidable _) 1 0 =
      1 - @ite ℝ (event w) (Classical.propDecidable _) 1 0 := by
    by_cases hw : event w <;> simp [hw]
  simp_rw [h]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
  rw [sub_div, div_self (by positivity : (2 : ℝ) ^ n ≠ 0)]

/-- When each selected warmup prefix has suffix success fraction at least q,
    their concatenations account for at least q times the selected mass. -/
theorem wordEventFraction_after_warmup {s t : ℕ} (warm : Word s → Prop)
    (event : Word (s + t) → Prop) (q : ℝ)
    (h : ∀ w, warm w → q ≤ wordEventFraction (fun v => event (joinWords s t (w,v)))) :
    q * wordEventFraction warm ≤ wordEventFraction event := by
  classical
  rw [wordEventFraction_split, wordEventFraction_indicator]
  have hp (w : Word s) : q * (if warm w then (1 : ℝ) else 0) ≤
      wordEventFraction (fun v => event (joinWords s t (w,v))) := by
    by_cases hw : warm w
    · simpa only [hw, ite_true, mul_one] using h w hw
    · simp only [hw, ite_false, mul_zero]
      exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun w _ => hp w)) (by positivity)

private theorem wordEventFraction_union_le {n : ℕ} (P Q : Word n → Prop) :
    wordEventFraction (fun w => P w ∨ Q w) ≤ wordEventFraction P + wordEventFraction Q := by
  classical
  rw [wordEventFraction_indicator, wordEventFraction_indicator, wordEventFraction_indicator, ← add_div,
    ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun w _ => by by_cases hp : P w <;> by_cases hq : Q w <;> simp [hp,hq]

/-- On a warmup branch, sufficient favorable steps and an inexpensive
    normalized path have joint conditional fraction at least 1−η−n/(4d²). -/
theorem polarFavorable_suffix_mass (b : Bool) (n : ℕ) {η d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    1 - η - (n : ℝ) / (4 * d ^ 2) ≤ wordEventFraction (fun w : Word n =>
      normalizedPathLoss (favorableWeight b) (List.ofFn w) < 4 / η ∧
        (n : ℝ) / 2 - d < ((List.ofFn w).count b : ℝ)) := by
  let P (w : Word n) := 4 / η ≤ normalizedPathLoss (favorableWeight b) (List.ofFn w)
  let Q (w : Word n) := ((List.ofFn w).count b : ℝ) ≤ (n : ℝ) / 2 - d
  have h := (wordEventFraction_union_le P Q).trans
    (add_le_add (favorableRate_normalizedLoss_badFraction b n hη)
      (wordEventFraction_branch_below b n hd))
  have he : (fun w : Word n => normalizedPathLoss (favorableWeight b) (List.ofFn w) < 4 / η ∧
      (n : ℝ) / 2 - d < ((List.ofFn w).count b : ℝ)) = fun w => ¬(P w ∨ Q w) := by
    funext w
    apply propext
    simp [P, Q, not_or]
  rw [he, wordEventFraction_complement]
  linarith only [h]

noncomputable def favorableDepth (b : Bool) : InteriorBms → ℝ :=
  if b then overlapLogDepth else capacityLogDepth

/-- The joint suffix event turns a favorable warmup prefix into an actual
    pure prefix once the trajectory has enough logarithmic depth. -/
theorem favorablePolar_suffix_is_pure {s n t : ℕ} (b : Bool) (U : InteriorBms)
    {f η d : ℝ} (hf : 1 ≤ f) (w : Word s) (v : Word n)
    (hWarm : 4 / η + 2 ≤ favorableDepth b (interiorBms_path U w))
    (hLoss : normalizedPathLoss (favorableWeight b) (List.ofFn v) < 4 / η)
    (hCount : (n : ℝ) / 2 - d ≤ ((List.ofFn v).count b : ℝ))
    (hTarget : (if b then (t : ℝ) + f else t) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2 - d)) :
    goodPrefix (t := t) (fun z =>
      if b then mixtureThresholdInformation U.val f z else ¬mixtureThresholdInformation U.val f z)
        (joinWords s n (w,v)) := by
  let W := interiorBms_path U w
  let V := interiorBms_path W v
  have hGrowth := interiorBms_normalizedGrowth b W v
  change (2 : ℝ) ^ (List.ofFn v).count b *
    (favorableDepth b W - normalizedPathLoss (favorableWeight b) (List.ofFn v)) ≤ favorableDepth b V at hGrowth
  have hPow : (2 : ℝ) ^ ((n : ℝ) / 2 - d) ≤ (2 : ℝ) ^ (List.ofFn v).count b := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hCount
  have hMargin : (if b then (t : ℝ) + f else t) < favorableDepth b V := by
    refine (hTarget.trans (mul_le_mul_of_nonneg_left hPow (by norm_num))).trans_lt ?_
    have hStrict : 2 < favorableDepth b W - normalizedPathLoss (favorableWeight b) (List.ofFn v) := by
      linarith only [hWarm, hLoss]
    rw [mul_comm 2]
    exact (mul_lt_mul_of_pos_left hStrict (by positivity)).trans_le hGrowth
  have hPath : mixturePath U.val (joinWords s n (w,v)) = V.val := by
    rw [mixturePath_join, ← interiorBms_path_val, ← interiorBms_path_val]
  intro z
  cases b with
  | false =>
    have hz := capacityLogDepth_all_completions_bad V hf (show (t : ℝ) ≤ capacityLogDepth V from hMargin.le) z
    change ¬mixtureOverlap (mixturePath V.val z) < Real.exp (-f * Real.log 2) at hz
    change ¬mixtureOverlap (mixturePath U.val (joinWords (s+n) t (joinWords s n (w,v),z))) <
      Real.exp (-f * Real.log 2)
    rwa [mixturePath_join, hPath]
  | true =>
    have hz := overlapLogDepth_all_completions_good V
      (show (t : ℝ) + f < overlapLogDepth V from hMargin) z
    change mixtureOverlap (mixturePath V.val z) < Real.exp (-f * Real.log 2) at hz
    change mixtureOverlap (mixturePath U.val (joinWords (s+n) t (joinWords s n (w,v),z))) <
      Real.exp (-f * Real.log 2)
    rwa [mixturePath_join, hPath]

/-- The early bad and later good purification estimates share the same
    finite occupancy bound, with their different required terminal depths. -/
theorem favorablePolar_pure_mass {s n t : ℕ} (b : Bool) (U : InteriorBms)
    {f η d : ℝ} (hf : 1 ≤ f) (hη : 0 < η) (hd : 0 < d)
    (hTarget : (if b then (t : ℝ) + f else t) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) / 2 - d)) :
    (1 - η - (n : ℝ) / (4 * d ^ 2)) * wordEventFraction (fun w : Word s =>
      4 / η + 2 ≤ favorableDepth b (interiorBms_path U w)) ≤
      purePrefixFraction (s := s+n) (t := t) (fun z =>
        if b then mixtureThresholdInformation U.val f z else ¬mixtureThresholdInformation U.val f z) := by
  rw [purePrefixFraction_eq_event]
  apply wordEventFraction_after_warmup
  intro w hw
  refine (polarFavorable_suffix_mass b n hη hd).trans (wordEventFraction_mono ?_)
  intro v hv
  exact favorablePolar_suffix_is_pure b U hf w v hw hv.1 hv.2.le hTarget

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
