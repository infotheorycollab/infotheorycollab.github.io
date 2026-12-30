import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarEndpointLogGrowth
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.NormalizedPolarGrowth
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarTwoStage

/-! Quantified log growth after the BMS warmup for both favorable polar branches. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def interiorBms_path {n : ℕ} (U : InteriorBms) (w : Word n) : InteriorBms :=
  (List.ofFn w).foldl interiorBms_step U

private theorem interiorBms_fold_eq_path (U : InteriorBms) (w : List Bool) :
    (w.foldl interiorBms_step U).val = syntheticPrefix minusOverlapMixture plusOverlapMixture U.val w := by
  induction w generalizing U with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [List.foldl_cons, syntheticPrefix, ih] <;> rfl

theorem interiorBms_path_val {n : ℕ} (U : InteriorBms) (w : Word n) :
    (interiorBms_path U w).val = mixturePath U.val w := interiorBms_fold_eq_path U (List.ofFn w)

def favorableWeight (b : Bool) (i : Bool) : ℝ := if i = b then 2 else 1

private theorem favorableWeight_ge_one (b i : Bool) : 1 ≤ favorableWeight b i := by
  unfold favorableWeight
  split <;> norm_num

private theorem favorableWeight_prod (b : Bool) (w : List Bool) :
    (w.map (favorableWeight b)).prod = (2 : ℝ) ^ w.count b := by
  induction w with
  | nil => simp
  | cons i w ih =>
    by_cases h : i = b <;> simp [h, favorableWeight, ih, pow_succ, mul_comm]

/-- A favorable branch has enough log growth after paying the sum of
    inverse prefix products along its finite word. -/
theorem interiorBms_normalizedGrowth (b : Bool) (U : InteriorBms) {n : ℕ} (w : Word n) :
    let Y := if b then overlapLogDepth else capacityLogDepth
    (2 : ℝ) ^ (List.ofFn w).count b * (Y U - normalizedPathLoss (favorableWeight b) (List.ofFn w)) ≤
      Y (interiorBms_path U w) := by
  let Y := if b then overlapLogDepth else capacityLogDepth
  have hStep (V : InteriorBms) (i : Bool) : favorableWeight b i * Y V - 1 ≤ Y (interiorBms_step V i) := by
    cases b <;> cases i <;> simp only [Y, favorableWeight, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
    · exact capacityLogDepth_step V false
    · exact capacityLogDepth_step V true
    · exact overlapLogDepth_step V false
    · exact overlapLogDepth_step V true
  have h := normalizedPath_amplification (favorableWeight b) (favorableWeight_ge_one b)
    interiorBms_step Y 1 zero_le_one hStep U (List.ofFn w)
  simpa only [favorableWeight_prod, one_mul, interiorBms_path, Y] using h

/-- The finite bad event for the rescaled branch loss has probability at
    most η at any tested suffix depth. -/
theorem favorableRate_normalizedLoss_badFraction (b : Bool) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    wordEventFraction (fun w : Word n => 4 / η ≤ normalizedPathLoss (favorableWeight b) (List.ofFn w)) ≤ η := by
  classical
  let L (w : Word n) := normalizedPathLoss (favorableWeight b) (List.ofFn w)
  have hNonneg (w : List Bool) : 0 ≤ normalizedPathLoss (favorableWeight b) w := by
    induction w with
    | nil => simp [normalizedPathLoss]
    | cons i w ih =>
      have ha := zero_le_one.trans (favorableWeight_ge_one b i)
      simp only [normalizedPathLoss]
      positivity
  have hReciprocal : (∑ i : Bool, (favorableWeight b i)⁻¹) / (Fintype.card Bool : ℝ) = 3 / 4 := by
    cases b <;> norm_num [favorableWeight, Fintype.sum_bool, Fintype.card_bool]
  have hMean := normalizedPath_expected_loss_le (favorableWeight b) (favorableWeight_ge_one b) n
    (by rw [hReciprocal]; norm_num)
  rw [hReciprocal, Fintype.card_bool] at hMean
  have hMean' : (∑ w : Word n, L w) ≤ 4 * (2 : ℝ) ^ n := by
    convert hMean using 1
    norm_num
    ring
  let A := Finset.univ.filter fun w : Word n => 4 / η ≤ L w
  have hS : (A.card : ℝ) * (4 / η) ≤ 4 * (2 : ℝ) ^ n := by
    calc
      _ = ∑ _w ∈ A, (4 / η : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ w ∈ A, L w := Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
      _ ≤ ∑ w : Word n, L w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => hNonneg (List.ofFn w)
      _ ≤ _ := hMean'
  have hProd : (A.card : ℝ) ≤ η * (2 : ℝ) ^ n := by
    have hh := mul_le_mul_of_nonneg_right hS hη.le
    have he : ((A.card : ℝ) * (4 / η)) * η = 4 * (A.card : ℝ) := by field_simp [hη.ne']
    rw [he] at hh
    linarith only [hh, show (4 * (2 : ℝ) ^ n) * η = 4 * (η * (2 : ℝ) ^ n) by ring]
  change (A.card : ℝ) / (2 : ℝ) ^ n ≤ η
  exact (div_le_iff₀ (by positivity)).mpr hProd

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
