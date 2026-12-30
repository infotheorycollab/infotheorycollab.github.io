import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GeomAndShortening

/-! Tail thresholds with a logarithmic reserve for finite-block expurgation. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- The standard Gaussian tail decreases strictly since every open interval
of positive length has positive Gaussian probability. -/
theorem Q_tail_strictAnti : StrictAnti Q_tail := by
  intro a b hab
  let ν : Measure ℝ := gaussianReal 0 1
  letI : ν.IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hPos : 0 < ν.real (Ioo a b) :=
    ENNReal.toReal_pos (isOpen_Ioo.measure_pos ν (nonempty_Ioo.mpr hab)).ne' (measure_ne_top _ _)
  have hDisj : Disjoint (Ioo a b) (Ici b) := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    exact (not_le_of_gt hz.2) hz'
  have hSub : Ioo a b ∪ Ici b ⊆ Ici a := by
    intro z hz
    rcases hz with hz | hz
    · exact hz.1.le
    · exact hab.le.trans hz
  have hLe := measureReal_mono (μ := ν) hSub (measure_ne_top _ _)
  rw [measureReal_union hDisj measurableSet_Ici] at hLe
  change ν.real (Ici b) < ν.real (Ici a)
  linarith

/-- A logarithmic reserve in the negative log error ensures that the
standard Gaussian tail dominates a prescribed multiple of the error. -/
theorem exp_neg_mul_le_Q_tail_of_reserve {A c a K : ℝ}
    (hc : 0 < c) (ha : 0 ≤ a) (haK : a ≤ K)
    (hReserve : a ^ 2 / 2 ≤
      A - Real.log (c * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) * (1 + K))) :
    c * Real.exp (-A) ≤ Q_tail a := by
  have hπ : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hK : 0 ≤ K := ha.trans haK
  let C := c * Real.sqrt (2 * Real.pi) * Real.exp (3 / 2) * (1 + K)
  have hC : 0 < C := by dsimp [C]; positivity
  have hExp : C * Real.exp (-A) ≤ Real.exp (-(a ^ 2) / 2) := by
    rw [← Real.exp_log hC, ← Real.exp_add]
    change a ^ 2 / 2 ≤ A - Real.log C at hReserve
    exact Real.exp_le_exp.mpr (by linarith)
  have hDen : 0 < Real.sqrt (2 * Real.pi) * (1 + a) := by positivity
  refine le_trans ?_ (lemma1_gaussian_tail ha).1
  rw [div_mul_eq_mul_div, le_div_iff₀ hDen]
  calc
    _ ≤ (c * Real.exp (-A)) * (Real.sqrt (2 * Real.pi) * (1 + K)) := by
      gcongr
    _ = Real.exp (-3 / 2) * (C * Real.exp (-A)) := by
      have hE : Real.exp (-3 / 2) * Real.exp (3 / 2) = 1 := by
        rw [← Real.exp_add]
        norm_num
      unfold C
      calc
        _ = (Real.exp (-3 / 2) * Real.exp (3 / 2)) *
              ((c * Real.exp (-A)) * (Real.sqrt (2 * Real.pi) * (1 + K))) := by
          rw [hE, one_mul]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hExp (Real.exp_pos _).le

/-- With an a priori square-root threshold bound, the Gaussian logarithmic
reserve grows at most as (log(n+1)). -/
theorem gaussian_tail_reserve_logarithmic {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log (c * (1 + Real.sqrt (B * (n : ℝ)))) ≤ C * Real.log ((n : ℝ) + 1) := by
  let K := max 1 (c * (B + 2))
  have hK₁ : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hLogK : 0 ≤ Real.log K := Real.log_nonneg hK₁
  have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + Real.log K / Real.log 2, by positivity, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hBn : 0 ≤ B * (n : ℝ) := mul_nonneg hB (Nat.cast_nonneg n)
  have hS : Real.sqrt (B * (n : ℝ)) ≤ B * (n : ℝ) + 1 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (B * (n : ℝ))]
  have hLog : Real.log 2 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hTerm : c * (1 + Real.sqrt (B * (n : ℝ))) ≤ K * ((n : ℝ) + 1) := by
    calc
      _ ≤ c * ((B + 2) * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hS, mul_nonneg hB (Nat.cast_nonneg n)]) hc.le
      _ = (c * (B + 2)) * ((n : ℝ) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  calc
    _ ≤ Real.log (K * ((n : ℝ) + 1)) := Real.log_le_log (by positivity) hTerm
    _ = Real.log K + Real.log ((n : ℝ) + 1) := Real.log_mul hK.ne' (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hLog (div_nonneg hLogK hLog2.le)
      rw [div_mul_cancel₀ _ hLog2.ne'] at h
      linarith [h]

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
