import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RunCount

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

def alternate (n : ℕ) : Bool := decide (n % 2 = 1)

def alternatingSchedule (n : ℕ) : Fin n → Bool := fun i => alternate i.val

private theorem alternating_snoc (n : ℕ) :
    Fin.snoc (alternatingSchedule n) (alternate n) = alternatingSchedule (n+1) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [alternatingSchedule]
  · simp [alternatingSchedule]

private theorem alternate_succ (n : ℕ) : alternate (n+1) = !alternate n := by
  unfold alternate
  by_cases hn : n % 2 = 1
  · have h' : ¬ (n+1) % 2 = 1 := by omega
    simp [hn, h']
  · have h' : (n+1) % 2 = 1 := by omega
    simp [hn, h']

private theorem speakerSign_neg (b : Bool) : speakerSign (!b) = -speakerSign b := by
  cases b <;> norm_num [speakerSign]

private theorem speakerSign_sq (b : Bool) : speakerSign b ^ 2 = 1 := by
  cases b <;> norm_num [speakerSign]

variable {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)

private theorem alternating_phase_mean (n : ℕ) :
    speakerSign (alternate n) * meanLast (hε := hε) (hε' := hε') (alternatingSchedule n) =
      -(1-ε)/(1+ε) * (1-(-ε)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hσ := speakerSign_sq (alternate n)
    calc
      _ = -ε * (speakerSign (alternate n) *
           meanLast (hε := hε) (hε' := hε') (alternatingSchedule n)) - (1-ε) := by
        rw [← alternating_snoc, meanLast_snoc, alternate_succ, speakerSign_neg]
        linear_combination -(1-ε) * hσ
      _ = _ := by
        rw [ih, pow_succ]
        field_simp [show 1 + ε ≠ 0 by positivity]
        ring

theorem alternating_mean_lower (n : ℕ) :
    n * ((1-ε)/(1+ε)) ≤
      meanRuns (hε := hε) (hε' := hε') (alternatingSchedule n) := by
  have hd : 0 < 1+ε := by positivity
  have hq : 0 ≤ 1-ε := sub_nonneg.mpr hε'
  have hfrac := div_nonneg hq hd.le
  have hfrac' : (1-ε)/(1+ε) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (-ε)^n ≤ ε^n := by
      exact (le_abs_self _).trans_eq (by rw [abs_pow, abs_neg, abs_of_nonneg hε])
    have hcor : 0 ≤ ε^n - ((1-ε)/(1+ε)) * (-ε)^n :=
      sub_nonneg.mpr (calc
        _ ≤ ((1-ε)/(1+ε)) * ε^n := mul_le_mul_of_nonneg_left hpow hfrac
        _ ≤ 1 * ε^n := mul_le_mul_of_nonneg_right hfrac' (pow_nonneg hε _)
        _ = _ := one_mul _)
    have hinc : (1-ε)/(1+ε) ≤
        (1-ε) * (1 + ε^n - (-(1-ε)/(1+ε) * (1-(-ε)^n))) / 2 := by
      calc
        _ = (1-ε) * (1 + (1-ε)/(1+ε)) / 2 := by field_simp; ring
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left (by rw [neg_div]; linarith only [hcor]) hq
    rw [← alternating_snoc, meanRuns_snoc, alternating_phase_mean]
    push_cast
    linarith only [ih,hinc]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
