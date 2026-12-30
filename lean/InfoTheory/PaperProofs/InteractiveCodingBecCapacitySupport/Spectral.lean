import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RunCount

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

private theorem runPotential {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (s : Fin n → Bool) :
    meanRuns (hε := hε) (hε' := hε') s + ε ^ n / 2 +
        meanLast (hε := hε) (hε' := hε') s ^ 2 / 4 ≤
      1 / 2 + n * ((1 - ε) / (1 + ε)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < 1 + ε := by linarith
    have hstep (v p : ℝ) (b : Bool) :
        (1 - ε) * (1 + p - speakerSign b * v) / 2 + ε * p / 2 +
            (ε * v + (1 - ε) * speakerSign b) ^ 2 / 4 =
          p / 2 + v ^ 2 / 4 + (1 - ε) / (1 + ε) -
            (1 - ε) / (1 + ε) * ((1 + ε) * v + (1 - ε) * speakerSign b) ^ 2 / 4 := by
      cases b <;> simp only [speakerSign, Bool.false_eq_true, ↓reduceIte] <;>
        field_simp [hp.ne'] <;> ring
    have hinc :
        meanRuns (hε := hε) (hε' := hε') s + ε ^ (n + 1) / 2 +
            meanLast (hε := hε) (hε' := hε') s ^ 2 / 4 ≤
          meanRuns (hε := hε) (hε' := hε') (Fin.init s) + ε ^ n / 2 +
            meanLast (hε := hε) (hε' := hε') (Fin.init s) ^ 2 / 4 +
            (1 - ε) / (1 + ε) := by
      conv_lhs =>
        rw [← Fin.snoc_init_self s, meanRuns_snoc, meanLast_snoc, pow_succ]
      have hsq := mul_nonneg (div_nonneg (sub_nonneg.mpr hε') hp.le)
        (sq_nonneg ((1 + ε) * meanLast (hε := hε) (hε' := hε') (Fin.init s) +
          (1 - ε) * speakerSign (s (Fin.last n))))
      linarith only [hstep (meanLast (hε := hε) (hε' := hε') (Fin.init s)) (ε ^ n)
        (s (Fin.last n)), hsq]
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith only [hinc, ih (Fin.init s)]

/-- The expected number of maximal runs in any fixed schedule restricted to the
independently delivered slots satisfies the manuscript's spectral bound. -/
theorem spectral_run_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (s : Fin n → Bool) :
    maskExpect ε hε.le hε'.le (fun e => runCount (deliveredSpeakers s e)) ≤
      1 + n * (1 - ε) / (1 + ε) := by
  change meanRuns (hε := hε.le) (hε' := hε'.le) s ≤ _
  rw [mul_div_assoc]
  linarith only [runPotential hε.le hε'.le s, pow_nonneg hε.le n,
    sq_nonneg (meanLast (hε := hε.le) (hε' := hε'.le) s)]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
