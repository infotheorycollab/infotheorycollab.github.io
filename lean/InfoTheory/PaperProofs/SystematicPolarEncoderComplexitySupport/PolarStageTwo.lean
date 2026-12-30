import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarCoinTail
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarEndpointTail
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarTwoStage

/-! A fair polar suffix improves a sufficiently small endpoint score with high probability. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem polarEndpoint_fraction_le {Channel : Type*} (grow square : Channel → Channel)
    (score : Channel → ℝ) (hscore : ∀ U, 0 ≤ score U) (hgrow : ∀ U, score (grow U) ≤ 2 * score U)
    (hsquare : ∀ U, score (square U) ≤ score U ^ 2) (U : Channel) (n : ℕ) {m M : ℝ}
    (hm : 2 ≤ m) (hM : m + 2 ≤ M) (hn : 12 * InfoTheory.log2 (2 * M) ≤ n)
    (hU : score U ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    wordEventFraction (fun w : Word n => Real.exp (-M * Real.log 2) ≤
      score (syntheticPrefix grow square U (List.ofFn w))) ≤ 1 / (4 * m ^ 2) := by
  apply (wordEventFraction_mono (larger := fun w : Word n => (plusCount w : ℝ) ≤ InfoTheory.log2 M) ?_).trans
    (plusCount_log_tail n hm hM hn)
  intro w hbad
  by_contra! hw
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM0 : 0 < M := by linarith
  have hpow : M < (2 : ℝ) ^ plusCount w := by
    unfold InfoTheory.log2 at hw
    have h := (div_lt_iff₀ hlog).1 hw
    apply (Real.log_lt_log_iff hM0 (by positivity)).mp
    rw [Real.log_pow]
    exact h
  have hbound := polarEndpoint_small grow square score hscore hgrow hsquare U (List.ofFn w)
    (by simpa using hU)
  rw [← plusCount_eq_list_count] at hbound
  have hstep : (1 / 2 : ℝ) ^ (2 ^ plusCount w : ℕ) < Real.exp (-M * Real.log 2) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div],
      ← Real.exp_nat_mul]
    apply Real.exp_lt_exp.mpr
    push_cast
    nlinarith only [mul_lt_mul_of_pos_right hpow hlog]
  exact (not_lt_of_ge hbad) (hbound.trans_lt hstep)

private def flipPolarWord (n : ℕ) : Word n ≃ Word n where
  toFun w := fun i => !(w i)
  invFun w := fun i => !(w i)
  left_inv w := funext fun i => Bool.not_not (w i)
  right_inv w := funext fun i => Bool.not_not (w i)

private theorem polarStageTwo_swap {Channel : Type*} (grow square : Channel → Channel)
    (U : Channel) (w : List Bool) :
    syntheticPrefix grow square U (w.map Bool.not) = syntheticPrefix square grow U w := by
  induction w generalizing U with
  | nil => rfl
  | cons b w ih => cases b <;> simp [syntheticPrefix, ih]

theorem polarEndpoint_fraction_le_swapped {Channel : Type*} (square grow : Channel → Channel)
    (score : Channel → ℝ) (hscore : ∀ U, 0 ≤ score U) (hgrow : ∀ U, score (grow U) ≤ 2 * score U)
    (hsquare : ∀ U, score (square U) ≤ score U ^ 2) (U : Channel) (n : ℕ) {m M : ℝ}
    (hm : 2 ≤ m) (hM : m + 2 ≤ M) (hn : 12 * InfoTheory.log2 (2 * M) ≤ n)
    (hU : score U ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    wordEventFraction (fun w : Word n => Real.exp (-M * Real.log 2) ≤
      score (syntheticPrefix square grow U (List.ofFn w))) ≤ 1 / (4 * m ^ 2) := by
  let event := fun w : Word n => Real.exp (-M * Real.log 2) ≤
    score (syntheticPrefix grow square U (List.ofFn w))
  have hflip (w : Word n) : event (flipPolarWord n w) ↔ Real.exp (-M * Real.log 2) ≤
      score (syntheticPrefix square grow U (List.ofFn w)) := by
    change (Real.exp (-M * Real.log 2) ≤ score (syntheticPrefix grow square U (List.ofFn (Bool.not ∘ w)))) ↔ _
    rw [← List.map_ofFn, polarStageTwo_swap]
  have he := wordEventFraction_equiv (flipPolarWord n) event
  simp_rw [hflip] at he
  rw [he]
  exact polarEndpoint_fraction_le grow square score hscore hgrow hsquare U n hm hM hn hU

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
