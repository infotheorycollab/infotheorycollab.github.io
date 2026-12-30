import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.Sign
import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.DeltaZero

/-!
# Lemma 7, sign statements (packaged)

For `m ∈ [-1,1]^n` with `‖m‖² = v ∈ [2.1, 4.74]`: `M(v, w) ≥ 0`; `M ≥ 1.52 · 10⁻⁶` off
`(2.986, 3.014)`; and `M = 0` forces `v = 3` and `m` to have three coordinates in `{±1}` and
all others zero.
-/

open Real

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- **Lemma 7, sign statements.** -/
theorem lemma8_sign {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ 1) {v : ℝ}
    (hv : ∑ i, m i ^ 2 = v) (h1 : 21 / 10 ≤ v) (h2 : v ≤ 474 / 100) :
    0 ≤ Mvw v (fun i => αv v * m i) ∧
      ((v ≤ 2986 / 1000 ∨ 3014 / 1000 ≤ v) →
        (152 / 100000000 : ℝ) ≤ Mvw v (fun i => αv v * m i)) ∧
      (Mvw v (fun i => αv v * m i) = 0 → v = 3 ∧
        ∃ I : Finset (Fin n), I.card = 3 ∧ (∀ i ∈ I, |m i| = 1) ∧ ∀ i ∉ I, m i = 0) := by
  obtain ⟨hM0, hMm, hMid⟩ := rescaled_sign m hm hv h1 h2
  refine ⟨hM0, hMm, fun hM => ?_⟩
  have hmid : 2986 / 1000 < v ∧ v < 3014 / 1000 := by
    by_contra h
    rw [not_and_or] at h
    push_neg at h
    have := hMm h
    linarith
  have hΔ0 := hMid hmid.1.le hmid.2.le
  have hpi := Real.pi_pos
  have hb0 : 0 ≤ (v - 3) ^ 2 / (32 * (v + 1)) := div_nonneg (sq_nonneg _) (by linarith)
  have hK0 : 0 < (v + 1) / (96 * π) := div_pos (by linarith) (by positivity)
  have hKΔ : 0 ≤ (v + 1) / (96 * π) * Δw (fun i => αv v * m i) := mul_nonneg hK0.le hΔ0
  have hMdef : Mvw v (fun i => αv v * m i) = (v - 3) ^ 2 / (32 * (v + 1)) +
      (v + 1) / (96 * π) * Δw (fun i => αv v * m i) := rfl
  have hb : (v - 3) ^ 2 / (32 * (v + 1)) = 0 := by linarith
  have hv3 : v = 3 := by
    rw [div_eq_zero_iff] at hb
    rcases hb with h | h
    · have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp h
      linarith
    · linarith
  refine ⟨hv3, ?_⟩
  have hKz : (v + 1) / (96 * π) * Δw (fun i => αv v * m i) = 0 := by linarith
  have hΔz : Δw (fun i => αv v * m i) = 0 := (mul_eq_zero.mp hKz).resolve_left hK0.ne'
  have hα1 : αv v = 1 := by rw [hv3, αv]; norm_num
  have hw : (fun i => αv v * m i) = m := by funext i; rw [hα1, one_mul]
  rw [hw] at hΔz
  exact delta_zero_struct m hm (by rw [hv, hv3]) hΔz.le

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
