import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.TwoCopy
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.CitedInputs
import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.TwoCopyWitness

/-!
# Theorem 1, Theorem 2 and Corollary 1 of the paper
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Real

/-- `D_*(p) = 1 - (p + √((1-p) Q(p)))²`. -/
def Dstar (p : ℝ) : ℝ := 1 - (p + Real.sqrt ((1 - p) * Qp p)) ^ 2

/-- **Theorem 2(1).** For `p ≥ 3/5`, `E₁(p, D) = A(p, D)` for every `D ≥ 0`. -/
theorem thm2_part1 {p D : ℝ} (hp : 3 / 5 ≤ p) (hp1 : p < 1) (hD : 0 ≤ D) :
    E1 p D = dampingCurve p D :=
  le_antisymm (E1_le_dampingCurve (by linarith) hp1 hD)
    (dampingCurve_le_E1 (by linarith) hp1 hD (Or.inl hp))

theorem Qp_pos {p : ℝ} (hp35 : p < 3 / 5) : 0 < Qp p := by unfold Qp; nlinarith

/-- **Theorem 2(2).** For `1/2 ≤ p < 3/5`, `E₁(p, D) = A(p, D)` for `0 ≤ D ≤ D_*(p)`. -/
theorem thm2_part2 {p D : ℝ} (hp : 1 / 2 ≤ p) (hp35 : p < 3 / 5) (hD : 0 ≤ D)
    (hDs : D ≤ Dstar p) : E1 p D = dampingCurve p D := by
  have hp1 : p < 1 := by linarith
  refine le_antisymm (E1_le_dampingCurve hp hp1 hD)
    (dampingCurve_le_E1 hp hp1 hD (Or.inr ⟨hp35, fun _ => ?_⟩))
  have hr : 0 < 1 - p := by linarith
  have hQ := Qp_pos hp35
  set t := Real.sqrt ((1 - p) * Qp p)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = (1 - p) * Qp p := Real.sq_sqrt (by positivity)
  have hz : p + t ≤ Real.sqrt (1 - D) := Real.le_sqrt_of_sq_le (by unfold Dstar at hDs; linarith)
  unfold dampingPopulation
  rw [le_div_iff₀ hr]
  nlinarith

/-- **Theorem 2(2), numerical part.** `Q(1/2) = 118/525` and `0.302386 < D_*(1/2) < 0.302387`. -/
theorem thm2_half_values :
    Qp (1 / 2) = 118 / 525 ∧ (302386 / 10 ^ 6 : ℝ) < Dstar (1 / 2) ∧
      Dstar (1 / 2) < 302387 / 10 ^ 6 := by
  have hQ : Qp (1 / 2) = 118 / 525 := by unfold Qp; norm_num
  have e : (1 - 1 / 2 : ℝ) * (118 / 525) = 59 / 525 := by norm_num
  have hlo : (33523268 / 10 ^ 8 : ℝ) < Real.sqrt (59 / 525) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt (59 / 525) < 33523269 / 10 ^ 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨hQ, ?_, ?_⟩ <;> unfold Dstar <;> rw [hQ, e] <;> nlinarith

/-- `E₁(1/2, 3/10) = h(2(√(7/10) - 1/2)²)`. -/
theorem E1_half_3_10 : E1 (1 / 2) (3 / 10) = binaryEntropy (2 * (Real.sqrt (7 / 10) - 1 / 2) ^ 2) := by
  have hD : (3 / 10 : ℝ) ≤ Dstar (1 / 2) := by
    have := (thm2_half_values).2.1; linarith
  rw [thm2_part2 (le_refl _) (by norm_num) (by norm_num) hD, dampingCurve, if_pos (by norm_num),
    dampingPopulation]
  congr 1
  rw [show (1 : ℝ) - 3 / 10 = 7 / 10 by norm_num]
  field_simp <;> ring

/-- The two-copy witness at `p = 1/2`, `D = 3/10`. -/
theorem E2_half_3_10 :
    Eq (1 / 2) 2 (3 / 10) ≤ 1 + binaryEntropy (2 * (Real.sqrt (2 / 5) - 1 / 2) ^ 2) := by
  set ℓ := 2 * Real.sqrt (2 / 5) - 1
  have hs : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have hlo : (6 / 10 : ℝ) < Real.sqrt (2 / 5) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt (2 / 5) < 7 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : ℓ ^ 2 ≤ 1 := by simp only [ℓ]; nlinarith
  have hD : (1 - ((1 + ℓ) / 2) ^ 2) / 2 = 3 / 10 := by simp only [ℓ]; nlinarith
  have hq : ℓ ^ 2 / 2 = 2 * (Real.sqrt (2 / 5) - 1 / 2) ^ 2 := by simp only [ℓ]; ring
  have := E2_half_le ℓ h1
  rwa [hD, hq] at this

/-- **Theorem 1.** Given the cited achievability theorem,
`R_Q(1/2, 3/10) ≤ E₂(1/2, 3/10)/2 < 0.609652 < 0.634 < E₁(1/2, 3/10)`. -/
theorem thm1 (hDHW : DHWAchievability) :
    RQ (qw (1 / 2)) (3 / 10) ≤ Eq (1 / 2) 2 (3 / 10) / 2 ∧
      Eq (1 / 2) 2 (3 / 10) / 2 < 609652 / 10 ^ 6 ∧
      (609652 / 10 ^ 6 : ℝ) < 634 / 1000 ∧ (634 / 1000 : ℝ) < E1 (1 / 2) (3 / 10) := by
  have hw0 := qw_nonneg (p := 1 / 2) (by norm_num) (by norm_num)
  have hR := hDHW (Fin 2) (qw (1 / 2)) hw0 (sum_qw' _) 2 (by norm_num) (3 / 10) (by norm_num)
    (by norm_num)
  have hE2 : Eq (1 / 2) 2 (3 / 10) / 2 < 609652 / 10 ^ 6 :=
    lt_of_le_of_lt (by have := E2_half_3_10; linarith) twoCopy_amplitudeDamping_rate_bound
  refine ⟨by show RQ (qw (1 / 2)) (3 / 10) ≤ Ek (qw (1 / 2)) 2 (3 / 10) / 2; simpa using hR,
    hE2, by norm_num, ?_⟩
  rw [E1_half_3_10]
  linarith [h_q_3_10_bounds.1]

/-- **Corollary 1.** Given the cited achievability theorem,
`R_Q ≤ E₂/2 < 0.609652 < 0.772178 < E₁(1/2, 3/10) < 0.772179`, and the gap exceeds `0.162526`. -/
theorem cor1 (hDHW : DHWAchievability) :
    RQ (qw (1 / 2)) (3 / 10) ≤ Eq (1 / 2) 2 (3 / 10) / 2 ∧
      Eq (1 / 2) 2 (3 / 10) / 2 < 609652 / 10 ^ 6 ∧
      (772178 / 10 ^ 6 : ℝ) < E1 (1 / 2) (3 / 10) ∧ E1 (1 / 2) (3 / 10) < 772179 / 10 ^ 6 ∧
      (162526 / 10 ^ 6 : ℝ) < E1 (1 / 2) (3 / 10) - Eq (1 / 2) 2 (3 / 10) / 2 := by
  obtain ⟨h1, h2, -, -⟩ := thm1 hDHW
  rw [E1_half_3_10]
  obtain ⟨hl, hu⟩ := h_q_3_10_bounds
  exact ⟨h1, h2, hl, hu, by linarith⟩

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
