import InfoTheory.PaperProofs.CarbonCopyingDirtyPaperSupport.Profile

/-!
# Single-letter optimizations (Lemma 2 of the paper)

`PhiK` is the converse functional `Φ_K(q, ρ)` of equation (PhiK) and `LambdaK` the achievable
rate `Λ_K(d, t)` of equation (LK), both in bits.
-/

open Real Set

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

/-- `Φ_K(q, ρ)` (bits). -/
noncomputable def PhiK (K : ℕ) (P N q ρ : ℝ) : ℝ :=
  1 / 2 * logb 2 (P + N + ((K : ℝ) - 1) / K * q)
    - ((K : ℝ) - 1) / (2 * K) * logb 2 (q + N * (1 - ρ))
    - 1 / (2 * (K : ℝ)) * logb 2 (N * (1 + ((K : ℝ) - 1) * ρ))

/-- `Λ_K(d, t)` (bits). -/
noncomputable def LambdaK (K : ℕ) (P N d t : ℝ) : ℝ :=
  1 / 2 * logb 2 ((P + N + d) / (N + t + d)) + 1 / (2 * (K : ℝ)) * logb 2 (1 + t / N)

section
variable {K : ℕ} {P N : ℝ}

lemma logb_two_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logb 2 (x / y) = logb 2 x - logb 2 y := logb_div hx.ne' hy.ne'

lemma logb_two_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logb 2 (x * y) = logb 2 x + logb 2 y := logb_mul hx.ne' hy.ne'

/-- Lemma 2(1): the saddle point `(q*, ρ*)` of `Φ_K` attains `F_K(d)`. -/
theorem PhiK_saddle (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) {r : ℝ} (hr : 0 < r) :
    (0 < min r (K * (P + N)) ∧ min r (K * (P + N)) ≤ r) ∧
    (0 < min 1 (min r (K * (P + N)) / (K * N)) ∧ min 1 (min r (K * (P + N)) / (K * N)) ≤ 1) ∧
    PhiK K P N (min r (K * (P + N))) (min 1 (min r (K * (P + N)) / (K * N)))
      = FK K P N (((K : ℝ) - 1) / K * r) := by
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  have hKT : 0 < (K : ℝ) * (P + N) := by positivity
  have hKN : 0 < (K : ℝ) * N := by positivity
  have hq0 : 0 < min r (K * (P + N)) := lt_min hr hKT
  refine ⟨⟨hq0, min_le_left _ _⟩, ⟨lt_min one_pos (by positivity), min_le_left _ _⟩, ?_⟩
  set d := ((K : ℝ) - 1) / K * r with hd
  rcases le_or_gt r (K * N) with hrN | hrN
  · -- low branch
    have hqs : min r (K * (P + N)) = r := min_eq_left (by nlinarith)
    have hrho : min 1 (r / (K * N)) = r / (K * N) :=
      min_eq_right ((div_le_one hKN).mpr hrN)
    rw [hqs, hrho]
    have hdle : d ≤ ((K : ℝ) - 1) * N := by
      rw [hd, div_mul_eq_mul_div, div_le_iff₀ h0]; nlinarith
    have hdpos : 0 < d := by positivity
    unfold FK fkLow PhiK
    rw [if_pos hdle]
    have e1 : r + N * (1 - r / (K * N)) = N + d := by rw [hd]; field_simp; try ring
    have e2 : N * (1 + ((K : ℝ) - 1) * (r / (K * N))) = N + d := by rw [hd]; field_simp; try ring
    rw [e1, e2, ← hd, logb_two_div (by positivity) (by positivity)]
    field_simp
    ring
  · rcases lt_or_ge r (K * (P + N)) with hrT | hrT
    · -- middle branch
      have hqs : min r (K * (P + N)) = r := min_eq_left hrT.le
      have hrho : min 1 (r / (K * N)) = 1 :=
        min_eq_left ((one_le_div hKN).mpr hrN.le)
      rw [hqs, hrho]
      have hdgt : ¬ d ≤ ((K : ℝ) - 1) * N := by
        rw [not_le, hd, div_mul_eq_mul_div, lt_div_iff₀ h0]; nlinarith
      have hdlt : d < ((K : ℝ) - 1) * (P + N) := by
        rw [hd, div_mul_eq_mul_div, div_lt_iff₀ h0]; nlinarith
      unfold FK fkMid PhiK
      rw [if_neg hdgt, if_pos hdlt]
      have e1 : r + N * (1 - 1) = r := by ring
      have e2 : N * (1 + ((K : ℝ) - 1) * 1) = K * N := by ring
      have e3 : (K : ℝ) * d / ((K : ℝ) - 1) = r := by rw [hd]; field_simp
      rw [e1, e2, e3, ← hd]
    · -- time-sharing branch
      have hqs : min r (K * (P + N)) = K * (P + N) := min_eq_right hrT
      have hrho : min 1 ((K : ℝ) * (P + N) / (K * N)) = 1 :=
        min_eq_left ((one_le_div hKN).mpr (by nlinarith))
      rw [hqs, hrho]
      have hdgt : ¬ d ≤ ((K : ℝ) - 1) * N := by
        rw [not_le, hd, div_mul_eq_mul_div, lt_div_iff₀ h0]; nlinarith
      have hdge : ¬ d < ((K : ℝ) - 1) * (P + N) := by
        rw [not_lt, hd, div_mul_eq_mul_div, le_div_iff₀ h0]; nlinarith
      unfold FK fkTS PhiK
      rw [if_neg hdgt, if_neg hdge]
      have e0 : P + N + ((K : ℝ) - 1) / K * (K * (P + N)) = K * (P + N) := by field_simp; try ring
      have e1 : (K : ℝ) * (P + N) + N * (1 - 1) = K * (P + N) := by ring
      have e2 : N * (1 + ((K : ℝ) - 1) * 1) = K * N := by ring
      rw [e0, e1, e2, logb_two_mul h0 (by positivity), logb_two_mul h0 hN,
        logb_two_div (by positivity) hN]
      field_simp
      ring

/-- Lemma 2(2): `Φ_K(q, ρ) ≥ ½ log₂((T + d_q)/(N + d_q))` for every admissible `ρ`. -/
theorem PhiK_ge (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) {q ρ : ℝ} (hq : 0 < q)
    (hρ1 : -1 / ((K : ℝ) - 1) < ρ) (hρ2 : ρ ≤ 1) :
    1 / 2 * logb 2 ((P + N + ((K : ℝ) - 1) / K * q) / (N + ((K : ℝ) - 1) / K * q))
      ≤ PhiK K P N q ρ := by
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  set dq := ((K : ℝ) - 1) / K * q with hdq
  have hdq0 : 0 < dq := by positivity
  have hx : 0 < N * (1 + ((K : ℝ) - 1) * ρ) := by
    have : -1 < ((K : ℝ) - 1) * ρ := by
      rw [div_lt_iff₀ h1] at hρ1; linarith
    have : 0 < 1 + ((K : ℝ) - 1) * ρ := by linarith
    positivity
  have hy : 0 < q + N * (1 - ρ) := by
    have : 0 ≤ 1 - ρ := by linarith
    positivity
  -- weighted AM-GM through concavity of `log`
  have hw1 : (0 : ℝ) ≤ 1 / K := by positivity
  have hw2 : (0 : ℝ) ≤ ((K : ℝ) - 1) / K := by positivity
  have hsum : (1 : ℝ) / K + ((K : ℝ) - 1) / K = 1 := by field_simp; try ring
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) hw1 hw2 hsum
  simp only [smul_eq_mul] at hconc
  have hmean : 1 / (K : ℝ) * (N * (1 + ((K : ℝ) - 1) * ρ)) + ((K : ℝ) - 1) / K * (q + N * (1 - ρ))
      = N + dq := by rw [hdq]; field_simp; try ring
  rw [hmean] at hconc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : PhiK K P N q ρ - 1 / 2 * logb 2 ((P + N + dq) / (N + dq)) =
      (Real.log (N + dq) - (1 / (K : ℝ) * Real.log (N * (1 + ((K : ℝ) - 1) * ρ))
        + ((K : ℝ) - 1) / K * Real.log (q + N * (1 - ρ)))) / (2 * Real.log 2) := by
    unfold PhiK
    rw [← hdq, logb_two_div (by positivity) (by positivity)]
    simp only [Real.logb]
    field_simp
    ring
  have : 0 ≤ PhiK K P N q ρ - 1 / 2 * logb 2 ((P + N + dq) / (N + dq)) := by
    rw [key]; apply div_nonneg (by linarith) (by positivity)
  linarith

/-- Lemma 2(2), equality case: at `ρ = q/(KN)` (`q ≤ KN`) the bound is attained. -/
theorem PhiK_eq_at (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) {q : ℝ} (hq : 0 < q) :
    PhiK K P N q (q / (K * N)) =
      1 / 2 * logb 2 ((P + N + ((K : ℝ) - 1) / K * q) / (N + ((K : ℝ) - 1) / K * q)) := by
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  set dq := ((K : ℝ) - 1) / K * q with hdq
  have hdq0 : 0 < dq := by positivity
  unfold PhiK
  have e1 : q + N * (1 - q / (K * N)) = N + dq := by rw [hdq]; field_simp; try ring
  have e2 : N * (1 + ((K : ℝ) - 1) * (q / (K * N))) = N + dq := by rw [hdq]; field_simp; try ring
  rw [e1, e2, ← hdq, logb_two_div (by positivity) (by positivity)]
  field_simp
  ring

/-- Lemma 2(3): the time-sharing/DPC split `t*` attains `F_K(d)`. -/
theorem LambdaK_opt (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) {d : ℝ} (hd : 0 ≤ d) :
    (0 ≤ min P (max 0 (d / ((K : ℝ) - 1) - N)) ∧ min P (max 0 (d / ((K : ℝ) - 1) - N)) ≤ P) ∧
    LambdaK K P N d (min P (max 0 (d / ((K : ℝ) - 1) - N))) = FK K P N d := by
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  refine ⟨⟨le_min hP.le (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  rcases le_or_gt d (((K : ℝ) - 1) * N) with hlow | hlow
  · have hm : max 0 (d / ((K : ℝ) - 1) - N) = 0 := by
      apply max_eq_left
      have : d / ((K : ℝ) - 1) ≤ N := by rw [div_le_iff₀ h1]; linarith
      linarith
    rw [hm, min_eq_right hP.le]
    unfold LambdaK FK fkLow
    rw [if_pos hlow]
    simp
  · rcases lt_or_ge d (((K : ℝ) - 1) * (P + N)) with hmid | hmid
    · have hpos : 0 < d / ((K : ℝ) - 1) - N := by
        have : N < d / ((K : ℝ) - 1) := by rw [lt_div_iff₀ h1]; linarith
        linarith
      have hm : max 0 (d / ((K : ℝ) - 1) - N) = d / ((K : ℝ) - 1) - N := max_eq_right hpos.le
      have hltP : d / ((K : ℝ) - 1) - N < P := by
        have : d / ((K : ℝ) - 1) < P + N := by rw [div_lt_iff₀ h1]; linarith
        linarith
      rw [hm, min_eq_right hltP.le]
      have hd0 : 0 < d := by nlinarith
      unfold LambdaK FK fkMid
      rw [if_neg (not_le.mpr hlow), if_pos hmid]
      have e1 : N + (d / ((K : ℝ) - 1) - N) + d = (K : ℝ) * d / ((K : ℝ) - 1) := by
        field_simp; try ring
      have e2 : 1 + (d / ((K : ℝ) - 1) - N) / N = (K : ℝ) * d / ((K : ℝ) - 1) / ((K : ℝ) * N) := by
        field_simp; try ring
      have hY : 0 < (K : ℝ) * d / ((K : ℝ) - 1) := by positivity
      have hZ : 0 < (K : ℝ) * N := by positivity
      rw [e1, e2, logb_two_div (x := P + N + d) (y := (K : ℝ) * d / ((K : ℝ) - 1)) (by positivity) hY,
        logb_two_div (x := (K : ℝ) * d / ((K : ℝ) - 1)) (y := (K : ℝ) * N) hY hZ]
      generalize logb 2 (P + N + d) = A
      generalize logb 2 ((K : ℝ) * d / ((K : ℝ) - 1)) = B
      generalize logb 2 ((K : ℝ) * N) = C
      field_simp
      ring
    · have hge : P ≤ d / ((K : ℝ) - 1) - N := by
        have : P + N ≤ d / ((K : ℝ) - 1) := by rw [le_div_iff₀ h1]; linarith
        linarith
      have hm : max 0 (d / ((K : ℝ) - 1) - N) = d / ((K : ℝ) - 1) - N :=
        max_eq_right (by linarith)
      rw [hm, min_eq_left hge]
      have hd0 : 0 < d := by nlinarith
      unfold LambdaK FK fkTS
      rw [if_neg (not_le.mpr hlow), if_neg (not_lt.mpr hmid)]
      have e1 : (P + N + d) / (N + P + d) = 1 := by
        rw [div_eq_one_iff_eq (by positivity)]; ring
      have e2 : 1 + P / N = (P + N) / N := by field_simp; try ring
      rw [e1, e2]
      simp

end

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
