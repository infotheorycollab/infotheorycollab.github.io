import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.CitedInputs

/-!
# Proof of the Fang–Huang two-cosine majorant (Lemma 1 of the paper)

`Φ(u) = u² - 1 + (4/π) cos(πu/2) - (2/(3π)) cos²(πu/2) ≥ 8 (|u| - 2)₊` for every real `u`
(Fang and Huang, arXiv:2610.40486v1, Lemma 2.3, inequality part).

Proof.  `Φ` is even, and the reflections `Φ(u) = Φ(4 - u) + 8(u - 2) = Φ(u - 4) + 8(u - 2)`
reduce `u ∈ [2, 6]` to `Φ ≥ 0` on `[0, 2]`; for `u ≥ 6` the inequality is crude.  On `[0, 2]`,
with `c = cos(πu/2)` and `3πΦ = 3π(u² - 1) + 12c - 2c²` (increasing in `c ≤ 3`):
* `u ∈ [0, 9/20]`: `c ≥ 1 - (πu/2)²/2`;
* `u ∈ [9/20, 1]`: `c = sin s`, `s = π(1-u)/2`, and `sin s ≥ s - s³/6`;
* `u ∈ [1, 2]`: `c = -sin s`, `s = π(u-1)/2`, and `0 ≤ sin s ≤ s`.
-/

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

open Real

/-- The Fang–Huang function `Φ`. -/
noncomputable def fhPhi (u : ℝ) : ℝ :=
  u ^ 2 - 1 + 4 / π * Real.cos (π * u / 2) - 2 / (3 * π) * Real.cos (π * u / 2) ^ 2

lemma fhPhi_eq (u : ℝ) :
    fhPhi u = (3 * π * (u ^ 2 - 1) + 12 * Real.cos (π * u / 2)
      - 2 * Real.cos (π * u / 2) ^ 2) / (3 * π) := by
  have hpi := Real.pi_pos
  unfold fhPhi
  field_simp
  ring

/-- `12c - 2c²` is increasing on `c ≤ 1`. -/
lemma fh_mono {c c0 : ℝ} (h : c0 ≤ c) (hc : c ≤ 1) :
    12 * c0 - 2 * c0 ^ 2 ≤ 12 * c - 2 * c ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ 12 - 2 * (c + c0))]

lemma fhPhi_nonneg_of {u : ℝ}
    (h : 0 ≤ 3 * π * (u ^ 2 - 1) + 12 * Real.cos (π * u / 2) - 2 * Real.cos (π * u / 2) ^ 2) :
    0 ≤ fhPhi u := by
  rw [fhPhi_eq]
  exact div_nonneg h (by positivity)

lemma fhPhi_nonneg_A {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 9 / 20) : 0 ≤ fhPhi u := by
  apply fhPhi_nonneg_of
  have hlo := Real.pi_gt_d2
  have hhi := Real.pi_lt_d4
  set c := Real.cos (π * u / 2)
  have hc0 : 1 - (π * u / 2) ^ 2 / 2 ≤ c := Real.one_sub_sq_div_two_le_cos
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hm := fh_mono hc0 hc1
  set w := u ^ 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 81 / 400 := by rw [hw]; nlinarith
  -- `3π(w - 1) + 12 c0 - 2 c0² = (10 - 3π) - π(π - 3) w - π⁴ w² / 32`
  have hid : 3 * π * (w - 1) + 12 * (1 - (π * u / 2) ^ 2 / 2) - 2 * (1 - (π * u / 2) ^ 2 / 2) ^ 2
      = (10 - 3 * π) - π * (π - 3) * w - π ^ 4 * w ^ 2 / 32 := by
    rw [hw]; ring
  have hp1 : π * (π - 3) ≤ 45 / 100 := by nlinarith
  have hp1' : 0 ≤ π * (π - 3) := by nlinarith
  have hp4 : π ^ 4 ≤ 98 := by
    have h2 : π ^ 2 ≤ 9.87 := by nlinarith
    nlinarith
  have ht1 : π * (π - 3) * w ≤ 45 / 100 * (81 / 400) :=
    mul_le_mul hp1 hw1 hw0 (by norm_num)
  have hw2 : w ^ 2 ≤ (81 / 400) ^ 2 := pow_le_pow_left₀ hw0 hw1 2
  have ht2 : π ^ 4 * w ^ 2 ≤ 98 * (81 / 400) ^ 2 :=
    mul_le_mul hp4 hw2 (by positivity) (by norm_num)
  nlinarith

lemma fhPhi_nonneg_B {u : ℝ} (h0 : 9 / 20 ≤ u) (h1 : u ≤ 1) : 0 ≤ fhPhi u := by
  apply fhPhi_nonneg_of
  have hlo := Real.pi_gt_d2
  have hhi := Real.pi_lt_d4
  set t := 1 - u with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 11 / 20 := by linarith
  set s := π * t / 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs]; nlinarith
  have hcos : Real.cos (π * u / 2) = Real.sin s := by
    rw [← Real.cos_pi_div_two_sub]; congr 1; rw [hs, ht]; ring
  rw [hcos]
  set y := Real.sin s
  have hy0 : s - s ^ 3 / 6 ≤ y := Real.sin_ge_sub_cube hs0
  have hy1 : y ≤ 1 := Real.sin_le_one _
  have hm := fh_mono hy0 hy1
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs3 : s ^ 3 ≤ s := by
    have : s ^ 3 = s * s ^ 2 := by ring
    rw [this]; nlinarith
  have hs3' : 0 ≤ s ^ 3 := by positivity
  have hy00 : 0 ≤ s - s ^ 3 / 6 := by linarith
  have hy0s : s - s ^ 3 / 6 ≤ s := by linarith
  have hsq : (s - s ^ 3 / 6) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hy00 hy0s 2
  -- lower bound `t² (3π - π²/2 - π³ t / 4)`
  have hu : u = 1 - t := by rw [ht]; ring
  have hlow : 3 * π * (u ^ 2 - 1) + 12 * (s - s ^ 3 / 6) - 2 * s ^ 2
      = t ^ 2 * (3 * π - π ^ 2 / 2 - π ^ 3 * t / 4) := by
    rw [hu, hs]; ring
  have hp3 : π ^ 3 ≤ 31.01 := by
    have h2 : π ^ 2 ≤ 9.87 := by nlinarith
    nlinarith
  have hq1 : π ^ 3 * t ≤ 31.01 * (11 / 20) := mul_le_mul hp3 ht1 ht0 (by norm_num)
  have hq2 : 4.48 ≤ 3 * π - π ^ 2 / 2 := by nlinarith
  have hq : 0 ≤ 3 * π - π ^ 2 / 2 - π ^ 3 * t / 4 := by linarith
  have := mul_nonneg (sq_nonneg t) hq
  nlinarith

lemma fhPhi_nonneg_C {u : ℝ} (h0 : 1 ≤ u) (h1 : u ≤ 2) : 0 ≤ fhPhi u := by
  apply fhPhi_nonneg_of
  have hlo := Real.pi_gt_d2
  have hhi := Real.pi_lt_d4
  set t := u - 1 with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  set s := π * t / 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hsπ : s ≤ π := by rw [hs]; nlinarith
  have hcos : Real.cos (π * u / 2) = - Real.sin s := by
    rw [← Real.cos_add_pi_div_two]; congr 1; rw [hs, ht]; ring
  rw [hcos]
  set y := Real.sin s
  have hy0 : 0 ≤ y := Real.sin_nonneg_of_nonneg_of_le_pi hs0 hsπ
  have hys : y ≤ s := Real.sin_le hs0
  have hsq : y ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hy0 hys 2
  have hu : u = 1 + t := by rw [ht]; ring
  have hlow : 3 * π * (u ^ 2 - 1) - 12 * s - 2 * s ^ 2 = t ^ 2 * (3 * π - π ^ 2 / 2) := by
    rw [hu, hs]; ring
  have hq : 0 ≤ 3 * π - π ^ 2 / 2 := by nlinarith
  have := mul_nonneg (sq_nonneg t) hq
  nlinarith

lemma fhPhi_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 2) : 0 ≤ fhPhi u := by
  rcases le_total u (9 / 20) with h | h
  · exact fhPhi_nonneg_A h0 h
  rcases le_total u 1 with h' | h'
  · exact fhPhi_nonneg_B h h'
  · exact fhPhi_nonneg_C h' h1

lemma fhPhi_reflect (u : ℝ) : fhPhi u = fhPhi (4 - u) + 8 * (u - 2) := by
  unfold fhPhi
  have : π * (4 - u) / 2 = 2 * π - π * u / 2 := by ring
  rw [this, Real.cos_two_pi_sub]
  ring

lemma fhPhi_shift (u : ℝ) : fhPhi u = fhPhi (u - 4) + 8 * (u - 2) := by
  unfold fhPhi
  have : π * (u - 4) / 2 = π * u / 2 - 2 * π := by ring
  rw [this, Real.cos_sub_two_pi]
  ring

lemma fhPhi_large {u : ℝ} (h : 6 ≤ u) : 8 * (u - 2) ≤ fhPhi u := by
  have hlo := Real.pi_gt_d2
  have hpi := Real.pi_pos
  unfold fhPhi
  set c := Real.cos (π * u / 2)
  have hc1 : -1 ≤ c := Real.neg_one_le_cos _
  have hc2 : c ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _
  have h4 : 4 / π ≤ 4 / 3 := by rw [div_le_iff₀ hpi]; nlinarith
  have h4' : 0 ≤ 4 / π := by positivity
  have h2 : 2 / (3 * π) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2' : 0 ≤ 2 / (3 * π) := by positivity
  have e1 : -(4 / π) ≤ 4 / π * c := by nlinarith [mul_nonneg h4' (by linarith : (0:ℝ) ≤ c + 1)]
  have e2 : 2 / (3 * π) * c ^ 2 ≤ 2 / (3 * π) := by
    nlinarith [mul_nonneg h2' (by linarith : (0:ℝ) ≤ 1 - c ^ 2)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u - 6) (by linarith : (0:ℝ) ≤ u - 2)]

lemma fhPhi_even (u : ℝ) : fhPhi |u| = fhPhi u := by
  unfold fhPhi
  rcases abs_choice u with h | h
  · rw [h]
  · rw [h]
    have : π * -u / 2 = -(π * u / 2) := by ring
    rw [this, Real.cos_neg]
    ring

/-- **Lemma 1 (Fang–Huang two-cosine majorant), proved.** -/
theorem fangHuangMajorant_holds : FangHuangMajorant := by
  intro u
  have hgoal : u ^ 2 - 1 + 4 / π * Real.cos (π * u / 2) - 2 / (3 * π) * Real.cos (π * u / 2) ^ 2
      = fhPhi |u| := by rw [fhPhi_even]; rfl
  rw [hgoal]
  set v := |u|
  have hv : 0 ≤ v := abs_nonneg u
  rcases le_total v 2 with h2 | h2
  · rw [max_eq_right (by linarith)]
    have := fhPhi_nonneg hv h2
    linarith
  rw [max_eq_left (by linarith)]
  rcases le_total v 4 with h4 | h4
  · have h1 := fhPhi_reflect v
    have := fhPhi_nonneg (u := 4 - v) (by linarith) (by linarith)
    linarith
  rcases le_total v 6 with h6 | h6
  · have h1 := fhPhi_shift v
    have := fhPhi_nonneg (u := v - 4) (by linarith) (by linarith)
    linarith
  · exact fhPhi_large h6

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
