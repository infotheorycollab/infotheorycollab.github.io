import InfoTheory.PaperProofs.CourtadeKumarMultibitFourierSupport.DeltaBound
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CosineRationalTaylor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rational certificates for `exp`, `cos` and `π`

All finite checks of the box certificates are rational inequalities, decided by kernel
evaluation (`decide +kernel`). This file proves the bridge lemmas from those rational
inequalities to real ones.
-/

open Real
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

namespace InfoTheory.PaperProofs.CourtadeKumarMultibitFourier

/-- Rational lower bound for `π`. -/
def PL : ℚ := 3141592 / 1000000
/-- Rational upper bound for `π`. -/
def PH : ℚ := 3141593 / 1000000

theorem PL_lt_pi : (PL : ℝ) < π := by
  have := Real.pi_gt_d6; unfold PL; push_cast; norm_num at this ⊢; linarith

theorem pi_lt_PH : π < (PH : ℝ) := by
  have := Real.pi_lt_d6; unfold PH; push_cast; norm_num at this ⊢; linarith

theorem PL_pos : (0 : ℝ) < PL := by unfold PL; norm_num

theorem PL_sq_le_pi_sq : (PL : ℝ) ^ 2 ≤ π ^ 2 :=
  pow_le_pow_left₀ PL_pos.le PL_lt_pi.le 2

/-- Term and partial sum of the exponential series: `(x^N/N!, ∑_{k<N} x^k/k!)`. -/
def expTay (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => ((expTay x n).1 * x / (n + 1), (expTay x n).2 + (expTay x n).1)

theorem expTay_eq (x : ℚ) : ∀ N : ℕ, (expTay x N).1 = x ^ N / N.factorial ∧
    (expTay x N).2 = ∑ k ∈ Finset.range N, x ^ k / k.factorial
  | 0 => by simp [expTay]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := expTay_eq x n
    simp only [expTay, h1, h2, Finset.sum_range_succ, Nat.factorial_succ]
    refine ⟨?_, by first | trivial | rfl⟩
    push_cast
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring

theorem expTay_le_exp {x : ℚ} (hx : 0 ≤ x) (N : ℕ) :
    ((expTay x N).2 : ℝ) ≤ Real.exp x := by
  rw [(expTay_eq x N).2]
  push_cast
  exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hx) N

theorem expTay_nonneg {x : ℚ} (hx : 0 ≤ x) (N : ℕ) : (0 : ℝ) ≤ (expTay x N).2 := by
  rw [(expTay_eq x N).2]
  push_cast
  exact Finset.sum_nonneg fun k _ => by positivity

/-- `a · exp(-y) ≤ c` from a rational certificate `a ≤ c · T_N(x)` with `x ≤ y`. -/
theorem mul_exp_neg_le {y : ℝ} {x a c : ℚ} (N : ℕ) (hx : 0 ≤ x) (hy : (x : ℝ) ≤ y)
    (hc0 : 0 ≤ c) (hc : a ≤ c * (expTay x N).2) :
    (a : ℝ) * Real.exp (-y) ≤ c := by
  have hT := expTay_le_exp hx N
  have hc' : (a : ℝ) ≤ c * (expTay x N).2 := by exact_mod_cast hc
  have hc0' : (0 : ℝ) ≤ c := by exact_mod_cast hc0
  have hey : Real.exp (-y) * Real.exp x ≤ 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hE := Real.exp_pos (-y)
  calc (a : ℝ) * Real.exp (-y) ≤ c * (expTay x N).2 * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hc' hE.le
    _ ≤ c * Real.exp x * Real.exp (-y) := by gcongr
    _ = c * (Real.exp (-y) * Real.exp x) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hey hc0'
    _ = c := mul_one _

theorem exp_neg_le {y : ℝ} {x c : ℚ} (N : ℕ) (hx : 0 ≤ x) (hy : (x : ℝ) ≤ y)
    (hc0 : 0 ≤ c) (hc : 1 ≤ c * (expTay x N).2) : Real.exp (-y) ≤ c := by
  have := mul_exp_neg_le N hx hy hc0 hc
  simpa using this

/-- Certified lower bound for `cos z`, `z` rational. -/
def cosLo (z : ℚ) : ℚ := rationalCosTaylor z 24 - rationalCosTaylorError z 24

theorem cosLo_le (z : ℚ) : (cosLo z : ℝ) ≤ Real.cos z := by
  have := rational_cos_taylor_certificate z 24
  unfold cosLo; push_cast
  linarith [(abs_le.mp this).1]

/-- Certified lower bound for `cos(π t)`, `t ≥ 0` rational. -/
def cosPiLo (t : ℚ) : ℚ := cosLo (PL * t) - (PH - PL) * t

theorem cosPiLo_le {t : ℚ} (ht : 0 ≤ t) : (cosPiLo t : ℝ) ≤ Real.cos (π * t) := by
  have h1 := cosLo_le (PL * t)
  have h2 := Real.abs_cos_sub_cos_le (π * t) (PL * t)
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have h3 : |π * (t : ℝ) - (PL : ℝ) * t| ≤ ((PH : ℝ) - PL) * t := by
    rw [← sub_mul, abs_mul, abs_of_nonneg ht', abs_of_pos (by linarith [PL_lt_pi])]
    exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_PH]) ht'
  unfold cosPiLo; push_cast at h1 ⊢
  linarith [(abs_le.mp (h2.trans h3)).1]

/-- `sin²(π t / 2) ≤ (1 - cosPiLo t)/2` for rational `t ≥ 0`. -/
theorem sin_sq_le_of_cosPiLo {t : ℚ} (ht : 0 ≤ t) :
    Real.sin (π * t / 2) ^ 2 ≤ ((1 - cosPiLo t) / 2 : ℚ) := by
  have h := cosPiLo_le ht
  have : Real.sin (π * t / 2) ^ 2 = (1 - Real.cos (π * t)) / 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (π * (t : ℝ) / 2) = π * t by ring]; ring
  rw [this]; push_cast; linarith

theorem qcast_lt {a b : ℚ} (h : a < b) : (a : ℝ) < b := Rat.cast_lt.mpr h
theorem qcast_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := Rat.cast_le.mpr h

/-! ### Elementary facts about `α = 4/(v+1)` and `‖w‖² = 16 v/(v+1)²` -/

theorem sum_w_sq {n : ℕ} (m : Fin n → ℝ) {v : ℝ} (hv : ∑ i, m i ^ 2 = v) :
    ∑ i, (αv v * m i) ^ 2 = 16 * v / (v + 1) ^ 2 := by
  simp_rw [mul_pow]; rw [← Finset.mul_sum, hv, αv]
  have : 0 ≤ v := hv ▸ Finset.sum_nonneg fun i _ => sq_nonneg (m i)
  have : v + 1 ≠ 0 := by linarith
  field_simp; ring

theorem sw_ge {v v2 s : ℝ} (h1 : 1 ≤ v) (h2 : v ≤ v2) (hs : s * (v2 + 1) ^ 2 ≤ 16 * v2) :
    s ≤ 16 * v / (v + 1) ^ 2 := by
  rw [le_div_iff₀ (pow_pos (by linarith) 2)]
  have key : v2 * (v + 1) ^ 2 ≤ v * (v2 + 1) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by nlinarith : (0:ℝ) ≤ v * v2 - 1)]
  rcases le_or_gt s 0 with hs0 | hs0
  · nlinarith [sq_nonneg (v + 1)]
  · have h3 : s * (v2 + 1) ^ 2 * (v + 1) ^ 2 ≤ 16 * v2 * (v + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    have h4 : (0:ℝ) < (v2 + 1) ^ 2 := pow_pos (by linarith) 2
    nlinarith

theorem sw_le {v v1 s : ℝ} (h0 : 1 ≤ v1) (h1 : v1 ≤ v) (hs : 16 * v1 ≤ s * (v1 + 1) ^ 2) :
    16 * v / (v + 1) ^ 2 ≤ s := by
  rw [div_le_iff₀ (pow_pos (by linarith) 2)]
  have key : v * (v1 + 1) ^ 2 ≤ v1 * (v + 1) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by nlinarith : (0:ℝ) ≤ v * v1 - 1)]
  have h3 : 16 * v1 * (v + 1) ^ 2 ≤ s * (v1 + 1) ^ 2 * (v + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have h4 : (0:ℝ) < (v1 + 1) ^ 2 := pow_pos (by linarith) 2
  nlinarith

theorem sw_le_four {v : ℝ} (h : 0 ≤ v) : 16 * v / (v + 1) ^ 2 ≤ 4 := by
  rw [div_le_iff₀ (pow_pos (by linarith) 2)]; nlinarith [sq_nonneg (v - 1)]

theorem alpha_le {v v1 am : ℝ} (h0 : 0 ≤ v1) (h1 : v1 ≤ v) (h : 4 ≤ am * (v1 + 1)) :
    αv v ≤ am := by
  unfold αv
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ am := by
    by_contra hn; push_neg at hn; nlinarith
  nlinarith

theorem alpha_pos {v : ℝ} (h : 0 ≤ v) : 0 < αv v := by unfold αv; positivity

/-- Lower bound for the bonus term on a box. -/
def bonusLo (v1 v2 : ℚ) : ℚ :=
  if v2 ≤ 3 then (v2 - 3) ^ 2 / (32 * (v2 + 1))
  else if 3 ≤ v1 then (v1 - 3) ^ 2 / (32 * (v1 + 1)) else 0

theorem bonusLo_le {v1 v2 : ℚ} {v : ℝ} (h0 : 1 ≤ v1) (h1 : (v1 : ℝ) ≤ v) (h2 : v ≤ v2) :
    (bonusLo v1 v2 : ℝ) ≤ (v - 3) ^ 2 / (32 * (v + 1)) := by
  have h0' : (1 : ℝ) ≤ v1 := by exact_mod_cast h0
  unfold bonusLo
  split_ifs with ha hb
  · have ha' : (v2 : ℝ) ≤ 3 := by exact_mod_cast ha
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr ha'),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr ha'))
        (by linarith : (0:ℝ) ≤ v + 1),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr ha'))
        (by linarith : (0:ℝ) ≤ 3 - v)]
  · have hb' : (3 : ℝ) ≤ v1 := by exact_mod_cast hb
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hb'),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hb'))
        (by linarith : (0:ℝ) ≤ v1 + 1),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hb'))
        (by linarith : (0:ℝ) ≤ v - 3)]
  · push_cast; apply div_nonneg (sq_nonneg _); linarith

/-- Upper bound for `(v+1)/(96π)`. -/
def Kc (v2 : ℚ) : ℚ := (v2 + 1) / (96 * PL)

/-- `M ≥ bonusLo + Kc · min(D,0)` whenever `Δ ≥ min(D,0)`. -/
theorem M_ge_of_delta {n : ℕ} (w : Fin n → ℝ) {v1 v2 D : ℚ} {v : ℝ} (h0 : 1 ≤ v1)
    (h1 : (v1 : ℝ) ≤ v) (h2 : v ≤ v2) (hΔ : ((min D 0 : ℚ) : ℝ) ≤ Δw w) :
    ((bonusLo v1 v2 + Kc v2 * min D 0 : ℚ) : ℝ) ≤ Mvw v w := by
  have h0' : (1 : ℝ) ≤ v1 := by exact_mod_cast h0
  unfold Mvw
  have hb := bonusLo_le h0 h1 h2
  have hpi := Real.pi_pos
  have hPL := PL_lt_pi
  have hPL0 := PL_pos
  have hd : ((min D 0 : ℚ) : ℝ) ≤ 0 := by exact_mod_cast min_le_right D 0
  have hK : (v + 1) / (96 * π) ≤ (Kc v2 : ℝ) := by
    unfold Kc; push_cast
    apply div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
  have hK0 : 0 ≤ (v + 1) / (96 * π) := by apply div_nonneg <;> linarith
  have : (Kc v2 : ℝ) * ((min D 0 : ℚ) : ℝ) ≤ (v + 1) / (96 * π) * Δw w := by
    calc (Kc v2 : ℝ) * ((min D 0 : ℚ) : ℝ) ≤ (v + 1) / (96 * π) * ((min D 0 : ℚ) : ℝ) :=
          mul_le_mul_of_nonpos_right hK hd
      _ ≤ _ := mul_le_mul_of_nonneg_left hΔ hK0
  have e : ((bonusLo v1 v2 + Kc v2 * min D 0 : ℚ) : ℝ) =
      (bonusLo v1 v2 : ℝ) + (Kc v2 : ℝ) * ((min D 0 : ℚ) : ℝ) := by push_cast; ring
  rw [e]
  linarith

end InfoTheory.PaperProofs.CourtadeKumarMultibitFourier
