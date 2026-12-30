import InfoTheory.Core.Entropy
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Real-variable facts used in Corollary 1 (the functions `G` and `χ`, Table 2) and in
Theorem 4, Part 2 (the golden-ratio bound for two-bit AND). -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory

noncomputable section

/-- `G(s) = √(2 ln 2 · s)` for `s ≤ ln 2 / 2`, and `s + ln 2 / 2` otherwise (display (G-chi)). -/
def Gfun (s : ℝ) : ℝ :=
  if s ≤ Real.log 2 / 2 then Real.sqrt (2 * Real.log 2 * s) else s + Real.log 2 / 2

/-- `χ(u) = u² / (2 ln 2)` for `u ≤ ln 2`, and `u - ln 2 / 2` otherwise (display (G-chi)). -/
def chi (u : ℝ) : ℝ :=
  if u ≤ Real.log 2 then u ^ 2 / (2 * Real.log 2) else u - Real.log 2 / 2

private lemma ln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `h + √(2 ln 2 · d) ≤ G(h + d)` for `h, d ≥ 0`. -/
theorem add_sqrt_le_Gfun {h d : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) :
    h + Real.sqrt (2 * Real.log 2 * d) ≤ Gfun (h + d) := by
  have hL := ln2_pos
  set c := 2 * Real.log 2 with hc
  have hcpos : 0 < c := by positivity
  set w := Real.sqrt (c * d) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = c * d := Real.sq_sqrt (by positivity)
  unfold Gfun
  split_ifs with hs
  · -- small case: square both sides
    have hsmall : h + d ≤ c / 4 := by rw [hc]; linarith
    apply Real.le_sqrt_of_sq_le
    have h2w : 2 * w ≤ c - h := by
      have hch : 0 ≤ c - h := by nlinarith
      nlinarith [sq_nonneg (c - h), hw2]
    nlinarith [mul_nonneg hh (show 0 ≤ c - h - 2 * w by linarith)]
  · -- large case: AM-GM
    have : w ≤ d + c / 4 := by nlinarith [sq_nonneg (d - c / 4), hw2]
    rw [hc] at this
    linarith

theorem Gfun_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Gfun s := by
  unfold Gfun; split_ifs
  · exact Real.sqrt_nonneg _
  · linarith [ln2_pos]

/-- `χ(G(s)) = s` for `s ≥ 0`. -/
theorem chi_Gfun {s : ℝ} (hs : 0 ≤ s) : chi (Gfun s) = s := by
  have hL := ln2_pos
  unfold Gfun chi
  split_ifs with h1 h2 h2
  · rw [Real.sq_sqrt (by positivity)]; field_simp
  · exfalso; apply h2
    calc Real.sqrt (2 * Real.log 2 * s) ≤ Real.sqrt (2 * Real.log 2 * (Real.log 2 / 2)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.log 2 := by
          rw [show 2 * Real.log 2 * (Real.log 2 / 2) = Real.log 2 ^ 2 by ring]
          exact Real.sqrt_sq hL.le
  · exfalso; push Not at h1; linarith
  · ring

theorem chi_nonneg (u : ℝ) : 0 ≤ chi u := by
  have hL := ln2_pos
  unfold chi; split_ifs with h
  · positivity
  · push Not at h; linarith

theorem chi_le_of_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : chi u ≤ chi v := by
  have hL := ln2_pos
  unfold chi
  by_cases hv : v ≤ Real.log 2
  · have hu' : u ≤ Real.log 2 := le_trans huv hv
    rw [if_pos hu', if_pos hv]
    apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  · push Not at hv
    rw [if_neg (not_le.mpr hv)]
    by_cases hu' : u ≤ Real.log 2
    · rw [if_pos hu', div_le_iff₀ (by positivity)]; nlinarith
    · rw [if_neg hu']; linarith

theorem chi_monotoneOn : MonotoneOn chi (Set.Ici 0) := by
  intro u hu v _ huv
  exact chi_le_of_le (Set.mem_Ici.mp hu) huv

/-- `χ` is `1`-Lipschitz on `[0, ∞)`: `χ(v) - χ(u) ≤ v - u` for `0 ≤ u ≤ v`. -/
theorem chi_lipschitz {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : chi v - chi u ≤ v - u := by
  have hL := ln2_pos
  unfold chi
  by_cases hv : v ≤ Real.log 2
  · have hu' : u ≤ Real.log 2 := le_trans huv hv
    rw [if_pos hu', if_pos hv, ← sub_div, div_le_iff₀ (by positivity)]; nlinarith
  · push Not at hv
    rw [if_neg (not_le.mpr hv)]
    by_cases hu' : u ≤ Real.log 2
    · rw [if_pos hu']
      have key : u - Real.log 2 / 2 ≤ u ^ 2 / (2 * Real.log 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (u - Real.log 2)]
      linarith
    · rw [if_neg hu']; linarith

theorem chi_le_self {u : ℝ} (hu : 0 ≤ u) : chi u ≤ u := by
  have h := chi_lipschitz (le_refl 0) hu
  have h0 : chi 0 = 0 := by simp [chi, ln2_pos.le]
  linarith

/-- The inversion step of Corollary 1, Part 2: if `e ≥ 0` and `G(e) ≥ 1 - α - η` with
`α ≤ 1` and `η ≥ 0`, then `e ≥ χ(1 - α) - η`. -/
theorem chi_inversion {e α η : ℝ} (he : 0 ≤ e) (hα : α ≤ 1) (hη : 0 ≤ η)
    (hG : 1 - α - η ≤ Gfun e) : chi (1 - α) - η ≤ e := by
  have hGe := Gfun_nonneg he
  have key : chi (max (1 - α - η) 0) ≤ e := by
    rw [← chi_Gfun he]
    exact chi_le_of_le (le_max_right _ _) (max_le hG hGe)
  rcases le_total 0 (1 - α - η) with h | h
  · rw [max_eq_left h] at key
    have := chi_lipschitz h (show 1 - α - η ≤ 1 - α by linarith)
    linarith
  · have := chi_le_self (show 0 ≤ 1 - α by linarith)
    have h0 : 0 ≤ chi (max (1 - α - η) 0) := chi_nonneg _
    linarith

/-! Table 2: the printed lower bounds are at most `χ(1 - α)`. -/

theorem table2_alpha0 : (0.65342 : ℝ) ≤ chi 1 := by
  have := Real.log_two_lt_d9
  have := Real.log_two_gt_d9
  unfold chi; rw [if_neg (by norm_num; linarith)]; norm_num; linarith

theorem table2_alpha025 : (0.40342 : ℝ) ≤ chi (1 - 0.25) := by
  have := Real.log_two_lt_d9
  have := Real.log_two_gt_d9
  unfold chi; rw [if_neg (by norm_num; linarith)]; norm_num; linarith

theorem table2_alpha05 : (0.18033 : ℝ) ≤ chi (1 - 0.5) := by
  have := Real.log_two_lt_d9
  have := Real.log_two_gt_d9
  have hL := ln2_pos
  unfold chi; rw [if_pos (by norm_num; linarith)]
  rw [le_div_iff₀ (by positivity)]; norm_num; nlinarith

theorem table2_alpha075 : (0.04508 : ℝ) ≤ chi (1 - 0.75) := by
  have := Real.log_two_lt_d9
  have := Real.log_two_gt_d9
  have hL := ln2_pos
  unfold chi; rw [if_pos (by norm_num; linarith)]
  rw [le_div_iff₀ (by positivity)]; norm_num; nlinarith

theorem table2_alpha09 : (0.00721 : ℝ) ≤ chi (1 - 0.9) := by
  have := Real.log_two_lt_d9
  have := Real.log_two_gt_d9
  have hL := ln2_pos
  unfold chi; rw [if_pos (by norm_num; linarith)]
  rw [le_div_iff₀ (by positivity)]; norm_num; nlinarith

/-! Theorem 4, Part 2: the golden-ratio bound, by the Gibbs inequality. -/

/-- One Gibbs term: `s · (-(x/s) log₂ (x/s)) ≤ x log₂ (1/a) + (a s - x) / ln 2`. -/
private lemma gibbs_term {x s a : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) (ha : 0 < a) :
    s * negPLogP (x / s) ≤ x * log2 (1 / a) + (a * s - x) / Real.log 2 := by
  have hL := ln2_pos
  rcases hx.lt_or_eq with hx | hx
  · have hs : 0 < s := lt_of_lt_of_le hx hxs
    have hxs' : 0 < x / s := div_pos hx hs
    unfold negPLogP log2
    rw [if_neg (not_le.mpr hxs')]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < a * s / x by positivity)
    rw [Real.log_div (by positivity) hx.ne', Real.log_mul ha.ne' hs.ne'] at hlog
    rw [Real.log_div hx.ne' hs.ne', one_div, Real.log_inv]
    have hkey : x * (Real.log a + Real.log s - Real.log x) ≤ a * s - x := by
      have := mul_le_mul_of_nonneg_left hlog hx.le
      have e : x * (a * s / x - 1) = a * s - x := by field_simp
      linarith
    have e1 : s * (-(x / s) * ((Real.log x - Real.log s) / Real.log 2)) =
        (x * (Real.log s - Real.log x)) / Real.log 2 := by field_simp; ring
    rw [e1, mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hL]
    linarith
  · subst hx
    have hs : 0 ≤ s := hxs
    have h0 : s * negPLogP (0 / s) = 0 := by simp [negPLogP]
    rw [h0, zero_mul, zero_add]
    exact div_nonneg (by nlinarith) hL.le

/-- Gibbs bound for one conditional slice:
`(x + y) H₂(x / (x + y)) ≤ x log₂(1/a) + y log₂(1/b)` when `a, b > 0`, `a + b = 1`. -/
theorem slice_entropy_le {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    (x + y) * binaryEntropy (x / (x + y)) ≤ x * log2 (1 / a) + y * log2 (1 / b) := by
  rcases (add_nonneg hx hy).lt_or_eq with hs | hs
  · have h1 : 1 - x / (x + y) = y / (x + y) := by field_simp; ring
    unfold binaryEntropy
    rw [h1, mul_add]
    have g1 := gibbs_term hx (le_add_of_nonneg_right hy) ha
    have g2 := gibbs_term hy (le_add_of_nonneg_left hx) hb
    have : (a * (x + y) - x) / Real.log 2 + (b * (x + y) - y) / Real.log 2 = 0 := by
      rw [← add_div]
      have : a * (x + y) - x + (b * (x + y) - y) = (a + b - 1) * (x + y) := by ring
      rw [this, hab]; simp
    linarith
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; simp

/-- The golden ratio `φ = (1 + √5)/2`. -/
def goldenRatio' : ℝ := (1 + Real.sqrt 5) / 2

private lemma phi_facts : 1 < goldenRatio' ∧ goldenRatio' ^ 2 = goldenRatio' + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold goldenRatio'
  constructor
  · linarith
  · nlinarith

/-- **Theorem 4, Part 2 (upper bound).** For every law `(d, a, b, c)` of
`(X, Y) ∈ {(0,0), (0,1), (1,0), (1,1)}`, the two-sided `λ = 1/2` objective of two-bit AND,
`½ (H(F | Y) + H(F | X))`, written out as
`½ ((a + c) H₂(c / (a + c)) + (b + c) H₂(c / (b + c)))`, is at most `log₂ φ`. -/
theorem and_half_objective_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) :
    ((c + a) * binaryEntropy (c / (c + a)) + (c + b) * binaryEntropy (c / (c + b))) / 2
      ≤ log2 goldenRatio' := by
  obtain ⟨hφ1, hφ2⟩ := phi_facts
  have hφ0 : 0 < goldenRatio' := by linarith
  have hinv : 1 / goldenRatio' + 1 / goldenRatio' ^ 2 = 1 := by
    field_simp; nlinarith
  have hl1 : log2 (1 / (1 / goldenRatio')) = log2 goldenRatio' := by simp
  have hl2 : log2 (1 / (1 / goldenRatio' ^ 2)) = 2 * log2 goldenRatio' := by
    simp [log2, Real.log_pow]; ring
  have hlpos : 0 < log2 goldenRatio' := by
    unfold log2; exact div_pos (Real.log_pos hφ1) ln2_pos
  have s1 := slice_entropy_le hc ha (by positivity : 0 < 1 / goldenRatio')
    (by positivity : 0 < 1 / goldenRatio' ^ 2) hinv
  have s2 := slice_entropy_le hc hb (by positivity : 0 < 1 / goldenRatio')
    (by positivity : 0 < 1 / goldenRatio' ^ 2) hinv
  rw [hl1, hl2] at s1 s2
  rw [div_le_iff₀ (by norm_num)]
  nlinarith


/-- **Theorem 4, Part 2 (attainment).** At `μ*(0,0) = 0`, `μ*(0,1) = μ*(1,0) = (5 - √5)/10`,
`μ*(1,1) = 1/√5`, the objective of `and_half_objective_le` equals `log₂ φ`. -/
theorem and_half_objective_attained :
    let a : ℝ := (5 - Real.sqrt 5) / 10
    let c : ℝ := 1 / Real.sqrt 5
    ((c + a) * binaryEntropy (c / (c + a)) + (c + a) * binaryEntropy (c / (c + a))) / 2
      = log2 goldenRatio' := by
  intro a c
  obtain ⟨hφ1, hφ2⟩ := phi_facts
  have hφ0 : 0 < goldenRatio' := by linarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hca : c + a = c * goldenRatio' := by
    simp only [a, c, goldenRatio']; field_simp; nlinarith
  have hc0 : 0 < c := by positivity
  have hratio : c / (c + a) = 1 / goldenRatio' := by
    rw [hca]; field_simp
  have hcompl : 1 - 1 / goldenRatio' = 1 / goldenRatio' ^ 2 := by
    field_simp; nlinarith
  have hpos1 : 0 < 1 / goldenRatio' := by positivity
  have hpos2 : 0 < 1 / goldenRatio' ^ 2 := by positivity
  have hH : binaryEntropy (1 / goldenRatio') =
      (1 / goldenRatio' + 2 / goldenRatio' ^ 2) * log2 goldenRatio' := by
    unfold binaryEntropy negPLogP
    rw [hcompl, if_neg (not_le.mpr hpos1), if_neg (not_le.mpr hpos2)]
    simp only [log2, one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  have hkey : c * goldenRatio' * (1 / goldenRatio' + 2 / goldenRatio' ^ 2) = 1 := by
    simp only [c, goldenRatio']; field_simp; nlinarith
  rw [hratio, hH, hca]
  have : c * goldenRatio' * ((1 / goldenRatio' + 2 / goldenRatio' ^ 2) * log2 goldenRatio') =
      log2 goldenRatio' := by rw [← mul_assoc, hkey, one_mul]
  rw [this]; ring

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
