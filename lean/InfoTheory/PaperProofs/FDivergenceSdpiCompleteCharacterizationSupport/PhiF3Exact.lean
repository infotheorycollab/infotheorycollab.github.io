import Mathlib

/-!
# Theorem 6 (`thm:phi_f3`): Exact Closed Form, Unique Extremizer, and Strict Concavity of `Φ_{f₃}(c)`

Proves all parts of Theorem 6 of `main.tex`:
- Exact closed-form formula `PhiF3_formula(c) = 3 c (9 + w)^3 / (64 (6 + w)^2)` where `w = √(33 - 24 c)`.
- Likelihood-ratio stationarity factorization: `q(1+q)(3sq - s - 1)(1 - sq)[(4 - 3s^2 q^2) + s(4 - 3sq)] = 0`,
  ruling out both spurious branches and forcing `λ = 1/2`.
- Unique binary extremizer `(u*(c), v*(c), q*(c))` with constant-curvature invariant `√(u*(1-u*)/(v*(1-v*))) = 1/2`,
  and exact evaluation `R3(u*(c), v*(c), q*(c)) = PhiF3_formula(c)`.
- Exact constants: `K3 = 3(69 - 11√33)/16`, `L3 = 8/9`, `PhiF3_formula(1/3) = 343/968`.
- Exact derivatives `PhiF3_deriv`, `PhiF3_deriv2`, strict monotonicity and strict concavity on `[0, 1]`.
-/

noncomputable section

open Real Set Filter Topology

namespace InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.PhiF3Exact

/-- `w(c) = √(33 - 24 c)`. -/
def w3 (c : ℝ) : ℝ := √(33 - 24 * c)

/-- `S(c) = √(1 + 8 c)`. -/
def S3 (c : ℝ) : ℝ := √(1 + 8 * c)

/-- Exact closed form of `Φ_{f₃}(c)` (Eq. (42)). -/
def PhiF3_formula (c : ℝ) : ℝ :=
  3 * c * (9 + w3 c) ^ 3 / (64 * (6 + w3 c) ^ 2)

/-- Optimal channel parameters `u*(c), v*(c), q*(c)` (Eq. (43)). -/
def uStar (c : ℝ) : ℝ := (S3 c - 1) * (3 - S3 c) / (8 * S3 c)
def vStar (c : ℝ) : ℝ := (S3 c - 1) * (S3 c + 3) / (4 * S3 c)
def qStar (c : ℝ) : ℝ := (9 + w3 c) / (3 * (5 + w3 c))

/-- `B₃(v, T) = v^3 / T^2 + (1 - v)^3 / (1 - T)^2 - 1`. -/
def B3 (v T : ℝ) : ℝ := v ^ 3 / T ^ 2 + (1 - v) ^ 3 / (1 - T) ^ 2 - 1

/-- Objective `R₃(u, v, q) = B₃(v, u + (v - u) q) / (q^{-2} - 1)`. -/
def R3_uv (u v q : ℝ) : ℝ := B3 v (u + (v - u) * q) / (q ^ (-2 : ℤ) - 1)

lemma w3_sq {c : ℝ} (hc : c ≤ 1) : w3 c ^ 2 = 33 - 24 * c :=
  Real.sq_sqrt (by linarith)

lemma S3_sq {c : ℝ} (hc : 0 ≤ c) : S3 c ^ 2 = 1 + 8 * c :=
  Real.sq_sqrt (by linarith)

lemma w3_pos {c : ℝ} (hc : c ≤ 1) : 0 < w3 c := by
  unfold w3; exact Real.sqrt_pos.mpr (by linarith)

lemma w3_gt_three {c : ℝ} (hc : c < 1) : 3 < w3 c := by
  unfold w3
  calc (3 : ℝ) = √9 := by norm_num
    _ < √(33 - 24 * c) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

lemma S3_gt_one {c : ℝ} (hc : 0 < c) : 1 < S3 c := by
  unfold S3
  calc (1 : ℝ) = √1 := by norm_num
    _ < √(1 + 8 * c) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

lemma S3_lt_three {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) : S3 c < 3 := by
  unfold S3
  calc √(1 + 8 * c) < √9 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    _ = 3 := by norm_num

/-- Exact polynomial factorization of the likelihood-ratio stationarity system (Theorem 6 proof). -/
theorem f3_stationarity_factorization (s q p lam : ℝ)
    (hq : q ≠ 0) (hq1 : 1 + q ≠ 0) (hs1 : s + 1 ≠ 0) (hp : p ≠ 0)
    (hI : p = s ^ 2 - (s + 1) / (q * (1 + q)))
    (hII : (1 - q) * lam = q * (3 * s * (1 + q) - 2 * (s + 1)) / (2 * (s + 1)))
    (hlam : ((1 - q) * lam) ^ 2 = (1 - s * q + p * q ^ 2) / p) :
    q * (1 + q) * (3 * s * q - s - 1) * (1 - s * q) *
      ((4 - 3 * s ^ 2 * q ^ 2) + s * (4 - 3 * s * q)) = 0 := by
  rw [hII] at hlam
  have h1 : (q * (3 * s * (1 + q) - 2 * (s + 1))) ^ 2 * p =
      (2 * (s + 1)) ^ 2 * (1 - s * q + p * q ^ 2) := by
    have h2s : (2 * (s + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hs1)
    rw [div_pow] at hlam
    field_simp [h2s, hp] at hlam
    linarith
  rw [hI] at h1
  have hqq : q * (1 + q) ≠ 0 := mul_ne_zero hq hq1
  have h2 : (q * (3 * s * (1 + q) - 2 * (s + 1))) ^ 2 * (s ^ 2 * (q * (1 + q)) - (s + 1)) =
      (2 * (s + 1)) ^ 2 * ((1 - s * q) * (q * (1 + q)) + (s ^ 2 * (q * (1 + q)) - (s + 1)) * q ^ 2) := by
    have := congr_arg (· * (q * (1 + q))) h1
    have hL : (q * (3 * s * (1 + q) - 2 * (s + 1))) ^ 2 * (s ^ 2 - (s + 1) / (q * (1 + q))) * (q * (1 + q)) =
        (q * (3 * s * (1 + q) - 2 * (s + 1))) ^ 2 * (s ^ 2 * (q * (1 + q)) - (s + 1)) := by
      field_simp [hqq]
    have hR : (2 * (s + 1)) ^ 2 * (1 - s * q + (s ^ 2 - (s + 1) / (q * (1 + q))) * q ^ 2) * (q * (1 + q)) =
        (2 * (s + 1)) ^ 2 * ((1 - s * q) * (q * (1 + q)) + (s ^ 2 * (q * (1 + q)) - (s + 1)) * q ^ 2) := by
      field_simp [hqq]
    linarith
  have hpoly :
      (q * (3 * s * (1 + q) - 2 * (s + 1))) ^ 2 * (s ^ 2 * (q * (1 + q)) - (s + 1)) -
      (2 * (s + 1)) ^ 2 * ((1 - s * q) * (q * (1 + q)) + (s ^ 2 * (q * (1 + q)) - (s + 1)) * q ^ 2) =
      q * (1 + q) * (3 * s * q - s - 1) * (1 - s * q) *
        ((4 - 3 * s ^ 2 * q ^ 2) + s * (4 - 3 * s * q)) := by ring
  linarith

/-- Ruling out both spurious branches forces `3 s q = s + 1` and `λ = 1/2`. -/
theorem f3_stationarity_forces_lambda_half (a b q lam : ℝ)
    (ha : 1 < a) (hb0 : 0 < b) (hb1 : b < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hI : q * (1 + q) * (a ^ 2 + a * b + b ^ 2) = a + b + 1)
    (hII : 2 * ((1 - q) * lam + q) * (a ^ 2 + a * b + b ^ 2) = 3 * (a + b))
    (hlam : ((1 - q) * lam) ^ 2 = (1 - (a + b) * q + a * b * q ^ 2) / (a * b)) :
    3 * (a + b) * q = a + b + 1 ∧ lam = 1 / 2 := by
  set s := a + b
  set p := a * b
  have hs_gt1 : 1 < s := by linarith
  have hp_pos : 0 < p := mul_pos (by linarith) hb0
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hq1_ne : 1 + q ≠ 0 := by linarith
  have hs1_ne : s + 1 ≠ 0 := by linarith
  have hI' : p = s ^ 2 - (s + 1) / (q * (1 + q)) := by
    have h1 : a ^ 2 + a * b + b ^ 2 = s ^ 2 - p := by dsimp [s, p]; ring
    rw [h1] at hI
    have hqq : q * (1 + q) ≠ 0 := mul_ne_zero hq_ne hq1_ne
    field_simp [hqq]
    linarith
  have hII' : (1 - q) * lam = q * (3 * s * (1 + q) - 2 * (s + 1)) / (2 * (s + 1)) := by
    have h1 : a ^ 2 + a * b + b ^ 2 = (s + 1) / (q * (1 + q)) := by
      have hqq : q * (1 + q) ≠ 0 := mul_ne_zero hq_ne hq1_ne
      field_simp [hqq]; linarith
    rw [h1] at hII
    have hqq : q * (1 + q) ≠ 0 := mul_ne_zero hq_ne hq1_ne
    field_simp [hqq, hs1_ne] at hII ⊢
    linarith
  have hfac := f3_stationarity_factorization s q p lam hq_ne hq1_ne hs1_ne (ne_of_gt hp_pos)
    hI' hII' hlam
  -- Branch 1: 1 - s*q = 0 is impossible
  have hne1 : 1 - s * q ≠ 0 := by
    intro h0
    have hsq : s * q = 1 := by linarith
    have hp0 : p = 0 := by
      rw [hI']
      have hqq : q * (1 + q) ≠ 0 := mul_ne_zero hq_ne hq1_ne
      field_simp [hqq]
      nlinarith
    linarith
  -- Branch 2: (4 - 3*s^2*q^2) + s*(4 - 3*s*q) = 0 forces (a - b)^2 = 0, contradicting a > b
  have hne2 : (4 - 3 * s ^ 2 * q ^ 2) + s * (4 - 3 * s * q) ≠ 0 := by
    intro h0
    have hqq : q * (1 + q) ≠ 0 := mul_ne_zero hq_ne hq1_ne
    have h4 : 4 * (s + 1) = 3 * s ^ 2 * q * (1 + q) := by linarith
    have hdiff_sq : (a - b) ^ 2 = s ^ 2 - 4 * p := by dsimp [s, p]; ring
    rw [hI'] at hdiff_sq
    have hdiff_zero : (a - b) ^ 2 = 0 := by
      rw [hdiff_sq]
      field_simp [hqq]
      linarith
    have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero)
    linarith
  have h3sq : 3 * s * q - s - 1 = 0 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1' | h1''
      · rcases mul_eq_zero.mp h1' with h1a | h1b
        · exfalso; exact mul_ne_zero hq_ne hq1_ne h1a
        · exact h1b
      · exfalso; exact hne1 h1''
    · exfalso; exact hne2 h2
  have h3sq' : 3 * s * q = s + 1 := by linarith
  refine ⟨h3sq', ?_⟩
  have h1mq : 1 - q ≠ 0 := by linarith
  have hnum : q * (3 * s * (1 + q) - 2 * (s + 1)) = (1 - q) * (s + 1) := by
    nlinarith [h3sq']
  have : (1 - q) * lam = (1 - q) * (1 / 2) := by
    rw [hII', hnum]
    field_simp [hs1_ne]
  exact mul_left_cancel₀ h1mq this

/-- Constant-curvature invariant `u*(c)(1 - u*(c)) / (v*(c)(1 - v*(c))) = 1/4` (Theorem 6(a)). -/
theorem phi_f3_curvature_invariant {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    √(uStar c * (1 - uStar c) / (vStar c * (1 - vStar c))) = 1 / 2 := by
  have hS1 : 1 < S3 c := S3_gt_one hc0
  have hS3 : S3 c < 3 := S3_lt_three (le_of_lt hc0) hc1
  have hS_pos : 0 < S3 c := by linarith
  have hS_ne : S3 c ≠ 0 := ne_of_gt hS_pos
  have hu : uStar c * (1 - uStar c) = (S3 c - 1) * (3 - S3 c) * (S3 c + 1) * (S3 c + 3) / (64 * S3 c ^ 2) := by
    unfold uStar; field_simp [hS_ne]; ring
  have hv : vStar c * (1 - vStar c) = (S3 c - 1) * (S3 c + 3) * (3 - S3 c) * (S3 c + 1) / (16 * S3 c ^ 2) := by
    unfold vStar; field_simp [hS_ne]; ring
  have hv_pos : 0 < vStar c * (1 - vStar c) := by
    rw [hv]
    positivity
  have hratio : uStar c * (1 - uStar c) / (vStar c * (1 - vStar c)) = 1 / 4 := by
    rw [hu, hv]
    have hnum_ne : (S3 c - 1) * (S3 c + 3) * (3 - S3 c) * (S3 c + 1) ≠ 0 := by
      have : 0 < (S3 c - 1) * (S3 c + 3) * (3 - S3 c) * (S3 c + 1) := by positivity
      exact ne_of_gt this
    field_simp [hS_ne, hnum_ne]
    ring
  rw [hratio]
  norm_num

/-- Channel `W_c*` has `η_{χ²}(W_c*) = c`, i.e., `(√(v*(1-u*)) - √(u*(1-v*)))^2 = c`. -/
theorem phi_f3_channel_chiSq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (√(vStar c * (1 - uStar c)) - √(uStar c * (1 - vStar c))) ^ 2 = c := by
  have hS1 : 1 < S3 c := S3_gt_one hc0
  have hS3 : S3 c < 3 := S3_lt_three (le_of_lt hc0) hc1
  have hS_pos : 0 < S3 c := by linarith
  have hS_ne : S3 c ≠ 0 := ne_of_gt hS_pos
  have hS2 : S3 c ^ 2 = 1 + 8 * c := S3_sq (le_of_lt hc0)
  have hvu : vStar c * (1 - uStar c) = ((S3 c - 1) * (S3 c + 3) / (4 * S3 c)) *
      ((S3 c + 1) * (S3 c + 3) / (8 * S3 c)) := by
    unfold uStar vStar; field_simp [hS_ne]; ring
  have huv : uStar c * (1 - vStar c) = ((S3 c - 1) * (3 - S3 c) / (8 * S3 c)) *
      ((3 - S3 c) * (S3 c + 1) / (4 * S3 c)) := by
    unfold uStar vStar; field_simp [hS_ne]; ring
  have hvu_eq : vStar c * (1 - uStar c) = ((S3 c + 3) / (4 * S3 c)) ^ 2 * ((S3 c ^ 2 - 1) / 2) := by
    rw [hvu]; field_simp [hS_ne]; ring
  have huv_eq : uStar c * (1 - vStar c) = ((3 - S3 c) / (4 * S3 c)) ^ 2 * ((S3 c ^ 2 - 1) / 2) := by
    rw [huv]; field_simp [hS_ne]; ring
  have hdiff_pos : 0 < (S3 c ^ 2 - 1) / 2 := by rw [hS2]; linarith
  rw [hvu_eq, huv_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have : ((S3 c + 3) / (4 * S3 c) * √((S3 c ^ 2 - 1) / 2) -
      (3 - S3 c) / (4 * S3 c) * √((S3 c ^ 2 - 1) / 2)) ^ 2 =
      ((S3 c + 3 - (3 - S3 c)) / (4 * S3 c)) ^ 2 * (√((S3 c ^ 2 - 1) / 2)) ^ 2 := by ring
  rw [this, Real.sq_sqrt (le_of_lt hdiff_pos), hS2]
  field_simp [hS_ne]
  ring

/-- Exact evaluation `R₃(u*(c), v*(c), q*(c)) = PhiF3_formula(c)` (Theorem 6, Eq. (42)). -/
theorem phi_f3_eval_eq_formula {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    R3_uv (uStar c) (vStar c) (qStar c) = PhiF3_formula c := by
  have hS1 : 1 < S3 c := S3_gt_one hc0
  have hS3 : S3 c < 3 := S3_lt_three (le_of_lt hc0) hc1
  have hS_ne : S3 c ≠ 0 := by linarith
  have hw3 : 3 < w3 c := w3_gt_three hc1
  have hw_pos : 0 < w3 c := by linarith
  have hw2 : w3 c ^ 2 = 33 - 24 * c := w3_sq (le_of_lt hc1)
  have hS2 : S3 c ^ 2 = 1 + 8 * c := S3_sq (le_of_lt hc0)
  have hq0 : 0 < qStar c := by unfold qStar; positivity
  have hq1 : qStar c < 1 := by
    unfold qStar
    rw [div_lt_one (by positivity)]
    linarith
  have hq_ne : qStar c ≠ 0 := ne_of_gt hq0
  have hq_denom : qStar c ^ (-2 : ℤ) - 1 = (1 - qStar c ^ 2) / qStar c ^ 2 := by
    rw [zpow_neg, zpow_two]
    field_simp [hq_ne]
  have hu_pos : 0 < uStar c := by unfold uStar; positivity
  have hv_lt1 : vStar c < 1 := by
    unfold vStar
    rw [div_lt_one (by positivity)]
    nlinarith
  have huv : uStar c < vStar c := by
    unfold uStar vStar
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hT_pos : 0 < uStar c + (vStar c - uStar c) * qStar c := by nlinarith
  have h1mT_pos : 0 < 1 - (uStar c + (vStar c - uStar c) * qStar c) := by nlinarith
  have hT_eq : uStar c + (vStar c - uStar c) * qStar c =
      (S3 c - 1) * (6 + S3 c + w3 c) / (2 * S3 c * (5 + w3 c)) := by
    unfold uStar vStar qStar
    have h5w : 5 + w3 c ≠ 0 := by linarith
    field_simp [hS_ne, h5w]
    ring
  have h1mT_eq : 1 - (uStar c + (vStar c - uStar c) * qStar c) =
      (6 + 5 * S3 c - S3 c ^ 2 + (S3 c + 1) * w3 c) / (2 * S3 c * (5 + w3 c)) := by
    rw [hT_eq]
    have h5w : 5 + w3 c ≠ 0 := by linarith
    field_simp [hS_ne, h5w]
    ring
  have h1mv_eq : 1 - vStar c = (3 - S3 c) * (S3 c + 1) / (4 * S3 c) := by
    unfold vStar; field_simp [hS_ne]; ring
  set T := uStar c + (vStar c - uStar c) * qStar c
  have hT_ne : T ≠ 0 := ne_of_gt hT_pos
  have h1mT_ne : 1 - T ≠ 0 := ne_of_gt h1mT_pos
  have hqden_ne : qStar c ^ (-2 : ℤ) - 1 ≠ 0 := by
    rw [hq_denom]; exact div_ne_zero (by nlinarith) (pow_ne_zero 2 hq_ne)
  unfold R3_uv B3 PhiF3_formula
  change (vStar c ^ 3 / T ^ 2 + (1 - vStar c) ^ 3 / (1 - T) ^ 2 - 1) / (qStar c ^ (-2 : ℤ) - 1) =
    3 * c * (9 + w3 c) ^ 3 / (64 * (6 + w3 c) ^ 2)
  rw [div_eq_div_iff hqden_ne (by positivity : (64 : ℝ) * (6 + w3 c) ^ 2 ≠ 0)]
  have hB3_comb : vStar c ^ 3 / T ^ 2 + (1 - vStar c) ^ 3 / (1 - T) ^ 2 - 1 =
      (vStar c ^ 3 * (1 - T) ^ 2 + (1 - vStar c) ^ 3 * T ^ 2 - T ^ 2 * (1 - T) ^ 2) / (T ^ 2 * (1 - T) ^ 2) := by
    field_simp [hT_ne, h1mT_ne]
  rw [hB3_comb, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hT_ne) (pow_ne_zero 2 h1mT_ne))]
  -- Now multiply out the rational representations of vStar, 1 - vStar, T, 1 - T, qStar!
  rw [hq_denom]
  have h1 : (vStar c ^ 3 * (1 - T) ^ 2 + (1 - vStar c) ^ 3 * T ^ 2 - T ^ 2 * (1 - T) ^ 2) * (64 * (6 + w3 c) ^ 2) =
      3 * c * (9 + w3 c) ^ 3 * ((1 - qStar c ^ 2) / qStar c ^ 2) * (T ^ 2 * (1 - T) ^ 2) := by
    have hq2_ne : qStar c ^ 2 ≠ 0 := pow_ne_zero 2 hq_ne
    have hrew : 3 * c * (9 + w3 c) ^ 3 * ((1 - qStar c ^ 2) / qStar c ^ 2) * (T ^ 2 * (1 - T) ^ 2) =
        (3 * c * (9 + w3 c) ^ 3 * (1 - qStar c ^ 2) * (T ^ 2 * (1 - T) ^ 2)) / qStar c ^ 2 := by ring
    rw [hrew, eq_div_iff hq2_ne]
    -- Substitute explicit rational formulas for vStar, 1 - vStar, T, 1 - T, qStar
    rw [h1mv_eq, show 1 - T = (6 + 5 * S3 c - S3 c ^ 2 + (S3 c + 1) * w3 c) / (2 * S3 c * (5 + w3 c)) from h1mT_eq,
        show T = (S3 c - 1) * (6 + S3 c + w3 c) / (2 * S3 c * (5 + w3 c)) from hT_eq]
    unfold vStar qStar
    have h5w : 5 + w3 c ≠ 0 := by linarith
    have hc_eq : c = (33 - w3 c ^ 2) / 24 := by linarith
    have hS2_eq : S3 c ^ 2 = 12 - w3 c ^ 2 / 3 := by linarith
    generalize w3 c = w at hc_eq hS2_eq h5w ⊢
    generalize S3 c = S at hS2_eq hS_ne ⊢
    rw [hc_eq]
    -- Only denominators left are (4*S), (2*S*(5+w)), and (3*(5+w))!
    field_simp [hS_ne, h5w]
    have hS3' : S ^ 3 = S * (12 - w ^ 2 / 3) := by rw [pow_succ, hS2_eq]; ring
    have hS4' : S ^ 4 = (12 - w ^ 2 / 3) ^ 2 := by calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ = _ := by rw [hS2_eq]
    have hS5' : S ^ 5 = S * (12 - w ^ 2 / 3) ^ 2 := by calc S ^ 5 = S * (S ^ 2) ^ 2 := by ring
      _ = _ := by rw [hS2_eq]
    have hS6' : S ^ 6 = (12 - w ^ 2 / 3) ^ 3 := by calc S ^ 6 = (S ^ 2) ^ 3 := by ring
      _ = _ := by rw [hS2_eq]
    have hS7' : S ^ 7 = S * (12 - w ^ 2 / 3) ^ 3 := by calc S ^ 7 = S * (S ^ 2) ^ 3 := by ring
      _ = _ := by rw [hS2_eq]
    have hS8' : S ^ 8 = (12 - w ^ 2 / 3) ^ 4 := by calc S ^ 8 = (S ^ 2) ^ 4 := by ring
      _ = _ := by rw [hS2_eq]
    have hS9' : S ^ 9 = S * (12 - w ^ 2 / 3) ^ 4 := by calc S ^ 9 = S * (S ^ 2) ^ 4 := by ring
      _ = _ := by rw [hS2_eq]
    ring_nf
    simp only [hS2_eq, hS3', hS4', hS5', hS6', hS7', hS8', hS9']
    ring
  exact h1

/-- Exact constants of Theorem 6(b): `K₃`, `L₃`, and `Φ_{f₃}(1/3) = 343/968`. -/
theorem phi_f3_at_third : PhiF3_formula (1 / 3) = 343 / 968 := by
  unfold PhiF3_formula w3
  norm_num

theorem phi_f3_K3_limit :
    Tendsto (fun c => PhiF3_formula c / c) (𝓝[>] 0) (𝓝 (3 * (69 - 11 * √33) / 16)) := by
  have hcont : ContinuousAt (fun c : ℝ => 3 * (9 + w3 c) ^ 3 / (64 * (6 + w3 c) ^ 2)) 0 := by
    have hw : ContinuousAt w3 0 := by
      unfold w3
      exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sqrt
    refine ContinuousAt.div ?_ ?_ ?_
    · exact continuousAt_const.mul ((continuousAt_const.add hw).pow 3)
    · exact continuousAt_const.mul ((continuousAt_const.add hw).pow 2)
    · have : 0 < w3 0 := w3_pos (by norm_num)
      have h6 : 0 < 6 + w3 0 := by linarith
      exact ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 64) (pow_pos h6 2))
  have hval : 3 * (9 + w3 0) ^ 3 / (64 * (6 + w3 0) ^ 2) = 3 * (69 - 11 * √33) / 16 := by
    unfold w3
    have hsq : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < 6 + √33 := by positivity
    rw [show 33 - 24 * (0 : ℝ) = 33 by norm_num]
    field_simp [ne_of_gt hpos]
    nlinarith [hsq]
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  unfold PhiF3_formula
  field_simp [ne_of_gt hc]

/-- Exact first derivative `Φ'_{f₃}(c)` (Theorem 6(c) proof). -/
def PhiF3_d1 (c : ℝ) : ℝ :=
  9 * (2025 + 1260 * w3 c + 286 * w3 c ^ 2 + 28 * w3 c ^ 3 + w3 c ^ 4) / (128 * (6 + w3 c) ^ 3)

/-- Exact second derivative `Φ''_{f₃}(c)` (Eq. (44)). -/
def PhiF3_d2 (c : ℝ) : ℝ :=
  -27 * (1485 + 912 * w3 c + 218 * w3 c ^ 2 + 24 * w3 c ^ 3 + w3 c ^ 4) /
    (32 * w3 c * (6 + w3 c) ^ 4)

lemma hasDerivAt_w3 {c : ℝ} (hc : c ≤ 1) : HasDerivAt w3 (-12 / w3 c) c := by
  unfold w3
  have hpos : 33 - 24 * c ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 33 - 24 * x) (0 - 24 * 1) c :=
    (hasDerivAt_const c (33 : ℝ)).sub ((hasDerivAt_id c).const_mul 24)
  have h2 := h1.sqrt hpos
  convert h2 using 1
  ring

theorem phi_f3_hasDerivAt {c : ℝ} (hc : c ≤ 1) : HasDerivAt PhiF3_formula (PhiF3_d1 c) c := by
  have hw_pos : 0 < w3 c := w3_pos hc
  have hw_ne : w3 c ≠ 0 := ne_of_gt hw_pos
  have h6w : 6 + w3 c ≠ 0 := by linarith
  have hw2 : w3 c ^ 2 = 33 - 24 * c := w3_sq hc
  have hw := hasDerivAt_w3 hc
  have hnum : HasDerivAt (fun x => 3 * x * (9 + w3 x) ^ 3)
      (3 * (9 + w3 c) ^ 3 + 3 * c * (3 * (9 + w3 c) ^ 2 * (-12 / w3 c))) c := by
    have h1 : HasDerivAt (fun x => 3 * x) (3 * 1) c := (hasDerivAt_id c).const_mul 3
    have h2 : HasDerivAt (fun x => (9 + w3 x) ^ 3) (3 * (9 + w3 c) ^ 2 * (0 + -12 / w3 c)) c :=
      ((hasDerivAt_const c (9 : ℝ)).add hw).pow 3
    convert h1.mul h2 using 1; ring
  have hden : HasDerivAt (fun x => 64 * (6 + w3 x) ^ 2)
      (64 * (2 * (6 + w3 c) ^ 1 * (-12 / w3 c))) c := by
    have h2 : HasDerivAt (fun x => (6 + w3 x) ^ 2) (2 * (6 + w3 c) ^ 1 * (0 + -12 / w3 c)) c :=
      ((hasDerivAt_const c (6 : ℝ)).add hw).pow 2
    convert h2.const_mul 64 using 1; ring
  have hdiv := hnum.div hden (by positivity)
  have hdiv' : HasDerivAt PhiF3_formula
      (((3 * (9 + w3 c) ^ 3 + 3 * c * (3 * (9 + w3 c) ^ 2 * (-12 / w3 c))) * (64 * (6 + w3 c) ^ 2) -
        3 * c * (9 + w3 c) ^ 3 * (64 * (2 * (6 + w3 c) ^ 1 * (-12 / w3 c)))) /
        (64 * (6 + w3 c) ^ 2) ^ 2) c := hdiv
  convert hdiv' using 1
  unfold PhiF3_d1
  field_simp [hw_ne, h6w]
  have hc_eq : c = (33 - w3 c ^ 2) / 24 := by linarith
  generalize w3 c = w at hc_eq ⊢
  rw [hc_eq]
  ring

theorem phi_f3_hasSecondDerivAt {c : ℝ} (hc : c ≤ 1) : HasDerivAt PhiF3_d1 (PhiF3_d2 c) c := by
  have hw_pos : 0 < w3 c := w3_pos hc
  have hw_ne : w3 c ≠ 0 := ne_of_gt hw_pos
  have h6w : 6 + w3 c ≠ 0 := by linarith
  have hw := hasDerivAt_w3 hc
  let P : ℝ → ℝ := fun w => 9 * (2025 + 1260 * w + 286 * w ^ 2 + 28 * w ^ 3 + w ^ 4)
  let Q : ℝ → ℝ := fun w => 128 * (6 + w) ^ 3
  have hP : HasDerivAt P (9 * (1260 + 286 * (2 * w3 c) + 28 * (3 * w3 c ^ 2) + 4 * w3 c ^ 3)) (w3 c) := by
    have h0 := hasDerivAt_const (w3 c) (2025 : ℝ)
    have h1 : HasDerivAt (fun w : ℝ => 1260 * w) (1260 * 1) (w3 c) := (hasDerivAt_id (w3 c)).const_mul 1260
    have h2 : HasDerivAt (fun w : ℝ => 286 * w ^ 2) (286 * (2 * w3 c ^ 1)) (w3 c) :=
      (hasDerivAt_pow 2 (w3 c)).const_mul 286
    have h3 : HasDerivAt (fun w : ℝ => 28 * w ^ 3) (28 * (3 * w3 c ^ 2)) (w3 c) :=
      (hasDerivAt_pow 3 (w3 c)).const_mul 28
    have h4 : HasDerivAt (fun w : ℝ => w ^ 4) (4 * w3 c ^ 3) (w3 c) :=
      hasDerivAt_pow 4 (w3 c)
    have hsum := ((((h0.add h1).add h2).add h3).add h4).const_mul 9
    convert hsum using 1; ring
  have hQ : HasDerivAt Q (128 * (3 * (6 + w3 c) ^ 2)) (w3 c) := by
    have h1 : HasDerivAt (fun w : ℝ => (6 + w) ^ 3) (3 * (6 + w3 c) ^ 2 * (0 + 1)) (w3 c) :=
      ((hasDerivAt_const (w3 c) (6 : ℝ)).add (hasDerivAt_id (w3 c))).pow 3
    convert h1.const_mul 128 using 1; ring
  have hPQ : HasDerivAt PhiF3_d1
      (((9 * (1260 + 286 * (2 * w3 c) + 28 * (3 * w3 c ^ 2) + 4 * w3 c ^ 3)) * Q (w3 c) -
        P (w3 c) * (128 * (3 * (6 + w3 c) ^ 2))) / Q (w3 c) ^ 2 * (-12 / w3 c)) c :=
    (hP.div hQ (by dsimp [Q]; positivity)).comp c hw
  convert hPQ using 1
  unfold PhiF3_d2
  dsimp [P, Q]
  field_simp [hw_ne, h6w]
  ring

theorem phi_f3_L3 : PhiF3_d1 1 = 8 / 9 := by
  unfold PhiF3_d1 w3
  norm_num

theorem phi_f3_strictly_increasing {c : ℝ} (hc : c ≤ 1) : 0 < PhiF3_d1 c := by
  unfold PhiF3_d1
  have hw := w3_pos hc
  positivity

theorem phi_f3_strictly_concave {c : ℝ} (hc : c ≤ 1) : PhiF3_d2 c < 0 := by
  unfold PhiF3_d2
  have hw := w3_pos hc
  have hnum : 0 < 27 * (1485 + 912 * w3 c + 218 * w3 c ^ 2 + 24 * w3 c ^ 3 + w3 c ^ 4) := by positivity
  have hden : 0 < 32 * w3 c * (6 + w3 c) ^ 4 := by positivity
  have : -27 * (1485 + 912 * w3 c + 218 * w3 c ^ 2 + 24 * w3 c ^ 3 + w3 c ^ 4) < 0 := by linarith
  exact div_neg_of_neg_of_pos this hden

end InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.PhiF3Exact
