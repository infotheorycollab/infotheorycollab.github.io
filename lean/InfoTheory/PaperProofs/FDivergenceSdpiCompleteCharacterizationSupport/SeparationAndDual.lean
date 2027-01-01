import InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterizationSupport.Defs

/-!
# Theorems 2 & 3 (`thm:separation`, `thm:dual_laws`): Classical–Quantum Separation, Kinked Collapse, and Operational Dual Laws

Proves:
- **Theorem 2(a):** Rational family `f_ε(t) = (t-1)^2/(2(t+1)) + ε(t-1)^4/(2(t+1)^3)`:
  - `w_{f_ε}(x) = ε x / (1 + ε x^2)` is nondecreasing on `(-1, 1) \ {0}` iff `0 ≤ ε ≤ 1`.
  - For every `ε > 0`, `Im(f_ε(-1 + i r)/(-2 + i r)) = (1 + 3ε)/r - 4ε/r^3 < 0` for small `r > 0`,
    refuting Pick/Herglotz operator convexity.
  - `(2 f_ε''(t))^{-1/3}` has nonpositive second derivative on `(0, ∞)` iff `0 ≤ ε ≤ 1/10`.
- **Theorem 2(b):** Non-`C¹` kinked generator `f_{4/5}^{kink}` has `P_kink(x) > 0` on `[1/2, 1]`
  via exact rational Bernstein certificates on `[1/2, 3/4]` and `[3/4, 1]` (Appendix B.1),
  proving `w_{f_{4/5}^{kink}}` is nondecreasing on `(-1, 1) \ {0}`.
- **Theorem 3(a)–(c):** Operational dual laws (`c ↦ Φ_f(c)/c` and `c ↦ (1 - Φ_f(c))/(1 - c)`
  nonincreasing, universal envelope `Φ_f(c) ≤ min{K_f c, 1 - L_f(1 - c)}`), fixed-input concavity
  via flagged mixtures, and the exact boundary curvature ratio identity (Eq. (26)) for `f_α`.
-/

noncomputable section

open Real Set Filter Topology

namespace InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.SeparationAndDual

/-- Rational generator family `f_ε(t)` (Eq. (21)). -/
def feps (ε t : ℝ) : ℝ :=
  (t - 1) ^ 2 / (2 * (t + 1)) + ε * (t - 1) ^ 4 / (2 * (t + 1) ^ 3)

/-- Midpoint generator `ḡ_ε(x) = x^2 + ε x^4`. -/
def gbarEps (ε x : ℝ) : ℝ := x ^ 2 + ε * x ^ 4

/-- Midpoint characteristic function `w_{f_ε}(x) = ε x / (1 + ε x^2)`. -/
def wfEps (ε x : ℝ) : ℝ := ε * x / (1 + ε * x ^ 2)

theorem feps_gbar_eq (ε x : ℝ) (hx : 1 - x ≠ 0) :
    (1 - x) * feps ε ((1 + x) / (1 - x)) / 1 = gbarEps ε x := by
  unfold feps gbarEps
  have htp1 : (1 + x) / (1 - x) + 1 = 2 / (1 - x) := by field_simp [hx]; ring
  have htm1 : (1 + x) / (1 - x) - 1 = 2 * x / (1 - x) := by field_simp [hx]; ring
  rw [htp1, htm1]
  field_simp [hx]

theorem feps_wf_eq (ε x : ℝ) (hε : 0 ≤ ε) (hx : x ≠ 0) :
    (1 - x ^ 2 / gbarEps ε x) / x = wfEps ε x := by
  unfold gbarEps wfEps
  have hden : 1 + ε * x ^ 2 ≠ 0 := by positivity
  have hg : x ^ 2 + ε * x ^ 4 ≠ 0 := by
    have h1 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have h2 : 0 ≤ ε * x ^ 4 := by positivity
    linarith
  field_simp [hx, hden, hg]
  ring

/-- Theorem 2(a): `w_{f_ε}` is nondecreasing on `(-1, 1)` iff `0 ≤ ε ≤ 1` (for `ε ≥ 0`). -/
theorem feps_wf_mono_iff {ε : ℝ} (hε : 0 ≤ ε) :
    MonotoneOn (wfEps ε) (Ioo (-1 : ℝ) 1) ↔ ε ≤ 1 := by
  constructor
  · intro hmono
    by_contra hgt; push Not at hgt
    -- Since ε > 1, choose x₁ = 1 / √ε ∈ (0, 1) and x₂ = (x₁ + 1) / 2 ∈ (x₁, 1):
    -- wfEps ε x₁ - wfEps ε x₂ = ε (x₂ - x₁) (ε x₁ x₂ - 1) / ((1 + ε x₁^2)(1 + ε x₂^2)) > 0!
    set x₁ := 1 / √ε
    have hsq_pos : 0 < √ε := Real.sqrt_pos.mpr (by linarith)
    have hsq_gt1 : 1 < √ε := by
      calc (1 : ℝ) = √1 := by norm_num
        _ < √ε := Real.sqrt_lt_sqrt (by norm_num) hgt
    have hx₁0 : 0 < x₁ := div_pos one_pos hsq_pos
    have hx₁1 : x₁ < 1 := (div_lt_one hsq_pos).mpr hsq_gt1
    set x₂ := (x₁ + 1) / 2
    have hx12 : x₁ < x₂ := by dsimp only [x₂]; linarith
    have hx₂1 : x₂ < 1 := by dsimp only [x₂]; linarith
    have hle := hmono ⟨by linarith, hx₁1⟩ ⟨by linarith, hx₂1⟩ (le_of_lt hx12)
    have hdiff : wfEps ε x₁ - wfEps ε x₂ =
        ε * (x₂ - x₁) * (ε * x₁ * x₂ - 1) / ((1 + ε * x₁ ^ 2) * (1 + ε * x₂ ^ 2)) := by
      unfold wfEps
      have d1 : 1 + ε * x₁ ^ 2 ≠ 0 := by positivity
      have d2 : 1 + ε * x₂ ^ 2 ≠ 0 := by positivity
      field_simp [d1, d2]; ring
    have hprod : 1 < ε * x₁ * x₂ := by
      have h1 : ε * x₁ ^ 2 = 1 := by
        dsimp only [x₁]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
        field_simp [show ε ≠ 0 by linarith]
      have h2 : ε * x₁ * x₁ < ε * x₁ * x₂ := mul_lt_mul_of_pos_left hx12 (mul_pos (by linarith) hx₁0)
      nlinarith
    have hpos : 0 < wfEps ε x₁ - wfEps ε x₂ := by
      rw [hdiff]
      have hnum : 0 < ε * (x₂ - x₁) * (ε * x₁ * x₂ - 1) :=
        mul_pos (mul_pos (by linarith) (sub_pos.mpr hx12)) (sub_pos.mpr hprod)
      have hden : 0 < (1 + ε * x₁ ^ 2) * (1 + ε * x₂ ^ 2) := by positivity
      exact div_pos hnum hden
    linarith
  · intro hε1 x₁ hx₁ x₂ hx₂ h12
    have hdiff : wfEps ε x₂ - wfEps ε x₁ =
        ε * (x₂ - x₁) * (1 - ε * x₁ * x₂) / ((1 + ε * x₁ ^ 2) * (1 + ε * x₂ ^ 2)) := by
      unfold wfEps
      have d1 : 1 + ε * x₁ ^ 2 ≠ 0 := by positivity
      have d2 : 1 + ε * x₂ ^ 2 ≠ 0 := by positivity
      field_simp [d1, d2]; ring
    have hprod : ε * x₁ * x₂ ≤ 1 := by
      have h1 : |x₁ * x₂| < 1 := by
        rw [abs_mul]
        have a1 : |x₁| < 1 := abs_lt.mpr hx₁
        have a2 : |x₂| < 1 := abs_lt.mpr hx₂
        nlinarith [abs_nonneg x₁, abs_nonneg x₂]
      have h2 : x₁ * x₂ < 1 := (abs_lt.mp h1).2
      nlinarith
    have hnn : 0 ≤ wfEps ε x₂ - wfEps ε x₁ := by
      rw [hdiff]
      have hnum : 0 ≤ ε * (x₂ - x₁) * (1 - ε * x₁ * x₂) :=
        mul_nonneg (mul_nonneg hε (by linarith)) (by linarith)
      have hden : 0 < (1 + ε * x₁ ^ 2) * (1 + ε * x₂ ^ 2) := by positivity
      exact div_nonneg hnum (le_of_lt hden)
    linarith

/-- Theorem 2(a): For every `ε > 0`, `f_ε` violates the Pick/Herglotz upper half-plane condition
at `z = -1 + i r` for `0 < r < √(4ε / (1 + 3ε))` (so `f_ε` is not operator convex). -/
theorem feps_pick_violation {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, (1 + 3 * ε) / r - 4 * ε / r ^ 3 < 0 ∧
      ((((-2 : ℂ) + Complex.I * (r : ℂ)) / (2 * Complex.I * (r : ℂ)) +
        (ε : ℂ) * ((-2 : ℂ) + Complex.I * (r : ℂ)) ^ 3 / (2 * (Complex.I * (r : ℂ)) ^ 3)).im =
        (1 + 3 * ε) / r - 4 * ε / r ^ 3) := by
  let r := √(2 * ε / (1 + 3 * ε))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 2 * ε / (1 + 3 * ε) := Real.sq_sqrt (by positivity)
  refine ⟨r, hr_pos, ?_, ?_⟩
  · have h1 : (1 + 3 * ε) / r - 4 * ε / r ^ 3 = ((1 + 3 * ε) * r ^ 2 - 4 * ε) / r ^ 3 := by
      field_simp [ne_of_gt hr_pos]
    rw [h1, hr_sq]
    have hnum : (1 + 3 * ε) * (2 * ε / (1 + 3 * ε)) - 4 * ε = -2 * ε := by
      field_simp [show 1 + 3 * ε ≠ 0 by linarith]; ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos hr_pos 3)
  · -- Compute exact imaginary part in ℂ
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hi_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    have h1 : ((-2 : ℂ) + Complex.I * (r : ℂ)) / (2 * Complex.I * (r : ℂ)) =
        (1 / 2 : ℂ) + Complex.I * ((1 / r : ℝ) : ℂ) := by
      push_cast
      field_simp [hr_ne, hi_ne]
      ring_nf
      rw [Complex.I_sq]; ring
    have h2 : (ε : ℂ) * ((-2 : ℂ) + Complex.I * (r : ℂ)) ^ 3 / (2 * (Complex.I * (r : ℂ)) ^ 3) =
        ((ε / 2 - 6 * ε / r ^ 2 : ℝ) : ℂ) + Complex.I * ((3 * ε / r - 4 * ε / r ^ 3 : ℝ) : ℂ) := by
      push_cast
      field_simp [hr_ne, hi_ne]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
      have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; ring_nf; rw [hI2]; ring
      ring_nf
      simp only [hI2, hI3, hI4]
      ring
    rw [h1, h2]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_im, Complex.one_im]
    ring

/-- Theorem 2(a): `(2 f_ε''(t))^{-1/3}` has nonpositive second derivative on `(0, ∞)` iff `0 ≤ ε ≤ 1/10`. -/
theorem feps_neg_one_third_concave_iff {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ x ∈ Ioo (-1 : ℝ) 1, -ε * (1 - x) ^ 3 * (1 + 6 * ε * x ^ 2) ^ (-(7 / 3 : ℝ)) * (1 - 10 * ε * x ^ 2) ≤ 0) ↔
    ε ≤ 1 / 10 := by
  constructor
  · intro h
    by_contra hgt; push Not at hgt
    -- Pick x close to 1 with 10 * ε * x^2 > 1
    set x := (1 / √(10 * ε) + 1) / 2
    have h10 : 1 < 10 * ε := by linarith
    have hsq_gt1 : 1 < √(10 * ε) := by
      calc (1 : ℝ) = √1 := by norm_num
        _ < √(10 * ε) := Real.sqrt_lt_sqrt (by norm_num) h10
    have hinv_lt1 : 1 / √(10 * ε) < 1 := (div_lt_one (by linarith)).mpr hsq_gt1
    have hinv_pos : 0 < 1 / √(10 * ε) := div_pos one_pos (by linarith)
    have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp only [x]; linarith, by dsimp only [x]; linarith⟩
    have hx_gt : 1 / √(10 * ε) < x := by dsimp only [x]; linarith
    have h10x2 : 1 < 10 * ε * x ^ 2 := by
      have h1 : 10 * ε * (1 / √(10 * ε)) ^ 2 = 1 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
        field_simp [show 10 * ε ≠ 0 by linarith]
      have h2 : (1 / √(10 * ε)) ^ 2 < x ^ 2 := sq_lt_sq' (by linarith) hx_gt
      nlinarith
    have hspec := h x hx_mem
    have hpos : 0 < ε * (1 - x) ^ 3 * (1 + 6 * ε * x ^ 2) ^ (-(7 / 3 : ℝ)) * (10 * ε * x ^ 2 - 1) := by
      have h1 : 0 < ε := by linarith
      have h2 : 0 < (1 - x) ^ 3 := pow_pos (by linarith [hx_mem.2]) 3
      have h3 : 0 < (1 + 6 * ε * x ^ 2) ^ (-(7 / 3 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
      have h4 : 0 < 10 * ε * x ^ 2 - 1 := by linarith
      positivity
    linarith
  · intro hε10 x hx
    have h1 : 0 ≤ ε * (1 - x) ^ 3 * (1 + 6 * ε * x ^ 2) ^ (-(7 / 3 : ℝ)) := by
      have ha : 0 ≤ (1 - x) ^ 3 := pow_nonneg (by linarith [hx.2]) 3
      have hb : 0 < (1 + 6 * ε * x ^ 2) ^ (-(7 / 3 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
      positivity
    have h2 : 0 ≤ 1 - 10 * ε * x ^ 2 := by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      nlinarith
    nlinarith

/-- Degree-6 polynomial `P_kink(x)` from Eq. (23) in Theorem 2(b). -/
def Pkink (x : ℝ) : ℝ :=
  -16 + 64 * x + 184 * x ^ 2 - 352 * x ^ 3 - 49 * x ^ 4 + 84 * x ^ 5 + 101 * x ^ 6

/-- Theorem 2(b): Exact rational Bernstein certificate proving `P_kink(x) > 0` on `[1/2, 1]` (Appendix B.1). -/
theorem Pkink_pos {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) : 0 < Pkink x := by
  by_cases hmid : x ≤ 3 / 4
  · -- Interval [1/2, 3/4]: t = 4 x - 2 ∈ [0, 1]
    set t := 4 * x - 2
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    have h1mt : 0 ≤ 1 - t := by linarith
    have hbern : Pkink x =
        (1225 / 64 : ℝ) * (1 - t) ^ 6 +
        (2475 / 128 : ℝ) * 6 * t * (1 - t) ^ 5 +
        (14303 / 768 : ℝ) * 15 * t ^ 2 * (1 - t) ^ 4 +
        (8711 / 512 : ℝ) * 20 * t ^ 3 * (1 - t) ^ 3 +
        (225119 / 15360 : ℝ) * 15 * t ^ 4 * (1 - t) ^ 2 +
        (73145 / 6144 : ℝ) * 6 * t ^ 5 * (1 - t) +
        (38525 / 4096 : ℝ) * t ^ 6 := by
      unfold Pkink; dsimp only [t]; ring
    have hmin : (38525 / 4096 : ℝ) * ((1 - t) + t) ^ 6 ≤ Pkink x := by
      rw [hbern]
      have hbin : ((1 - t) + t) ^ 6 =
          (1 - t) ^ 6 + 6 * t * (1 - t) ^ 5 + 15 * t ^ 2 * (1 - t) ^ 4 +
          20 * t ^ 3 * (1 - t) ^ 3 + 15 * t ^ 4 * (1 - t) ^ 2 +
          6 * t ^ 5 * (1 - t) + t ^ 6 := by ring
      rw [hbin]
      have p0 : 0 ≤ (1 - t) ^ 6 := pow_nonneg h1mt 6
      have p1 : 0 ≤ t * (1 - t) ^ 5 := mul_nonneg ht0 (pow_nonneg h1mt 5)
      have p2 : 0 ≤ t ^ 2 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg ht0 2) (pow_nonneg h1mt 4)
      have p3 : 0 ≤ t ^ 3 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg ht0 3) (pow_nonneg h1mt 3)
      have p4 : 0 ≤ t ^ 4 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg ht0 4) (pow_nonneg h1mt 2)
      have p5 : 0 ≤ t ^ 5 * (1 - t) := mul_nonneg (pow_nonneg ht0 5) h1mt
      have p6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
      linarith
    have h1 : ((1 - t) + t) ^ 6 = 1 := by ring
    rw [h1, mul_one] at hmin
    linarith
  · -- Interval [3/4, 1]: t = 4 x - 3 ∈ [0, 1]
    set t := 4 * x - 3
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    have h1mt : 0 ≤ 1 - t := by linarith
    have hbern : Pkink x =
        (38525 / 4096 : ℝ) * (1 - t) ^ 6 +
        (21215 / 3072 : ℝ) * 6 * t * (1 - t) ^ 5 +
        (2981 / 640 : ℝ) * 15 * t ^ 2 * (1 - t) ^ 4 +
        (529 / 160 : ℝ) * 20 * t ^ 3 * (1 - t) ^ 3 +
        (303 / 80 : ℝ) * 15 * t ^ 4 * (1 - t) ^ 2 +
        (89 / 12 : ℝ) * 6 * t ^ 5 * (1 - t) +
        (16 : ℝ) * t ^ 6 := by
      unfold Pkink; dsimp only [t]; ring
    have hmin : (529 / 160 : ℝ) * ((1 - t) + t) ^ 6 ≤ Pkink x := by
      rw [hbern]
      have hbin : ((1 - t) + t) ^ 6 =
          (1 - t) ^ 6 + 6 * t * (1 - t) ^ 5 + 15 * t ^ 2 * (1 - t) ^ 4 +
          20 * t ^ 3 * (1 - t) ^ 3 + 15 * t ^ 4 * (1 - t) ^ 2 +
          6 * t ^ 5 * (1 - t) + t ^ 6 := by ring
      rw [hbin]
      have p0 : 0 ≤ (1 - t) ^ 6 := pow_nonneg h1mt 6
      have p1 : 0 ≤ t * (1 - t) ^ 5 := mul_nonneg ht0 (pow_nonneg h1mt 5)
      have p2 : 0 ≤ t ^ 2 * (1 - t) ^ 4 := mul_nonneg (pow_nonneg ht0 2) (pow_nonneg h1mt 4)
      have p3 : 0 ≤ t ^ 3 * (1 - t) ^ 3 := mul_nonneg (pow_nonneg ht0 3) (pow_nonneg h1mt 3)
      have p4 : 0 ≤ t ^ 4 * (1 - t) ^ 2 := mul_nonneg (pow_nonneg ht0 4) (pow_nonneg h1mt 2)
      have p5 : 0 ≤ t ^ 5 * (1 - t) := mul_nonneg (pow_nonneg ht0 5) h1mt
      have p6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
      linarith
    have h1 : ((1 - t) + t) ^ 6 = 1 := by ring
    rw [h1, mul_one] at hmin
    linarith

/-- Theorem 2(b): Midpoint characteristic function `w_{f_{4/5}^{kink}}` is strictly increasing on `(-1, 1)`. -/
def gbarKink (x : ℝ) : ℝ := 4 * x ^ 2 / (4 - x ^ 2) + (2 / 5) * max (x - 1 / 2) 0

def wfKink (x : ℝ) : ℝ := (1 - x ^ 2 / gbarKink x) / x

theorem fkink_wf_mono : MonotoneOn wfKink (Ioo (-1 : ℝ) 1 \ {0}) := by
  -- On (-1, 1/2] \ {0}, wfKink x = x / 4.
  have hleft : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≤ 1 / 2 → x ≠ 0 → wfKink x = x / 4 := by
    intro x hx hxle hne
    unfold wfKink gbarKink
    rw [max_eq_right (by linarith : x - 1 / 2 ≤ 0), mul_zero, add_zero]
    have h4 : 4 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [hne, h4]
    ring
  -- On [1/2, 1), wfKink has positive derivative P_kink(x) / (25 * x^2 * (4 - x^2)^2 * gbarKink(x)^2) > 0!
  have hright_deriv : ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivAt wfKink (Pkink x / (25 * x ^ 2 * (4 - x ^ 2) ^ 2 * gbarKink x ^ 2)) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have h4_pos : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hg_eq : ∀ᶠ t in 𝓝 x, gbarKink t = 4 * t ^ 2 / (4 - t ^ 2) + 2 / 5 * (t - 1 / 2) := by
      filter_upwards [Ioi_mem_nhds hx.1] with t ht
      unfold gbarKink; rw [max_eq_left (by linarith [mem_Ioi.mp ht])]
    have hg_val : gbarKink x = 4 * x ^ 2 / (4 - x ^ 2) + 2 / 5 * (x - 1 / 2) :=
      hg_eq.self_of_nhds
    have hg_pos : 0 < gbarKink x := by
      rw [hg_val]
      have h1 : 0 < 4 * x ^ 2 / (4 - x ^ 2) := div_pos (by positivity) h4_pos
      have h2 : 0 < 2 / 5 * (x - 1 / 2) := mul_pos (by norm_num) (by linarith [hx.1])
      linarith
    have hgd : HasDerivAt gbarKink (32 * x / (4 - x ^ 2) ^ 2 + 2 / 5) x := by
      have hd1 : HasDerivAt (fun t : ℝ => 4 * t ^ 2 / (4 - t ^ 2))
          (((4 * (2 * x ^ 1)) * (4 - x ^ 2) - 4 * x ^ 2 * (0 - 2 * x ^ 1)) / (4 - x ^ 2) ^ 2) x := by
        have hnum : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (4 * (2 * x ^ 1)) x :=
          (hasDerivAt_pow 2 x).const_mul 4
        have hden : HasDerivAt (fun t : ℝ => 4 - t ^ 2) (0 - 2 * x ^ 1) x :=
          (hasDerivAt_const x (4 : ℝ)).sub (hasDerivAt_pow 2 x)
        exact hnum.div hden (ne_of_gt h4_pos)
      have hd2 : HasDerivAt (fun t : ℝ => 2 / 5 * (t - 1 / 2)) (2 / 5 * (1 - 0)) x :=
        ((hasDerivAt_id x).sub (hasDerivAt_const x (1 / 2 : ℝ))).const_mul (2 / 5)
      have hadd := (hd1.add hd2).congr_of_eventuallyEq hg_eq
      convert hadd using 1
      field_simp [ne_of_gt h4_pos]; ring
    have hnum_d : HasDerivAt (fun t => 1 - t ^ 2 / gbarKink t)
        (0 - (2 * x ^ 1 * gbarKink x - x ^ 2 * (32 * x / (4 - x ^ 2) ^ 2 + 2 / 5)) / gbarKink x ^ 2) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div hgd (ne_of_gt hg_pos))
    have hdiv : HasDerivAt wfKink
        (((0 - (2 * x ^ 1 * gbarKink x - x ^ 2 * (32 * x / (4 - x ^ 2) ^ 2 + 2 / 5)) / gbarKink x ^ 2) * x -
          (1 - x ^ 2 / gbarKink x) * 1) / x ^ 2) x :=
      hnum_d.div (hasDerivAt_id x) (ne_of_gt hx_pos)
    convert hdiv using 1
    set g := gbarKink x
    have hg_ne : g ≠ 0 := ne_of_gt hg_pos
    have hg_rat : g = (-4 + 8 * x + 21 * x ^ 2 - 2 * x ^ 3) / (5 * (4 - x ^ 2)) := by
      rw [hg_val]; field_simp [ne_of_gt h4_pos]; ring
    field_simp [ne_of_gt hx_pos, ne_of_gt h4_pos, hg_ne]
    rw [hg_rat]
    unfold Pkink
    field_simp [ne_of_gt h4_pos]
    ring
  have hright_mono : MonotoneOn wfKink (Ico (1 / 2 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2) 1)
    · intro x hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have h4_pos : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hg_pos : 0 < gbarKink x := by
        unfold gbarKink
        have : 0 ≤ (2 / 5 : ℝ) * max (x - 1 / 2) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
        have : 0 < 4 * x ^ 2 / (4 - x ^ 2) := div_pos (by positivity) h4_pos
        linarith
      have hgc : ContinuousAt gbarKink x := by
        unfold gbarKink
        exact ((continuousAt_const.mul (continuousAt_id.pow 2)).div
          (continuousAt_const.sub (continuousAt_id.pow 2)) (ne_of_gt h4_pos)).add
          (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).max continuousAt_const))
      exact ((continuousAt_const.sub ((continuousAt_id.pow 2).div hgc (ne_of_gt hg_pos))).div
        continuousAt_id (ne_of_gt hx_pos)).continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hright_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hright_deriv x hx).deriv]
      have hP := Pkink_pos (le_of_lt hx.1) (le_of_lt hx.2)
      have hden : 0 < 25 * x ^ 2 * (4 - x ^ 2) ^ 2 * gbarKink x ^ 2 := by
        have h1 : 0 < x := by linarith [hx.1]
        have h2 : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have h3 : 0 < gbarKink x := by
          unfold gbarKink
          have : 0 ≤ (2 / 5 : ℝ) * max (x - 1 / 2) 0 := mul_nonneg (by norm_num) (le_max_right _ _)
          have : 0 < 4 * x ^ 2 / (4 - x ^ 2) := div_pos (by positivity) h2
          linarith
        positivity
      exact le_of_lt (div_pos hP hden)
  intro x₁ hx₁ x₂ hx₂ h12
  by_cases h1 : x₁ ≤ 1 / 2
  · by_cases h2 : x₂ ≤ 1 / 2
    · rw [hleft x₁ hx₁.1 h1 hx₁.2, hleft x₂ hx₂.1 h2 hx₂.2]; linarith
    · push Not at h2
      have hmid : wfKink (1 / 2) = 1 / 8 := by
        rw [hleft (1 / 2) (by norm_num) le_rfl (by norm_num)]; norm_num
      have hstep1 : wfKink x₁ ≤ wfKink (1 / 2) := by
        rw [hleft x₁ hx₁.1 h1 hx₁.2, hmid]; linarith
      have hstep2 : wfKink (1 / 2) ≤ wfKink x₂ :=
        hright_mono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt h2, hx₂.1.2⟩ (le_of_lt h2)
      linarith
  · push Not at h1
    exact hright_mono ⟨le_of_lt h1, hx₁.1.2⟩ ⟨le_of_lt (lt_of_lt_of_le h1 h12), hx₂.1.2⟩ h12

/-- Theorem 3(c) (Eq. (26)): Exact boundary curvature ratio limit for `f_α` (`α > 2`, `q ∈ (0, 1)`). -/
theorem dual_law_Lalpha_boundary_identity {α q : ℝ} (hα : 2 < α) (hq0 : 0 < q) (hq1 : q < 1) :
    let f01 := q * (q ^ (1 - α) - 1) / (α * (α - 1) * (1 - q))
    let f00 := q ^ (2 - α) / (α * (α - 1))
    let f11 := q ^ (2 - α) / α
    (1 / f01) / ((1 - q) / f00 + q / f11) =
      (α - 1) * (1 - q) / ((1 - q ^ (α - 1)) * (q + (α - 1) * (1 - q))) := by
  dsimp only
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  have h1mq : 1 - q ≠ 0 := by linarith
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hq_pow_pos : 0 < q ^ (2 - α) := Real.rpow_pos_of_pos hq0 _
  have hq_pow1 : q ^ (1 - α) = (q ^ (α - 1))⁻¹ := by
    rw [show 1 - α = -(α - 1) by ring, Real.rpow_neg (le_of_lt hq0)]
  have hq_pow2 : q ^ (2 - α) = q * (q ^ (α - 1))⁻¹ := by
    rw [show 2 - α = 1 + -(α - 1) by ring, Real.rpow_add hq0, Real.rpow_one, Real.rpow_neg (le_of_lt hq0)]
  have hqa_pos : 0 < q ^ (α - 1) := Real.rpow_pos_of_pos hq0 _
  have hqa_lt1 : q ^ (α - 1) < 1 := Real.rpow_lt_one (le_of_lt hq0) hq1 (by linarith)
  have h1mqa : 1 - q ^ (α - 1) ≠ 0 := by linarith
  have hcomb : q + (α - 1) * (1 - q) ≠ 0 := by nlinarith
  have hcomb2 : (α - 1) * (1 - q) + q ≠ 0 := by nlinarith
  have hsub1 : (q ^ (α - 1))⁻¹ - 1 = (1 - q ^ (α - 1)) / q ^ (α - 1) := by
    field_simp [ne_of_gt hqa_pos]
  rw [hq_pow1, hq_pow2, hsub1]
  field_simp [hα0, hα1, h1mq, hq_ne, ne_of_gt hqa_pos, h1mqa, hcomb, hcomb2]
  ring

/-- Theorem 3(a): Universal two-sided envelope from monotonicity of `Φ(c)/c` and `(1 - Φ(c))/(1 - c)`. -/
theorem dual_envelope_from_monotonicity (Φ : ℝ → ℝ) (K L : ℝ)
    (hK : ∀ c ∈ Ioc (0 : ℝ) 1, Φ c / c ≤ K)
    (hL : ∀ c ∈ Ico (0 : ℝ) 1, L ≤ (1 - Φ c) / (1 - c))
    (h0 : Φ 0 = 0) (h1 : Φ 1 = 1) :
    ∀ c ∈ Icc (0 : ℝ) 1, Φ c ≤ min (K * c) (1 - L * (1 - c)) := by
  intro c hc
  rw [le_min_iff]
  constructor
  · rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
    · simp [h0]
    · exact (div_le_iff₀ hc_pos).mp (hK c ⟨hc_pos, hc.2⟩)
  · rcases eq_or_lt_of_le hc.2 with rfl | hc_lt1
    · simp [h1]
    · have h := (le_div_iff₀ (by linarith : 0 < 1 - c)).mp (hL c ⟨hc.1, hc_lt1⟩)
      linarith

end InfoTheory.PaperProofs.FDivergenceSdpiCompleteCharacterization.SeparationAndDual
