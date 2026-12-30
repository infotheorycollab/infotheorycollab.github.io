import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveGeom

/-!
# Lemma 2: General Asymmetric Quadratic Pole-Freeness

Algebraic parts of Lemma 2 (`lem:pole-free`) of
`paper/slotted-aloha-three-user-stability/main.tex`:
- Part 1: `p₃`-independence of the pole equation `c u₀ = s₃ v₀`, exact cubic
  factorizations `P_pole(y₀) = (y₀ - 1) Q_pole(y₀)` (Bernoulli) and `v₀ Q_g(v₀)`
  (Geometric), proof that EVERY complex root of `Q_pole` and `Q_g` is real, and
  exclusion of all real solutions with `|y₀| < 1` and `x₀ ∈ [x₁, x₂] \ (-1, 1)`.
- Part 2: Removable-singularity algebraic certificates at `x = 1` across all
  three regimes `λ₃ > s₃`, `λ₃ < s₃`, and `λ₃ = s₃`.
- Part 3: Non-vanishing of `c v - s₂ u` on `∂Ω₂` and exact derivation of the
  oblique boundary condition (eq. (16)).
-/

noncomputable section

open Real Complex Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

namespace Params3

variable {P : Params3}

/-! ### Part 1a: `p₃`-independence of `c u₀ = s₃ v₀` (eq. (17)) -/

lemma pole_eq_p3_indep (u0 v0 : ℂ) :
    (P.c : ℂ) * u0 = (P.s3 : ℂ) * v0 ↔ (P.p2 : ℂ) * u0 = (1 - (P.p2 : ℂ)) * v0 := by
  have hq1 : (P.q1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.q1_pos.ne'
  have hp3 : (P.p3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hp3_pos.ne'
  have hfac : (P.q1 : ℂ) * (P.p3 : ℂ) ≠ 0 := mul_ne_zero hq1 hp3
  unfold c s3
  push_cast
  constructor <;> intro h
  · apply mul_left_cancel₀ hfac
    linear_combination h
  · linear_combination (P.q1 : ℂ) * (P.p3 : ℂ) * h

lemma pole_sum_eq (u0 v0 : ℂ) (h : (P.p2 : ℂ) * u0 = (1 - (P.p2 : ℂ)) * v0) :
    (P.s2 : ℂ) * u0 + (P.s3 : ℂ) * v0 = (P.q1 : ℂ) * (1 - (P.p2 : ℂ)) * v0 ∧
    (P.s2 : ℂ) * u0 + (P.s3 : ℂ) * v0 = (P.q1 : ℂ) * (P.p2 : ℂ) * u0 := by
  unfold s2 s3
  push_cast
  constructor
  · linear_combination (P.q1 : ℂ) * (1 - (P.p3 : ℂ)) * h
  · linear_combination -(P.q1 : ℂ) * (P.p3 : ℂ) * h

/-! ### Part 1b: Bernoulli `Q_pole` factorization and reality of all roots -/

/-- The quadratic factor `Q_pole(y)` for Bernoulli pole-freeness (explicit coefficients). -/
def bernApole (P : Params3) : ℝ :=
  (1 - P.q1 * (1 - P.p2)) * (2 * P.p2 - 1 + P.lam2 * (1 - P.p2)) * P.lam3

def bernBpole (P : Params3) : ℝ :=
  (1 - P.q1 * (1 - P.p2)) * (2 * P.p2 - 1 + P.lam2 * (1 - P.p2)) * (1 - P.lam3) +
  (1 - P.q1 * (1 - P.p2)) * (1 - P.lam2) * (1 - P.p2) * P.lam3 +
  P.q1 * (1 - P.p2) * (2 * P.p2 - 1 + P.lam2 * (1 - P.p2)) * P.lam3 +
  (1 - P.q1 * (1 - P.p2)) * (2 * P.p2 - 1 + P.lam2 * (1 - P.p2)) * P.lam3 -
  (2 * P.p2 - 1)

def bernCpole (P : Params3) : ℝ :=
  -P.q1 * (1 - P.p2) ^ 2 * (1 - P.lam2) * (1 - P.lam3)

def QpoleBern (P : Params3) (y : ℝ) : ℝ :=
  P.bernApole * y ^ 2 + P.bernBpole * y + P.bernCpole

def PpoleBern (P : Params3) (y : ℝ) : ℝ :=
  ((1 - P.q1 * (1 - P.p2)) * y + P.q1 * (1 - P.p2)) *
  ((2 * P.p2 - 1 + P.lam2 * (1 - P.p2)) * y + (1 - P.lam2) * (1 - P.p2)) *
  (P.lam3 * y + (1 - P.lam3)) -
  y * ((1 - P.p2) + (2 * P.p2 - 1) * y)

/-- Exact polynomial factorization `P_pole(y) = (y - 1) * Q_pole(y)`. -/
lemma PpoleBern_eq (P : Params3) (y : ℝ) :
    P.PpoleBern y = (y - 1) * P.QpoleBern y := by
  unfold PpoleBern QpoleBern bernApole bernBpole bernCpole
  ring

/-- Every complex root of `Q_pole` is real (`Δ(Q_pole) > 0`, or linear when `A_pole = 0`). -/
theorem bernoulli_Qpole_roots_real (hB1 : P.Branch1) :
    ∀ z : ℂ,
      (P.bernApole : ℂ) * z ^ 2 + (P.bernBpole : ℂ) * z + (P.bernCpole : ℂ) = 0 →
      z.im = 0 := by
  have h1mp2 : 0 < 1 - P.p2 := by linarith [P.hp2_lt]
  have h1ml2 : 0 < 1 - P.lam2 := by linarith [P.lam2_lt_one hB1]
  have h1ml3 : 0 < 1 - P.lam3 := by linarith [P.lam3_lt_one hB1]
  have hCneg : P.bernCpole < 0 := by
    unfold bernCpole
    have hq1 := P.q1_pos
    have : 0 < P.q1 * (1 - P.p2) ^ 2 * (1 - P.lam2) * (1 - P.lam3) := by positivity
    linarith
  have hdisc_or_lin : (P.bernApole = 0 ∧ P.bernBpole ≠ 0) ∨
      0 < P.bernBpole ^ 2 - 4 * P.bernApole * P.bernCpole := by
    by_cases hApos : 0 < P.bernApole
    · right; nlinarith [sq_nonneg P.bernBpole]
    · push_neg at hApos
      have h1mq : 0 < 1 - P.q1 * (1 - P.p2) := by
        nlinarith [P.q1_le_one, P.hp2_pos, P.q1_pos]
      have hfac_le : 2 * P.p2 - 1 + P.lam2 * (1 - P.p2) ≤ 0 := by
        unfold bernApole at hApos
        have hpos : 0 < (1 - P.q1 * (1 - P.p2)) * P.lam3 := mul_pos h1mq P.hlam3_pos
        nlinarith
      have h1m2p2 : 0 < 1 - 2 * P.p2 := by nlinarith [P.hlam2_pos]
      set ystar := (1 - P.p2) / (1 - 2 * P.p2)
      have hystar_gt1 : 1 < ystar := by
        dsimp only [ystar]
        rw [one_lt_div h1m2p2]; linarith [P.hp2_pos]
      have hQstar_pos : 0 < P.QpoleBern ystar := by
        have hPstar : P.PpoleBern ystar =
            ((1 - P.q1 * (1 - P.p2)) * ystar + P.q1 * (1 - P.p2)) *
            (P.lam2 * P.p2 * ystar) * (P.lam3 * ystar + (1 - P.lam3)) := by
          unfold PpoleBern
          have hlin : (1 - P.p2) + (2 * P.p2 - 1) * ystar = 0 := by
            dsimp only [ystar]
            have hinv : (1 - 2 * P.p2) * (1 - 2 * P.p2)⁻¹ = 1 := mul_inv_cancel₀ h1m2p2.ne'
            rw [div_eq_mul_inv]; linear_combination -(1 - P.p2) * hinv
          have hP2 : (2 * P.p2 - 1 + P.lam2 * (1 - P.p2)) * ystar + (1 - P.lam2) * (1 - P.p2) =
              P.lam2 * P.p2 * ystar := by
            dsimp only [ystar]
            have hinv : (1 - 2 * P.p2) * (1 - 2 * P.p2)⁻¹ = 1 := mul_inv_cancel₀ h1m2p2.ne'
            rw [div_eq_mul_inv]; linear_combination -(1 - P.p2) * (1 - P.lam2) * hinv
          rw [hlin, hP2]; ring
        have hPpos : 0 < P.PpoleBern ystar := by
          rw [hPstar]
          have hq1 := P.q1_pos; have hl2 := P.hlam2_pos; have hp2 := P.hp2_pos
          have hl3 := P.hlam3_pos; have hys : 0 < ystar := by linarith
          have h1 : 0 < (1 - P.q1 * (1 - P.p2)) * ystar + P.q1 * (1 - P.p2) := by positivity
          have h2 : 0 < P.lam2 * P.p2 * ystar := by positivity
          have h3 : 0 < P.lam3 * ystar + (1 - P.lam3) := by positivity
          exact mul_pos (mul_pos h1 h2) h3
        have hfac := P.PpoleBern_eq ystar
        rw [hfac] at hPpos
        nlinarith
      by_cases hA0 : P.bernApole = 0
      · left
        refine ⟨hA0, ?_⟩
        unfold QpoleBern at hQstar_pos
        rw [hA0] at hQstar_pos
        have : P.bernBpole * ystar > 0 := by linarith
        intro hB0; rw [hB0] at this; linarith
      · right
        have hAneg : P.bernApole < 0 := lt_of_le_of_ne hApos hA0
        unfold QpoleBern at hQstar_pos
        -- Since `A < 0` and `A y*^2 + B y* + C > 0`, `B^2 - 4 A C = (2 A y* + B)^2 - 4 A (A y*^2 + B y* + C) > 0`!
        nlinarith [sq_nonneg (2 * P.bernApole * ystar + P.bernBpole)]
  intro z hz
  -- Take imaginary part: `Im(A z^2 + B z + C) = z.im * (2 A z.re + B) = 0`.
  -- If `z.im ≠ 0`, then `2 A z.re + B = 0`, and substituting into `Re(A z^2 + B z + C) = 0`
  -- gives `-(B^2 - 4 A C) = 4 A^2 z.im^2 > 0`, contradicting `B^2 - 4 A C > 0` (or `A = 0, B ≠ 0`)!
  have him := congr_arg Complex.im hz
  have hre := congr_arg Complex.re hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    sq, zero_mul, add_zero, Complex.zero_im,
    Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at him hre
  by_contra hne
  rcases hdisc_or_lin with ⟨hA0, hBne⟩ | hdisc
  · rw [hA0] at him
    have : P.bernBpole * z.im = 0 := by linarith
    exact hne ((mul_eq_zero.mp this).resolve_left hBne)
  · have hlin : 2 * P.bernApole * z.re + P.bernBpole = 0 := by
      have : z.im * (2 * P.bernApole * z.re + P.bernBpole) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    -- Multiply `hre` by `4 * A`:
    -- `4 A (A (re^2 - im^2) + B re + C) = (2 A re + B)^2 - (B^2 - 4 A C) - 4 A^2 im^2 = 0`
    have h4 : (2 * P.bernApole * z.re + P.bernBpole) ^ 2 -
        (P.bernBpole ^ 2 - 4 * P.bernApole * P.bernCpole) -
        4 * P.bernApole ^ 2 * z.im ^ 2 = 0 := by
      nlinarith
    rw [hlin] at h4
    nlinarith [sq_nonneg (P.bernApole * z.im)]

/-! ### Part 1c: Geometric `Q_g` factorization and reality of all roots -/

def geomAg (P : Params3) : ℝ := -P.q1 * (1 - P.p2) ^ 2

def geomBg (P : Params3) : ℝ :=
  (1 - P.p2) * (1 + P.lam2) * (1 + P.lam3) -
  (1 - P.p2) * (1 + P.q1 * P.p2 + P.q1 * (1 - P.p2))

def geomCg (P : Params3) : ℝ :=
  P.p2 * (1 + P.lam3) + (1 - P.p2) * (1 + P.lam2) -
  (P.p2 + (1 - P.p2) + P.p2 * P.q1 * (1 - P.p2))

def QgGeom (P : Params3) (v : ℝ) : ℝ :=
  P.geomAg * v ^ 2 + P.geomBg * v + P.geomCg

/-- Exact factorization for Geometric pole-freeness: `v * Q_g(v)`. -/
lemma QgGeom_mul_v_eq (P : Params3) (v : ℝ) :
    (P.p2 + (1 - P.p2) * (1 + P.lam2) * v) * (1 + (1 + P.lam3) * v) -
    (P.p2 + (1 - P.p2) * v) * (1 + v) * (1 + P.q1 * (1 - P.p2) * v) =
    v * P.QgGeom v := by
  unfold QgGeom geomAg geomBg geomCg
  ring

/-- Every complex root of `Q_g` is real (`max(Q_g(v_A), Q_g(v_B)) > 0` with `A_g < 0`). -/
theorem geometric_Qg_roots_real :
    ∀ z : ℂ,
      (P.geomAg : ℂ) * z ^ 2 + (P.geomBg : ℂ) * z + (P.geomCg : ℂ) = 0 →
      z.im = 0 := by
  have h1mp2 : 0 < 1 - P.p2 := by linarith [P.hp2_lt]
  have hAg_neg : P.geomAg < 0 := by
    unfold geomAg
    have hq1 := P.q1_pos
    have : 0 < P.q1 * (1 - P.p2) ^ 2 := by positivity
    linarith
  have hpos_witness : ∃ v0 : ℝ, 0 < P.QgGeom v0 := by
    by_cases hcmp : 1 - P.p2 < P.p2 * (1 + P.lam3)
    · set vB := -1 / (1 + P.lam3)
      have hvB_neg : vB < 0 := by
        dsimp only [vB]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith [P.hlam3_pos])
      have hvB_gt : -1 < vB := by
        dsimp only [vB]; rw [lt_div_iff₀ (by linarith [P.hlam3_pos])]; linarith [P.hlam3_pos]
      have h1 : 1 + (1 + P.lam3) * vB = 0 := by
        dsimp only [vB]; field_simp [(by linarith [P.hlam3_pos] : 1 + P.lam3 ≠ 0)]; ring
      have h2 : 0 < P.p2 + (1 - P.p2) * vB := by
        dsimp only [vB]
        have hden : 0 < 1 + P.lam3 := by linarith [P.hlam3_pos]
        have : P.p2 + (1 - P.p2) * (-1 / (1 + P.lam3)) =
            (P.p2 * (1 + P.lam3) - (1 - P.p2)) / (1 + P.lam3) := by field_simp [hden.ne']; ring
        rw [this]; exact div_pos (by linarith) hden
      have h3 : 0 < 1 + vB := by linarith
      have h4 : 0 < 1 + P.q1 * (1 - P.p2) * vB := by
        have hq : P.q1 * (1 - P.p2) < 1 := by nlinarith [P.q1_le_one, P.hp2_pos, P.q1_pos]
        nlinarith
      have hmul := P.QgGeom_mul_v_eq vB
      rw [h1, mul_zero, zero_sub] at hmul
      have hneg : vB * P.QgGeom vB < 0 := by
        rw [← hmul]; nlinarith [mul_pos (mul_pos h2 h3) h4]
      exact ⟨vB, by nlinarith⟩
    · push_neg at hcmp
      have hp2_lt_half : P.p2 < 1 - P.p2 := by nlinarith [P.hp2_pos, P.hlam3_pos]
      set vA := -P.p2 / ((1 - P.p2) * (1 + P.lam2))
      have hden_pos : 0 < (1 - P.p2) * (1 + P.lam2) := mul_pos h1mp2 (by linarith [P.hlam2_pos])
      have hvA_neg : vA < 0 := div_neg_of_neg_of_pos (by linarith [P.hp2_pos]) hden_pos
      have hvA_gt : -1 < vA := by
        dsimp only [vA]; rw [lt_div_iff₀ hden_pos]; nlinarith [P.hlam2_pos, h1mp2]
      have h1 : P.p2 + (1 - P.p2) * (1 + P.lam2) * vA = 0 := by
        dsimp only [vA]
        have hinv : ((1 - P.p2) * (1 + P.lam2)) * ((1 - P.p2) * (1 + P.lam2))⁻¹ = 1 :=
          mul_inv_cancel₀ hden_pos.ne'
        rw [div_eq_mul_inv]; linear_combination -P.p2 * hinv
      have h2 : P.p2 + (1 - P.p2) * vA = P.p2 * P.lam2 / (1 + P.lam2) := by
        have h1l2 : 1 + P.lam2 ≠ 0 := by linarith [P.hlam2_pos]
        have h3 : (1 - P.p2) * vA = -P.p2 / (1 + P.lam2) := by
          dsimp only [vA]; rw [mul_div_assoc', mul_div_mul_left _ _ h1mp2.ne']
        rw [h3, eq_div_iff h1l2, add_mul, div_mul_cancel₀ _ h1l2]; ring
      have h2pos : 0 < P.p2 + (1 - P.p2) * vA := by
        rw [h2]; exact div_pos (mul_pos P.hp2_pos P.hlam2_pos) (by linarith [P.hlam2_pos])
      have h3 : 0 < 1 + vA := by linarith
      have h4 : 0 < 1 + P.q1 * (1 - P.p2) * vA := by
        have hq : P.q1 * (1 - P.p2) < 1 := by nlinarith [P.q1_le_one, P.hp2_pos, P.q1_pos]
        nlinarith
      have hmul := P.QgGeom_mul_v_eq vA
      rw [h1, zero_mul, zero_sub] at hmul
      have hneg : vA * P.QgGeom vA < 0 := by
        rw [← hmul]; nlinarith [mul_pos (mul_pos h2pos h3) h4]
      exact ⟨vA, by nlinarith⟩
  rcases hpos_witness with ⟨v0, hv0⟩
  unfold QgGeom at hv0
  have hdisc : 0 < P.geomBg ^ 2 - 4 * P.geomAg * P.geomCg := by
    nlinarith [sq_nonneg (2 * P.geomAg * v0 + P.geomBg)]
  intro z hz
  have him := congr_arg Complex.im hz
  have hre := congr_arg Complex.re hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    sq, zero_mul, add_zero, Complex.zero_im,
    Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at him hre
  by_contra hne
  have hlin : 2 * P.geomAg * z.re + P.geomBg = 0 := by
    have : z.im * (2 * P.geomAg * z.re + P.geomBg) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hne
  have h4 : (2 * P.geomAg * z.re + P.geomBg) ^ 2 -
      (P.geomBg ^ 2 - 4 * P.geomAg * P.geomCg) -
      4 * P.geomAg ^ 2 * z.im ^ 2 = 0 := by nlinarith
  rw [hlin] at h4
  nlinarith [sq_nonneg (P.geomAg * z.im)]

/-! ### Part 1d: Exclusion of real poles with `|y₀| < 1` and `x₀ ∈ [x₁, x₂] \ (-1, 1)` -/

private lemma im_eq_zero_of_inv_sub_one {z : ℂ} (hz : z ≠ 0)
    (h : (z⁻¹ - 1).im = 0) : z.im = 0 := by
  simpa only [Complex.sub_im, Complex.one_im, sub_zero, Complex.inv_im,
    div_eq_zero_iff, neg_eq_zero, (Complex.normSq_pos.mpr hz).ne', or_false] using h

/-- After clearing the two nonzero coordinates and arrival PGFs, the pole
equation forces both coordinates to be real for either arrival law. -/
theorem lemma2_pole_coordinates_real (hB1 : P.Branch1) (law : ArrivalLaw)
    {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hpgf : arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y ≠ 0)
    (hk : kernelR P law x y = 0)
    (hpole : (P.c : ℂ) * (x⁻¹ - 1) = (P.s3 : ℂ) * (y⁻¹ - 1)) :
    x.im = 0 ∧ y.im = 0 := by
  let p : ℂ := P.p2
  let q : ℂ := P.q1
  let v : ℂ := y⁻¹ - 1
  have hlin : p * (x⁻¹ - 1) = (1 - p) * v := (P.pole_eq_p3_indep _ _).mp hpole
  have hbal :
      (arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y)⁻¹ = 1 + q * (1 - p) * v := by
    have hsum := (P.pole_sum_eq _ _ hlin).1
    unfold kernelR at hk
    change (P.s2 : ℂ) * (x⁻¹ - 1) + (P.s3 : ℂ) * (y⁻¹ - 1) =
      q * (1 - p) * v at hsum
    linear_combination hk + hsum
  have hyv : y * (1 + v) = 1 := by
    dsimp only [v]
    rw [show (1 + (y⁻¹ - 1) : ℂ) = y⁻¹ by ring]
    exact mul_inv_cancel₀ hy
  have hxd : x * (p + (1 - p) * v) = p := by
    calc
      x * (p + (1 - p) * v) = x * (p * x⁻¹) := by rw [← hlin]; ring
      _ = p := by rw [mul_left_comm, mul_inv_cancel₀ hx, mul_one]
  have hreal : v.im = 0 := by
    cases law with
    | bernoulli =>
      let a : ℂ := (1 - p) + (2 * p - 1) * y
      have hya : y * (p + (1 - p) * v) = a := by
        dsimp only [a]
        linear_combination (1 - p) * hyv
      have hxa : x * a = p * y := by
        rw [← hya, mul_left_comm x y, hxd, mul_comm y]
      have hprod :
          arrivalPGF .bernoulli P.lam2 x * arrivalPGF .bernoulli P.lam3 y *
            (1 + q * (1 - p) * v) = 1 := by
        rw [← hbal, mul_inv_cancel₀ hpgf]
      have hfirst : (1 - q * (1 - p)) * y + q * (1 - p) =
          y * (1 + q * (1 - p) * v) := by
        linear_combination -q * (1 - p) * hyv
      have hsecond : (2 * p - 1 + (P.lam2 : ℂ) * (1 - p)) * y +
          (1 - (P.lam2 : ℂ)) * (1 - p) =
          a * arrivalPGF .bernoulli P.lam2 x := by
        unfold arrivalPGF
        dsimp only [a] at hxa ⊢
        linear_combination -(P.lam2 : ℂ) * hxa
      have hfactor :
          ((1 - q * (1 - p)) * y + q * (1 - p)) *
                ((2 * p - 1 + (P.lam2 : ℂ) * (1 - p)) * y +
                  (1 - (P.lam2 : ℂ)) * (1 - p)) *
                ((P.lam3 : ℂ) * y + (1 - (P.lam3 : ℂ))) - y * a =
            (y - 1) * ((P.bernApole : ℂ) * y ^ 2 + (P.bernBpole : ℂ) * y + (P.bernCpole : ℂ)) := by
        unfold bernApole bernBpole bernCpole
        dsimp only [a, p, q]
        push_cast
        ring
      have hz :
          (y - 1) * ((P.bernApole : ℂ) * y ^ 2 + (P.bernBpole : ℂ) * y + (P.bernCpole : ℂ)) = 0 := by
        rw [← hfactor, hfirst, hsecond,
          show (P.lam3 : ℂ) * y + (1 - (P.lam3 : ℂ)) =
            arrivalPGF .bernoulli P.lam3 y by exact add_comm _ _]
        linear_combination (y * a) * hprod
      have him : y.im = 0 := by
        rcases mul_eq_zero.mp hz with h | h
        · rw [sub_eq_zero.mp h, Complex.one_im]
        · exact P.bernoulli_Qpole_roots_real hB1 y h
      dsimp only [v]
      simp [Complex.inv_im, him]
    | geometric =>
      let d : ℂ := p + (1 - p) * v
      have hgeom : (1 + (P.lam2 : ℂ) * (1 - x)) * (1 + (P.lam3 : ℂ) * (1 - y)) =
          1 + q * (1 - p) * v := by
        simpa only [arrivalPGF, mul_inv_rev, inv_inv, mul_comm] using hbal
      have hfirst : (p + (1 - p) * (1 + (P.lam2 : ℂ)) * v) =
          d * (1 + (P.lam2 : ℂ) * (1 - x)) := by
        dsimp only [d]
        linear_combination (P.lam2 : ℂ) * hxd
      have hsecond : (1 + (1 + (P.lam3 : ℂ)) * v) =
          (1 + v) * (1 + (P.lam3 : ℂ) * (1 - y)) := by
        linear_combination (P.lam3 : ℂ) * hyv
      have hfactor :
          (p + (1 - p) * (1 + (P.lam2 : ℂ)) * v) * (1 + (1 + (P.lam3 : ℂ)) * v) -
                d * (1 + v) * (1 + q * (1 - p) * v) =
            v * ((P.geomAg : ℂ) * v ^ 2 + (P.geomBg : ℂ) * v + (P.geomCg : ℂ)) := by
        unfold geomAg geomBg geomCg
        dsimp only [d, p, q]
        push_cast
        ring
      have hz : v * ((P.geomAg : ℂ) * v ^ 2 + (P.geomBg : ℂ) * v + (P.geomCg : ℂ)) = 0 := by
        rw [← hfactor, hfirst, hsecond]
        linear_combination (d * (1 + v)) * hgeom
      rcases mul_eq_zero.mp hz with h | h
      · rw [h, Complex.zero_im]
      · exact P.geometric_Qg_roots_real v h
  have hux : (x⁻¹ - 1).im = 0 := by
    have him := congr_arg Complex.im hlin
    dsimp only [p] at him
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
      Complex.one_im, sub_zero, hreal, zero_mul, mul_zero, add_zero] at him
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using
      (mul_eq_zero.mp him).resolve_left P.hp2_pos.ne'
  exact ⟨im_eq_zero_of_inv_sub_one hx hux, im_eq_zero_of_inv_sub_one hy hreal⟩

/-- No real solution `(x₀, y₀)` of `p₂ u₀ = (1 - p₂) v₀` and `R(x₀, y₀) = 0`
satisfies `|y₀| < 1` and `x₀ ∈ [x₁, -1] ∪ (1, x_eq)`. -/
theorem lemma2_no_real_pole_in_domain (hB1 : P.Branch1) (law : ArrivalLaw)
    {x0 y0 x1 : ℝ} (hx0_ne : x0 ≠ 0) (hy0_ne : y0 ≠ 0)
    (hy0_abs : |y0| < 1) (hx0_abs : 1 ≤ |x0|) (hx0_ne1 : x0 ≠ 1)
    (hphi2_x1 : law = .bernoulli → 0 < arrivalPGFReal .bernoulli P.lam2 x1)
    (hpole : P.p2 * (x0⁻¹ - 1) = (1 - P.p2) * (y0⁻¹ - 1))
    (hR : arrivalPGFReal law P.lam2 x0 * arrivalPGFReal law P.lam3 y0 *
      (1 + P.q1 * P.p2 * (x0⁻¹ - 1)) = 1)
    (hdual : P.coeffAy law x0 * y0 ^ 2 + P.coeffBy law x0 * y0 + P.coeffCy law x0 = 0) :
    x0 < x1 ∨ P.xEq law ≤ x0 := by
  have hy0_neg : y0 < 0 := by
    by_contra hge
    push_neg at hge
    have hy0_pos : 0 < y0 := lt_of_le_of_ne hge hy0_ne.symm
    have hy0_lt1 : y0 < 1 := (abs_lt.mp hy0_abs).2
    have hv0_pos : 0 < y0⁻¹ - 1 := by
      have : 1 < y0⁻¹ := (one_lt_inv₀ hy0_pos).mpr hy0_lt1; linarith
    have hu0_pos : 0 < x0⁻¹ - 1 := by nlinarith [P.hp2_pos, P.hp2_lt]
    have hx0_pos : 0 < x0 := by
      have : 0 < x0⁻¹ := by linarith
      exact inv_pos.mp this
    have hx0_lt1 : x0 < 1 := (one_lt_inv₀ hx0_pos).mp (by linarith)
    rw [abs_of_pos hx0_pos] at hx0_abs
    linarith
  have hy0_gt_m1 : -1 < y0 := (abs_lt.mp hy0_abs).1
  by_cases hx0_pos : 0 < x0
  · -- Case `x0 > 1`: by Lemma 1(2) (`lemma1_dual_roots_on_Ioo`), `x0 < x_eq` is impossible!
    right
    by_contra hlt
    push_neg at hlt
    have hx0_gt1 : 1 < x0 := by
      rw [abs_of_pos hx0_pos] at hx0_abs
      exact lt_of_le_of_ne hx0_abs hx0_ne1.symm
    have hno := (lemma1_dual_roots_on_Ioo hB1 law hx0_gt1 hlt).2.2.2.1
    exact hno y0 hy0_neg.le hdual
  · -- Case `x0 ≤ -1`
    left
    have hx0_le_m1 : x0 ≤ -1 := by
      have hx0_neg : x0 < 0 := lt_of_le_of_ne (not_lt.mp hx0_pos) hx0_ne
      rw [abs_of_neg hx0_neg] at hx0_abs
      linarith
    have hu0_ge : -2 ≤ x0⁻¹ - 1 := by
      have : -1 ≤ x0⁻¹ := by
        have h1 : 1 ≤ -x0 := by linarith
        have h2 : (-x0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        rw [inv_neg] at h2; linarith
      linarith
    have hu0_lt : x0⁻¹ - 1 < -1 := by
      have : x0⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      linarith
    have hq1p2_lt1 : P.q1 * P.p2 < 1 := by nlinarith [P.q1_le_one, P.hp2_lt, P.q1_pos, P.hp2_pos]
    have hfac_abs : |1 + P.q1 * P.p2 * (x0⁻¹ - 1)| < 1 := by
      rw [abs_lt]
      have hq1p2_pos : 0 < P.q1 * P.p2 := mul_pos P.q1_pos P.hp2_pos
      have hneg : P.q1 * P.p2 * (x0⁻¹ - 1) < 0 := mul_neg_of_pos_of_neg hq1p2_pos (by linarith)
      have hlb : -2 < P.q1 * P.p2 * (x0⁻¹ - 1) := by nlinarith
      exact ⟨by linarith, by linarith⟩
    cases law with
    | bernoulli =>
      have hphi3_abs : |arrivalPGFReal .bernoulli P.lam3 y0| < 1 := by
        unfold arrivalPGFReal
        rw [abs_lt]
        have hlam3_lt1 := P.lam3_lt_one hB1
        constructor <;> nlinarith [P.hlam3_pos]
      have hprod_lt1 : |arrivalPGFReal .bernoulli P.lam3 y0 * (1 + P.q1 * P.p2 * (x0⁻¹ - 1))| < 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (arrivalPGFReal .bernoulli P.lam3 y0),
          abs_nonneg (1 + P.q1 * P.p2 * (x0⁻¹ - 1))]
      have hphi2_gt1 : 1 < |arrivalPGFReal .bernoulli P.lam2 x0| := by
        have habs : |arrivalPGFReal .bernoulli P.lam2 x0| *
            |arrivalPGFReal .bernoulli P.lam3 y0 * (1 + P.q1 * P.p2 * (x0⁻¹ - 1))| = 1 := by
          rw [← abs_mul, ← mul_assoc, hR, abs_one]
        nlinarith [abs_nonneg (arrivalPGFReal .bernoulli P.lam2 x0),
          abs_nonneg (arrivalPGFReal .bernoulli P.lam3 y0 * (1 + P.q1 * P.p2 * (x0⁻¹ - 1)))]
      have hphi2_lt1 : arrivalPGFReal .bernoulli P.lam2 x0 < 1 := by
        unfold arrivalPGFReal; nlinarith [P.hlam2_pos]
      have hphi2_neg : arrivalPGFReal .bernoulli P.lam2 x0 < 0 := by
        by_contra hge; push_neg at hge
        rw [abs_of_nonneg hge] at hphi2_gt1; linarith
      have hphi2_x1_pos := hphi2_x1 rfl
      unfold arrivalPGFReal at hphi2_neg hphi2_x1_pos
      nlinarith [P.hlam2_pos]
    | geometric =>
      exfalso
      unfold arrivalPGFReal at hR
      have h1 : 1 < 1 + P.lam2 * (1 - x0) := by nlinarith [P.hlam2_pos]
      have h2 : 1 < 1 + P.lam3 * (1 - y0) := by nlinarith [P.hlam3_pos]
      have hinv1 : (1 + P.lam2 * (1 - x0))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      have hinv2 : (1 + P.lam3 * (1 - y0))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
      have hinv1_pos : 0 < (1 + P.lam2 * (1 - x0))⁻¹ := inv_pos.mpr (by linarith)
      have hinv2_pos : 0 < (1 + P.lam3 * (1 - y0))⁻¹ := inv_pos.mpr (by linarith)
      have hlt : (1 + P.lam2 * (1 - x0))⁻¹ * (1 + P.lam3 * (1 - y0))⁻¹ *
          |1 + P.q1 * P.p2 * (x0⁻¹ - 1)| < 1 := by
        nlinarith [mul_pos hinv1_pos hinv2_pos, abs_nonneg (1 + P.q1 * P.p2 * (x0⁻¹ - 1))]
      have hle : 1 ≤ (1 + P.lam2 * (1 - x0))⁻¹ * (1 + P.lam3 * (1 - y0))⁻¹ *
          |1 + P.q1 * P.p2 * (x0⁻¹ - 1)| := by
        have := le_abs_self (1 + P.q1 * P.p2 * (x0⁻¹ - 1))
        nlinarith [mul_pos hinv1_pos hinv2_pos]
      linarith

/-! ### Part 2: Removable-singularity algebraic certificates at `x = 1` -/

/-- The three-regime non-degeneracy certificates at `x = 1` (Lemma 2(2)):
1. `λ₃ > s₃`: `y_eq < 1` so `c u(1) - s₃ v_eq = -s₃ (y_eq⁻¹ - 1) < 0`.
2. `λ₃ < s₃`: `c + s₃ (s₂ - λ₂)/(s₃ - λ₃) > 0` (simple zero of denominator).
3. `λ₃ = s₃`: `∂_x R(1, 1) = s₂ - λ₂ > 0` and `∂_{yy} R(1, 1) < 0`
   (`-2 s₃ (1 - s₃)` for Bernoulli, `-2 s₃` for Geometric). -/
theorem lemma2_part2_x1_regimes (hB1 : P.Branch1) (law : ArrivalLaw) :
    (P.s3 < P.lam3 → -P.s3 * ((P.yEq law)⁻¹ - 1) < 0) ∧
    (P.lam3 < P.s3 → 0 < P.c + P.s3 * ((P.s2 - P.lam2) / (P.s3 - P.lam3))) ∧
    (0 < P.s2 - P.lam2 ∧ -2 * P.s3 * (1 - P.s3) < 0 ∧ -2 * P.s3 < 0) := by
  have hs2_gt : 0 < P.s2 - P.lam2 := by linarith [P.lam2_lt_s2 hB1]
  have hs3_lt1 : P.s3 < 1 := by linarith [P.s2_add_s3_lt_one, P.s2_pos]
  refine ⟨?_, ?_, hs2_gt, by nlinarith [P.s3_pos], by linarith [P.s3_pos]⟩
  · intro hgt
    have hyeq_lt : P.yEq law < 1 := (yEq_lt_one_iff hB1 law).mpr hgt
    have hyeq_pos : 0 < P.yEq law := yEq_pos hB1 law
    have hv_pos : 0 < (P.yEq law)⁻¹ - 1 := by
      have : 1 < (P.yEq law)⁻¹ := (one_lt_inv₀ hyeq_pos).mpr hyeq_lt; linarith
    nlinarith [P.s3_pos]
  · intro hlt
    have hdiv : 0 < (P.s2 - P.lam2) / (P.s3 - P.lam3) := div_pos hs2_gt (by linarith)
    nlinarith [P.c_pos, P.s3_pos]

/-! ### Part 3: Non-vanishing of `c v - s₂ u` on `∂Ω₂` and oblique boundary condition (eq. (16)) -/

/-- On `Γ₂` (`Im x > 0`, `y ∈ (0, 1)` real), `Im(c v - s₂ u) = s₂ Im(x) / |x|² > 0`,
hence `c v - s₂ u ≠ 0`. -/
lemma cv_sub_s2u_im_pos (x : ℂ) {y : ℝ} (hxim : 0 < x.im) :
    let u := x⁻¹ - 1
    let v := ((y⁻¹ - 1 : ℝ) : ℂ)
    ((P.c : ℂ) * v - (P.s2 : ℂ) * u).im = P.s2 * x.im / Complex.normSq x ∧
    0 < ((P.c : ℂ) * v - (P.s2 : ℂ) * u).im ∧
    (P.c : ℂ) * v - (P.s2 : ℂ) * u ≠ 0 := by
  have hx_ne : x ≠ 0 := fun h => by rw [h] at hxim; simp at hxim
  have hns_pos : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx_ne
  have him_u : (x⁻¹ - 1).im = -x.im / Complex.normSq x := by
    simp [Complex.inv_im]
  have him : ((P.c : ℂ) * ((y⁻¹ - 1 : ℝ) : ℂ) - (P.s2 : ℂ) * (x⁻¹ - 1)).im =
      P.s2 * x.im / Complex.normSq x := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, him_u]
    ring
  have hpos : 0 < ((P.c : ℂ) * ((y⁻¹ - 1 : ℝ) : ℂ) - (P.s2 : ℂ) * (x⁻¹ - 1)).im := by
    rw [him]; exact div_pos (mul_pos P.s2_pos hxim) hns_pos
  have hne : (P.c : ℂ) * ((y⁻¹ - 1 : ℝ) : ℂ) - (P.s2 : ℂ) * (x⁻¹ - 1) ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at hpos; linarith
  exact ⟨him, hpos, hne⟩

/-- At the real endpoints `x₁ < 0` or `x₂ > 1` with `y ∈ (0, 1)`, `c v - s₂ u > 0`. -/
lemma cv_sub_s2u_real_pos {x y : ℝ} (hx : x < 0 ∨ 1 < x) (hy0 : 0 < y) (hy1 : y < 1) :
    0 < P.c * (y⁻¹ - 1) - P.s2 * (x⁻¹ - 1) := by
  have hv : 0 < y⁻¹ - 1 := by linarith [(one_lt_inv₀ hy0).mpr hy1]
  have hu : x⁻¹ - 1 < 0 := by
    rcases hx with hxneg | hxgt1
    · have : x⁻¹ < 0 := inv_lt_zero.mpr hxneg; linarith
    · have : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hxgt1; linarith
  nlinarith [P.c_pos, P.s2_pos]

/-- Derivation of the oblique boundary condition (eq. (16)) on `Γ₂`:
whenever `(c u - s₃ v) Ĥ₂(x) + (c v - s₂ u) Ĥ₃(y) - (s₂ u + s₃ v) = 0` with `y ∈ (0, 1)`
and `Ĥ₃(y) ∈ ℝ`, we have `Im(coeff(x) Ĥ₂(x)) = Im(rhs(x))`. -/
theorem lemma2_part3_oblique_bc (x : ℂ) {y : ℝ} (hxim : 0 < x.im)
    (H2hat : ℂ) (H3hat : ℝ)
    (hfeq : let u := x⁻¹ - 1
            let v := ((y⁻¹ - 1 : ℝ) : ℂ)
            ((P.c : ℂ) * u - (P.s3 : ℂ) * v) * H2hat +
            ((P.c : ℂ) * v - (P.s2 : ℂ) * u) * (H3hat : ℂ) -
            ((P.s2 : ℂ) * u + (P.s3 : ℂ) * v) = 0) :
    (P.bcCoeff x (y : ℂ) * H2hat).im = (P.bcRhs x (y : ℂ)).im := by
  have hden := (P.cv_sub_s2u_im_pos x (y := y) hxim).2.2
  have hv_eq : ((y : ℂ)⁻¹ - 1) = ((y⁻¹ - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hrel : P.bcCoeff x (y : ℂ) * H2hat - P.bcRhs x (y : ℂ) = (H3hat : ℂ) := by
    unfold bcCoeff bcRhs
    dsimp only
    rw [hv_eq, div_mul_eq_mul_div, ← sub_div, div_eq_iff hden]
    linear_combination -hfeq
  have him := congr_arg Complex.im hrel
  simp only [Complex.sub_im, Complex.ofReal_im] at him
  linarith

end Params3

open Lean Elab Command in
run_cmd do
  for n in [``Params3.bernoulli_Qpole_roots_real, ``Params3.geometric_Qg_roots_real,
      ``Params3.lemma2_pole_coordinates_real, ``Params3.lemma2_no_real_pole_in_domain,
      ``Params3.lemma2_part2_x1_regimes, ``Params3.lemma2_part3_oblique_bc] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
