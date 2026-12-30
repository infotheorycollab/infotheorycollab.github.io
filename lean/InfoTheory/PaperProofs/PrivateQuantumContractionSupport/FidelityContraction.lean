import InfoTheory.PaperProofs.PrivateQuantumContractionSupport.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Theorem 1: Fidelity and Order-1/2 Sandwiched Rényi Contraction

Formalizes Section III (Theorem 1) of the manuscript:
1. 2×2 real positive-definite projective comparison and Helly intersecting-interval inequality.
2. Fuchs–Caves measurement and real 2×2 Gram matrix compression via Uhlmann purifications.
3. `fidelity_contraction_projDiameter`: `1 - F(T ρ, T σ)^2 ≤ tanh^2(Δ/4) (1 - F(ρ, σ)^2)`.
4. `fidelity_contraction_purePrivate`: `1 - F(T ρ, T σ)^2 ≤ tanh^2(ε/2) (1 - F(ρ, σ)^2)`.
5. `fidelity_contraction_sharp_purePair` and `fidelity_contraction_sharp_projDiameter`:
   exact attainment at every input fidelity `f ∈ [0, 1]` and for every prescribed pair of pure states.
6. `sandwichedRenyiHalf_contraction_purePrivate` and `sandwichedRenyiHalf_universal_coeff_eq`:
   sharp universal sandwiched Rényi order-1/2 contraction coefficient `tanh^2(ε/2)`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

namespace InfoTheory.PaperProofs.PrivateQuantumContraction

noncomputable section

/-! ### 1. Elementary Real Algebra: 2×2 Projective Bound and Intersecting Intervals -/

/-- For `t ≥ 0`, `cosh(t / 2) = 1 + 2 sinh^2(t / 4)`. -/
lemma cosh_half_eq_one_add_two_sq_sinh_quarter (t : ℝ) :
    Real.cosh (t / 2) = 1 + 2 * (Real.sinh (t / 4)) ^ 2 := by
  have h : t / 2 = 2 * (t / 4) := by ring
  rw [h, Real.cosh_two_mul, Real.cosh_sq]
  ring

/-- `1 ≤ cosh x` for all `x ∈ ℝ`. -/
lemma one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have h1 : Real.exp x + (Real.exp x)⁻¹ - 2 = (Real.exp x - 1) ^ 2 / Real.exp x := by
    field_simp [hpos.ne']; ring
  have hnn : 0 ≤ (Real.exp x - 1) ^ 2 / Real.exp x := div_nonneg (sq_nonneg _) hpos.le
  linarith

/-- `cosh` is strictly increasing on `[0, ∞)`. -/
lemma cosh_strictMonoOn_Ici : StrictMonoOn Real.cosh (Set.Ici 0) := by
  intro a ha b hb hab
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have ha1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have hlt : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have ha_pos : 0 < Real.exp a := Real.exp_pos a
  have hb_pos : 0 < Real.exp b := Real.exp_pos b
  have hdiff : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
      (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) / (Real.exp a * Real.exp b) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have hpos : 0 < (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) / (Real.exp a * Real.exp b) :=
    div_pos (mul_pos (sub_pos.mpr hlt) (by nlinarith)) (mul_pos ha_pos hb_pos)
  linarith

/-- Inverse hyperbolic sine `arsinh x = log(x + √(1 + x^2))`. -/
def realArsinh (x : ℝ) : ℝ := Real.log (x + Real.sqrt (1 + x ^ 2))

lemma realArsinh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ realArsinh x := by
  unfold realArsinh
  apply Real.log_nonneg
  have h1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith
  linarith

lemma sinh_realArsinh (x : ℝ) : Real.sinh (realArsinh x) = x := by
  unfold realArsinh
  have hpos : 0 < x + Real.sqrt (1 + x ^ 2) := by
    have hgt : |x| < Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
    linarith [neg_abs_le x]
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos]
  have hinv : (x + Real.sqrt (1 + x ^ 2))⁻¹ = Real.sqrt (1 + x ^ 2) - x := by
    rw [inv_eq_iff_eq_inv]
    have hprod : (x + Real.sqrt (1 + x ^ 2)) * (Real.sqrt (1 + x ^ 2) - x) = 1 := by
      have : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    exact eq_inv_of_mul_eq_one_left (by linarith)
  rw [hinv]; ring

lemma cosh_realArsinh (x : ℝ) : Real.cosh (realArsinh x) = Real.sqrt (1 + x ^ 2) := by
  unfold realArsinh
  have hpos : 0 < x + Real.sqrt (1 + x ^ 2) := by
    have hgt : |x| < Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
    linarith [neg_abs_le x]
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos]
  have hinv : (x + Real.sqrt (1 + x ^ 2))⁻¹ = Real.sqrt (1 + x ^ 2) - x := by
    have hprod : (x + Real.sqrt (1 + x ^ 2)) * (Real.sqrt (1 + x ^ 2) - x) = 1 := by
      have : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    exact (eq_inv_of_mul_eq_one_right hprod).symm
  rw [hinv]; ring

/-- `sinh(t)^2 / (1 + sinh(t)^2) = tanh(t)^2`. -/
lemma sq_sinh_div_one_add_sq_sinh (t : ℝ) :
    (Real.sinh t) ^ 2 / (1 + (Real.sinh t) ^ 2) = (Real.tanh t) ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq']

set_option maxHeartbeats 400000 in
/-- 2×2 real positive-definite projective comparison: if `C_i = s_i [[e^{y_i}, z_i], [z_i, e^{-y_i}]]`
    and `C_j = s_j [[e^{y_j}, z_j], [z_j, e^{-y_j}]]` obey the cross-ratio bound with `e^Δ`,
    then `(cosh(y_i - y_j) - z_i z_j) / (w_i w_j) ≤ 1 + 2 sinh^2(Δ / 4)`. -/
lemma twoByTwo_cosh_bound {Δ s₁ s₂ y₁ y₂ z₁ z₂ : ℝ} (hΔ : 0 ≤ Δ)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hz₁ : |z₁| < 1) (hz₂ : |z₂| < 1)
    (hcr : ∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) →
      (s₁ * (a ^ 2 * Real.exp y₁ + 2 * a * b * z₁ + b ^ 2 * Real.exp (-y₁))) *
      (s₂ * (c ^ 2 * Real.exp y₂ + 2 * c * d * z₂ + d ^ 2 * Real.exp (-y₂))) ≤
      Real.exp Δ *
      ((s₂ * (a ^ 2 * Real.exp y₂ + 2 * a * b * z₂ + b ^ 2 * Real.exp (-y₂))) *
       (s₁ * (c ^ 2 * Real.exp y₁ + 2 * c * d * z₁ + d ^ 2 * Real.exp (-y₁))))) :
    (Real.cosh (y₁ - y₂) - z₁ * z₂) / (Real.sqrt (1 - z₁ ^ 2) * Real.sqrt (1 - z₂ ^ 2)) ≤
      1 + 2 * (Real.sinh (Δ / 4)) ^ 2 := by
  set w₁ := Real.sqrt (1 - z₁ ^ 2)
  set w₂ := Real.sqrt (1 - z₂ ^ 2)
  have hz₁_sq : 0 < 1 - z₁ ^ 2 := by nlinarith [abs_lt.mp hz₁]
  have hz₂_sq : 0 < 1 - z₂ ^ 2 := by nlinarith [abs_lt.mp hz₂]
  have hw₁ : 0 < w₁ := Real.sqrt_pos.mpr hz₁_sq
  have hw₂ : 0 < w₂ := Real.sqrt_pos.mpr hz₂_sq
  have hw₁_sq : w₁ ^ 2 = 1 - z₁ ^ 2 := Real.sq_sqrt hz₁_sq.le
  have hw₂_sq : w₂ ^ 2 = 1 - z₂ ^ 2 := Real.sq_sqrt hz₂_sq.le
  -- Define the generalized eigenvalue quadratic λ^2 - B λ + P = 0
  set B := (2 * s₁ / (s₂ * w₂ ^ 2)) * (Real.cosh (y₁ - y₂) - z₁ * z₂)
  set P := (s₁ * w₁ / (s₂ * w₂)) ^ 2
  have hP_pos : 0 < P := sq_pos_of_pos (div_pos (mul_pos hs₁ hw₁) (mul_pos hs₂ hw₂))
  have hsqrtP : Real.sqrt P = s₁ * w₁ / (s₂ * w₂) :=
    Real.sqrt_sq (div_pos (mul_pos hs₁ hw₁) (mul_pos hs₂ hw₂)).le
  -- Check cosh(y₁ - y₂) - z₁ z₂ ≥ w₁ w₂
  have hzw : z₁ * z₂ + w₁ * w₂ ≤ 1 := by
    have hsq : (z₁ * w₂ - z₂ * w₁) ^ 2 ≥ 0 := sq_nonneg _
    have h1 : (z₁ * z₂ + w₁ * w₂) ^ 2 ≤ 1 := by
      have hid : (z₁ * z₂ + w₁ * w₂) ^ 2 + (z₁ * w₂ - z₂ * w₁) ^ 2 =
          (z₁ ^ 2 + w₁ ^ 2) * (z₂ ^ 2 + w₂ ^ 2) := by ring
      rw [hw₁_sq, hw₂_sq] at hid
      nlinarith
    nlinarith
  have hcosh_ge : w₁ * w₂ ≤ Real.cosh (y₁ - y₂) - z₁ * z₂ := by
    linarith [one_le_cosh_real (y₁ - y₂)]
  have hratio_ge_one : 1 ≤ (Real.cosh (y₁ - y₂) - z₁ * z₂) / (w₁ * w₂) :=
    (one_le_div (mul_pos hw₁ hw₂)).mpr hcosh_ge
  have hB_eq : B / (2 * Real.sqrt P) = (Real.cosh (y₁ - y₂) - z₁ * z₂) / (w₁ * w₂) := by
    rw [hsqrtP]
    dsimp [B]
    field_simp [hs₁.ne', hs₂.ne', hw₁.ne', hw₂.ne']
  have hdisc_nn : 0 ≤ B ^ 2 - 4 * P := by
    have h2 : 2 * Real.sqrt P ≤ B := by
      have := (one_le_div (mul_pos two_pos (Real.sqrt_pos.mpr hP_pos))).mp (hB_eq ▸ hratio_ge_one)
      linarith
    have h4 : (2 * Real.sqrt P) ^ 2 ≤ B ^ 2 := by nlinarith [Real.sqrt_nonneg P]
    rw [mul_pow, Real.sq_sqrt hP_pos.le] at h4
    linarith
  set lam₁ := (B - Real.sqrt (B ^ 2 - 4 * P)) / 2
  set lam₂ := (B + Real.sqrt (B ^ 2 - 4 * P)) / 2
  have hsum : lam₁ + lam₂ = B := by ring
  have hprod : lam₁ * lam₂ = P := by
    have hsq : (Real.sqrt (B ^ 2 - 4 * P)) ^ 2 = B ^ 2 - 4 * P := Real.sq_sqrt hdisc_nn
    dsimp [lam₁, lam₂]
    nlinarith
  have hlam₂_pos : 0 < lam₂ := by
    have hB_pos : 0 < B := by
      have : 0 < B / (2 * Real.sqrt P) := lt_of_lt_of_le zero_lt_one (hB_eq ▸ hratio_ge_one)
      exact (div_pos_iff_of_pos_right (mul_pos two_pos (Real.sqrt_pos.mpr hP_pos))).mp this
    have hsq_nn : 0 ≤ Real.sqrt (B ^ 2 - 4 * P) := Real.sqrt_nonneg _
    dsimp [lam₂]; linarith
  have hlam₁_pos : 0 < lam₁ := by
    nlinarith [hprod, hP_pos, hlam₂_pos]
  have hlam_le : lam₁ ≤ lam₂ := by
    dsimp [lam₁, lam₂]; linarith [Real.sqrt_nonneg (B ^ 2 - 4 * P)]
  -- For any root λ of λ^2 - B λ + P = 0, there exists nonzero (a, b) with Q₁(a,b) = λ Q₂(a,b)
  have hex_eig : ∀ lam : ℝ, lam ^ 2 - B * lam + P = 0 →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        s₁ * (a ^ 2 * Real.exp y₁ + 2 * a * b * z₁ + b ^ 2 * Real.exp (-y₁)) =
        lam * (s₂ * (a ^ 2 * Real.exp y₂ + 2 * a * b * z₂ + b ^ 2 * Real.exp (-y₂))) := by
    intro lam hlam
    set m00 := s₁ * Real.exp y₁ - lam * (s₂ * Real.exp y₂)
    set m01 := s₁ * z₁ - lam * (s₂ * z₂)
    set m11 := s₁ * Real.exp (-y₁) - lam * (s₂ * Real.exp (-y₂))
    have hdet : m00 * m11 - m01 ^ 2 = 0 := by
      have hcosh : 2 * Real.cosh (y₁ - y₂) =
          Real.exp y₁ * Real.exp (-y₂) + Real.exp (-y₁) * Real.exp y₂ := by
        rw [Real.cosh_eq, Real.exp_sub, Real.exp_neg, Real.exp_sub]
        have h1 : Real.exp y₁ * (Real.exp y₂)⁻¹ = Real.exp y₁ / Real.exp y₂ := div_eq_mul_inv _ _
        have h2 : (Real.exp y₁)⁻¹ * Real.exp y₂ = Real.exp y₂ / Real.exp y₁ := by
          rw [div_eq_mul_inv, mul_comm]
        rw [Real.exp_neg, Real.exp_neg, h1, h2]
        field_simp [(Real.exp_pos y₁).ne', (Real.exp_pos y₂).ne']
      have he1 : Real.exp y₁ * Real.exp (-y₁) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he2 : Real.exp y₂ * Real.exp (-y₂) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hexp : m00 * m11 - m01 ^ 2 = s₂ ^ 2 * w₂ ^ 2 * (lam ^ 2 - B * lam + P) := by
        dsimp [m00, m01, m11]
        have h1 : (s₁ * Real.exp y₁ - lam * (s₂ * Real.exp y₂)) *
            (s₁ * Real.exp (-y₁) - lam * (s₂ * Real.exp (-y₂))) -
            (s₁ * z₁ - lam * (s₂ * z₂)) ^ 2 =
            s₁ ^ 2 * (Real.exp y₁ * Real.exp (-y₁) - z₁ ^ 2) -
            lam * s₁ * s₂ * (Real.exp y₁ * Real.exp (-y₂) + Real.exp (-y₁) * Real.exp y₂ - 2 * z₁ * z₂) +
            lam ^ 2 * s₂ ^ 2 * (Real.exp y₂ * Real.exp (-y₂) - z₂ ^ 2) := by ring
        have hB' : s₂ ^ 2 * w₂ ^ 2 * B = 2 * s₁ * s₂ * (Real.cosh (y₁ - y₂) - z₁ * z₂) := by
          dsimp [B]; field_simp [hs₂.ne', hw₂.ne']
        have hP' : s₂ ^ 2 * w₂ ^ 2 * P = s₁ ^ 2 * w₁ ^ 2 := by
          dsimp [P]; field_simp [hs₂.ne', hw₂.ne']
        rw [h1, he1, he2, ← hcosh, ← hw₁_sq, ← hw₂_sq]
        calc s₁ ^ 2 * w₁ ^ 2 - lam * s₁ * s₂ * (2 * Real.cosh (y₁ - y₂) - 2 * z₁ * z₂) + lam ^ 2 * s₂ ^ 2 * w₂ ^ 2
            = s₂ ^ 2 * w₂ ^ 2 * lam ^ 2 - lam * (2 * s₁ * s₂ * (Real.cosh (y₁ - y₂) - z₁ * z₂)) + s₁ ^ 2 * w₁ ^ 2 := by ring
          _ = s₂ ^ 2 * w₂ ^ 2 * lam ^ 2 - lam * (s₂ ^ 2 * w₂ ^ 2 * B) + s₂ ^ 2 * w₂ ^ 2 * P := by rw [← hB', ← hP']
          _ = s₂ ^ 2 * w₂ ^ 2 * (lam ^ 2 - B * lam + P) := by ring
      rw [hexp, hlam, mul_zero]
    by_cases h0 : m00 = 0 ∧ m01 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      have : m00 = 0 := h0.1
      dsimp [m00] at this
      linarith
    · refine ⟨-m01, m00, ?_, ?_⟩
      · by_contra hne; push_neg at hne; exact h0 ⟨hne.2, by linarith [hne.1]⟩
      · have hquad : (-m01) ^ 2 * m00 + 2 * (-m01) * m00 * m01 + m00 ^ 2 * m11 =
            m00 * (m00 * m11 - m01 ^ 2) := by ring
        rw [hdet, mul_zero] at hquad
        dsimp [m00, m01, m11] at hquad
        linarith
  have hQ2_pos : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      0 < s₂ * (a ^ 2 * Real.exp y₂ + 2 * a * b * z₂ + b ^ 2 * Real.exp (-y₂)) := by
    intro a b hab
    apply mul_pos hs₂
    have he : Real.exp y₂ * Real.exp (-y₂) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcomp : a ^ 2 * Real.exp y₂ + 2 * a * b * z₂ + b ^ 2 * Real.exp (-y₂) =
        Real.exp (-y₂) * ((a * Real.exp y₂ + b * z₂) ^ 2 + b ^ 2 * (1 - z₂ ^ 2)) := by
      have h1 : Real.exp (-y₂) * (Real.exp y₂ * Real.exp y₂) = Real.exp y₂ := by
        calc Real.exp (-y₂) * (Real.exp y₂ * Real.exp y₂)
            = (Real.exp y₂ * Real.exp (-y₂)) * Real.exp y₂ := by ring
          _ = Real.exp y₂ := by rw [he, one_mul]
      have h2 : Real.exp (-y₂) * Real.exp y₂ = 1 := by rw [mul_comm, he]
      calc a ^ 2 * Real.exp y₂ + 2 * a * b * z₂ + b ^ 2 * Real.exp (-y₂)
          = a ^ 2 * (Real.exp (-y₂) * (Real.exp y₂ * Real.exp y₂)) +
            2 * a * b * z₂ * (Real.exp (-y₂) * Real.exp y₂) + b ^ 2 * Real.exp (-y₂) := by
              rw [h1, h2, mul_one]
        _ = Real.exp (-y₂) * ((a * Real.exp y₂ + b * z₂) ^ 2 + b ^ 2 * (1 - z₂ ^ 2)) := by ring
    rw [hcomp]
    apply mul_pos (Real.exp_pos _)
    rcases eq_or_ne b 0 with rfl | hb
    · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr rfl)
      have : 0 < (a * Real.exp y₂) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha (Real.exp_pos _).ne')
      nlinarith
    · have : 0 < b ^ 2 * (1 - z₂ ^ 2) := mul_pos (sq_pos_of_ne_zero hb) hz₂_sq
      nlinarith [sq_nonneg (a * Real.exp y₂ + b * z₂)]
  obtain ⟨a₁, b₁, hab₁, hQ₁⟩ := hex_eig lam₁ (by nlinarith [hsum, hprod])
  obtain ⟨a₂, b₂, hab₂, hQ₂⟩ := hex_eig lam₂ (by nlinarith [hsum, hprod])
  have hcr12 := hcr a₂ b₂ a₁ b₁ hab₂ hab₁
  rw [hQ₂, hQ₁] at hcr12
  have hlam_ratio : lam₂ ≤ Real.exp Δ * lam₁ := by
    have hp1 := hQ2_pos a₁ b₁ hab₁
    have hp2 := hQ2_pos a₂ b₂ hab₂
    set q1 := s₂ * (a₁ ^ 2 * Real.exp y₂ + 2 * a₁ * b₁ * z₂ + b₁ ^ 2 * Real.exp (-y₂))
    set q2 := s₂ * (a₂ ^ 2 * Real.exp y₂ + 2 * a₂ * b₂ * z₂ + b₂ ^ 2 * Real.exp (-y₂))
    have hp12 : 0 < q2 * q1 := mul_pos hp2 hp1
    have hcr12' : lam₂ * (q2 * q1) ≤ (Real.exp Δ * lam₁) * (q2 * q1) := by
      have : lam₂ * q2 * q1 ≤ Real.exp Δ * (q2 * (lam₁ * q1)) := hcr12
      linarith
    exact le_of_mul_le_mul_right hcr12' hp12
  -- Now B / (2 √P) = (lam₁ + lam₂) / (2 √(lam₁ lam₂)) ≤ cosh(Δ / 2) = 1 + 2 sinh^2(Δ / 4)
  rw [← hB_eq, ← cosh_half_eq_one_add_two_sq_sinh_quarter Δ]
  have hsqrt_le : Real.sqrt (lam₂ / lam₁) ≤ Real.exp (Δ / 2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (Δ / 2) = Δ by ring]
    exact (div_le_iff₀ hlam₁_pos).mpr hlam_ratio
  have hsqrt_ge : 1 ≤ Real.sqrt (lam₂ / lam₁) := by
    rw [Real.one_le_sqrt]
    exact (one_le_div hlam₁_pos).mpr hlam_le
  set r := Real.sqrt (lam₂ / lam₁)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hsqrt_ge
  have hB_r : B / (2 * Real.sqrt P) = (r + r⁻¹) / 2 := by
    rw [← hsum, ← hprod, Real.sqrt_mul hlam₁_pos.le]
    have hsq1 : Real.sqrt (lam₂ / lam₁) = Real.sqrt lam₂ / Real.sqrt lam₁ :=
      Real.sqrt_div hlam₂_pos.le lam₁
    have h1 : 0 < Real.sqrt lam₁ := Real.sqrt_pos.mpr hlam₁_pos
    have h2 : 0 < Real.sqrt lam₂ := Real.sqrt_pos.mpr hlam₂_pos
    have hr_eq : r = Real.sqrt lam₂ / Real.sqrt lam₁ := hsq1
    rw [hr_eq, inv_div]
    field_simp [h1.ne', h2.ne']
    rw [Real.sq_sqrt hlam₁_pos.le, Real.sq_sqrt hlam₂_pos.le]
    ring
  rw [hB_r, Real.cosh_eq, Real.exp_neg]
  set E := Real.exp (Δ / 2)
  have hE_pos : 0 < E := Real.exp_pos _
  -- Since 1 ≤ r ≤ E, r + 1/r ≤ E + 1/E because (E - r)(E r - 1) ≥ 0
  have hmono : r + r⁻¹ ≤ E + E⁻¹ := by
    have hdiff : (E + E⁻¹) - (r + r⁻¹) = (E - r) * (E * r - 1) / (E * r) := by
      field_simp [hE_pos.ne', hr_pos.ne']; ring
    have hEr : 1 ≤ E * r := one_le_mul_of_one_le_of_one_le (le_trans hsqrt_ge hsqrt_le) hsqrt_ge
    have hnn : 0 ≤ (E - r) * (E * r - 1) / (E * r) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hsqrt_le) (sub_nonneg.mpr hEr)) (mul_pos hE_pos hr_pos).le
    linarith
  linarith

/-- Core finite-sum interval-intersection bound from Section III:
    given `s_i > 0`, `y_i`, `|z_i| < 1` with `∑ s_i e^{y_i} = 1`, `∑ s_i e^{-y_i} = 1`,
    `∑ s_i z_i = f`, `∑ s_i = S`, and pairwise `cosh(y_i - y_j) - z_i z_j ≤ (1 + 2 k^2) w_i w_j`,
    we obtain `1 - S^2 ≤ (k^2 / (1 + k^2)) * (1 - f^2)`. -/
lemma intersecting_intervals_fidelity_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {k f S : ℝ} (hk : 0 ≤ k)
    (s y z : ι → ℝ)
    (hs : ∀ i, 0 < s i)
    (hz : ∀ i, |z i| < 1)
    (hsum_pos : ∑ i, s i * Real.exp (y i) = 1)
    (hsum_neg : ∑ i, s i * Real.exp (-y i) = 1)
    (hsum_z : ∑ i, s i * z i = f)
    (hsum_s : ∑ i, s i = S)
    (hpair : ∀ i j,
      (Real.cosh (y i - y j) - z i * z j) /
        (Real.sqrt (1 - (z i) ^ 2) * Real.sqrt (1 - (z j) ^ 2)) ≤ 1 + 2 * k ^ 2) :
    1 - S ^ 2 ≤ (k ^ 2 / (1 + k ^ 2)) * (1 - f ^ 2) := by
  let w : ι → ℝ := fun i => Real.sqrt (1 - (z i) ^ 2)
  have hw_pos : ∀ i, 0 < w i := fun i => Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp (hz i)])
  have hw_sq : ∀ i, (w i) ^ 2 = 1 - (z i) ^ 2 := fun i => Real.sq_sqrt (by nlinarith [abs_lt.mp (hz i)])
  let ell : ι → ℝ := fun i => realArsinh (k * w i)
  have hell_nn : ∀ i, 0 ≤ ell i := fun i =>
    realArsinh_nonneg (mul_nonneg hk (hw_pos i).le)
  -- Pairwise interval intersection: |y_i - y_j| ≤ ell_i + ell_j
  have hinter : ∀ i j, |y i - y j| ≤ ell i + ell j := by
    intro i j
    have h1 : Real.cosh (y i - y j) ≤ 1 + 2 * k ^ 2 * w i * w j := by
      have hp := (div_le_iff₀ (mul_pos (hw_pos i) (hw_pos j))).mp (hpair i j)
      have hzw : z i * z j + w i * w j ≤ 1 := by
        have hid : (z i * z j + w i * w j) ^ 2 + (z i * w j - z j * w i) ^ 2 =
            ((z i) ^ 2 + (w i) ^ 2) * ((z j) ^ 2 + (w j) ^ 2) := by ring
        rw [hw_sq i, hw_sq j] at hid
        nlinarith [sq_nonneg (z i * w j - z j * w i)]
      nlinarith
    have h2 : 1 + 2 * k ^ 2 * w i * w j ≤ Real.cosh (ell i + ell j) := by
      rw [Real.cosh_add, cosh_realArsinh, cosh_realArsinh, sinh_realArsinh, sinh_realArsinh]
      have hsq_ge : 1 + (k * w i) * (k * w j) ≤
          Real.sqrt (1 + (k * w i) ^ 2) * Real.sqrt (1 + (k * w j) ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        rw [Real.le_sqrt (by positivity) (by positivity)]
        nlinarith [sq_nonneg (k * w i - k * w j)]
      nlinarith
    have hcosh_le : Real.cosh |y i - y j| ≤ Real.cosh (ell i + ell j) := by
      rw [Real.cosh_abs]; linarith
    by_contra hgt
    push Not at hgt
    have hlt : Real.cosh (ell i + ell j) < Real.cosh |y i - y j| :=
      cosh_strictMonoOn_Ici (Set.mem_Ici.mpr (add_nonneg (hell_nn i) (hell_nn j)))
        (Set.mem_Ici.mpr (abs_nonneg _)) hgt
    linarith
  -- Helly on ℝ: choose common center y0 = max_j (y_j - ell_j)
  let lefts := Finset.univ.image (fun j : ι => y j - ell j)
  have hlefts_ne : lefts.Nonempty := Finset.univ_nonempty.image _
  let y0 := lefts.max' hlefts_ne
  obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp (Finset.max'_mem lefts hlefts_ne)
  have hcenter : ∀ i, |y i - y0| ≤ ell i := by
    intro i
    rw [abs_le]
    constructor
    · have hle : y j0 - ell j0 ≤ y i + ell i := by
        have := (abs_le.mp (hinter j0 i)).2
        linarith
      linarith
    · have hge : y i - ell i ≤ y0 :=
        Finset.le_max' lefts _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      linarith
  -- Sum cosh(y_i - y0) = cosh(y0) ≥ 1
  have hsum_cosh : ∑ i, s i * Real.cosh (y i - y0) = Real.cosh y0 := by
    have h1 : ∀ i, s i * Real.cosh (y i - y0) =
        (Real.exp (-y0) / 2) * (s i * Real.exp (y i)) +
        (Real.exp y0 / 2) * (s i * Real.exp (-y i)) := by
      intro i
      rw [Real.cosh_eq, show -(y i - y0) = y0 - y i by ring, Real.exp_sub, Real.exp_sub,
        Real.exp_neg, Real.exp_neg]
      field_simp [(Real.exp_pos (y i)).ne', (Real.exp_pos y0).ne']
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_pos, hsum_neg, mul_one,
      Real.cosh_eq]
    ring
  have h1_le_sum : 1 ≤ ∑ i, s i * Real.sqrt (1 + k ^ 2 * (1 - (z i) ^ 2)) := by
    calc (1 : ℝ) ≤ Real.cosh y0 := one_le_cosh_real y0
      _ = ∑ i, s i * Real.cosh (y i - y0) := hsum_cosh.symm
      _ ≤ ∑ i, s i * Real.sqrt (1 + k ^ 2 * (1 - (z i) ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          apply mul_le_mul_of_nonneg_left _ (hs i).le
          have hc : Real.cosh (y i - y0) ≤ Real.cosh (ell i) := by
            rw [← Real.cosh_abs]
            exact cosh_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr (abs_nonneg _))
              (Set.mem_Ici.mpr (hell_nn i)) (hcenter i)
          rw [cosh_realArsinh, mul_pow, hw_sq i] at hc
          exact hc
  -- Two Cauchy–Schwarz steps:
  -- (∑ s_i √(1 + k^2 (1 - z_i^2)))^2 ≤ S * (∑ s_i (1 + k^2 (1 - z_i^2)))
  -- and f^2 = (∑ s_i z_i)^2 ≤ S * (∑ s_i z_i^2)
  have hS_pos : 0 < S := by
    rw [← hsum_s]
    exact Finset.sum_pos (fun i _ => hs i) Finset.univ_nonempty
  have hcs1 : (∑ i, s i * Real.sqrt (1 + k ^ 2 * (1 - (z i) ^ 2))) ^ 2 ≤
      S * ∑ i, s i * (1 + k ^ 2 * (1 - (z i) ^ 2)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => Real.sqrt (s i))
      (fun i => Real.sqrt (s i) * Real.sqrt (1 + k ^ 2 * (1 - (z i) ^ 2)))
    have hL : ∑ i : ι, Real.sqrt (s i) * (Real.sqrt (s i) * Real.sqrt (1 + k ^ 2 * (1 - (z i) ^ 2))) =
        ∑ i : ι, s i * Real.sqrt (1 + k ^ 2 * (1 - (z i) ^ 2)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hs i).le]
    have hR1 : ∑ i : ι, (Real.sqrt (s i)) ^ 2 = S := by
      rw [← hsum_s]
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hs i).le
    have hR2 : ∑ i : ι, (Real.sqrt (s i) * Real.sqrt (1 + k ^ 2 * (1 - (z i) ^ 2))) ^ 2 =
        ∑ i : ι, s i * (1 + k ^ 2 * (1 - (z i) ^ 2)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hs i).le, Real.sq_sqrt (by nlinarith [hw_sq i, sq_nonneg k, sq_nonneg (w i)])]
    rwa [hL, hR1, hR2] at h
  have hcs2 : f ^ 2 ≤ S * ∑ i, s i * (z i) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => Real.sqrt (s i))
      (fun i => Real.sqrt (s i) * z i)
    have hL : ∑ i : ι, Real.sqrt (s i) * (Real.sqrt (s i) * z i) = f := by
      rw [← hsum_z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hs i).le]
    have hR1 : ∑ i : ι, (Real.sqrt (s i)) ^ 2 = S := by
      rw [← hsum_s]
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hs i).le
    have hR2 : ∑ i : ι, (Real.sqrt (s i) * z i) ^ 2 = ∑ i : ι, s i * (z i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hs i).le]
    rwa [hL, hR1, hR2] at h
  have hsum_expand : ∑ i, s i * (1 + k ^ 2 * (1 - (z i) ^ 2)) =
      (1 + k ^ 2) * S - k ^ 2 * ∑ i, s i * (z i) ^ 2 := by
    have : ∀ i, s i * (1 + k ^ 2 * (1 - (z i) ^ 2)) =
        (1 + k ^ 2) * s i - k ^ 2 * (s i * (z i) ^ 2) := fun i => by ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_s]
  have h1_le_sq : 1 ≤ S * ∑ i, s i * (1 + k ^ 2 * (1 - (z i) ^ 2)) := by
    calc (1 : ℝ) = 1 ^ 2 := by norm_num
      _ ≤ (∑ i, s i * Real.sqrt (1 + k ^ 2 * (1 - (z i) ^ 2))) ^ 2 :=
          pow_le_pow_left₀ zero_le_one h1_le_sum 2
      _ ≤ S * ∑ i, s i * (1 + k ^ 2 * (1 - (z i) ^ 2)) := hcs1
  rw [hsum_expand] at h1_le_sq
  have hcomb : 1 ≤ (1 + k ^ 2) * S ^ 2 - k ^ 2 * f ^ 2 := by
    nlinarith [sq_nonneg k]
  have h1k : 0 < 1 + k ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h1k]
  linarith

/-! ### 2. Main Fidelity Contraction Theorem (Theorem 1, Part 1) -/

/-- Root fidelity is preserved by isometric embedding `A ↦ V A Vᴴ` (`Vᴴ V = 1`). -/
lemma rootFidelity_isometry_conj {k d : ℕ} (V : Matrix (Fin d) (Fin k) ℂ) (hV : Vᴴ * V = 1)
    (ρ σ : DensityMatrix k) (ρ' σ' : DensityMatrix d)
    (hρ : ρ'.mat = V * ρ.mat * Vᴴ) (hσ : σ'.mat = V * σ.mat * Vᴴ) :
    rootFidelity ρ' σ' = rootFidelity ρ σ := by
  have hA : (V * CFC.sqrt ρ.mat) * (V * CFC.sqrt ρ.mat)ᴴ = ρ'.mat := by
    have hrh : (CFC.sqrt ρ.mat).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)).isHermitian
    rw [Matrix.conjTranspose_mul, hrh.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt ρ.mat),
      CFC.sqrt_mul_sqrt_self ρ.mat ρ.posSemidef.nonneg, ← Matrix.mul_assoc, hρ]
  have hB : (V * CFC.sqrt σ.mat) * (V * CFC.sqrt σ.mat)ᴴ = σ'.mat := by
    have hsh : (CFC.sqrt σ.mat).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.mat)).isHermitian
    rw [Matrix.conjTranspose_mul, hsh.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt σ.mat),
      CFC.sqrt_mul_sqrt_self σ.mat σ.posSemidef.nonneg, ← Matrix.mul_assoc, hσ]
  rw [rootFidelity_eq_traceNorm_purification ρ' σ' (V * CFC.sqrt ρ.mat) (V * CFC.sqrt σ.mat) hA hB]
  have hsh : (CFC.sqrt σ.mat).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.mat)).isHermitian
  have hmul : (V * CFC.sqrt σ.mat)ᴴ * (V * CFC.sqrt ρ.mat) = CFC.sqrt σ.mat * CFC.sqrt ρ.mat := by
    rw [Matrix.conjTranspose_mul, hsh.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV,
      Matrix.one_mul]
  rw [hmul]
  exact rootFidelity_symm σ ρ

/-- Root fidelity of `A` and `B` equals `Re Tr √(√A B √A)`. -/
lemma rootFidelity_eq_trace_sqrt_sandwich {d : ℕ} (ρ σ : DensityMatrix d) :
    rootFidelity ρ σ = (CFC.sqrt (CFC.sqrt ρ.mat * σ.mat * CFC.sqrt ρ.mat)).trace.re := by
  rw [rootFidelity_symm]
  unfold rootFidelity traceNorm
  have hrh : (CFC.sqrt ρ.mat).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.mat)).isHermitian
  have hsh : (CFC.sqrt σ.mat).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ.mat)).isHermitian
  have heq : (CFC.sqrt σ.mat * CFC.sqrt ρ.mat)ᴴ * (CFC.sqrt σ.mat * CFC.sqrt ρ.mat) =
      CFC.sqrt ρ.mat * σ.mat * CFC.sqrt ρ.mat := by
    rw [Matrix.conjTranspose_mul, hrh.eq, hsh.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt σ.mat), CFC.sqrt_mul_sqrt_self σ.mat σ.posSemidef.nonneg,
      ← Matrix.mul_assoc]
  rw [heq]

/-- Full-rank-output case of Theorem 1: if `T` has projective diameter `≤ Δ` and all outputs
    are positive definite, then `1 - F(T ρ, T σ)^2 ≤ tanh^2(Δ/4) (1 - F(ρ, σ)^2)`. -/
theorem fidelity_contraction_projDiameter_posDef {d₁ d₂ : ℕ}
    (T : QuantumChannel d₁ d₂) {Δ : ℝ} (hT : HasProjDiameterBound T Δ)
    (hpd : ∀ ω : DensityMatrix d₁, (T.applyMat ω.mat).PosDef)
    (ρ σ : DensityMatrix d₁) :
    1 - (rootFidelity (applyDensity T ρ) (applyDensity T σ)) ^ 2 ≤
      (Real.tanh (Δ / 4)) ^ 2 * (1 - (rootFidelity ρ σ) ^ 2) := by
  set f := rootFidelity ρ σ
  have hf_nn : 0 ≤ f := rootFidelity_nonneg ρ σ
  have hf_le : f ≤ 1 := rootFidelity_le_one ρ σ
  by_cases hf1 : f = 1
  · -- When F(ρ, σ) = 1, ρ = σ (from Uhlmann purifications with ⟨u, v⟩ = 1)
    obtain ⟨u, v, hu, hv, hun, hvn, huv⟩ := uhlmann_exists ρ σ
    have hdiff : vecNormSq (u - v) = 0 := by
      have h1 : vecInner (u - v) (u - v) =
          vecInner u u - vecInner u v - vecInner v u + vecInner v v := by
        simp [vecInner, dotProduct, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
          Finset.sum_add_distrib]
        ring
      have hre := congrArg Complex.re h1
      have hvu : vecInner v u = star (vecInner u v) := (vecInner_conj_symm u v).symm
      rw [vecInner_self, vecInner_self, vecInner_self, hun, hvn, hvu, huv,
        show rootFidelity ρ σ = 1 from hf1] at hre
      simpa using hre
    have huv_eq : u = v := by
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖(u - v) j‖)).mp hdiff i (Finset.mem_univ i)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))
    have hρσ : ρ = σ := by
      have hmat : ρ.mat = σ.mat := by rw [← hu, ← hv, huv_eq]
      cases ρ; cases σ; congr 1
    subst hρσ
    rw [rootFidelity_self, hf1]; norm_num
  have hf_lt : f < 1 := lt_of_le_of_ne hf_le hf1
  have hd₂_pos : 0 < d₂ := by
    by_contra h0
    have hd0 : d₂ = 0 := by omega
    subst hd0
    have := (applyDensity T ρ).trace_one
    simp at this
  haveI : Nonempty (Fin d₂) := ⟨⟨0, hd₂_pos⟩⟩
  -- Step 1: Uhlmann purifications of ρ and σ
  obtain ⟨u, v, hu, hv, hun, hvn, huv⟩ := uhlmann_exists ρ σ
  let Uρ : Matrix (Fin d₁) (Fin (2 * d₁)) ℂ := vecToMat u
  let Uσ : Matrix (Fin d₁) (Fin (2 * d₁)) ℂ := vecToMat v
  have hUρ : Uρ * Uρᴴ = ρ.mat := by rw [← partialTraceA_vecOuter, hu]
  have hUσ : Uσ * Uσᴴ = σ.mat := by rw [← partialTraceA_vecOuter, hv]
  have hUρσ : (Uσ * Uρᴴ).trace = (f : ℂ) := by
    calc (Uσ * Uρᴴ).trace = vecInner (matToVec Uρ) (matToVec Uσ) := (vecInner_matToVec Uρ Uσ).symm
      _ = vecInner u v := by rw [matToVec_vecToMat, matToVec_vecToMat]
      _ = (f : ℂ) := huv
  -- Step 2: Fuchs–Caves operator L on A = T ρ > 0, B = T σ > 0
  let A := T.applyMat ρ.mat
  let B := T.applyMat σ.mat
  have hA_pd : A.PosDef := hpd ρ
  have hB_pd : B.PosDef := hpd σ
  have hAh := hA_pd.posSemidef.isHermitian
  let UA : Matrix (Fin d₂) (Fin d₂) ℂ := hAh.eigenvectorUnitary
  let sqrtA : Matrix (Fin d₂) (Fin d₂) ℂ :=
    UA * Matrix.diagonal (fun i => (Real.sqrt (hAh.eigenvalues i) : ℂ)) * UAᴴ
  let invSqrtA : Matrix (Fin d₂) (Fin d₂) ℂ :=
    UA * Matrix.diagonal (fun i => (((Real.sqrt (hAh.eigenvalues i))⁻¹ : ℝ) : ℂ)) * UAᴴ
  have hUAL : UAᴴ * UA = 1 := hermitian_eigenvector_unitary_left hAh
  have hUAR : UA * UAᴴ = 1 := hermitian_eigenvector_unitary_right hAh
  have hsqrtA_eq_cfc : sqrtA = CFC.sqrt A := by
    rw [cfc_sqrt_spectral hA_pd.posSemidef]
  have hsqrtA_h : sqrtA.IsHermitian := by
    rw [hsqrtA_eq_cfc]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hinvA_h : invSqrtA.IsHermitian := by
    change (UA * Matrix.diagonal (fun i => (((Real.sqrt (hAh.eigenvalues i))⁻¹ : ℝ) : ℂ)) * UAᴴ)ᴴ =
      UA * Matrix.diagonal (fun i => (((Real.sqrt (hAh.eigenvalues i))⁻¹ : ℝ) : ℂ)) * UAᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hdiag : Matrix.diagonal (star (fun i => (((Real.sqrt (hAh.eigenvalues i))⁻¹ : ℝ) : ℂ))) =
        Matrix.diagonal (fun i => (((Real.sqrt (hAh.eigenvalues i))⁻¹ : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
  have hsqrtA_inv : sqrtA * invSqrtA = 1 := by
    dsimp [sqrtA, invSqrtA]
    rw [unitary_conj_mul hUAL, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i : Fin d₂ =>
        (Real.sqrt (hAh.eigenvalues i) : ℂ) * (((Real.sqrt (hAh.eigenvalues i))⁻¹ : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos : (Real.sqrt (hAh.eigenvalues i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hA_pd.eigenvalues_pos i)).ne'
        simp [mul_inv_cancel₀ hpos]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hUAR]
  have hinv_sqrtA : invSqrtA * sqrtA = 1 := by
    have := congrArg Matrix.conjTranspose hsqrtA_inv
    rw [Matrix.conjTranspose_mul, hinvA_h.eq, hsqrtA_h.eq, Matrix.conjTranspose_one] at this
    exact this
  have hsqrtA_sq : sqrtA * sqrtA = A := by
    rw [hsqrtA_eq_cfc]; exact CFC.sqrt_mul_sqrt_self A hA_pd.posSemidef.nonneg
  let M : Matrix (Fin d₂) (Fin d₂) ℂ := sqrtA * B * sqrtA
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · change (sqrtA * B * sqrtA)ᴴ = sqrtA * B * sqrtA
      have h1 : (sqrtA * B * sqrtA)ᴴ = sqrtAᴴ * (sqrtA * B)ᴴ := Matrix.conjTranspose_mul (sqrtA * B) sqrtA
      have h2 : (sqrtA * B)ᴴ = Bᴴ * sqrtAᴴ := Matrix.conjTranspose_mul sqrtA B
      rw [h1, h2, hsqrtA_h.eq, hB_pd.isHermitian.eq, ← Matrix.mul_assoc]
    · have hne : sqrtA.mulVec x ≠ 0 := by
        intro h0; apply hx
        have := congrArg invSqrtA.mulVec h0
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hinv_sqrtA, Matrix.one_mulVec] at this
        exact this
      have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hB_pd).2 hne
      have heq : star (sqrtA.mulVec x) ⬝ᵥ B.mulVec (sqrtA.mulVec x) = star x ⬝ᵥ M.mulVec x := by
        dsimp [M]
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hsqrtA_h.eq, Matrix.mul_assoc]
      rwa [heq] at h
  let sqrtM : Matrix (Fin d₂) (Fin d₂) ℂ := CFC.sqrt M
  have hsqrtM_eq := cfc_sqrt_spectral hM_pd.posSemidef
  have hsqrtM_pd : sqrtM.PosDef := by
    change (CFC.sqrt M).PosDef
    rw [hsqrtM_eq]
    have hD : (Matrix.diagonal (fun i : Fin d₂ =>
        (Real.sqrt (hM_pd.posSemidef.isHermitian.eigenvalues i) : ℂ))).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro i; exact Complex.zero_lt_real.mpr (Real.sqrt_pos.mpr (hM_pd.eigenvalues_pos i))
    let UM : Matrix (Fin d₂) (Fin d₂) ℂ := hM_pd.posSemidef.isHermitian.eigenvectorUnitary
    have hUML : UMᴴ * UM = 1 := hermitian_eigenvector_unitary_left hM_pd.posSemidef.isHermitian
    have hUMR : UM * UMᴴ = 1 := hermitian_eigenvector_unitary_right hM_pd.posSemidef.isHermitian
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · exact (diagonal_real_posSemidef _ (fun i => Real.sqrt_nonneg _)).mul_mul_conjTranspose_same UM |>.isHermitian
    · have hne : UMᴴ.mulVec x ≠ 0 := by
        intro h0; apply hx
        have := congrArg UM.mulVec h0
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hUMR, Matrix.one_mulVec] at this
        exact this
      have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hne
      have heq : star (UMᴴ.mulVec x) ⬝ᵥ
          (Matrix.diagonal (fun i : Fin d₂ => (Real.sqrt (hM_pd.posSemidef.isHermitian.eigenvalues i) : ℂ))).mulVec (UMᴴ.mulVec x) =
          star x ⬝ᵥ (UM * Matrix.diagonal (fun i : Fin d₂ => (Real.sqrt (hM_pd.posSemidef.isHermitian.eigenvalues i) : ℂ)) * UMᴴ).mulVec x := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rwa [heq] at h
  have hsqrtM_sq : sqrtM * sqrtM = M := CFC.sqrt_mul_sqrt_self M hM_pd.posSemidef.nonneg
  let L : Matrix (Fin d₂) (Fin d₂) ℂ := invSqrtA * sqrtM * invSqrtA
  have hL_pd : L.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · change (invSqrtA * sqrtM * invSqrtA)ᴴ = invSqrtA * sqrtM * invSqrtA
      have h1 : (invSqrtA * sqrtM * invSqrtA)ᴴ = invSqrtAᴴ * (invSqrtA * sqrtM)ᴴ :=
        Matrix.conjTranspose_mul (invSqrtA * sqrtM) invSqrtA
      have h2 : (invSqrtA * sqrtM)ᴴ = sqrtMᴴ * invSqrtAᴴ := Matrix.conjTranspose_mul invSqrtA sqrtM
      rw [h1, h2, hinvA_h.eq, hsqrtM_pd.isHermitian.eq, ← Matrix.mul_assoc]
    · have hne : invSqrtA.mulVec x ≠ 0 := by
        intro h0; apply hx
        have := congrArg sqrtA.mulVec h0
        rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hsqrtA_inv, Matrix.one_mulVec] at this
        exact this
      have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hsqrtM_pd).2 hne
      have heq : star (invSqrtA.mulVec x) ⬝ᵥ sqrtM.mulVec (invSqrtA.mulVec x) = star x ⬝ᵥ L.mulVec x := by
        dsimp [L]
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hinvA_h.eq, Matrix.mul_assoc]
      rwa [heq] at h
  have hLAL : L * A * L = B := by
    dsimp [L]
    calc (invSqrtA * sqrtM * invSqrtA) * A * (invSqrtA * sqrtM * invSqrtA)
        = invSqrtA * sqrtM * (invSqrtA * (sqrtA * sqrtA) * invSqrtA) * sqrtM * invSqrtA := by
          rw [hsqrtA_sq]; simp [Matrix.mul_assoc]
      _ = invSqrtA * (sqrtM * sqrtM) * invSqrtA := by
          have h1 : invSqrtA * (sqrtA * sqrtA) * invSqrtA = 1 := by
            calc invSqrtA * (sqrtA * sqrtA) * invSqrtA
                = (invSqrtA * sqrtA) * (sqrtA * invSqrtA) := by simp [Matrix.mul_assoc]
              _ = 1 * 1 := by rw [hinv_sqrtA, hsqrtA_inv]
              _ = 1 := Matrix.one_mul 1
          rw [h1, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = invSqrtA * (sqrtA * B * sqrtA) * invSqrtA := by rw [hsqrtM_sq]
      _ = (invSqrtA * sqrtA) * B * (sqrtA * invSqrtA) := by simp [Matrix.mul_assoc]
      _ = B := by rw [hinv_sqrtA, hsqrtA_inv, Matrix.one_mul, Matrix.mul_one]
  -- Eigenbasis of L
  have hLh := hL_pd.isHermitian
  let UL : Matrix (Fin d₂) (Fin d₂) ℂ := hLh.eigenvectorUnitary
  let e : Fin d₂ → Fin d₂ → ℂ := fun i k => UL k i
  let P : Fin d₂ → Matrix (Fin d₂) (Fin d₂) ℂ := fun i => vecOuter (e i) (e i)
  have hP_psd : ∀ i, (P i).PosSemidef := fun i => vecOuter_posSemidef (e i)
  have hP_sum : ∑ i : Fin d₂, P i = 1 := by
    have hUR := hermitian_eigenvector_unitary_right hLh
    ext r s
    have h := congrFun (congrFun hUR r) s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
    simpa only [P, e, vecOuter, Matrix.sum_apply, Matrix.of_apply] using h
  have htr_outer : ∀ (i : Fin d₂) (X : Matrix (Fin d₂) (Fin d₂) ℂ),
      (P i * X).trace = star (e i) ⬝ᵥ X.mulVec (e i) := by
    intro i X
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, vecOuter, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  -- Outcome probabilities p_i, q_i
  let p : Fin d₂ → ℝ := fun i => (P i * A).trace.re
  let q : Fin d₂ → ℝ := fun i => (P i * B).trace.re
  have hp_pos : ∀ i, 0 < p i := by
    intro i
    dsimp [p]
    rw [htr_outer]
    have hev := hermitian_eigenvec_mulVec hLh i
    have hne : e i ≠ 0 := by
      intro h0
      have h2 : vecNormSq (e i) = 1 := hev.2
      rw [h0] at h2; simp [vecNormSq] at h2
    exact (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hA_pd).2 hne)).1
  have hq_eq : ∀ i, q i = (hLh.eigenvalues i) ^ 2 * p i := by
    intro i
    dsimp [q, p]
    rw [htr_outer, htr_outer, ← hLAL]
    have hev := hermitian_eigenvec_mulVec hLh i
    have h1 : star (e i) ⬝ᵥ (L * A * L).mulVec (e i) =
        ((hLh.eigenvalues i : ℂ) ^ 2) * (star (e i) ⬝ᵥ A.mulVec (e i)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change star (e i) ⬝ᵥ L.mulVec (A.mulVec (L.mulVec (e i))) = _
      have hL_left : star (e i) ᵥ* L = star (L.mulVec (e i)) := by
        rw [Matrix.star_mulVec, hLh.eq]
      rw [hev.1, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul,
        Matrix.dotProduct_mulVec, hL_left, hev.1]
      simp only [star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      ring
    rw [h1]
    have hre : ((hLh.eigenvalues i : ℂ) ^ 2) = (((hLh.eigenvalues i) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hq_pos : ∀ i, 0 < q i := fun i => by
    rw [hq_eq i]; exact mul_pos (sq_pos_of_pos (hL_pd.eigenvalues_pos i)) (hp_pos i)
  let s : Fin d₂ → ℝ := fun i => Real.sqrt (p i * q i)
  let y : Fin d₂ → ℝ := fun i => (1 / 2 : ℝ) * Real.log (p i / q i)
  let c01 : Fin d₂ → ℝ := fun i => (adjointMat T (P i) * (Uσ * Uρᴴ)).trace.re
  let z : Fin d₂ → ℝ := fun i => c01 i / s i
  have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (mul_pos (hp_pos i) (hq_pos i))
  have hs_exp : ∀ i, s i * Real.exp (y i) = p i := by
    intro i
    dsimp [s, y]
    rw [mul_comm (1 / 2 : ℝ), Real.exp_mul, Real.exp_log (div_pos (hp_pos i) (hq_pos i)),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (hp_pos i).le, Real.sqrt_mul (hp_pos i).le]
    field_simp [(Real.sqrt_pos.mpr (hq_pos i)).ne']
    exact Real.sq_sqrt (hp_pos i).le
  have hs_neg_exp : ∀ i, s i * Real.exp (-y i) = q i := by
    intro i
    dsimp [s, y]
    rw [show -((1 / 2 : ℝ) * Real.log (p i / q i)) = Real.log (q i / p i) * (1 / 2) by
      rw [Real.log_div (hq_pos i).ne' (hp_pos i).ne', Real.log_div (hp_pos i).ne' (hq_pos i).ne']; ring]
    rw [Real.exp_mul, Real.exp_log (div_pos (hq_pos i) (hp_pos i)),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (hq_pos i).le, Real.sqrt_mul (hp_pos i).le]
    field_simp [(Real.sqrt_pos.mpr (hp_pos i)).ne']
    exact Real.sq_sqrt (hq_pos i).le
  -- Sum of s_i equals F(T ρ, T σ)
  have hsum_s : ∑ i : Fin d₂, s i = rootFidelity (applyDensity T ρ) (applyDensity T σ) := by
    have hsi : ∀ i, s i = (P i * (L * A)).trace.re := by
      intro i
      dsimp [s]
      rw [hq_eq i]
      have h1 : Real.sqrt (p i * ((hLh.eigenvalues i) ^ 2 * p i)) = hLh.eigenvalues i * p i := by
        rw [show p i * ((hLh.eigenvalues i) ^ 2 * p i) = (hLh.eigenvalues i * p i) ^ 2 by ring]
        exact Real.sqrt_sq (mul_pos (hL_pd.eigenvalues_pos i) (hp_pos i)).le
      rw [h1, htr_outer]
      have hev := hermitian_eigenvec_mulVec hLh i
      have h2 : star (e i) ⬝ᵥ (L * A).mulVec (e i) =
          (hLh.eigenvalues i : ℂ) * (star (e i) ⬝ᵥ A.mulVec (e i)) := by
        have hL_left : star (e i) ᵥ* L = star (L.mulVec (e i)) := by
          rw [Matrix.star_mulVec, hLh.eq]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hL_left,
          hev.1, star_smul, smul_dotProduct,
          Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp [p]; rw [htr_outer]
    simp_rw [hsi, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hP_sum, Matrix.one_mul]
    rw [rootFidelity_eq_trace_sqrt_sandwich (applyDensity T ρ) (applyDensity T σ)]
    change (L * A).trace.re = (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace.re
    rw [← hsqrtA_eq_cfc]
    have htr : (L * A).trace = sqrtM.trace := by
      dsimp [L]
      calc (invSqrtA * sqrtM * invSqrtA * A).trace
          = (invSqrtA * sqrtM * (invSqrtA * (sqrtA * sqrtA))).trace := by
            rw [hsqrtA_sq]; simp [Matrix.mul_assoc]
        _ = (invSqrtA * sqrtM * sqrtA).trace := by
            rw [← Matrix.mul_assoc invSqrtA sqrtA sqrtA, hinv_sqrtA, Matrix.one_mul]
        _ = (sqrtA * (invSqrtA * sqrtM)).trace := Matrix.trace_mul_comm _ _
        _ = ((sqrtA * invSqrtA) * sqrtM).trace := by rw [← Matrix.mul_assoc]
        _ = sqrtM.trace := by rw [hsqrtA_inv, Matrix.one_mul]
    rw [htr]
  have hsum_pos : ∑ i : Fin d₂, s i * Real.exp (y i) = 1 := by
    simp_rw [hs_exp]
    dsimp [p]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hP_sum, Matrix.one_mul,
      applyMat_trace, ρ.trace_one, Complex.one_re]
  have hsum_neg : ∑ i : Fin d₂, s i * Real.exp (-y i) = 1 := by
    simp_rw [hs_neg_exp]
    dsimp [q]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hP_sum, Matrix.one_mul,
      applyMat_trace, σ.trace_one, Complex.one_re]
  have hsum_z : ∑ i : Fin d₂, s i * z i = f := by
    have hsz : ∀ i, s i * z i = c01 i := fun i => mul_div_cancel₀ _ (hs_pos i).ne'
    simp_rw [hsz]
    dsimp [c01]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← adjointMat_sum, hP_sum,
      adjointMat_one, Matrix.one_mul, hUρσ, Complex.ofReal_re]
  -- Quadratic form identity for real (a, b):
  -- s_i (a^2 e^{y_i} + 2 a b z_i + b^2 e^{-y_i}) = Re Tr(P_i T(W Wᴴ)) where W = a Uρ + b Uσ
  have hquad_eq : ∀ (i : Fin d₂) (a b : ℝ),
      let W : Matrix (Fin d₁) (Fin (2 * d₁)) ℂ := (a : ℂ) • Uρ + (b : ℂ) • Uσ
      s i * (a ^ 2 * Real.exp (y i) + 2 * a * b * z i + b ^ 2 * Real.exp (-y i)) =
        (P i * T.applyMat (W * Wᴴ)).trace.re := by
    intro i a b W
    have hWW : W * Wᴴ = ((a ^ 2 : ℝ) : ℂ) • ρ.mat + ((a * b : ℝ) : ℂ) • (Uρ * Uσᴴ + Uσ * Uρᴴ) +
        ((b ^ 2 : ℝ) : ℂ) • σ.mat := by
      dsimp [W]
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hUρ, hUσ]
      ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, star_trivial,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul]; push_cast; ring
    rw [trace_mul_applyMat, hWW, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have htr_sym : (adjointMat T (P i) * (Uρ * Uσᴴ)).trace.re = c01 i := by
      have hconj : star (adjointMat T (P i) * (Uσ * Uρᴴ)).trace =
          (adjointMat T (P i) * (Uρ * Uσᴴ)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose,
          (adjointMat_isHermitian T (hP_psd i).isHermitian).eq, Matrix.trace_mul_comm]
      have := congrArg Complex.re hconj
      rw [Complex.star_def, Complex.conj_re] at this
      exact this.symm
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.mul_re,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, zero_mul,
      sub_zero, sub_zero, sub_zero, Complex.add_re, htr_sym]
    have hpi : (adjointMat T (P i) * ρ.mat).trace.re = p i := by
      dsimp [p]; rw [trace_mul_applyMat]
    have hqi : (adjointMat T (P i) * σ.mat).trace.re = q i := by
      dsimp [q]; rw [trace_mul_applyMat]
    rw [hpi, hqi]
    have hsz : s i * z i = c01 i := mul_div_cancel₀ _ (hs_pos i).ne'
    calc s i * (a ^ 2 * Real.exp (y i) + 2 * a * b * z i + b ^ 2 * Real.exp (-y i))
        = a ^ 2 * (s i * Real.exp (y i)) + 2 * (a * b) * (s i * z i) + b ^ 2 * (s i * Real.exp (-y i)) := by ring
      _ = a ^ 2 * p i + a * b * (c01 i + c01 i) + b ^ 2 * q i := by rw [hs_exp, hs_neg_exp, hsz]; ring
  -- Positive definiteness of C_i gives |z_i| < 1
  have hW_tr : ∀ a b : ℝ,
      let W : Matrix (Fin d₁) (Fin (2 * d₁)) ℂ := (a : ℂ) • Uρ + (b : ℂ) • Uσ
      (W * Wᴴ).trace = ((a ^ 2 + 2 * a * b * f + b ^ 2 : ℝ) : ℂ) := by
    intro a b W
    dsimp [W]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hUρ, hUσ,
      Matrix.trace_add, Matrix.trace_smul, ρ.trace_one, σ.trace_one, hUρσ]
    have hconj : (Uρ * Uσᴴ).trace = (f : ℂ) := by
      have h1 := congrArg star hUρσ
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] at h1
      simpa using h1
    rw [hconj]
    simp only [Complex.real_smul, star_trivial, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, mul_one]
    push_cast; ring
  have hW_pos : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → 0 < a ^ 2 + 2 * a * b * f + b ^ 2 := by
    intro a b hab
    have h1 : a ^ 2 + 2 * a * b * f + b ^ 2 = (a + b * f) ^ 2 + b ^ 2 * (1 - f ^ 2) := by ring
    rw [h1]
    have h1f : 0 < 1 - f ^ 2 := by nlinarith
    rcases eq_or_ne b 0 with rfl | hb
    · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr rfl)
      have : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      nlinarith
    · have : 0 < b ^ 2 * (1 - f ^ 2) := mul_pos (sq_pos_of_ne_zero hb) h1f
      nlinarith [sq_nonneg (a + b * f)]
  have hmk_state : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      ∃ τ : DensityMatrix d₁,
        ((a ^ 2 + 2 * a * b * f + b ^ 2 : ℝ) : ℂ) • τ.mat =
          ((a : ℂ) • Uρ + (b : ℂ) • Uσ) * ((a : ℂ) • Uρ + (b : ℂ) • Uσ)ᴴ := by
    intro a b hab
    let W := (a : ℂ) • Uρ + (b : ℂ) • Uσ
    set c := a ^ 2 + 2 * a * b * f + b ^ 2
    have hc : 0 < c := hW_pos a b hab
    have hW_psd : (W * Wᴴ).PosSemidef := by
      simpa [Matrix.mul_one] using (Matrix.PosSemidef.one).mul_mul_conjTranspose_same W
    let τ : DensityMatrix d₁ :=
      { mat := ((c⁻¹ : ℝ) : ℂ) • (W * Wᴴ)
        posSemidef := hW_psd.smul (Complex.zero_le_real.mpr (inv_pos.mpr hc).le)
        trace_one := by
          rw [Matrix.trace_smul, hW_tr a b, smul_eq_mul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hc.ne', Complex.ofReal_one] }
    refine ⟨τ, ?_⟩
    change ((c : ℝ) : ℂ) • (((c⁻¹ : ℝ) : ℂ) • (W * Wᴴ)) = W * Wᴴ
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  have hz_lt : ∀ i, |z i| < 1 := by
    intro i
    -- Test (a, b) = (exp(-y_i/2), -sign(z_i) * exp(y_i/2))
    let sgn : ℝ := if 0 ≤ z i then -1 else 1
    let a := Real.exp (-y i / 2)
    let b := sgn * Real.exp (y i / 2)
    have hab : a ≠ 0 ∨ b ≠ 0 := Or.inl (Real.exp_pos _).ne'
    obtain ⟨τ, hτ⟩ := hmk_state a b hab
    have hpos_tr : 0 < (P i * T.applyMat (((a : ℂ) • Uρ + (b : ℂ) • Uσ) *
        ((a : ℂ) • Uρ + (b : ℂ) • Uσ)ᴴ)).trace.re := by
      rw [← hτ, applyMat_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      apply mul_pos (hW_pos a b hab)
      have hPne : P i ≠ 0 := by
        intro h0
        have := hp_pos i; dsimp [p] at this; rw [h0, Matrix.zero_mul, Matrix.trace_zero] at this
        simp at this
      rw [Matrix.trace_mul_comm]
      exact trace_posSemidef_mul_pos (hpd τ) (hP_psd i) hPne
    rw [← hquad_eq i a b] at hpos_tr
    have hval : a ^ 2 * Real.exp (y i) + 2 * a * b * z i + b ^ 2 * Real.exp (-y i) = 2 * (1 - |z i|) := by
      have ha2 : a ^ 2 * Real.exp (y i) = 1 := by
        dsimp [a]; rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hb2 : b ^ 2 * Real.exp (-y i) = 1 := by
        have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        dsimp [b]; rw [mul_pow, hsgn2, one_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf; exact Real.exp_zero
      have hab_z : a * b * z i = -|z i| := by
        have he0 : Real.exp (-y i / 2) * Real.exp (y i / 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        dsimp [a, b]
        calc Real.exp (-y i / 2) * (sgn * Real.exp (y i / 2)) * z i
            = sgn * (Real.exp (-y i / 2) * Real.exp (y i / 2)) * z i := by ring
          _ = sgn * z i := by rw [he0, mul_one]
          _ = -|z i| := by
              dsimp [sgn]; split_ifs with h
              · rw [abs_of_nonneg h]; ring
              · rw [abs_of_neg (not_le.mp h)]; ring
      linarith
    rw [hval] at hpos_tr
    have : 0 < 2 * (1 - |z i|) := (mul_pos_iff_of_pos_left (hs_pos i)).mp hpos_tr
    linarith
  -- Pairwise projective bound on C_i, C_j
  have hpair : ∀ i j : Fin d₂,
      (Real.cosh (y i - y j) - z i * z j) /
        (Real.sqrt (1 - (z i) ^ 2) * Real.sqrt (1 - (z j) ^ 2)) ≤
        1 + 2 * (Real.sinh (Δ / 4)) ^ 2 := by
    intro i j
    apply twoByTwo_cosh_bound hT.1 (hs_pos i) (hs_pos j) (hz_lt i) (hz_lt j)
    intro a b c d hab hcd
    rw [hquad_eq i a b, hquad_eq j c d, hquad_eq j a b, hquad_eq i c d]
    obtain ⟨τ₁, hτ₁⟩ := hmk_state a b hab
    obtain ⟨τ₂, hτ₂⟩ := hmk_state c d hcd
    rw [← hτ₁, ← hτ₂, applyMat_smul, applyMat_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcr := crossRatio_le_exp_diam hT τ₁ τ₂ (hP_psd i) (hP_psd j)
    have hc1 := hW_pos a b hab
    have hc2 := hW_pos c d hcd
    have hprod_pos : 0 < (a ^ 2 + 2 * a * b * f + b ^ 2) * (c ^ 2 + 2 * c * d * f + d ^ 2) :=
      mul_pos hc1 hc2
    nlinarith
  -- Apply intersecting_intervals_fidelity_bound
  have hbound := intersecting_intervals_fidelity_bound
    (sinh_nonneg_of_nonneg (by linarith [hT.1]))
    s y z hs_pos hz_lt hsum_pos hsum_neg hsum_z hsum_s hpair
  rwa [sq_sinh_div_one_add_sq_sinh (Δ / 4)] at hbound

/-- **Theorem 1 (general finite projective diameter):**
    For any finite-dimensional quantum channel `T` of projective diameter `≤ Δ` (`Δ ≥ 0`),
    `1 - F(T ρ, T σ)^2 ≤ tanh^2(Δ / 4) * (1 - F(ρ, σ)^2)`. -/
theorem fidelity_contraction_projDiameter {d₁ d₂ : ℕ}
    (T : QuantumChannel d₁ d₂) {Δ : ℝ} (hT : HasProjDiameterBound T Δ)
    (ρ σ : DensityMatrix d₁) :
    1 - (rootFidelity (applyDensity T ρ) (applyDensity T σ)) ^ 2 ≤
      (Real.tanh (Δ / 4)) ^ 2 * (1 - (rootFidelity ρ σ) ^ 2) := by
  have hd₁ : 0 < d₁ := by
    by_contra h0
    have hd0 : d₁ = 0 := by omega
    subst hd0
    have := ρ.trace_one; simp at this
  obtain ⟨k, V, TS, hVV, _, hVTS, hTS_pd, hTS_diam⟩ := restrict_to_output_support hd₁ T hT
  have hF : rootFidelity (applyDensity T ρ) (applyDensity T σ) =
      rootFidelity (applyDensity TS ρ) (applyDensity TS σ) :=
    rootFidelity_isometry_conj V hVV (applyDensity TS ρ) (applyDensity TS σ)
      (applyDensity T ρ) (applyDensity T σ) (hVTS ρ).symm (hVTS σ).symm
  rw [hF]
  exact fidelity_contraction_projDiameter_posDef TS hTS_diam hTS_pd ρ σ

/-- **Theorem 1 (pure `ε`-local differential privacy):**
    For any pure `ε`-private channel `T`, `1 - F(T ρ, T σ)^2 ≤ tanh^2(ε / 2) * (1 - F(ρ, σ)^2)`. -/
theorem fidelity_contraction_purePrivate {d₁ d₂ : ℕ}
    (T : QuantumChannel d₁ d₂) {ε : ℝ} (hT : IsPurePrivate T ε)
    (ρ σ : DensityMatrix d₁) :
    1 - (rootFidelity (applyDensity T ρ) (applyDensity T σ)) ^ 2 ≤
      (Real.tanh (ε / 2)) ^ 2 * (1 - (rootFidelity ρ σ) ^ 2) := by
  have h := fidelity_contraction_projDiameter T (isPurePrivate_imp_projDiameter hT) ρ σ
  rwa [show 2 * ε / 4 = ε / 2 by ring] at h

/-! ### 3. Sharpness for Pure Pairs and Prescribed Projective Diameter (Theorem 1, Part 2) -/

/-- Helper: root fidelity of two diagonal `2 × 2` states `diag(p, 1-p)` and `diag(q, 1-q)`. -/
lemma rootFidelity_diag_two {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ρ σ : DensityMatrix 2)
    (hρ : ρ.mat = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)])
    (hσ : σ.mat = Matrix.diagonal ![(q : ℂ), ((1 - q : ℝ) : ℂ)]) :
    rootFidelity ρ σ = Real.sqrt (p * q) + Real.sqrt ((1 - p) * (1 - q)) := by
  unfold rootFidelity
  let fρ : Fin 2 → ℝ := ![Real.sqrt p, Real.sqrt (1 - p)]
  let fσ : Fin 2 → ℝ := ![Real.sqrt q, Real.sqrt (1 - q)]
  have hDρ : CFC.sqrt ρ.mat = Matrix.diagonal (fun i => (fρ i : ℂ)) := by
    refine (CFC.sqrt_eq_iff _ _ ρ.posSemidef.nonneg
      (diagonal_real_posSemidef fρ (fun i => by fin_cases i <;> exact Real.sqrt_nonneg _)).nonneg).mpr ?_
    rw [Matrix.diagonal_mul_diagonal, hρ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fρ, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
  have hDσ : CFC.sqrt σ.mat = Matrix.diagonal (fun i => (fσ i : ℂ)) := by
    refine (CFC.sqrt_eq_iff _ _ σ.posSemidef.nonneg
      (diagonal_real_posSemidef fσ (fun i => by fin_cases i <;> exact Real.sqrt_nonneg _)).nonneg).mpr ?_
    rw [Matrix.diagonal_mul_diagonal, hσ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [fσ, ← Complex.ofReal_mul, Real.mul_self_sqrt hq0, Real.mul_self_sqrt (sub_nonneg.mpr hq1)]
  rw [hDρ, hDσ, Matrix.diagonal_mul_diagonal, traceNorm_diagonal, Fin.sum_univ_two]
  simp only [fρ, fσ, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ← Real.sqrt_mul hp0, ← Real.sqrt_mul (sub_nonneg.mpr hp1)]
  simp only [abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **Theorem 1 (sharpness at any prescribed finite diameter `Δ ≥ 0` and input fidelity `f ∈ [0, 1]`):**
    There exist a channel `T` of exact projective diameter `Δ` (and pure `(Δ/2)`-private) and
    pure states `ρ, σ` with `F(ρ, σ) = f` attaining `1 - F(T ρ, T σ)^2 = tanh^2(Δ/4) (1 - f^2)`. -/
theorem fidelity_contraction_sharp_projDiameter {Δ f : ℝ} (hΔ : 0 ≤ Δ)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    ∃ (T : QuantumChannel 2 2) (ρ σ : DensityMatrix 2),
      HasExactProjDiameter T Δ ∧
      IsPurePrivate T (Δ / 2) ∧
      rootFidelity ρ σ = f ∧
      1 - (rootFidelity (applyDensity T ρ) (applyDensity T σ)) ^ 2 =
        (Real.tanh (Δ / 4)) ^ 2 * (1 - f ^ 2) := by
  let ε := Δ / 2
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  let T := binaryRRChannel ε
  set s := Real.sqrt (1 - f ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le : s ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hs_sq : s ^ 2 = 1 - f ^ 2 := Real.sq_sqrt (by nlinarith)
  have hp_nn : 0 ≤ (1 + s) / 2 := by linarith
  have hq_nn : 0 ≤ (1 - s) / 2 := by linarith
  let u : Fin 2 → ℂ := ![(Real.sqrt ((1 + s) / 2) : ℂ), (Real.sqrt ((1 - s) / 2) : ℂ)]
  let v : Fin 2 → ℂ := ![(Real.sqrt ((1 - s) / 2) : ℂ), (Real.sqrt ((1 + s) / 2) : ℂ)]
  have hu_norm : vecNormSq u = 1 := by
    unfold vecNormSq; rw [Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hp_nn, Real.sq_sqrt hq_nn]; ring
  have hv_norm : vecNormSq v = 1 := by
    unfold vecNormSq; rw [Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt hp_nn, Real.sq_sqrt hq_nn]; ring
  let ρ : DensityMatrix 2 := pureState u hu_norm
  let σ : DensityMatrix 2 := pureState v hv_norm
  have hF_in : rootFidelity ρ σ = f := by
    rw [rootFidelity_pure_pure u v hu_norm hv_norm]
    have hinner : vecInner u v = (f : ℂ) := by
      unfold vecInner; rw [Fin.sum_univ_two]
      simp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      rw [← Real.sqrt_mul hp_nn, ← Real.sqrt_mul hq_nn]
      have hprod : (1 + s) / 2 * ((1 - s) / 2) = f ^ 2 / 4 := by nlinarith [hs_sq]
      have hprod' : (1 - s) / 2 * ((1 + s) / 2) = f ^ 2 / 4 := by linarith
      rw [hprod, hprod', Real.sqrt_div (sq_nonneg f), Real.sqrt_sq hf0,
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
      ring
    rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf0]
  set a := Real.tanh (Δ / 4)
  have ha_eq : Real.tanh (ε / 2) = a := by dsimp [ε, a]; ring_nf
  have ha0 : 0 ≤ a := tanh_nonneg_of_nonneg (by linarith)
  have ha1 : a < 1 := Real.tanh_lt_one (Δ / 4)
  have hTρ : (applyDensity T ρ).mat =
      Matrix.diagonal ![(((1 + a * s) / 2 : ℝ) : ℂ), (((1 - a * s) / 2 : ℝ) : ℂ)] := by
    change (binaryRRChannel ε).applyMat ρ.mat = _
    rw [binaryRRChannel_apply, ha_eq]
    have h00 : ρ.mat 0 0 = (((1 + s) / 2 : ℝ) : ℂ) := by
      simp only [ρ, pureState, Matrix.of_apply, u, Matrix.cons_val_zero, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp_nn]
    have h11 : ρ.mat 1 1 = (((1 - s) / 2 : ℝ) : ℂ) := by
      have hu1 : u 1 = (Real.sqrt ((1 - s) / 2) : ℂ) := rfl
      change u 1 * star (u 1) = _
      rw [hu1]; simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hq_nn]
    rw [h00, h11]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.diagonal_apply, Fin.mk_zero, Fin.mk_one, ↓reduceIte, zero_ne_one,
        one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> push_cast <;> ring
  have hTσ : (applyDensity T σ).mat =
      Matrix.diagonal ![(((1 - a * s) / 2 : ℝ) : ℂ), (((1 + a * s) / 2 : ℝ) : ℂ)] := by
    change (binaryRRChannel ε).applyMat σ.mat = _
    rw [binaryRRChannel_apply, ha_eq]
    have h00 : σ.mat 0 0 = (((1 - s) / 2 : ℝ) : ℂ) := by
      simp only [σ, pureState, Matrix.of_apply, v, Matrix.cons_val_zero, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hq_nn]
    have h11 : σ.mat 1 1 = (((1 + s) / 2 : ℝ) : ℂ) := by
      have hv1 : v 1 = (Real.sqrt ((1 + s) / 2) : ℂ) := rfl
      change v 1 * star (v 1) = _
      rw [hv1]; simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp_nn]
    rw [h00, h11]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.diagonal_apply, Fin.mk_zero, Fin.mk_one, ↓reduceIte, zero_ne_one,
        one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> push_cast <;> ring
  have has_le : a * s ≤ 1 := by nlinarith
  have has_nn : 0 ≤ a * s := mul_nonneg ha0 hs_nn
  have hF_out : rootFidelity (applyDensity T ρ) (applyDensity T σ) =
      Real.sqrt (1 - a ^ 2 * (1 - f ^ 2)) := by
    have h1 : 1 - (1 + a * s) / 2 = (1 - a * s) / 2 := by ring
    have h2 : 1 - (1 - a * s) / 2 = (1 + a * s) / 2 := by ring
    have hTρ' : (applyDensity T ρ).mat =
        Matrix.diagonal ![(((1 + a * s) / 2 : ℝ) : ℂ), ((1 - (1 + a * s) / 2 : ℝ) : ℂ)] := by
      rw [h1]; exact hTρ
    have hTσ' : (applyDensity T σ).mat =
        Matrix.diagonal ![(((1 - a * s) / 2 : ℝ) : ℂ), ((1 - (1 - a * s) / 2 : ℝ) : ℂ)] := by
      rw [h2]; exact hTσ
    rw [rootFidelity_diag_two (by linarith) (by linarith) (by linarith) (by linarith)
      (applyDensity T ρ) (applyDensity T σ) hTρ' hTσ']
    rw [h1, h2]
    have hprod : (1 + a * s) / 2 * ((1 - a * s) / 2) = (1 - a ^ 2 * (1 - f ^ 2)) / 4 := by
      nlinarith [hs_sq]
    have hprod' : (1 - a * s) / 2 * ((1 + a * s) / 2) = (1 - a ^ 2 * (1 - f ^ 2)) / 4 := by
      linarith
    rw [hprod, hprod', Real.sqrt_div (by nlinarith [hs_sq, sq_nonneg (a * s)]),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
    ring
  refine ⟨T, ρ, σ, ?_, binaryRRChannel_isPurePrivate hε, hF_in, ?_⟩
  · have h := binaryRRChannel_exactProjDiameter hε
    rwa [show 2 * ε = Δ by dsimp [ε]; ring] at h
  · rw [hF_out, Real.sq_sqrt (by nlinarith [hs_sq, sq_nonneg (a * s)])]
    dsimp [a]; ring

/-- 2-outcome quantum-classical POVM channel `ω ↦ diag(Tr(E0 ω), Tr(E1 ω))` for PSD `E0 + E1 = 1`. -/
def povmChannel2 {d : ℕ} (E0 E1 : Matrix (Fin d) (Fin d) ℂ)
    (hE0 : E0.PosSemidef) (hE1 : E1.PosSemidef) (hsum : E0 + E1 = 1) : QuantumChannel d 2 :=
  let S0 := CFC.sqrt E0
  let S1 := CFC.sqrt E1
  { numKraus := 2 * d
    kraus := fun idx =>
      let b : Fin 2 := ⟨idx.1 % 2, Nat.mod_lt _ two_pos⟩
      let j : Fin d := ⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by have := idx.2; omega)⟩
      Matrix.of fun r c => if r = b then (if b = 0 then S0 j c else S1 j c) else 0
    tracePreserving := by
      have hS0_h : S0.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E0)).isHermitian
      have hS1_h : S1.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E1)).isHermitian
      have hS0_sq : S0 * S0 = E0 := CFC.sqrt_mul_sqrt_self E0 hE0.nonneg
      have hS1_sq : S1 * S1 = E1 := CFC.sqrt_mul_sqrt_self E1 hE1.nonneg
      ext r c
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hterm : ∀ idx : Fin (2 * d),
          let b : Fin 2 := ⟨idx.1 % 2, Nat.mod_lt _ two_pos⟩
          let j : Fin d := ⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by have := idx.2; omega)⟩
          ∑ k : Fin 2, star (if k = b then (if b = 0 then S0 j r else S1 j r) else 0) *
            (if k = b then (if b = 0 then S0 j c else S1 j c) else 0) =
          if b = 0 then star (S0 j r) * S0 j c else star (S1 j r) * S1 j c := by
        intro idx b j
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]; split_ifs <;> rfl
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      let e : Fin d × Fin 2 ≃ Fin (2 * d) :=
        { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
          invFun := fun idx => (⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by have := idx.2; omega)⟩,
            ⟨idx.1 % 2, Nat.mod_lt _ two_pos⟩)
          left_inv := fun p => by ext <;> dsimp <;> have := p.2.2 <;> omega
          right_inv := fun idx => by ext; dsimp; omega }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, Fin.isValue]
      rw [Finset.sum_add_distrib]
      have h0 : ∀ j : Fin d, (2 * j.1) % 2 = 0 ∧ (2 * j.1) / 2 = j.1 := fun j => by omega
      have h1 : ∀ j : Fin d, (2 * j.1 + 1) % 2 = 1 ∧ (2 * j.1 + 1) / 2 = j.1 := fun j => by omega
      have hsum0 : ∑ j : Fin d, (if (⟨(2 * j.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0
          then star (S0 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
               S0 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c
          else star (S1 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
               S1 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c) = E0 r c := by
        have : ∀ j : Fin d, (if (⟨(2 * j.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0
            then star (S0 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
                 S0 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c
            else star (S1 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
                 S1 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c) = star (S0 j r) * S0 j c := fun j => by
          simp [(h0 j).1, (h0 j).2]
        simp_rw [this]
        have h0' : S0ᴴ * S0 = E0 := by rw [hS0_h.eq, hS0_sq]
        have h := congrFun (congrFun h0' r) c
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
      have hsum1 : ∑ j : Fin d, (if (⟨(2 * j.1 + 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0
          then star (S0 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
               S0 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c
          else star (S1 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
               S1 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c) = E1 r c := by
        have : ∀ j : Fin d, (if (⟨(2 * j.1 + 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0
            then star (S0 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
                 S0 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c
            else star (S1 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
                 S1 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c) = star (S1 j r) * S1 j c := fun j => by
          simp [(h1 j).1, (h1 j).2]
        simp_rw [this]
        have h1' : S1ᴴ * S1 = E1 := by rw [hS1_h.eq, hS1_sq]
        have h := congrFun (congrFun h1' r) c
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
      change (∑ j : Fin d, (if (⟨(2 * j.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0
          then star (S0 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
               S0 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c
          else star (S1 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
               S1 ⟨(2 * j.1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c)) +
        (∑ j : Fin d, (if (⟨(2 * j.1 + 1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0
          then star (S0 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
               S0 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c
          else star (S1 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ r) *
               S1 ⟨(2 * j.1 + 1) / 2, Nat.div_lt_of_lt_mul (by have := j.2; omega)⟩ c)) = (1 : Matrix (Fin d) (Fin d) ℂ) r c
      rw [hsum0, hsum1]
      exact congrFun (congrFun hsum r) c }

lemma povmChannel2_apply {d : ℕ} (E0 E1 : Matrix (Fin d) (Fin d) ℂ)
    (hE0 : E0.PosSemidef) (hE1 : E1.PosSemidef) (hsum : E0 + E1 = 1)
    (ω : Matrix (Fin d) (Fin d) ℂ) :
    (povmChannel2 E0 E1 hE0 hE1 hsum).applyMat ω = Matrix.diagonal ![(E0 * ω).trace, (E1 * ω).trace] := by
  set S0 := CFC.sqrt E0
  set S1 := CFC.sqrt E1
  have hS0_h : S0.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E0)).isHermitian
  have hS1_h : S1.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E1)).isHermitian
  have hS0_sq : S0 * S0 = E0 := CFC.sqrt_mul_sqrt_self E0 hE0.nonneg
  have hS1_sq : S1 * S1 = E1 := CFC.sqrt_mul_sqrt_self E1 hE1.nonneg
  unfold povmChannel2 QuantumChannel.applyMat
  dsimp only
  ext r c
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.diagonal_apply]
  let e : Fin d × Fin 2 ≃ Fin (2 * d) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun idx => (⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by have := idx.2; omega)⟩,
        ⟨idx.1 % 2, Nat.mod_lt _ two_pos⟩)
      left_inv := fun p => by ext <;> dsimp <;> have := p.2.2 <;> omega
      right_inv := fun idx => by ext; dsimp; omega }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, Fin.isValue]
  have h0 : ∀ j : Fin d, (2 * j.1) % 2 = 0 ∧ (2 * j.1) / 2 = j.1 := fun j => by omega
  have h1 : ∀ j : Fin d, (2 * j.1 + 1) % 2 = 1 ∧ (2 * j.1 + 1) / 2 = j.1 := fun j => by omega
  fin_cases r <;> fin_cases c
  · simp only [Fin.mk_zero, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero]
    trans (S0 * ω * S0ᴴ).trace
    · rw [Matrix.trace]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [(h0 j).1, (h0 j).2, (h1 j).1, Fin.mk_zero, ↓reduceIte,
        Fin.mk_one, zero_ne_one, zero_mul, Finset.sum_const_zero, add_zero, Fin.eta,
        Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rfl
    · rw [hS0_h.eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS0_sq]
  · simp only [Fin.mk_zero, Fin.mk_one, zero_ne_one, ↓reduceIte, Fin.isValue]
    refine Finset.sum_eq_zero fun j _ => ?_; simp [(h0 j).1, (h1 j).1]
  · simp only [Fin.mk_zero, Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.isValue]
    refine Finset.sum_eq_zero fun j _ => ?_; simp [(h0 j).1, (h1 j).1]
  · simp only [Fin.mk_one, ↓reduceIte, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    trans (S1 * ω * S1ᴴ).trace
    · rw [Matrix.trace]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [(h0 j).1, (h1 j).1, (h1 j).2, Fin.mk_zero, one_ne_zero, ↓reduceIte,
        Fin.mk_one, zero_mul, Finset.sum_const_zero, zero_add, Fin.eta,
        Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rfl
    · rw [hS1_h.eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS1_sq]

private lemma vecInner_add_left {d : ℕ} (u v w : Fin d → ℂ) :
    vecInner (u + v) w = vecInner u w + vecInner v w := by
  simp [vecInner, dotProduct, add_mul, Finset.sum_add_distrib]

private lemma vecInner_sub_left {d : ℕ} (u v w : Fin d → ℂ) :
    vecInner (u - v) w = vecInner u w - vecInner v w := by
  simp [vecInner, dotProduct, sub_mul, Finset.sum_sub_distrib]

private lemma vecInner_smul_left {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    vecInner (c • u) v = star c * vecInner u v := by
  simp [vecInner, dotProduct, mul_assoc, Finset.mul_sum]

private lemma vecInner_add_right {d : ℕ} (u v w : Fin d → ℂ) :
    vecInner u (v + w) = vecInner u v + vecInner u w := by
  simp [vecInner, dotProduct, mul_add, Finset.sum_add_distrib]

private lemma vecInner_sub_right {d : ℕ} (u v w : Fin d → ℂ) :
    vecInner u (v - w) = vecInner u v - vecInner u w := by
  simp [vecInner, dotProduct, mul_sub, Finset.sum_sub_distrib]

private lemma vecInner_smul_right {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    vecInner u (c • v) = c * vecInner u v := by
  simp only [vecInner, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

set_option maxHeartbeats 400000 in
/-- **Theorem 1 (sharpness for any prescribed pair of pure states in any dimension `d`):**
    For any `ε ≥ 0` and any pair of pure states `ρ = |ψ⟩⟨ψ|`, `σ = |φ⟩⟨φ|` on `ℂ^d`,
    there exists a pure `ε`-private channel `T : QuantumChannel d 2` attaining
    `1 - F(T ρ, T σ)^2 = tanh^2(ε / 2) * (1 - F(ρ, σ)^2)`. -/
theorem fidelity_contraction_sharp_purePair {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (ψ φ : Fin d → ℂ) (hψ : vecNormSq ψ = 1) (hφ : vecNormSq φ = 1)
    (ρ σ : DensityMatrix d) (hρ : ρ.mat = vecOuter ψ ψ) (hσ : σ.mat = vecOuter φ φ) :
    ∃ T : QuantumChannel d 2,
      IsPurePrivate T ε ∧
      1 - (rootFidelity (applyDensity T ρ) (applyDensity T σ)) ^ 2 =
        (Real.tanh (ε / 2)) ^ 2 * (1 - (rootFidelity ρ σ) ^ 2) := by
  have hρ_pure : ρ = pureState ψ hψ := by cases ρ; congr 1
  have hσ_pure : σ = pureState φ hφ := by cases σ; congr 1
  set f := rootFidelity ρ σ
  have hf_eq : f = ‖vecInner ψ φ‖ := by
    dsimp [f]; rw [hρ_pure, hσ_pure]; exact rootFidelity_pure_pure ψ φ hψ hφ
  have hf_nn : 0 ≤ f := rootFidelity_nonneg ρ σ
  have hf_le : f ≤ 1 := rootFidelity_le_one ρ σ
  by_cases hf1 : f = 1
  · -- Identical pure states: constant channel via POVM {(1/2) I, (1/2) I}
    let E : Matrix (Fin d) (Fin d) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
    have hE_psd : E.PosSemidef := Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by norm_num))
    have hE_sum : E + E = 1 := by dsimp [E]; rw [← add_smul]; norm_num
    let T := povmChannel2 E E hE_psd hE_psd hE_sum
    have hT_const : ∀ ω : DensityMatrix d,
        T.applyMat ω.mat = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
      intro ω
      rw [povmChannel2_apply]
      have htr : (E * ω.mat).trace = ((1 / 2 : ℝ) : ℂ) := by
        dsimp [E]; rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, ω.trace_one]; simp
      rw [htr]
    refine ⟨T, ⟨hε, fun ω₁ ω₂ => ?_⟩, ?_⟩
    · rw [hT_const ω₁, hT_const ω₂]
      have heq : (Real.exp ε : ℂ) • Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] -
          Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] =
          Matrix.diagonal (fun _ : Fin 2 => (((Real.exp ε - 1) / 2 : ℝ) : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
            Fin.mk_zero, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero, Fin.isValue] <;>
          push_cast <;> ring
      rw [heq]
      exact diagonal_real_posSemidef _ fun _ => div_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) two_pos.le
    · have hmat : (applyDensity T ρ).mat = (applyDensity T σ).mat := by
        change T.applyMat ρ.mat = T.applyMat σ.mat; rw [hT_const ρ, hT_const σ]
      have heq : applyDensity T ρ = applyDensity T σ := by
        cases h1 : applyDensity T ρ; cases h2 : applyDensity T σ; simp [h1, h2] at hmat; subst hmat; rfl
      rw [heq, rootFidelity_self, hf1]; norm_num
  · -- Distinct pure states (f < 1)
    have hf_lt : f < 1 := lt_of_le_of_ne hf_le hf1
    let phase : ℂ := if vecInner ψ φ = 0 then 1 else star (vecInner ψ φ) / (‖vecInner ψ φ‖ : ℂ)
    have hphase_norm : ‖phase‖ = 1 := by
      dsimp [phase]; split_ifs with h0
      · simp
      · simp [norm_div, h0]
    let φ' : Fin d → ℂ := phase • φ
    have hφ'_norm : vecNormSq φ' = 1 := by
      unfold vecNormSq
      have : ∀ k, ‖φ' k‖ ^ 2 = ‖φ k‖ ^ 2 := fun k => by
        simp [φ', hphase_norm]
      simp_rw [this]; exact hφ
    have hφ'_outer : vecOuter φ' φ' = vecOuter φ φ := by
      ext r c; simp only [vecOuter, Matrix.of_apply, φ', Pi.smul_apply, smul_eq_mul, star_mul]
      have hp : phase * star phase = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hphase_norm]; simp
      calc phase * φ r * (star (φ c) * star phase) = (phase * star phase) * (φ r * star (φ c)) := by ring
        _ = φ r * star (φ c) := by rw [hp, one_mul]
    have hinner' : vecInner ψ φ' = (f : ℂ) := by
      dsimp [φ']; rw [vecInner_smul_right, hf_eq]
      dsimp [phase]; split_ifs with h0
      · simp [h0]
      · have hmul : (starRingEnd ℂ) (vecInner ψ φ) * vecInner ψ φ = ((‖vecInner ψ φ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [div_mul_eq_mul_div, hmul]
        have hne : (‖vecInner ψ φ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        field_simp [hne]; push_cast; ring
    have hinner_sym : vecInner φ' ψ = (f : ℂ) := by
      have : vecInner φ' ψ = star (vecInner ψ φ') := (vecInner_conj_symm ψ φ').symm
      rw [this, hinner']; simp
    have h1pf : 0 < 2 * (1 + f) := by linarith
    have h1mf : 0 < 2 * (1 - f) := by linarith
    let c0 : ℝ := (Real.sqrt (2 * (1 + f)))⁻¹
    let c1 : ℝ := (Real.sqrt (2 * (1 - f)))⁻¹
    let c2 : ℝ := (Real.sqrt 2)⁻¹
    let c0c : ℂ := (c0 : ℂ)
    let c1c : ℂ := (c1 : ℂ)
    let c2c : ℂ := (c2 : ℂ)
    let e0 : Fin d → ℂ := c0c • (ψ + φ')
    let e1 : Fin d → ℂ := c1c • (ψ - φ')
    let w0 : Fin d → ℂ := c2c • (e0 + e1)
    let w1 : Fin d → ℂ := c2c • (e0 - e1)
    have hc0_sq : c0 * c0 = (2 * (1 + f))⁻¹ := by dsimp [c0]; rw [← mul_inv, Real.mul_self_sqrt h1pf.le]
    have hc1_sq : c1 * c1 = (2 * (1 - f))⁻¹ := by dsimp [c1]; rw [← mul_inv, Real.mul_self_sqrt h1mf.le]
    have hc2_sq : c2 * c2 = (2 : ℝ)⁻¹ := by dsimp [c2]; rw [← mul_inv, Real.mul_self_sqrt two_pos.le]
    have he0_norm : vecInner e0 e0 = 1 := by
      dsimp [e0]
      rw [vecInner_smul_left, vecInner_smul_right, vecInner_add_left, vecInner_add_right,
        vecInner_add_right, vecInner_self, vecInner_self, hψ, hφ'_norm, hinner', hinner_sym]
      simp only [c0c, Complex.star_def, Complex.conj_ofReal]
      calc (c0 : ℂ) * ((c0 : ℂ) * (((1 : ℝ) : ℂ) + (f : ℂ) + ((f : ℂ) + ((1 : ℝ) : ℂ))))
          = ((c0 * c0 * (2 * (1 + f)) : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [hc0_sq, inv_mul_cancel₀ h1pf.ne', Complex.ofReal_one]
    have he1_norm : vecInner e1 e1 = 1 := by
      dsimp [e1]
      rw [vecInner_smul_left, vecInner_smul_right, vecInner_sub_left, vecInner_sub_right,
        vecInner_sub_right, vecInner_self, vecInner_self, hψ, hφ'_norm, hinner', hinner_sym]
      simp only [c1c, Complex.star_def, Complex.conj_ofReal]
      calc (c1 : ℂ) * ((c1 : ℂ) * (((1 : ℝ) : ℂ) - (f : ℂ) - ((f : ℂ) - ((1 : ℝ) : ℂ))))
          = ((c1 * c1 * (2 * (1 - f)) : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [hc1_sq, inv_mul_cancel₀ h1mf.ne', Complex.ofReal_one]
    have he01_orth : vecInner e0 e1 = 0 := by
      dsimp [e0, e1]
      rw [vecInner_smul_left, vecInner_smul_right, vecInner_add_left, vecInner_sub_right,
        vecInner_sub_right, vecInner_self, vecInner_self, hψ, hφ'_norm, hinner', hinner_sym]
      simp only [c0c, c1c, Complex.star_def, Complex.conj_ofReal]; ring
    have he10_orth : vecInner e1 e0 = 0 := by
      have : vecInner e1 e0 = star (vecInner e0 e1) := (vecInner_conj_symm e0 e1).symm
      rw [this, he01_orth]; simp
    have hw0_norm : vecInner w0 w0 = 1 := by
      dsimp [w0]
      rw [vecInner_smul_left, vecInner_smul_right, vecInner_add_left, vecInner_add_right,
        vecInner_add_right, he0_norm, he1_norm, he01_orth, he10_orth]
      simp only [c2c, Complex.star_def, Complex.conj_ofReal]
      calc (c2 : ℂ) * ((c2 : ℂ) * (1 + 0 + (0 + 1))) = ((c2 * c2 * 2 : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [hc2_sq]; norm_num
    have hw1_norm : vecInner w1 w1 = 1 := by
      dsimp [w1]
      rw [vecInner_smul_left, vecInner_smul_right, vecInner_sub_left, vecInner_sub_right,
        vecInner_sub_right, he0_norm, he1_norm, he01_orth, he10_orth]
      simp only [c2c, Complex.star_def, Complex.conj_ofReal]
      calc (c2 : ℂ) * ((c2 : ℂ) * (1 - 0 - (0 - 1))) = ((c2 * c2 * 2 : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [hc2_sq]; norm_num
    have hw01_orth : vecInner w0 w1 = 0 := by
      dsimp [w0, w1]
      rw [vecInner_smul_left, vecInner_smul_right, vecInner_add_left, vecInner_sub_right,
        vecInner_sub_right, he0_norm, he1_norm, he01_orth, he10_orth]
      simp only [c2c, Complex.star_def, Complex.conj_ofReal]; ring
    set a := Real.tanh (ε / 2)
    have ha0 : 0 ≤ a := tanh_nonneg_of_nonneg (by linarith)
    have ha1 : a < 1 := Real.tanh_lt_one (ε / 2)
    let P0 := vecOuter w0 w0
    let P1 := vecOuter w1 w1
    let X := P0 - P1
    let E0 : Matrix (Fin d) (Fin d) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + (a : ℂ) • X)
    let E1 : Matrix (Fin d) (Fin d) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - (a : ℂ) • X)
    have hP01_le_one : (1 - (P0 + P1)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · have h0 := (vecOuter_posSemidef w0).isHermitian
        have h1 := (vecOuter_posSemidef w1).isHermitian
        change (1 - (P0 + P1))ᴴ = 1 - (P0 + P1)
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_add, h0.eq, h1.eq]
      · let α0 := vecInner w0 v
        let α1 := vecInner w1 v
        let r : Fin d → ℂ := v - α0 • w0 - α1 • w1
        have hP_eval : ∀ w : Fin d → ℂ,
            star v ⬝ᵥ (vecOuter w w).mulVec v = star (vecInner w v) * vecInner w v := by
          intro w
          rw [vecInner_conj_symm w v]
          simp only [dotProduct, Matrix.mulVec, vecOuter, Matrix.of_apply, vecInner, Pi.star_apply,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hr_norm : vecInner r r = vecInner v v - star α0 * α0 - star α1 * α1 := by
          have hw10 : vecInner w1 w0 = 0 := by
            have : vecInner w1 w0 = star (vecInner w0 w1) := (vecInner_conj_symm w0 w1).symm
            rw [this, hw01_orth]; simp
          have hvw0 : vecInner v w0 = star α0 := (vecInner_conj_symm w0 v).symm
          have hvw1 : vecInner v w1 = star α1 := (vecInner_conj_symm w1 v).symm
          dsimp [r]
          simp only [vecInner_sub_left, vecInner_sub_right, vecInner_smul_left, vecInner_smul_right,
            hw0_norm, hw1_norm, hw01_orth, hw10, hvw0, hvw1]
          change vecInner v v - star α0 * α0 - star α1 * α1 -
            α0 * (star α0 - star α0 * 1 - star α1 * 0) -
            α1 * (star α1 - star α0 * 0 - star α1 * 1) =
            vecInner v v - star α0 * α0 - star α1 * α1
          ring
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
          hP_eval w0, hP_eval w1]
        have heq : star v ⬝ᵥ v - (star α0 * α0 + star α1 * α1) = vecInner r r := by
          rw [hr_norm]; change vecInner v v - (star α0 * α0 + star α1 * α1) = _; ring
        rw [heq, vecInner_self]
        exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hE0_psd : E0.PosSemidef := by
      have heq : E0 = ((1 / 2 : ℝ) : ℂ) • (1 - (P0 + P1)) +
          (((1 + a) / 2 : ℝ) : ℂ) • P0 + (((1 - a) / 2 : ℝ) : ℂ) • P1 := by
        dsimp [E0, X]; ext i j; simp; push_cast; ring
      rw [heq]
      exact ((hP01_le_one.smul (Complex.zero_le_real.mpr (by norm_num))).add
        ((vecOuter_posSemidef w0).smul (Complex.zero_le_real.mpr (by linarith)))).add
        ((vecOuter_posSemidef w1).smul (Complex.zero_le_real.mpr (by linarith)))
    have hE1_psd : E1.PosSemidef := by
      have heq : E1 = ((1 / 2 : ℝ) : ℂ) • (1 - (P0 + P1)) +
          (((1 - a) / 2 : ℝ) : ℂ) • P0 + (((1 + a) / 2 : ℝ) : ℂ) • P1 := by
        dsimp [E1, X]; ext i j; simp; push_cast; ring
      rw [heq]
      exact ((hP01_le_one.smul (Complex.zero_le_real.mpr (by norm_num))).add
        ((vecOuter_posSemidef w0).smul (Complex.zero_le_real.mpr (by linarith)))).add
        ((vecOuter_posSemidef w1).smul (Complex.zero_le_real.mpr (by linarith)))
    have hE_sum : E0 + E1 = 1 := by
      dsimp [E0, E1]; ext i j; simp; push_cast; ring
    let T := povmChannel2 E0 E1 hE0_psd hE1_psd hE_sum
    have hE_bounds : ∀ (ω : DensityMatrix d),
        (1 - a) / 2 ≤ (E0 * ω.mat).trace.re ∧ (E0 * ω.mat).trace.re ≤ (1 + a) / 2 ∧
        (1 - a) / 2 ≤ (E1 * ω.mat).trace.re ∧ (E1 * ω.mat).trace.re ≤ (1 + a) / 2 ∧
        (E0 * ω.mat).trace.im = 0 ∧ (E1 * ω.mat).trace.im = 0 := by
      intro ω
      have h0 : 0 ≤ (P0 * ω.mat).trace.re := trace_posSemidef_mul_nonneg (vecOuter_posSemidef w0) ω.posSemidef
      have h1 : 0 ≤ (P1 * ω.mat).trace.re := trace_posSemidef_mul_nonneg (vecOuter_posSemidef w1) ω.posSemidef
      have h01 : (P0 * ω.mat).trace.re + (P1 * ω.mat).trace.re ≤ 1 := by
        have hnn := trace_posSemidef_mul_nonneg hP01_le_one ω.posSemidef
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
          ω.trace_one, Complex.sub_re, Complex.one_re, Complex.add_re] at hnn
        linarith
      have hX_re : (X * ω.mat).trace.re = (P0 * ω.mat).trace.re - (P1 * ω.mat).trace.re := by
        dsimp [X]; rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      have hE0_re : (E0 * ω.mat).trace.re = (1 + a * (X * ω.mat).trace.re) / 2 := by
        dsimp [E0]
        rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, ω.trace_one]
        simp [Complex.mul_re]; ring
      have hE1_re : (E1 * ω.mat).trace.re = (1 - a * (X * ω.mat).trace.re) / 2 := by
        dsimp [E1]
        rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, ω.trace_one]
        simp [Complex.mul_re]; ring
      refine ⟨?_, ?_, ?_, ?_,
        trace_posSemidef_mul_im hE0_psd.isHermitian ω.posSemidef.isHermitian,
        trace_posSemidef_mul_im hE1_psd.isHermitian ω.posSemidef.isHermitian⟩
      · rw [hE0_re]; nlinarith
      · rw [hE0_re]; nlinarith
      · rw [hE1_re]; nlinarith
      · rw [hE1_re]; nlinarith
    have hT_priv : IsPurePrivate T ε := by
      refine ⟨hε, fun ω₁ ω₂ => ?_⟩
      change ((Real.exp ε : ℂ) • (povmChannel2 E0 E1 hE0_psd hE1_psd hE_sum).applyMat ω₂.mat -
        (povmChannel2 E0 E1 hE0_psd hE1_psd hE_sum).applyMat ω₁.mat).PosSemidef
      rw [povmChannel2_apply, povmChannel2_apply]
      obtain ⟨h0l1, h0u1, h1l1, h1u1, h0i1, h1i1⟩ := hE_bounds ω₁
      obtain ⟨h0l2, h0u2, h1l2, h1u2, h0i2, h1i2⟩ := hE_bounds ω₂
      have hratio : (1 + a) / (1 - a) = Real.exp ε := by
        have := one_add_tanh_div_one_sub_tanh (ε / 2)
        simpa [a, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using this
      have hexp_eq : Real.exp ε * ((1 - a) / 2) = (1 + a) / 2 := by
        rw [← hratio]; field_simp [(sub_pos.mpr ha1).ne']
      have hc01 : (E0 * ω₁.mat).trace = ((E0 * ω₁.mat).trace.re : ℂ) := Complex.ext rfl (by simp [h0i1])
      have hc11 : (E1 * ω₁.mat).trace = ((E1 * ω₁.mat).trace.re : ℂ) := Complex.ext rfl (by simp [h1i1])
      have hc02 : (E0 * ω₂.mat).trace = ((E0 * ω₂.mat).trace.re : ℂ) := Complex.ext rfl (by simp [h0i2])
      have hc12 : (E1 * ω₂.mat).trace = ((E1 * ω₂.mat).trace.re : ℂ) := Complex.ext rfl (by simp [h1i2])
      have heq : (Real.exp ε : ℂ) • Matrix.diagonal ![(E0 * ω₂.mat).trace, (E1 * ω₂.mat).trace] -
          Matrix.diagonal ![(E0 * ω₁.mat).trace, (E1 * ω₁.mat).trace] =
          Matrix.diagonal (fun i : Fin 2 =>
            (((Real.exp ε * (if i = 0 then (E0 * ω₂.mat).trace.re else (E1 * ω₂.mat).trace.re) -
              (if i = 0 then (E0 * ω₁.mat).trace.re else (E1 * ω₁.mat).trace.re)) : ℝ) : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
            Fin.mk_zero, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero, Fin.isValue]
        · rw [hc01, hc02]; simp only [Complex.ofReal_re]; push_cast; ring
        · rw [hc11, hc12]; simp only [Complex.ofReal_re]; push_cast; ring
      rw [heq]
      apply diagonal_real_posSemidef
      intro i; fin_cases i
      · simp only [Fin.mk_zero, ↓reduceIte, Fin.isValue]; nlinarith [Real.exp_pos ε]
      · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.isValue]; nlinarith [Real.exp_pos ε]
    have htr_outer_vec : ∀ (w v : Fin d → ℂ),
        (vecOuter w w * vecOuter v v).trace = star (vecInner w v) * vecInner w v := by
      intro w v
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecOuter, Matrix.of_apply, vecInner,
        star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have he0ψ : vecInner e0 ψ = (Real.sqrt ((1 + f) / 2) : ℂ) := by
      dsimp [e0]; rw [vecInner_smul_left, vecInner_add_left, vecInner_self, hψ, hinner_sym]
      simp only [c0c, Complex.star_def, Complex.conj_ofReal]
      calc (c0 : ℂ) * (((1 : ℝ) : ℂ) + (f : ℂ)) = ((c0 * (1 + f) : ℝ) : ℂ) := by push_cast; ring
        _ = (Real.sqrt ((1 + f) / 2) : ℂ) := by
            congr 1; dsimp [c0]
            have hpos : 0 < 1 + f := by linarith
            rw [Real.sqrt_div hpos.le, Real.sqrt_mul two_pos.le]
            field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hpos).ne']
            exact (Real.sq_sqrt hpos.le).symm
    have he1ψ : vecInner e1 ψ = (Real.sqrt ((1 - f) / 2) : ℂ) := by
      dsimp [e1]; rw [vecInner_smul_left, vecInner_sub_left, vecInner_self, hψ, hinner_sym]
      simp only [c1c, Complex.star_def, Complex.conj_ofReal]
      calc (c1 : ℂ) * (((1 : ℝ) : ℂ) - (f : ℂ)) = ((c1 * (1 - f) : ℝ) : ℂ) := by push_cast; ring
        _ = (Real.sqrt ((1 - f) / 2) : ℂ) := by
            congr 1; dsimp [c1]
            have hpos : 0 < 1 - f := by linarith
            rw [Real.sqrt_div hpos.le, Real.sqrt_mul two_pos.le]
            field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hpos).ne']
            exact (Real.sq_sqrt hpos.le).symm
    have he0φ : vecInner e0 φ' = (Real.sqrt ((1 + f) / 2) : ℂ) := by
      dsimp [e0]; rw [vecInner_smul_left, vecInner_add_left, vecInner_self, hφ'_norm, hinner']
      simp only [c0c, Complex.star_def, Complex.conj_ofReal]
      calc (c0 : ℂ) * ((f : ℂ) + ((1 : ℝ) : ℂ)) = ((c0 * (1 + f) : ℝ) : ℂ) := by push_cast; ring
        _ = (Real.sqrt ((1 + f) / 2) : ℂ) := by
            congr 1; dsimp [c0]
            have hpos : 0 < 1 + f := by linarith
            rw [Real.sqrt_div hpos.le, Real.sqrt_mul two_pos.le]
            field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hpos).ne']
            exact (Real.sq_sqrt hpos.le).symm
    have he1φ : vecInner e1 φ' = -(Real.sqrt ((1 - f) / 2) : ℂ) := by
      dsimp [e1]; rw [vecInner_smul_left, vecInner_sub_left, vecInner_self, hφ'_norm, hinner']
      simp only [c1c, Complex.star_def, Complex.conj_ofReal]
      calc (c1 : ℂ) * ((f : ℂ) - ((1 : ℝ) : ℂ)) = -((c1 * (1 - f) : ℝ) : ℂ) := by push_cast; ring
        _ = -(Real.sqrt ((1 - f) / 2) : ℂ) := by
            congr 2; dsimp [c1]
            have hpos : 0 < 1 - f := by linarith
            rw [Real.sqrt_div hpos.le, Real.sqrt_mul two_pos.le]
            field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hpos).ne']
            exact (Real.sq_sqrt hpos.le).symm
    have hw0_inner : ∀ v, vecInner w0 v = (c2 : ℂ) * (vecInner e0 v + vecInner e1 v) := fun v => by
      dsimp [w0]; rw [vecInner_smul_left, vecInner_add_left]; simp [c2c]
    have hw1_inner : ∀ v, vecInner w1 v = (c2 : ℂ) * (vecInner e0 v - vecInner e1 v) := fun v => by
      dsimp [w1]; rw [vecInner_smul_left, vecInner_sub_left]; simp [c2c]
    set s := Real.sqrt (1 - f ^ 2)
    have hprod_s : Real.sqrt ((1 + f) / 2) * Real.sqrt ((1 - f) / 2) = s / 2 := by
      rw [← Real.sqrt_mul (by linarith), show (1 + f) / 2 * ((1 - f) / 2) = (1 - f ^ 2) / 4 by ring,
        Real.sqrt_div (by nlinarith),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
    have hXρ : (X * ρ.mat).trace = (s : ℂ) := by
      rw [hρ]; dsimp [X, P0, P1]
      rw [Matrix.sub_mul, Matrix.trace_sub, htr_outer_vec, htr_outer_vec,
        hw0_inner ψ, hw1_inner ψ, he0ψ, he1ψ]
      simp only [star_mul, map_add, map_sub, Complex.star_def, Complex.conj_ofReal]
      calc ((Real.sqrt ((1 + f) / 2) : ℂ) + (Real.sqrt ((1 - f) / 2) : ℂ)) * (c2 : ℂ) *
            ((c2 : ℂ) * ((Real.sqrt ((1 + f) / 2) : ℂ) + (Real.sqrt ((1 - f) / 2) : ℂ))) -
            ((Real.sqrt ((1 + f) / 2) : ℂ) - (Real.sqrt ((1 - f) / 2) : ℂ)) * (c2 : ℂ) *
            ((c2 : ℂ) * ((Real.sqrt ((1 + f) / 2) : ℂ) - (Real.sqrt ((1 - f) / 2) : ℂ)))
          = ((4 * (c2 * c2) * (Real.sqrt ((1 + f) / 2) * Real.sqrt ((1 - f) / 2)) : ℝ) : ℂ) := by
            push_cast; ring
        _ = (s : ℂ) := by rw [hc2_sq, hprod_s]; push_cast; ring
    have hXσ : (X * σ.mat).trace = -(s : ℂ) := by
      rw [hσ, ← hφ'_outer]; dsimp [X, P0, P1]
      rw [Matrix.sub_mul, Matrix.trace_sub, htr_outer_vec, htr_outer_vec,
        hw0_inner φ', hw1_inner φ', he0φ, he1φ]
      simp only [star_mul, map_add, map_sub, map_neg, Complex.star_def, Complex.conj_ofReal]
      calc ((Real.sqrt ((1 + f) / 2) : ℂ) + -(Real.sqrt ((1 - f) / 2) : ℂ)) * (c2 : ℂ) *
            ((c2 : ℂ) * ((Real.sqrt ((1 + f) / 2) : ℂ) + -(Real.sqrt ((1 - f) / 2) : ℂ))) -
            ((Real.sqrt ((1 + f) / 2) : ℂ) - -(Real.sqrt ((1 - f) / 2) : ℂ)) * (c2 : ℂ) *
            ((c2 : ℂ) * ((Real.sqrt ((1 + f) / 2) : ℂ) - -(Real.sqrt ((1 - f) / 2) : ℂ)))
          = -((4 * (c2 * c2) * (Real.sqrt ((1 + f) / 2) * Real.sqrt ((1 - f) / 2)) : ℝ) : ℂ) := by
            push_cast; ring
        _ = -(s : ℂ) := by rw [hc2_sq, hprod_s]; push_cast; ring
    have hTρ : (applyDensity T ρ).mat =
        Matrix.diagonal ![(((1 + a * s) / 2 : ℝ) : ℂ), ((1 - (1 + a * s) / 2 : ℝ) : ℂ)] := by
      change (povmChannel2 E0 E1 hE0_psd hE1_psd hE_sum).applyMat ρ.mat = _
      rw [povmChannel2_apply]
      have h0 : (E0 * ρ.mat).trace = (((1 + a * s) / 2 : ℝ) : ℂ) := by
        dsimp [E0]; rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, ρ.trace_one, hXρ]
        simp only [Complex.real_smul]; push_cast; ring
      have h1 : (E1 * ρ.mat).trace = ((1 - (1 + a * s) / 2 : ℝ) : ℂ) := by
        dsimp [E1]; rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, ρ.trace_one, hXρ]
        simp only [Complex.real_smul]; push_cast; ring
      rw [h0, h1]
    have hTσ : (applyDensity T σ).mat =
        Matrix.diagonal ![(((1 - a * s) / 2 : ℝ) : ℂ), ((1 - (1 - a * s) / 2 : ℝ) : ℂ)] := by
      change (povmChannel2 E0 E1 hE0_psd hE1_psd hE_sum).applyMat σ.mat = _
      rw [povmChannel2_apply]
      have h0 : (E0 * σ.mat).trace = (((1 - a * s) / 2 : ℝ) : ℂ) := by
        dsimp [E0]; rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, σ.trace_one, hXσ]
        simp only [Complex.real_smul]; push_cast; ring
      have h1 : (E1 * σ.mat).trace = ((1 - (1 - a * s) / 2 : ℝ) : ℂ) := by
        dsimp [E1]; rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, σ.trace_one, hXσ]
        simp only [Complex.real_smul]; push_cast; ring
      rw [h0, h1]
    have hs_sq : s ^ 2 = 1 - f ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs_le : s ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
    have has_le : a * s ≤ 1 := by nlinarith [Real.sqrt_nonneg (1 - f ^ 2)]
    have has_nn : 0 ≤ a * s := mul_nonneg ha0 (Real.sqrt_nonneg _)
    have hnum_nn : 0 ≤ 1 - a ^ 2 * (1 - f ^ 2) := by nlinarith [hs_sq, sq_nonneg (a * s)]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    have hF_out : rootFidelity (applyDensity T ρ) (applyDensity T σ) =
        Real.sqrt (1 - a ^ 2 * (1 - f ^ 2)) := by
      rw [rootFidelity_diag_two (by linarith) (by linarith) (by linarith) (by linarith)
        (applyDensity T ρ) (applyDensity T σ) hTρ hTσ]
      have h1 : 1 - (1 + a * s) / 2 = (1 - a * s) / 2 := by ring
      have h2 : 1 - (1 - a * s) / 2 = (1 + a * s) / 2 := by ring
      rw [h1, h2]
      have hprod : (1 + a * s) / 2 * ((1 - a * s) / 2) = (1 - a ^ 2 * (1 - f ^ 2)) / 4 := by
        nlinarith [hs_sq]
      have hprod' : (1 - a * s) / 2 * ((1 + a * s) / 2) = (1 - a ^ 2 * (1 - f ^ 2)) / 4 := by
        linarith
      rw [hprod, hprod', Real.sqrt_div hnum_nn, hsqrt4]
      ring
    refine ⟨T, hT_priv, ?_⟩
    rw [hF_out, Real.sq_sqrt hnum_nn]
    dsimp [a, f]; ring

/-! ### 4. Sandwiched Rényi Divergence of Order 1/2 (Theorem 1, Part 3) -/

/-- **Theorem 1 (sandwiched Rényi order-1/2 contraction under pure `ε`-privacy):**
    For any pure `ε`-private channel `T` and any states `ρ, σ` with `F(ρ, σ) > 0`,
    `D_{1/2}(T ρ ‖ T σ) ≤ tanh^2(ε / 2) * D_{1/2}(ρ ‖ σ)`. -/
theorem sandwichedRenyiHalf_contraction_purePrivate {d₁ d₂ : ℕ}
    (T : QuantumChannel d₁ d₂) {ε : ℝ} (hT : IsPurePrivate T ε)
    (ρ σ : DensityMatrix d₁) (hf_pos : 0 < rootFidelity ρ σ) :
    sandwichedRenyiHalf (applyDensity T ρ) (applyDensity T σ) ≤
      (Real.tanh (ε / 2)) ^ 2 * sandwichedRenyiHalf ρ σ := by
  set a := Real.tanh (ε / 2)
  set f := rootFidelity ρ σ
  set S := rootFidelity (applyDensity T ρ) (applyDensity T σ)
  have ha0 : 0 ≤ a := tanh_nonneg_of_nonneg (by linarith [hT.1])
  have ha1 : a < 1 := Real.tanh_lt_one (ε / 2)
  have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
  have ha2_le : a ^ 2 ≤ 1 := by nlinarith
  have hf_le : f ≤ 1 := rootFidelity_le_one ρ σ
  have hF := fidelity_contraction_projDiameter T (isPurePrivate_imp_projDiameter hT) ρ σ
  rw [show 2 * ε / 4 = ε / 2 by ring] at hF
  -- Weighted AM-GM: 1 - a^2 + a^2 f^2 ≥ (f^2)^{a^2} = f^{2 a^2}
  have hamgm : (f ^ 2) ^ (a ^ 2) ≤ (1 - a ^ 2) * 1 + a ^ 2 * f ^ 2 := by
    have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ha2_le) ha2_nn
      zero_le_one (sq_nonneg f) (by ring)
    simpa [Real.one_rpow] using h
  have hS_sq_ge : (f ^ 2) ^ (a ^ 2) ≤ S ^ 2 := by linarith
  have hS_pos : 0 < S := by
    have h1 : 0 < (f ^ 2) ^ (a ^ 2) := Real.rpow_pos_of_pos (sq_pos_of_pos hf_pos) _
    have hS_nn : 0 ≤ S := rootFidelity_nonneg _ _
    nlinarith
  have hlog : Real.log ((f ^ 2) ^ (a ^ 2)) ≤ Real.log (S ^ 2) :=
    Real.log_le_log (Real.rpow_pos_of_pos (sq_pos_of_pos hf_pos) _) hS_sq_ge
  rw [Real.log_rpow (sq_pos_of_pos hf_pos), Real.log_pow, Real.log_pow] at hlog
  dsimp [sandwichedRenyiHalf]
  push_cast at hlog
  linarith

/-- **Theorem 1 (sharpness of the universal sandwiched Rényi order-1/2 coefficient):**
    For any `ε ≥ 0`, the universal ratio `sup (D_{1/2}(T ρ ‖ T σ) / D_{1/2}(ρ ‖ σ))` over finite
    dimensions, pure `ε`-private channels `T`, and pairs with `0 < D_{1/2}(ρ ‖ σ) < ∞` equals `tanh^2(ε/2)`. -/
theorem sandwichedRenyiHalf_universal_coeff_eq {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ {d₁ d₂ : ℕ} (T : QuantumChannel d₁ d₂) (ρ σ : DensityMatrix d₁),
      IsPurePrivate T ε → 0 < rootFidelity ρ σ → rootFidelity ρ σ < 1 →
      sandwichedRenyiHalf (applyDensity T ρ) (applyDensity T σ) / sandwichedRenyiHalf ρ σ ≤
        (Real.tanh (ε / 2)) ^ 2) ∧
    (∀ δ > 0, ∃ (T : QuantumChannel 2 2) (ρ σ : DensityMatrix 2),
      IsPurePrivate T ε ∧ 0 < rootFidelity ρ σ ∧ rootFidelity ρ σ < 1 ∧
      (Real.tanh (ε / 2)) ^ 2 - δ <
        sandwichedRenyiHalf (applyDensity T ρ) (applyDensity T σ) / sandwichedRenyiHalf ρ σ) := by
  constructor
  · intro d₁ d₂ T ρ σ hT hf0 hf1
    have hden : 0 < sandwichedRenyiHalf ρ σ := by
      dsimp [sandwichedRenyiHalf]
      have : Real.log (rootFidelity ρ σ) < 0 := Real.log_neg hf0 hf1
      linarith
    rw [div_le_iff₀ hden]
    exact sandwichedRenyiHalf_contraction_purePrivate T hT ρ σ hf0
  · intro δ hδ
    set a := Real.tanh (ε / 2)
    have ha0 : 0 ≤ a := tanh_nonneg_of_nonneg (by linarith)
    have ha1 : a < 1 := Real.tanh_lt_one (ε / 2)
    -- For f ∈ (0, 1) close to 1, the attaining pair from fidelity_contraction_sharp_projDiameter
    -- gives ratio = log(1 - a^2 (1 - f^2)) / log(f^2) → a^2 as f → 1⁻.
    -- Use elementary bound: for x = 1 - f^2 ∈ (0, 1),
    -- log(1 - a^2 x) ≤ -a^2 x and log(1 - x) ≥ -x / (1 - x),
    -- so log(1 - a^2 x) / log(1 - x) ≥ a^2 (1 - x) = a^2 f^2!
    set x := min (1 / 2) (δ / (a ^ 2 + 1))
    have hx0 : 0 < x := lt_min (by norm_num) (div_pos hδ (by positivity))
    have hx_le : x ≤ 1 / 2 := min_le_left _ _
    set f := Real.sqrt (1 - x)
    have hf0 : 0 < f := Real.sqrt_pos.mpr (by linarith)
    have hf1 : f < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
    have hf_sq : f ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
    obtain ⟨T, ρ, σ, _, hTpriv, hFin, hFout⟩ :=
      fidelity_contraction_sharp_projDiameter (by linarith : 0 ≤ 2 * ε) hf0.le hf1.le
    rw [show 2 * ε / 2 = ε by ring] at hTpriv
    rw [show 2 * ε / 4 = ε / 2 by ring] at hFout
    refine ⟨T, ρ, σ, hTpriv, hFin ▸ hf0, hFin ▸ hf1, ?_⟩
    have hS_sq : (rootFidelity (applyDensity T ρ) (applyDensity T σ)) ^ 2 = 1 - a ^ 2 * x := by
      have : 1 - f ^ 2 = x := by linarith
      rw [this] at hFout
      dsimp [a]
      linarith
    have hS_pos : 0 < rootFidelity (applyDensity T ρ) (applyDensity T σ) := by
      have hnn := rootFidelity_nonneg (applyDensity T ρ) (applyDensity T σ)
      have hpos : 0 < 1 - a ^ 2 * x := by nlinarith
      nlinarith
    have hratio : sandwichedRenyiHalf (applyDensity T ρ) (applyDensity T σ) / sandwichedRenyiHalf ρ σ =
        Real.log (1 - a ^ 2 * x) / Real.log (1 - x) := by
      dsimp [sandwichedRenyiHalf]
      rw [hFin]
      have h1 : -2 * Real.log (rootFidelity (applyDensity T ρ) (applyDensity T σ)) =
          -Real.log (1 - a ^ 2 * x) := by
        rw [← hS_sq, Real.log_pow]; push_cast; ring
      have h2 : -2 * Real.log f = -Real.log (1 - x) := by
        rw [← hf_sq, Real.log_pow]; push_cast; ring
      rw [h1, h2, neg_div_neg_eq]
    rw [hratio]
    have hlog_num : Real.log (1 - a ^ 2 * x) ≤ -(a ^ 2 * x) := by
      have h := Real.log_le_sub_one_of_pos (by nlinarith : 0 < 1 - a ^ 2 * x)
      linarith
    have hlog_den_neg : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
    have hlog_den_ge : -x / (1 - x) ≤ Real.log (1 - x) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - x))
      rw [Real.log_inv] at h
      have h1 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [(by linarith : 1 - x ≠ 0)]; ring
      rw [neg_div]; linarith
    have hge : a ^ 2 * (1 - x) ≤ Real.log (1 - a ^ 2 * x) / Real.log (1 - x) := by
      rw [le_div_iff_of_neg hlog_den_neg]
      have h1 : a ^ 2 * (1 - x) * Real.log (1 - x) ≥ a ^ 2 * (1 - x) * (-x / (1 - x)) :=
        mul_le_mul_of_nonneg_left hlog_den_ge (mul_nonneg (sq_nonneg a) (by linarith))
      have h2 : a ^ 2 * (1 - x) * (-x / (1 - x)) = -(a ^ 2 * x) := by
        field_simp [(by linarith : 1 - x ≠ 0)]
      linarith
    have hx_small : a ^ 2 * x < δ := by
      have hx2 : x ≤ δ / (a ^ 2 + 1) := min_le_right _ _
      have h1 : a ^ 2 * x ≤ a ^ 2 * (δ / (a ^ 2 + 1)) := mul_le_mul_of_nonneg_left hx2 (sq_nonneg a)
      have h2 : a ^ 2 * (δ / (a ^ 2 + 1)) < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith

end

end InfoTheory.PaperProofs.PrivateQuantumContraction
