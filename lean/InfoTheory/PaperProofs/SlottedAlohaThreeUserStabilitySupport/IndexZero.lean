import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CitedInputs
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PoleFree

/-!
# Lemma 3: Global Index-Zero Positivity and Canonical Weight

Algebraic positivity from Lemma 3 (`lem:index-zero`) and Appendix A.2 of
`paper/slotted-aloha-three-user-stability/main.tex`:
- Master identity (eq. (34)):
  `2 a_u Re[-(c u - s₃ v) conj(c v - s₂ u)] = 2 c s₂ c_u + (c² + s₂ s₃) v b_u + 2 c s₃ v² a_u`.
- Auxiliary Branch-1 strict inequalities.
- Exact Bernoulli shifted quadratic `v (R₁ + R₂ v + R₃ v²) = v (c₀ + c₁ w + c₂ w²)`
  with `c₀, c₁, c₂ > 0` for both `λ₃ ≤ s₃` and `λ₃ > s₃`.
- Exact Geometric shifted quadratic `v (G₀ + G₁ v + G₂ v²) = v (c₀ + c₁ w + c₂ w²)`
  with `c₀, c₁, c₂ > 0` for both `λ₃ ≤ s₃` and `λ₃ > s₃`.
- Strict positivity at every admissible upper, reflected, and real boundary
  point. The smooth canonical weight is conditional on the exact curve data
  and the analytic hypotheses in `KelloggWarschawskiInput`.
-/

noncomputable section

open Real Complex Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

namespace Params3

variable {P : Params3}

/-! ### Master Identity (eq. (34)) and Auxiliary Branch-1 Inequalities -/

/-- Master algebraic identity (eq. (34)): when `u ∈ ℂ` satisfies `a_u u² + b_u u + c_u = 0`
with `u.im ≠ 0` (so `‖u‖² = c_u / a_u` and `2 u.re = -b_u / a_u`),
`2 a_u Re[(s₃ v - c u) conj(c v - s₂ u)] = 2 c s₂ c_u + (c² + s₂ s₃) v b_u + 2 c s₃ v² a_u`. -/
lemma re_coeff_master (P : Params3) {au bu cu : ℝ} (v : ℝ) {u : ℂ}
    (hu_im : u.im ≠ 0)
    (hquad : (au : ℂ) * u ^ 2 + (bu : ℂ) * u + (cu : ℂ) = 0) :
    2 * au * ((((P.s3 : ℂ) * (v : ℂ) - (P.c : ℂ) * u) *
      starRingEnd ℂ ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u)).re) =
    2 * P.c * P.s2 * cu + (P.c ^ 2 + P.s2 * P.s3) * v * bu + 2 * P.c * P.s3 * v ^ 2 * au := by
  have him := congr_arg Complex.im hquad
  have hre := congr_arg Complex.re hquad
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    sq, zero_mul, add_zero, Complex.zero_im,
    Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at him hre
  have h2re : 2 * au * u.re = -bu := by
    have : u.im * (2 * au * u.re + bu) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hu_im
    linarith
  have hns : au * (u.re ^ 2 + u.im ^ 2) = cu := by
    linear_combination -hre + u.re * h2re
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.mul_im,
    zero_mul, sub_zero, add_zero]
  linear_combination 2 * P.c * P.s2 * hns - (P.c ^ 2 + P.s2 * P.s3) * v * h2re

/-- Auxiliary Branch-1 inequalities from Appendix A.2. -/
lemma aux_branch1_ineq1 (hB1 : P.Branch1) :
    0 < 2 * P.c * P.s2 * (2 - P.lam2 - P.lam3) - (P.s2 * P.s3 + P.c ^ 2) * P.lam2 := by
  have hlam2 := P.lam2_lt_s2 hB1
  have hsum := P.lam2_add_lam3_lt_one hB1
  have h1 : (1 - P.p2) * (1 - P.p3) + P.p2 * P.p3 < 1 := by
    nlinarith [P.hp2_pos, P.hp2_lt, P.hp3_pos, P.hp3_lt]
  have hfac : P.s2 * P.s3 + P.c ^ 2 =
      P.q1 ^ 2 * P.p2 * P.p3 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3) := by
    unfold s2 s3 c; ring
  have hpos_coef : 0 < P.s2 * P.q1 * P.p2 * P.p3 :=
    mul_pos (mul_pos (mul_pos P.s2_pos P.q1_pos) P.hp2_pos) P.hp3_pos
  have hpos2 : 0 < (1 - P.p2) * (1 - P.p3) + P.p2 * P.p3 :=
    add_pos (mul_pos (sub_pos.mpr P.hp2_lt) (sub_pos.mpr P.hp3_lt)) (mul_pos P.hp2_pos P.hp3_pos)
  have hbound : (P.s2 * P.s3 + P.c ^ 2) * P.lam2 <
      P.s2 * P.q1 * P.p2 * P.p3 * (P.q1 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3)) := by
    rw [hfac]
    have hq_pos : 0 < P.q1 ^ 2 * P.p2 * P.p3 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3) :=
      mul_pos (mul_pos (mul_pos (sq_pos_of_pos P.q1_pos) P.hp2_pos) P.hp3_pos) hpos2
    have hlt := mul_lt_mul_of_pos_left hlam2 hq_pos
    linarith [show P.q1 ^ 2 * P.p2 * P.p3 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3) * P.s2 =
      P.s2 * P.q1 * P.p2 * P.p3 * (P.q1 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3)) by ring]
  have h2cs2 : 2 * P.c * P.s2 * (2 - P.lam2 - P.lam3) =
      P.s2 * P.q1 * P.p2 * P.p3 * (2 * (2 - P.lam2 - P.lam3)) := by
    unfold c; ring
  have hlt2 : P.q1 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3) < 2 * (2 - P.lam2 - P.lam3) := by
    have hq1_prod : P.q1 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3) < 1 := by
      calc P.q1 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3)
          < P.q1 * 1 := mul_lt_mul_of_pos_left h1 P.q1_pos
        _ ≤ 1 := by linarith [P.q1_le_one]
    linarith
  have hlt3 := mul_lt_mul_of_pos_left hlt2 hpos_coef
  linarith

lemma aux_branch1_ineq2 (hB1 : P.Branch1) :
    0 < 4 * P.c * P.s2 - (P.c ^ 2 + P.s2 * P.s3) * P.lam2 := by
  have hlam2 := P.lam2_lt_s2 hB1
  have h1 : (1 - P.p2) * (1 - P.p3) + P.p2 * P.p3 < 1 := by
    nlinarith [P.hp2_pos, P.hp2_lt, P.hp3_pos, P.hp3_lt]
  have hfac : P.c ^ 2 + P.s2 * P.s3 =
      P.q1 ^ 2 * P.p2 * P.p3 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3) := by
    unfold s2 s3 c; ring
  have h4cs2 : 4 * P.c * P.s2 = P.s2 * P.q1 * P.p2 * P.p3 * 4 := by unfold c; ring
  have hpos_coef : 0 < P.s2 * P.q1 * P.p2 * P.p3 :=
    mul_pos (mul_pos (mul_pos P.s2_pos P.q1_pos) P.hp2_pos) P.hp3_pos
  have hpos2 : 0 < (1 - P.p2) * (1 - P.p3) + P.p2 * P.p3 :=
    add_pos (mul_pos (sub_pos.mpr P.hp2_lt) (sub_pos.mpr P.hp3_lt)) (mul_pos P.hp2_pos P.hp3_pos)
  have hq_pos : 0 < P.q1 ^ 2 * P.p2 * P.p3 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3) :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_pos P.q1_pos) P.hp2_pos) P.hp3_pos) hpos2
  have hbound := mul_lt_mul_of_pos_left hlam2 hq_pos
  have hq1_prod : P.q1 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3) < 4 := by
    calc P.q1 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3)
        < P.q1 * 1 := mul_lt_mul_of_pos_left h1 P.q1_pos
      _ ≤ 1 := by linarith [P.q1_le_one]
      _ < 4 := by norm_num
  have hlt3 := mul_lt_mul_of_pos_left hq1_prod hpos_coef
  rw [hfac, h4cs2]
  linarith [show P.q1 ^ 2 * P.p2 * P.p3 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3) * P.s2 =
    P.s2 * P.q1 * P.p2 * P.p3 * (P.q1 * ((1 - P.p2) * (1 - P.p3) + P.p2 * P.p3)) by ring]

/-! ### Bernoulli and Geometric Global Positivity `Re(coeff(x)) > 0` -/

/-- Bernoulli master numerator positivity: for every `v > v₀(bernoulli)` (i.e. `y ∈ (0, y_max)`),
`2 c s₂ c_u + (c² + s₂ s₃) v b_u + 2 c s₃ v² a_u > 0`. -/
theorem bernoulli_re_coeff_num_pos (hB1 : P.Branch1) {v : ℝ}
    (hv : P.v0 .bernoulli < v) :
    let D3 := 1 + (1 - P.lam3) * v
    let au := P.s2 * (1 - P.lam2) * D3
    let bu := (1 + P.s3 * v) * (1 - P.lam2) * D3 + P.s2 * D3 - (1 + v)
    let cu := v * ((P.s3 - P.lam3) + P.s3 * (1 - P.lam3) * v)
    0 < 2 * P.c * P.s2 * cu + (P.c ^ 2 + P.s2 * P.s3) * v * bu + 2 * P.c * P.s3 * v ^ 2 * au := by
  have hv0_nonneg : 0 ≤ P.v0 .bernoulli := by
    unfold v0
    have hypos := yMax_pos hB1 .bernoulli
    have hyle1 := yMax_le_one (P := P) .bernoulli
    linarith [(one_le_inv₀ hypos).mpr hyle1]
  have hv_pos : 0 < v := lt_of_le_of_lt hv0_nonneg hv
  have h1ml2 : 0 < 1 - P.lam2 := by linarith [P.lam2_lt_one hB1]
  have h1ml3 : 0 < 1 - P.lam3 := by linarith [P.lam3_lt_one hB1]
  have hs2_gt : 0 < P.s2 - P.lam2 := by linarith [P.lam2_lt_s2 hB1]
  have haux1 := aux_branch1_ineq1 hB1
  set R1 := 2 * P.c * P.s2 * (P.s3 - P.lam3) + (P.s2 * P.s3 + P.c ^ 2) * (P.s2 - P.lam2)
  set R2 := P.s3 * (2 * P.c * P.s2 * (2 - P.lam2 - P.lam3) - (P.s2 * P.s3 + P.c ^ 2) * P.lam2) +
      (P.s2 * P.s3 + P.c ^ 2) * ((P.s2 - P.lam2) * (1 - P.lam3) + (P.s3 - P.lam3))
  set R3 := (1 - P.lam2) * (1 - P.lam3) * P.s3 * (2 * P.c * P.s2 + P.s2 * P.s3 + P.c ^ 2)
  have hpoly : 2 * P.c * P.s2 * (v * ((P.s3 - P.lam3) + P.s3 * (1 - P.lam3) * v)) +
      (P.c ^ 2 + P.s2 * P.s3) * v *
        ((1 + P.s3 * v) * (1 - P.lam2) * (1 + (1 - P.lam3) * v) +
          P.s2 * (1 + (1 - P.lam3) * v) - (1 + v)) +
      2 * P.c * P.s3 * v ^ 2 * (P.s2 * (1 - P.lam2) * (1 + (1 - P.lam3) * v)) =
      v * (R1 + R2 * v + R3 * v ^ 2) := by
    dsimp only [R1, R2, R3]; ring
  dsimp only
  rw [hpoly]
  apply mul_pos hv_pos
  have hcs_pos : 0 < P.s2 * P.s3 + P.c ^ 2 :=
    add_pos (mul_pos P.s2_pos P.s3_pos) (sq_pos_of_pos P.c_pos)
  have hR3_pos : 0 < R3 := by
    dsimp only [R3]
    have hsum_pos : 0 < 2 * P.c * P.s2 + P.s2 * P.s3 + P.c ^ 2 := by
      have : 0 < 2 * P.c * P.s2 := mul_pos (mul_pos two_pos P.c_pos) P.s2_pos
      linarith
    exact mul_pos (mul_pos (mul_pos h1ml2 h1ml3) P.s3_pos) hsum_pos
  by_cases hle : P.lam3 ≤ P.s3
  · have hR1_pos : 0 < R1 := by
      dsimp only [R1]
      have h1 : 0 ≤ 2 * P.c * P.s2 * (P.s3 - P.lam3) :=
        mul_nonneg (mul_pos (mul_pos two_pos P.c_pos) P.s2_pos).le (by linarith)
      have h2 : 0 < (P.s2 * P.s3 + P.c ^ 2) * (P.s2 - P.lam2) := mul_pos hcs_pos hs2_gt
      linarith
    have hR2_pos : 0 < R2 := by
      dsimp only [R2]
      have h1 : 0 < P.s3 * (2 * P.c * P.s2 * (2 - P.lam2 - P.lam3) -
          (P.s2 * P.s3 + P.c ^ 2) * P.lam2) := mul_pos P.s3_pos haux1
      have h2 : 0 < (P.s2 * P.s3 + P.c ^ 2) *
          ((P.s2 - P.lam2) * (1 - P.lam3) + (P.s3 - P.lam3)) :=
        mul_pos hcs_pos (by linarith [mul_pos hs2_gt h1ml3])
      linarith
    exact add_pos (add_pos hR1_pos (mul_pos hR2_pos hv_pos)) (mul_pos hR3_pos (sq_pos_of_pos hv_pos))
  · push Not at hle
    -- `λ₃ > s₃`: shift `v = v_eq + w` with `w > 0`.
    set veq := (P.lam3 - P.s3) / (P.s3 * (1 - P.lam3))
    have hveq_eq : P.v0 .bernoulli = veq := by
      unfold v0 yMax
      rw [min_eq_right ((yEq_lt_one_iff hB1 .bernoulli).mpr hle).le]
      unfold yEq
      have hs3 := P.s3_pos.ne'
      have hlam3 := P.hlam3_pos.ne'
      have h1ms3 : 1 - P.s3 ≠ 0 := by linarith [P.s2_add_s3_lt_one, P.s2_pos]
      have h1ml3ne := h1ml3.ne'
      dsimp only [veq]
      field_simp [hs3, hlam3, h1ms3, h1ml3ne]
      ring
    set w := v - veq
    have hw_pos : 0 < w := by linarith
    have hv_eq : v = veq + w := by dsimp only [w]; ring
    set c0 := (P.lam3 / P.s3) *
      ((P.c ^ 2 + P.s2 * P.s3) * ((P.s2 * (1 - P.lam3) - P.lam2 * (1 - P.s3)) / (1 - P.lam3)) +
        2 * P.c * P.s3 * veq * ((1 - P.lam2) * P.s2))
    set c1 := (P.s2 * P.s3 + P.c ^ 2) * (P.s2 * (1 - P.lam3) - P.lam2 * (1 - P.s3)) +
      (1 - P.lam2) * (P.s2 * P.s3 + P.c ^ 2) * (P.lam3 - P.s3) +
      P.s3 * (2 * P.c * P.s2 * (2 - P.lam2 - P.lam3) - (P.s2 * P.s3 + P.c ^ 2) * P.lam2) +
      4 * P.c * P.s2 * (1 - P.lam2) * (P.lam3 - P.s3)
    have hshift : R1 + R2 * v + R3 * v ^ 2 = c0 + c1 * w + R3 * w ^ 2 := by
      rw [hv_eq]
      dsimp only [R1, R2, R3, c0, c1, veq]
      field_simp [P.s3_pos.ne', h1ml3.ne']
      ring
    rw [hshift]
    have hbp := (branch1_pos_bernoulli hB1).2
    have hveq_pos : 0 < veq := div_pos (by linarith) (mul_pos P.s3_pos h1ml3)
    have hc0_pos : 0 < c0 := by
      dsimp only [c0]
      have h1 : 0 < (P.c ^ 2 + P.s2 * P.s3) *
          ((P.s2 * (1 - P.lam3) - P.lam2 * (1 - P.s3)) / (1 - P.lam3)) :=
        mul_pos (by linarith) (div_pos hbp h1ml3)
      have h2 : 0 < 2 * P.c * P.s3 * veq * ((1 - P.lam2) * P.s2) :=
        mul_pos (mul_pos (mul_pos (mul_pos two_pos P.c_pos) P.s3_pos) hveq_pos)
          (mul_pos h1ml2 P.s2_pos)
      exact mul_pos (div_pos P.hlam3_pos P.s3_pos) (add_pos h1 h2)
    have hc1_pos : 0 < c1 := by
      dsimp only [c1]
      have h1 : 0 < (P.s2 * P.s3 + P.c ^ 2) * (P.s2 * (1 - P.lam3) - P.lam2 * (1 - P.s3)) :=
        mul_pos hcs_pos hbp
      have h2 : 0 < (1 - P.lam2) * (P.s2 * P.s3 + P.c ^ 2) * (P.lam3 - P.s3) :=
        mul_pos (mul_pos h1ml2 hcs_pos) (by linarith)
      have h3 : 0 < P.s3 * (2 * P.c * P.s2 * (2 - P.lam2 - P.lam3) -
          (P.s2 * P.s3 + P.c ^ 2) * P.lam2) := mul_pos P.s3_pos haux1
      have h4 : 0 < 4 * P.c * P.s2 * (1 - P.lam2) * (P.lam3 - P.s3) :=
        mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) P.c_pos) P.s2_pos) h1ml2) (by linarith)
      linarith
    exact add_pos (add_pos hc0_pos (mul_pos hc1_pos hw_pos)) (mul_pos hR3_pos (sq_pos_of_pos hw_pos))

/-- Geometric master numerator positivity: for every `v > v₀(geometric)`,
`2 c s₂ c_u + (c² + s₂ s₃) v b_u + 2 c s₃ v² a_u > 0`. -/
theorem geometric_re_coeff_num_pos (hB1 : P.Branch1) {v : ℝ}
    (hv : P.v0 .geometric < v) :
    let au := P.s2 * (1 + v)
    let bu := (P.s2 - P.lam2) + ((P.s2 - P.lam2) + (P.s3 - P.lam3) - P.lam2 * P.lam3) * v + P.s3 * v ^ 2
    let cu := v * ((P.s3 - P.lam3) + P.s3 * v)
    0 < 2 * P.c * P.s2 * cu + (P.c ^ 2 + P.s2 * P.s3) * v * bu + 2 * P.c * P.s3 * v ^ 2 * au := by
  have hv0_nonneg : 0 ≤ P.v0 .geometric := by
    unfold v0
    have hypos := yMax_pos hB1 .geometric
    have hyle1 := yMax_le_one (P := P) .geometric
    linarith [(one_le_inv₀ hypos).mpr hyle1]
  have hv_pos : 0 < v := lt_of_le_of_lt hv0_nonneg hv
  have hs2_gt : 0 < P.s2 - P.lam2 := by linarith [P.lam2_lt_s2 hB1]
  have haux2 := aux_branch1_ineq2 hB1
  set G0 := 2 * P.c * P.s2 * (P.s3 - P.lam3) + (P.c ^ 2 + P.s2 * P.s3) * (P.s2 - P.lam2)
  set G1 := 4 * P.c * P.s2 * P.s3 +
      (P.c ^ 2 + P.s2 * P.s3) * (P.s2 - P.lam2 + P.s3 - P.lam3 - P.lam2 * P.lam3)
  set G2 := P.s3 * (2 * P.c * P.s2 + P.c ^ 2 + P.s2 * P.s3)
  have hpoly : 2 * P.c * P.s2 * (v * ((P.s3 - P.lam3) + P.s3 * v)) +
      (P.c ^ 2 + P.s2 * P.s3) * v *
        ((P.s2 - P.lam2) + ((P.s2 - P.lam2) + (P.s3 - P.lam3) - P.lam2 * P.lam3) * v + P.s3 * v ^ 2) +
      2 * P.c * P.s3 * v ^ 2 * (P.s2 * (1 + v)) =
      v * (G0 + G1 * v + G2 * v ^ 2) := by
    dsimp only [G0, G1, G2]; ring
  dsimp only
  rw [hpoly]
  apply mul_pos hv_pos
  have hcs_pos : 0 < P.c ^ 2 + P.s2 * P.s3 := by nlinarith [P.c_pos, P.s2_pos, P.s3_pos]
  have hG2_pos : 0 < G2 := by
    dsimp only [G2]
    have : 0 < 2 * P.c * P.s2 + P.c ^ 2 + P.s2 * P.s3 := by nlinarith [P.c_pos, P.s2_pos]
    exact mul_pos P.s3_pos this
  by_cases hle : P.lam3 ≤ P.s3
  · have hG0_pos : 0 < G0 := by
      dsimp only [G0]
      have h1 : 0 ≤ 2 * P.c * P.s2 * (P.s3 - P.lam3) :=
        mul_nonneg (mul_pos (mul_pos two_pos P.c_pos) P.s2_pos).le (by linarith)
      have h2 : 0 < (P.c ^ 2 + P.s2 * P.s3) * (P.s2 - P.lam2) := mul_pos hcs_pos hs2_gt
      linarith
    have hG1_pos : 0 < G1 := by
      dsimp only [G1]
      have h1 : (P.c ^ 2 + P.s2 * P.s3) * (P.lam2 * P.lam3) ≤
          (P.c ^ 2 + P.s2 * P.s3) * P.lam2 * P.s3 := by
        have hle' := mul_le_mul_of_nonneg_left hle (mul_nonneg hcs_pos.le P.hlam2_pos.le)
        linarith
      have h2 : (P.c ^ 2 + P.s2 * P.s3) * P.lam2 * P.s3 < 4 * P.c * P.s2 * P.s3 := by
        have := mul_pos P.s3_pos haux2
        linarith
      have h3 : 0 < (P.c ^ 2 + P.s2 * P.s3) * (P.s2 - P.lam2 + (P.s3 - P.lam3)) :=
        mul_pos hcs_pos (by linarith)
      linarith
    exact add_pos (add_pos hG0_pos (mul_pos hG1_pos hv_pos)) (mul_pos hG2_pos (sq_pos_of_pos hv_pos))
  · push Not at hle
    set veq := (P.lam3 - P.s3) / P.s3
    have hveq_eq : P.v0 .geometric = veq := by
      unfold v0 yMax
      rw [min_eq_right ((yEq_lt_one_iff hB1 .geometric).mpr hle).le]
      unfold yEq
      dsimp only [veq]
      field_simp [P.s3_pos.ne', P.hlam3_pos.ne']
    set w := v - veq
    have hw_pos : 0 < w := by linarith
    have hv_eq : v = veq + w := by dsimp only [w]; ring
    set c0 := (P.lam3 / P.s3) *
      ((P.c ^ 2 + P.s2 * P.s3) * (P.s2 - P.lam2 * (1 + P.lam3 - P.s3)) +
        2 * P.c * P.s2 * (P.lam3 - P.s3))
    set c1 := (P.c ^ 2 + P.s2 * P.s3) * (P.s2 - P.lam2 * (1 + P.lam3 - P.s3)) +
      (P.c ^ 2 + P.s2 * P.s3) * (P.lam3 - P.s3) +
      P.s3 * (4 * P.c * P.s2 - (P.c ^ 2 + P.s2 * P.s3) * P.lam2) +
      4 * P.c * P.s2 * (P.lam3 - P.s3)
    have hshift : G0 + G1 * v + G2 * v ^ 2 = c0 + c1 * w + G2 * w ^ 2 := by
      rw [hv_eq]
      dsimp only [G0, G1, G2, c0, c1, veq]
      field_simp [P.s3_pos.ne']
      ring
    rw [hshift]
    have hgp := (branch1_pos_geometric hB1).2
    have hc0_pos : 0 < c0 := by
      dsimp only [c0]
      have h1 : 0 < (P.c ^ 2 + P.s2 * P.s3) * (P.s2 - P.lam2 * (1 + P.lam3 - P.s3)) :=
        mul_pos hcs_pos hgp
      have h2 : 0 < 2 * P.c * P.s2 * (P.lam3 - P.s3) :=
        mul_pos (mul_pos (mul_pos two_pos P.c_pos) P.s2_pos) (by linarith)
      exact mul_pos (div_pos P.hlam3_pos P.s3_pos) (add_pos h1 h2)
    have hc1_pos : 0 < c1 := by
      dsimp only [c1]
      have h1 : 0 < (P.c ^ 2 + P.s2 * P.s3) * (P.s2 - P.lam2 * (1 + P.lam3 - P.s3)) :=
        mul_pos hcs_pos hgp
      have h2 : 0 < (P.c ^ 2 + P.s2 * P.s3) * (P.lam3 - P.s3) := mul_pos hcs_pos (by linarith)
      have h3 : 0 < P.s3 * (4 * P.c * P.s2 - (P.c ^ 2 + P.s2 * P.s3) * P.lam2) :=
        mul_pos P.s3_pos haux2
      have h4 : 0 < 4 * P.c * P.s2 * (P.lam3 - P.s3) :=
        mul_pos (mul_pos (mul_pos (by norm_num) P.c_pos) P.s2_pos) (by linarith)
      linarith
    exact add_pos (add_pos hc0_pos (mul_pos hc1_pos hw_pos)) (mul_pos hG2_pos (sq_pos_of_pos hw_pos))

/-- On `Γ₂` (`Im x > 0`, `y ∈ (0, y_max)`, `R(x, y) = 0`), `Re(coeff(x)) > 0`
strictly for both Bernoulli and Geometric arrivals (Lemma 3, first statement). -/
theorem lemma3_re_coeff_pos (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} {y : ℝ} (hxim : 0 < x.im) (hy0 : 0 < y) (hy_lt : y < P.yMax law)
    (hR : kernelR P law x (y : ℂ) = 0) :
    0 < (P.bcCoeff x (y : ℂ)).re := by
  have hx_ne : x ≠ 0 := fun h => by rw [h] at hxim; simp at hxim
  have hu_im : (x⁻¹ - 1).im ≠ 0 := by
    simp only [Complex.sub_im, Complex.inv_im, Complex.one_im, sub_zero]
    exact div_ne_zero (neg_ne_zero.mpr hxim.ne') (Complex.normSq_pos.mpr hx_ne).ne'
  set u := x⁻¹ - 1
  set v := y⁻¹ - 1
  have hv_gt : P.v0 law < v := by
    unfold v0
    have hinv : (P.yMax law)⁻¹ < y⁻¹ := inv_strictAnti₀ hy0 hy_lt
    linarith
  have hv_pos : 0 < v := by
    have hy1 : y < 1 := lt_of_lt_of_le hy_lt (yMax_le_one law)
    linarith [(one_lt_inv₀ hy0).mpr hy1]
  have hden_ne := (P.cv_sub_s2u_im_pos x (y := y) hxim).2.2
  have hv_cast : ((y : ℂ)⁻¹ - 1) = (v : ℂ) := by dsimp only [v]; push_cast; rfl
  -- `Re(num / den) = Re(num * conj(den)) / normSq(den)`
  have hre_div : (P.bcCoeff x (y : ℂ)).re =
      ((((P.s3 : ℂ) * (v : ℂ) - (P.c : ℂ) * u) *
        starRingEnd ℂ ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u)).re) /
      Complex.normSq ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u) := by
    unfold bcCoeff
    rw [hv_cast]
    rw [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre_div]
  apply div_pos _ (Complex.normSq_pos.mpr hden_ne)
  -- Reduce `kernelR P law x y = 0` to `a_u u² + b_u u + c_u = 0` and apply `re_coeff_master`!
  cases law with
  | bernoulli =>
    set D3 := 1 + (1 - P.lam3) * v
    set au := P.s2 * (1 - P.lam2) * D3
    set bu := (1 + P.s3 * v) * (1 - P.lam2) * D3 + P.s2 * D3 - (1 + v)
    set cu := v * ((P.s3 - P.lam3) + P.s3 * (1 - P.lam3) * v)
    have h1ml2 : 0 < 1 - P.lam2 := by linarith [P.lam2_lt_one hB1]
    have h1ml3 : 0 < 1 - P.lam3 := by linarith [P.lam3_lt_one hB1]
    have hD3_pos : 0 < D3 := by dsimp only [D3]; positivity
    have hau_pos : 0 < au := mul_pos (mul_pos P.s2_pos h1ml2) hD3_pos
    have hnum_pos := bernoulli_re_coeff_num_pos hB1 hv_gt
    have hquad : (au : ℂ) * u ^ 2 + (bu : ℂ) * u + (cu : ℂ) = 0 := by
      unfold kernelR arrivalPGF at hR
      have hphi2_ne : (1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x ≠ 0 := by
        intro h
        have him := congr_arg Complex.im h
        simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
          Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, Complex.zero_im, sub_zero] at him
        nlinarith [P.hlam2_pos]
      have hphi3_ne : (1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ) ≠ 0 := by
        have hpos : 0 < 1 - P.lam3 + P.lam3 * y := by nlinarith [P.hlam3_pos]
        exact_mod_cast hpos.ne'
      have hx_eq : x = (1 + u)⁻¹ := by dsimp only [u]; rw [add_sub_cancel, inv_inv]
      have hy_eq : (y : ℂ) = (1 + (v : ℂ))⁻¹ := by rw [← hv_cast, add_sub_cancel, inv_inv]
      have h1pu_ne : (1 : ℂ) + u ≠ 0 := by dsimp only [u]; simpa using inv_ne_zero hx_ne
      have h1pv_ne : (1 : ℂ) + (v : ℂ) ≠ 0 := by
        have : 0 < 1 + v := by linarith
        exact_mod_cast this.ne'
      have hD3_eq : ((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ)) * (1 + (v : ℂ)) = (D3 : ℂ) := by
        rw [hy_eq]; dsimp only [D3]; push_cast; field_simp [h1pv_ne]; ring
      have hphi2_u : ((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) * (1 + u) =
          1 + (1 - (P.lam2 : ℂ)) * u := by
        rw [hx_eq]; field_simp [h1pu_ne]; ring
      have hprod_ne : ((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) *
          ((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ)) ≠ 0 := mul_ne_zero hphi2_ne hphi3_ne
      have hcleared : (1 : ℂ) - (1 + (P.s2 : ℂ) * u + (P.s3 : ℂ) * (v : ℂ)) *
          (((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) *
            ((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ))) = 0 := by
        rw [hv_cast] at hR
        have := congr_arg (· * (((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) *
            ((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ)))) hR
        simp only [zero_mul] at this
        rw [sub_mul, sub_mul, sub_mul, inv_mul_cancel₀ hprod_ne] at this
        linear_combination this
      have hmul := congr_arg (· * ((1 + u) * (1 + (v : ℂ)))) hcleared
      simp only [zero_mul] at hmul
      have hrew : ((1 : ℂ) - (1 + (P.s2 : ℂ) * u + (P.s3 : ℂ) * (v : ℂ)) *
          (((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) *
            ((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ)))) * ((1 + u) * (1 + (v : ℂ))) =
          (1 + u) * (1 + (v : ℂ)) - (1 + (P.s2 : ℂ) * u + (P.s3 : ℂ) * (v : ℂ)) *
            ((1 + (1 - (P.lam2 : ℂ)) * u) * (D3 : ℂ)) := by
        calc _ = (1 + u) * (1 + (v : ℂ)) - (1 + (P.s2 : ℂ) * u + (P.s3 : ℂ) * (v : ℂ)) *
            ((((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) * (1 + u)) *
              (((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ)) * (1 + (v : ℂ)))) := by ring
          _ = _ := by rw [hphi2_u, hD3_eq]
      rw [hrew] at hmul
      dsimp only [au, bu, cu, D3] at hmul ⊢
      push_cast at hmul ⊢
      linear_combination -hmul
    have hmaster := re_coeff_master P v hu_im hquad
    nlinarith
  | geometric =>
    set au := P.s2 * (1 + v)
    set bu := (P.s2 - P.lam2) + ((P.s2 - P.lam2) + (P.s3 - P.lam3) - P.lam2 * P.lam3) * v + P.s3 * v ^ 2
    set cu := v * ((P.s3 - P.lam3) + P.s3 * v)
    have hau_pos : 0 < au := mul_pos P.s2_pos (by linarith)
    have hnum_pos := geometric_re_coeff_num_pos hB1 hv_gt
    have hquad : (au : ℂ) * u ^ 2 + (bu : ℂ) * u + (cu : ℂ) = 0 := by
      unfold kernelR arrivalPGF at hR
      rw [mul_inv, inv_inv, inv_inv, hv_cast] at hR
      have hx_eq : x = (1 + u)⁻¹ := by dsimp only [u]; rw [add_sub_cancel, inv_inv]
      have hy_eq : (y : ℂ) = (1 + (v : ℂ))⁻¹ := by rw [← hv_cast, add_sub_cancel, inv_inv]
      have h1pu_ne : (1 : ℂ) + u ≠ 0 := by dsimp only [u]; simpa using inv_ne_zero hx_ne
      have h1pv_ne : (1 : ℂ) + (v : ℂ) ≠ 0 := by
        have : 0 < 1 + v := by linarith
        exact_mod_cast this.ne'
      have h1 : (1 + (P.lam2 : ℂ) * (1 - x)) * (1 + u) = 1 + (1 + (P.lam2 : ℂ)) * u := by
        rw [hx_eq]; field_simp [h1pu_ne]; ring
      have h2 : (1 + (P.lam3 : ℂ) * (1 - (y : ℂ))) * (1 + (v : ℂ)) =
          1 + (1 + (P.lam3 : ℂ)) * (v : ℂ) := by
        rw [hy_eq]; field_simp [h1pv_ne]; ring
      have hmul := congr_arg (· * ((1 + u) * (1 + (v : ℂ)))) hR
      simp only [zero_mul] at hmul
      have hrew : ((1 + (P.lam2 : ℂ) * (1 - x)) * (1 + (P.lam3 : ℂ) * (1 - (y : ℂ))) - 1 -
          (P.s2 : ℂ) * u - (P.s3 : ℂ) * (v : ℂ)) * ((1 + u) * (1 + (v : ℂ))) =
          (1 + (1 + (P.lam2 : ℂ)) * u) * (1 + (1 + (P.lam3 : ℂ)) * (v : ℂ)) -
          (1 + (P.s2 : ℂ) * u + (P.s3 : ℂ) * (v : ℂ)) * ((1 + u) * (1 + (v : ℂ))) := by
        calc _ = (((1 + (P.lam2 : ℂ) * (1 - x)) * (1 + u)) *
            ((1 + (P.lam3 : ℂ) * (1 - (y : ℂ))) * (1 + (v : ℂ)))) -
            (1 + (P.s2 : ℂ) * u + (P.s3 : ℂ) * (v : ℂ)) * ((1 + u) * (1 + (v : ℂ))) := by ring
          _ = _ := by rw [h1, h2]
      rw [hrew] at hmul
      dsimp only [au, bu, cu]
      push_cast
      linear_combination -hmul
    have hmaster := re_coeff_master P v hu_im hquad
    nlinarith

/-- Full Lemma 3 (`lem:index-zero`): global positivity `Re(coeff(x)) > 0` on `Γ₂`
implies existence of the zero-free holomorphic canonical weight `W` on `Ω₂`
with `W(1) = 1`, `W > 0` on `[x₁, x₂]`, and `arg W = arg coeff` on `Γ₂`. -/
theorem lemma3_coeff_real_positive_at_endpoints {x y : ℝ}
    (hx : x < 0 ∨ 1 < x) (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < (P.bcCoeff (x : ℂ) (y : ℂ)).re ∧
      (P.bcCoeff (x : ℂ) (y : ℂ)).im = 0 := by
  have hu : x⁻¹ - 1 < 0 := by
    rcases hx with hx | hx
    · linarith [inv_lt_zero.mpr hx]
    · linarith [(inv_lt_one₀ (show 0 < x by linarith)).mpr hx]
  have hv : 0 < y⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hy.1).mpr hy.2)
  have hn : 0 < P.s3 * (y⁻¹ - 1) - P.c * (x⁻¹ - 1) :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg P.c_pos hu).trans (mul_pos P.s3_pos hv))
  have hd : 0 < P.c * (y⁻¹ - 1) - P.s2 * (x⁻¹ - 1) :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg P.s2_pos hu).trans (mul_pos P.c_pos hv))
  have hcast :
      P.bcCoeff (x : ℂ) (y : ℂ) =
        (((P.s3 * (y⁻¹ - 1) - P.c * (x⁻¹ - 1)) /
          (P.c * (y⁻¹ - 1) - P.s2 * (x⁻¹ - 1)) : ℝ) : ℂ) := by
    unfold bcCoeff
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_pos hn hd, rfl⟩

private lemma kernelR_conj_real_right (law : ArrivalLaw) (x : ℂ) (y : ℝ) :
    kernelR P law (starRingEnd ℂ x) (y : ℂ) = starRingEnd ℂ (kernelR P law x (y : ℂ)) := by
  cases law <;> simp [kernelR, arrivalPGF, map_inv₀, map_sub, map_mul]

private lemma bcCoeff_conj_real_right (x : ℂ) (y : ℝ) :
    P.bcCoeff (starRingEnd ℂ x) (y : ℂ) = starRingEnd ℂ (P.bcCoeff x (y : ℂ)) := by
  simp [bcCoeff, map_inv₀, map_div₀, map_sub, map_mul]

/-- The positivity calculation also applies on the reflected arc and at
both real endpoints of the kernel curve. -/
theorem lemma3_re_coeff_pos_of_boundary_point (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} {y : ℝ} (hy0 : 0 < y) (hyMax : y < P.yMax law)
    (hR : kernelR P law x (y : ℂ) = 0)
    (hx : x.im = 0 → x.re < 0 ∨ 1 < x.re) :
    0 < (P.bcCoeff x (y : ℂ)).re := by
  rcases lt_trichotomy x.im 0 with him | him | him
  · have hconj : (starRingEnd ℂ x).im > 0 := by
      rw [Complex.conj_im]
      exact neg_pos.mpr him
    have hker : kernelR P law (starRingEnd ℂ x) (y : ℂ) = 0 := by
      rw [kernelR_conj_real_right, hR, map_zero]
    have h := lemma3_re_coeff_pos hB1 law hconj hy0 hyMax hker
    rwa [bcCoeff_conj_real_right, Complex.conj_re] at h
  · have hreal : (x.re : ℂ) = x := Complex.ext (by simp) (by simpa using him.symm)
    rw [← hreal]
    exact (lemma3_coeff_real_positive_at_endpoints (hx him)
      ⟨hy0, hyMax.trans_le (yMax_le_one law)⟩).1
  · exact lemma3_re_coeff_pos hB1 law him hy0 hyMax hR

/-- The kernel parameter and smooth symmetric coefficient on the complete
boundary, including the two real endpoints. -/
structure SmoothKernelBoundary (P : Params3) (law : ArrivalLaw)
    (D : SymmetricJordanDomain) (yOfX : ℂ → ℝ) : Prop where
  parameter : ∀ x ∈ frontier D.Ω,
    0 < yOfX x ∧ yOfX x < P.yMax law ∧ kernelR P law x (yOfX x : ℂ) = 0
  real_order : ∀ x ∈ frontier D.Ω, x.im = 0 → x.re < 0 ∨ 1 < x.re
  smooth : ContDiffOn ℝ ⊤ (fun x => P.bcCoeff x (yOfX x : ℂ)) (frontier D.Ω)
  conjugate : ∀ x ∈ frontier D.Ω,
    P.bcCoeff (starRingEnd ℂ x) (yOfX (starRingEnd ℂ x) : ℂ) =
      starRingEnd ℂ (P.bcCoeff x (yOfX x : ℂ))

theorem lemma3_canonical_weight (hB1 : P.Branch1) (law : ArrivalLaw)
    (D : SymmetricJordanDomain) (KW : KelloggWarschawskiInput D)
    (yOfX : ℂ → ℝ) (hBoundary : SmoothKernelBoundary P law D yOfX) :
    ∃ W : ℂ → ℂ,
      DifferentiableOn ℂ W D.Ω ∧
      ContDiffOn ℝ ⊤ W (closure D.Ω) ∧
      ContinuousOn W (closure D.Ω) ∧
      (∀ z ∈ closure D.Ω, W z ≠ 0) ∧
      (∀ t ∈ Set.Icc D.x1 D.x2, (W (t : ℂ)).im = 0 ∧ 0 < (W (t : ℂ)).re) ∧
      W 1 = 1 ∧
      (∀ x ∈ D.Γ, ∀ z : ℂ,
        (W x * z).im = (‖W x‖ / ‖P.bcCoeff x (yOfX x : ℂ)‖) * (P.bcCoeff x (yOfX x : ℂ) * z).im) := by
  refine KW.canonical_weight (fun x => P.bcCoeff x (yOfX x : ℂ))
    hBoundary.smooth hBoundary.conjugate ?_
  intro x hx
  rcases hBoundary.parameter x hx with ⟨hy0, hylt, hR⟩
  exact lemma3_re_coeff_pos_of_boundary_point hB1 law hy0 hylt hR (hBoundary.real_order x hx)

end Params3

open Lean Elab Command in
run_cmd do
  for n in [``Params3.lemma3_re_coeff_pos, ``Params3.lemma3_coeff_real_positive_at_endpoints,
      ``Params3.lemma3_re_coeff_pos_of_boundary_point, ``Params3.lemma3_canonical_weight] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
