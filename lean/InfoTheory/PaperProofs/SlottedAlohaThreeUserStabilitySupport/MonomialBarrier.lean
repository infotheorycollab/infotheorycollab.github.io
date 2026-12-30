import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PoleFree
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PropN3Equiv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Lean.Util.CollectAxioms

/-!
# Theorem 2: Universal Independent-Queue Super-Barrier Identity

Complete formalization of Theorem 2 (`thm:monomial-barrier`) of
`paper/slotted-aloha-three-user-stability/main.tex`:
- Part 1: Pole-margin inequality `0 < g_ind < x_eq⁻¹ < x₂⁻¹`, holomorphicity of
  `Ĥ₂^ind` on `{|z| < g_ind⁻¹} ⊃ overline(Ω₂)`, `Ĥ₂^ind(0) = 0`, and
  `Ĥ₂^ind(1) = q₂ / (p₂ - q₂) = r₂^ind / (1 - r₂^ind)`.
- Part 2: Exact universal monomial super-barrier identity (eq. (18)) for BOTH
  Bernoulli and Geometric arrivals, and strict positivity on `Γ₂`.
- Part 3: Pure-Dirichlet antidiagonal specialization (`p₂ + p₃ = 1`):
  `coeff(x) = (1 - p₂) / p₂`, `π₀₀ = (p₂ - q₂)(p₃ - q₃) / (p₂ p₃)`, and
  eq. (19) for Bernoulli arrivals.
-/

noncomputable section

open Real Complex Set

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

namespace Params3

variable {P : Params3}

/-! ### Part 1: Pole-Margin Inequality and Properties of `Ĥ₂^ind` -/

private lemma differentiableOn_mobius (a b g : ℂ) {s : Set ℂ}
    (hden : ∀ z ∈ s, b * (1 - g * z) ≠ 0) :
    DifferentiableOn ℂ (fun z : ℂ => (a * z) / (b * (1 - g * z))) s := fun z hz =>
  (((differentiableAt_const a).mul differentiableAt_id).div
    ((differentiableAt_const b).mul
      ((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const g).mul differentiableAt_id)))
    (hden z hz)).differentiableWithinAt

private lemma mobius_combine {A B C d1 d2 : ℂ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    (1 : ℂ) + A / d1 * (B / d2) - C / d1 = (d1 * d2 + A * B - C * d2) / (d1 * d2) := by
  field_simp [hd1, hd2]

theorem thm2_part1_pole_margin (hB1 : P.Branch1) (law : ArrivalLaw)
    {x2 : ℝ} (hx2_gt1 : 1 < x2) (hx2_lt : x2 < P.xEq law)
    (S : StationaryQuadrants P) :
    0 < P.gInd law ∧
    P.gInd law < (P.xEq law)⁻¹ ∧
    (P.xEq law)⁻¹ < x2⁻¹ ∧
    P.H2Ind law 0 = 0 ∧
    P.H2Ind law 1 = ((P.q2Ind / (P.p2 - P.q2Ind) : ℝ) : ℂ) ∧
    (∀ z : ℂ, ‖z‖ ≤ x2 → (1 : ℂ) - (P.gInd law : ℂ) * z ≠ 0) ∧
    DifferentiableOn ℂ (P.H2Ind law) {z : ℂ | ‖z‖ < (P.gInd law)⁻¹} ∧
    ContinuousOn (P.H2Ind law) {z : ℂ | ‖z‖ ≤ x2} := by
  rcases prop1_part2 hB1 S with
    ⟨_, _, _, _, _, _, _, _, hq2_pos, hq2_lt, hq3_pos, hq3_lt, ha2_eq, ha3_eq, _⟩
  have hlam2_eq : P.lam2 = P.q1 * P.q2Ind * (1 - P.q3Ind) := by
    rw [P.lam2_eq, ha2_eq]; ring
  have h1ml2 : 0 < 1 - P.lam2 := by linarith [P.lam2_lt_one hB1]
  have h1mp3 : 0 < 1 - P.p3 := by linarith [P.hp3_lt]
  have hx2_pos : 0 < x2 := by linarith
  have hxeq_inv_lt : (P.xEq law)⁻¹ < x2⁻¹ := inv_strictAnti₀ hx2_pos hx2_lt
  have hg_pos : 0 < P.gInd law := by
    cases law with
    | bernoulli =>
      unfold gInd
      have hnum : P.q2Ind - P.p2 * P.lam2 = P.q2Ind * (1 - P.q1 * P.p2 * (1 - P.q3Ind)) := by
        rw [hlam2_eq]; ring
      rw [hnum]
      have h1 : P.q1 * P.p2 * (1 - P.q3Ind) < 1 := by
        have : P.q1 * P.p2 < 1 := by nlinarith [P.q1_le_one, P.hp2_lt, P.q1_pos, P.hp2_pos]
        have : 1 - P.q3Ind < 1 := by linarith
        nlinarith [P.q1_pos, P.hp2_pos]
      exact div_pos (mul_pos hq2_pos (by linarith)) (mul_pos P.hp2_pos h1ml2)
    | geometric =>
      unfold gInd; exact div_pos hq2_pos P.hp2_pos
  have hg_lt : P.gInd law < (P.xEq law)⁻¹ := by
    cases law with
    | bernoulli =>
      unfold gInd xEq
      have hdiff : (P.s2 * (1 - P.lam2) / (P.lam2 * (1 - P.s2)))⁻¹ -
          (P.q2Ind - P.p2 * P.lam2) / (P.p2 * (1 - P.lam2)) =
          P.q2Ind * (P.p3 - P.q3Ind) / (P.p2 * (1 - P.p3) * (1 - P.lam2)) := by
        have hs2 : P.s2 = P.q1 * P.p2 * (1 - P.p3) := rfl
        have hs2_ne : P.s2 ≠ 0 := P.s2_pos.ne'
        rw [inv_div]
        field_simp [hs2_ne, P.hp2_pos.ne', h1ml2.ne', h1mp3.ne']
        rw [hs2, hlam2_eq]; ring
      have hpos : 0 < P.q2Ind * (P.p3 - P.q3Ind) / (P.p2 * (1 - P.p3) * (1 - P.lam2)) :=
        div_pos (mul_pos hq2_pos (by linarith)) (mul_pos (mul_pos P.hp2_pos h1mp3) h1ml2)
      linarith
    | geometric =>
      unfold gInd xEq
      have hdiff : (P.s2 / P.lam2)⁻¹ - P.q2Ind / P.p2 =
          P.q2Ind * (P.p3 - P.q3Ind) / (P.p2 * (1 - P.p3)) := by
        have hs2 : P.s2 = P.q1 * P.p2 * (1 - P.p3) := rfl
        rw [inv_div]
        field_simp [P.s2_pos.ne', P.hp2_pos.ne', h1mp3.ne']
        rw [hs2, hlam2_eq]; ring
      have hpos : 0 < P.q2Ind * (P.p3 - P.q3Ind) / (P.p2 * (1 - P.p3)) :=
        div_pos (mul_pos hq2_pos (by linarith)) (mul_pos P.hp2_pos h1mp3)
      linarith
  have hH0 : P.H2Ind law 0 = 0 := by cases law <;> simp [H2Ind]
  have hH1 : P.H2Ind law 1 = ((P.q2Ind / (P.p2 - P.q2Ind) : ℝ) : ℂ) := by
    have hden_ne : (P.p2 - P.q2Ind : ℝ) ≠ 0 := by linarith
    cases law with
    | bernoulli =>
      unfold H2Ind gInd
      have hsub : 1 - (P.q2Ind - P.p2 * P.lam2) / (P.p2 * (1 - P.lam2)) * 1 =
          (P.p2 - P.q2Ind) / (P.p2 * (1 - P.lam2)) := by
        field_simp [P.hp2_pos.ne', h1ml2.ne']; ring
      have hreal : P.q2Ind * 1 /
          (P.p2 * (1 - P.lam2) * (1 - (P.q2Ind - P.p2 * P.lam2) / (P.p2 * (1 - P.lam2)) * 1)) =
          P.q2Ind / (P.p2 - P.q2Ind) := by
        rw [hsub]; field_simp [P.hp2_pos.ne', h1ml2.ne', hden_ne]
      have hcast := congr_arg (fun r : ℝ => (r : ℂ)) hreal
      simpa using hcast
    | geometric =>
      unfold H2Ind gInd
      have hsub : 1 - P.q2Ind / P.p2 * 1 = (P.p2 - P.q2Ind) / P.p2 := by
        field_simp [P.hp2_pos.ne']
      have hreal : P.q2Ind * 1 / (P.p2 * (1 - P.q2Ind / P.p2 * 1)) =
          P.q2Ind / (P.p2 - P.q2Ind) := by
        rw [hsub]; field_simp [P.hp2_pos.ne', hden_ne]
      have hcast := congr_arg (fun r : ℝ => (r : ℂ)) hreal
      simpa using hcast
  have hne_on_ball : ∀ z : ℂ, ‖z‖ < (P.gInd law)⁻¹ → (1 : ℂ) - (P.gInd law : ℂ) * z ≠ 0 := by
    intro z hz h0
    have h1 : (P.gInd law : ℂ) * z = 1 := by linear_combination -h0
    have hnorm := congr_arg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg_pos, norm_one] at hnorm
    have hlt : P.gInd law * ‖z‖ < 1 := by
      calc P.gInd law * ‖z‖ < P.gInd law * (P.gInd law)⁻¹ := mul_lt_mul_of_pos_left hz hg_pos
        _ = 1 := mul_inv_cancel₀ hg_pos.ne'
    linarith
  have hx2_lt_ginv : x2 < (P.gInd law)⁻¹ := by
    have h1 : P.gInd law < x2⁻¹ := lt_trans hg_lt hxeq_inv_lt
    exact (lt_inv_comm₀ hg_pos hx2_pos).mp h1
  have hne_closed : ∀ z : ℂ, ‖z‖ ≤ x2 → (1 : ℂ) - (P.gInd law : ℂ) * z ≠ 0 :=
    fun z hz => hne_on_ball z (lt_of_le_of_lt hz hx2_lt_ginv)
  have hdiff : DifferentiableOn ℂ (P.H2Ind law) {z : ℂ | ‖z‖ < (P.gInd law)⁻¹} := by
    cases law with
    | bernoulli =>
      exact differentiableOn_mobius (P.q2Ind : ℂ) ((P.p2 : ℂ) * (1 - (P.lam2 : ℂ)))
        (P.gInd .bernoulli : ℂ) fun z hz =>
        mul_ne_zero
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr P.hp2_pos.ne')
            (by exact_mod_cast h1ml2.ne'))
          (hne_on_ball z hz)
    | geometric =>
      exact differentiableOn_mobius (P.q2Ind : ℂ) (P.p2 : ℂ)
        (P.gInd .geometric : ℂ) fun z hz =>
        mul_ne_zero (Complex.ofReal_ne_zero.mpr P.hp2_pos.ne') (hne_on_ball z hz)
  have hcont : ContinuousOn (P.H2Ind law) {z : ℂ | ‖z‖ ≤ x2} :=
    hdiff.continuousOn.mono fun z hz => lt_of_le_of_lt hz hx2_lt_ginv
  exact ⟨hg_pos, hg_lt, hxeq_inv_lt, hH0, hH1, hne_closed, hdiff, hcont⟩

/-- The independent boundary function preserves reality on real arguments. -/
theorem thm2_H2Ind_im_ofReal (law : ArrivalLaw) (x : ℝ) :
    (P.H2Ind law (x : ℂ)).im = 0 := by
  cases law with
  | bernoulli =>
    change (((P.q2Ind : ℂ) * (x : ℂ)) /
      ((P.p2 : ℂ) * (1 - (P.lam2 : ℂ)) *
        (1 - (P.gInd .bernoulli : ℂ) * (x : ℂ)))).im = 0
    norm_cast
  | geometric =>
    change (((P.q2Ind : ℂ) * (x : ℂ)) /
      ((P.p2 : ℂ) * (1 - (P.gInd .geometric : ℂ) * (x : ℂ)))).im = 0
    norm_cast

private theorem real_affine_inverse_shift_ne {a b : ℝ} (hb : 0 < b)
    {x : ℂ} (hxim : 0 < x.im) :
    (a : ℂ) + (b : ℂ) * (x⁻¹ - 1) ≠ 0 := by
  have hx : x ≠ 0 := fun he => by simp [he] at hxim
  have him : (x⁻¹ - 1).im = -x.im / Complex.normSq x := by
    simp [Complex.inv_im]
  have hu : (x⁻¹ - 1).im < 0 := by
    rw [him]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hxim) (Complex.normSq_pos.mpr hx)
  intro hz
  have himz := congrArg Complex.im hz
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, add_zero, zero_add, Complex.zero_im] at himz
  exact (mul_neg_of_pos_of_neg hb hu).ne himz

/-- Both monomial denominators are nonzero throughout the open upper arc. -/
theorem thm2_part2_denominators_ne (hB1 : P.Branch1) {x : ℂ} {y : ℝ} (hxim : 0 < x.im) :
    let u := x⁻¹ - 1
    let v := ((y⁻¹ - 1 : ℝ) : ℂ)
    ((P.c : ℂ) * v - (P.s2 : ℂ) * u) *
      (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * u) ≠ 0 ∧
    ((P.c : ℂ) * v - (P.s2 : ℂ) * u) *
      (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * u) ≠ 0 := by
  have hfirst := (P.cv_sub_s2u_im_pos x (y := y) hxim).2.2
  exact ⟨mul_ne_zero hfirst
    (real_affine_inverse_shift_ne (mul_pos P.hp2_pos (sub_pos.mpr (P.lam2_lt_one hB1))) hxim),
    mul_ne_zero hfirst (real_affine_inverse_shift_ne P.hp2_pos hxim)⟩

/-! ### Part 2: Universal Monomial Super-Barrier Identity (eq. (18)) -/

/-- Complex helper: `Im((L1 u + L0) / (D1 u + D0)) = (L0 D1 - L1 D0) * Im(x) / (|x|² |D1 u + D0|²)`
for real `L1, L0, D1, D0` and `u = x⁻¹ - 1`. -/
lemma im_mobius_u (L1 L0 D1 D0 : ℝ) {x : ℂ} (hx : x ≠ 0)
    (hden : (D1 : ℂ) * (x⁻¹ - 1) + (D0 : ℂ) ≠ 0) :
    (((L1 : ℂ) * (x⁻¹ - 1) + (L0 : ℂ)) / ((D1 : ℂ) * (x⁻¹ - 1) + (D0 : ℂ))).im =
    (L0 * D1 - L1 * D0) * x.im /
      (Complex.normSq x * Complex.normSq ((D1 : ℂ) * (x⁻¹ - 1) + (D0 : ℂ))) := by
  set u := x⁻¹ - 1
  have hu_im : u.im = -x.im / Complex.normSq x := by simp [u, Complex.inv_im]
  have h1 : (((L1 : ℂ) * u + (L0 : ℂ)) / ((D1 : ℂ) * u + (D0 : ℂ))).im =
      (L1 * D0 - L0 * D1) * u.im / Complex.normSq ((D1 : ℂ) * u + (D0 : ℂ)) := by
    rw [Complex.div_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero]
    ring
  rw [h1, hu_im]
  have hnsx : Complex.normSq x ≠ 0 := (Complex.normSq_pos.mpr hx).ne'
  have hnsd : Complex.normSq ((D1 : ℂ) * u + (D0 : ℂ)) ≠ 0 := (Complex.normSq_pos.mpr hden).ne'
  field_simp [hnsx, hnsd]
  ring

/-- Universal independent-queue super-barrier monomial identity (eq. (18), Bernoulli). -/
theorem thm2_part2_bernoulli (hB1 : P.Branch1) (S : StationaryQuadrants P)
    {x : ℂ} {y : ℝ} (hxim : 0 < x.im) (hy0 : 0 < y) (hy1 : y < 1)
    (hR : kernelR P .bernoulli x (y : ℂ) = 0)
    (H2hat : ℂ)
    (hbc : (P.bcCoeff x (y : ℂ) * H2hat).im = (P.bcRhs x (y : ℂ)).im)
    (hdenB_ne : ((P.c : ℂ) * ((y⁻¹ - 1 : ℝ) : ℂ) - (P.s2 : ℂ) * (x⁻¹ - 1)) *
        (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * (x⁻¹ - 1)) ≠ 0) :
    let u := x⁻¹ - 1
    let v := y⁻¹ - 1
    let DenB := ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u) *
      (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * u)
    (P.bcCoeff x (y : ℂ) * (P.H2Ind .bernoulli x - H2hat)).im =
      (P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) *
        (2 - P.q1 * (1 - P.q2Ind * P.q3Ind))) /
      (Complex.normSq x * (1 + (1 - P.lam3) * v) * Complex.normSq DenB) *
      v ^ 2 * x.im ∧
    0 < (P.bcCoeff x (y : ℂ) * (P.H2Ind .bernoulli x - H2hat)).im := by
  rcases prop1_part2 hB1 S with
    ⟨_, _, _, _, _, _, _, _, hq2_pos, hq2_lt, hq3_pos, hq3_lt, ha2_eq, ha3_eq, _⟩
  have hlam2_eq : P.lam2 = P.q1 * P.q2Ind * (1 - P.q3Ind) := by rw [P.lam2_eq, ha2_eq]; ring
  have hlam3_eq : P.lam3 = P.q1 * P.q3Ind * (1 - P.q2Ind) := by rw [P.lam3_eq, ha3_eq]; ring
  have hx_ne : x ≠ 0 := fun h => by rw [h] at hxim; simp at hxim
  set u := x⁻¹ - 1
  set v := y⁻¹ - 1
  have hv_pos : 0 < v := by dsimp only [v]; linarith [(one_lt_inv₀ hy0).mpr hy1]
  have h1ml2 : 0 < 1 - P.lam2 := by linarith [P.lam2_lt_one hB1]
  have h1ml3 : 0 < 1 - P.lam3 := by linarith [P.lam3_lt_one hB1]
  set D3 := 1 + (1 - P.lam3) * v
  have hD3_pos : 0 < D3 := by dsimp only [D3]; positivity
  set DenB := ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u) *
    (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * u)
  have hcv_ne := (P.cv_sub_s2u_im_pos x (y := y) hxim).2.2
  have h1ml2c : (1 : ℂ) - (P.lam2 : ℂ) ≠ 0 := by exact_mod_cast h1ml2.ne'
  have hp2c : (P.p2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hp2_pos.ne'
  have hfac2_ne : (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * u) ≠ 0 :=
    fun h => hdenB_ne (mul_eq_zero_of_right _ h)
  -- Step 1: Express `H2Ind .bernoulli x` in terms of `u`:
  -- `H2Ind .bernoulli x = q₂ / ((p₂ - q₂) + p₂ (1 - λ₂) u)`.
  have hH2_u : P.H2Ind .bernoulli x =
      (P.q2Ind : ℂ) / (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * u) := by
    unfold H2Ind gInd
    have hden_eq : (P.p2 : ℂ) * (1 - (P.lam2 : ℂ)) *
        (1 - (((P.q2Ind - P.p2 * P.lam2) / (P.p2 * (1 - P.lam2)) : ℝ) : ℂ) * x) =
        x * (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * u) := by
      dsimp only [u]
      push_cast
      field_simp [hx_ne, hp2c, h1ml2c]
      ring
    rw [hden_eq, mul_comm (P.q2Ind : ℂ) x, mul_div_mul_left _ _ hx_ne]
  -- Step 2: `Im(coeff * (H2Ind - H2hat)) = Im(1 + coeff * H2Ind - rhs) = Im(L(u) / DenB)`.
  have hv_cast : ((y : ℂ)⁻¹ - 1) = (v : ℂ) := by dsimp only [v]; push_cast; rfl
  have hL_eq : (1 : ℂ) + P.bcCoeff x (y : ℂ) * P.H2Ind .bernoulli x - P.bcRhs x (y : ℂ) =
      (((P.q1 * P.p2 * P.p3 * ((1 - P.lam2) * v - P.q2Ind) : ℝ) : ℂ) * u +
       ((P.q1 * P.p2 * P.p3 * (1 - P.q2Ind) * v : ℝ) : ℂ)) / DenB := by
    rw [hH2_u]
    unfold bcCoeff bcRhs
    dsimp only
    rw [hv_cast]
    dsimp only [DenB]
    have hcv_ne' : (P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u ≠ 0 := hcv_ne
    rw [mobius_combine hcv_ne' hfac2_ne]
    congr 1
    unfold c s2 s3
    push_cast
    ring
  -- Step 3: Reduce `DenB` linearly using `s₂(1 - λ₂) D₃ u² + b_u u + c_u = 0` from `R(x, y) = 0`.
  have hquad : ((P.s2 * (1 - P.lam2) * D3 : ℝ) : ℂ) * u ^ 2 +
      (((1 + P.s3 * v) * (1 - P.lam2) * D3 + P.s2 * D3 - (1 + v) : ℝ) : ℂ) * u +
      ((v * ((P.s3 - P.lam3) + P.s3 * (1 - P.lam3) * v) : ℝ) : ℂ) = 0 := by
    unfold kernelR arrivalPGF at hR
    have hphi2_ne : (1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x ≠ 0 := by
      intro h; have him := congr_arg Complex.im h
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
    have hv_cast : ((y : ℂ)⁻¹ - 1) = (v : ℂ) := by dsimp only [v]; push_cast; rfl
    rw [hv_cast] at hR
    have hprod_ne : ((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) *
        ((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ)) ≠ 0 := mul_ne_zero hphi2_ne hphi3_ne
    have hcleared := congr_arg (· * ((((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) *
        ((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ))) * ((1 + u) * (1 + (v : ℂ))))) hR
    simp only [zero_mul] at hcleared
    have hrew : ((1 / (((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) *
        ((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ)))) - 1 - (P.s2 : ℂ) * u - (P.s3 : ℂ) * (v : ℂ)) *
        ((((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) *
          ((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ))) * ((1 + u) * (1 + (v : ℂ)))) =
        (1 + u) * (1 + (v : ℂ)) - (1 + (P.s2 : ℂ) * u + (P.s3 : ℂ) * (v : ℂ)) *
          ((1 + (1 - (P.lam2 : ℂ)) * u) * (D3 : ℂ)) := by
      rw [one_div]
      calc _ = ((1 : ℂ) - (1 + (P.s2 : ℂ) * u + (P.s3 : ℂ) * (v : ℂ)) *
          (((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) *
            ((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ)))) * ((1 + u) * (1 + (v : ℂ))) := by
            rw [sub_mul, sub_mul, sub_mul, ← mul_assoc, inv_mul_cancel₀ hprod_ne]; ring
        _ = (1 + u) * (1 + (v : ℂ)) - (1 + (P.s2 : ℂ) * u + (P.s3 : ℂ) * (v : ℂ)) *
          ((((1 - (P.lam2 : ℂ)) + (P.lam2 : ℂ) * x) * (1 + u)) *
            (((1 - (P.lam3 : ℂ)) + (P.lam3 : ℂ) * (y : ℂ)) * (1 + (v : ℂ)))) := by ring
        _ = _ := by rw [hphi2_u, hD3_eq]
    rw [← one_div] at hcleared
    rw [hrew] at hcleared
    dsimp only [D3] at hcleared ⊢
    push_cast at hcleared ⊢
    linear_combination -hcleared
  set WB := P.p2 * v * (P.q1 * P.p3 * D3 - P.lam3) / D3
  set D1 := (1 - P.lam2) * WB + P.q2Ind * P.s2 - P.p2 * P.lam2 * (1 + v) / D3
  set D0 := WB - P.q2Ind * P.c * v
  have hDenB_lin : DenB = (D1 : ℂ) * u + (D0 : ℂ) := by
    have hD3c : (D3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD3_pos.ne'
    apply mul_left_cancel₀ hD3c
    have hlin : (D3 : ℂ) * DenB - (D3 : ℂ) * ((D1 : ℂ) * u + (D0 : ℂ)) =
        -(P.p2 : ℂ) * (((P.s2 * (1 - P.lam2) * D3 : ℝ) : ℂ) * u ^ 2 +
          (((1 + P.s3 * v) * (1 - P.lam2) * D3 + P.s2 * D3 - (1 + v) : ℝ) : ℂ) * u +
          ((v * ((P.s3 - P.lam3) + P.s3 * (1 - P.lam3) * v) : ℝ) : ℂ)) := by
      dsimp only [DenB, D1, D0, WB]
      push_cast
      field_simp [hD3c]
      unfold c s2 s3 D3
      push_cast
      ring
    rw [hquad, mul_zero] at hlin
    linear_combination hlin
  -- Step 4: Apply `im_mobius_u` and evaluate the exact monomial `L0 D1 - L1 D0`!
  set L1 := P.q1 * P.p2 * P.p3 * ((1 - P.lam2) * v - P.q2Ind)
  set L0 := P.q1 * P.p2 * P.p3 * (1 - P.q2Ind) * v
  have him_step : (P.bcCoeff x (y : ℂ) * (P.H2Ind .bernoulli x - H2hat)).im =
      (((L1 : ℂ) * u + (L0 : ℂ)) / ((D1 : ℂ) * u + (D0 : ℂ))).im := by
    rw [← hDenB_lin, ← hL_eq]
    simp only [mul_sub, Complex.sub_im, Complex.add_im, Complex.one_im, zero_add]
    linarith
  have hDenLin_ne : (D1 : ℂ) * u + (D0 : ℂ) ≠ 0 := by rwa [← hDenB_lin]
  rw [him_step, im_mobius_u L1 L0 D1 D0 hx_ne hDenLin_ne, ← hDenB_lin]
  -- Exact polynomial identity for `L0 * D1 - L1 * D0`!
  have hmonomial : L0 * D1 - L1 * D0 =
      (P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) *
        (2 - P.q1 * (1 - P.q2Ind * P.q3Ind))) * v ^ 2 / D3 := by
    dsimp only [L0, L1, D1, D0, WB]
    field_simp [hD3_pos.ne']
    rw [hlam2_eq, hlam3_eq]
    unfold s2 c D3
    rw [hlam3_eq]
    ring
  have hEq : (L0 * D1 - L1 * D0) * x.im / (Complex.normSq x * Complex.normSq DenB) =
      (P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) *
        (2 - P.q1 * (1 - P.q2Ind * P.q3Ind))) /
      (Complex.normSq x * D3 * Complex.normSq DenB) * v ^ 2 * x.im := by
    rw [hmonomial]
    have h1 : Complex.normSq x ≠ 0 := (Complex.normSq_pos.mpr hx_ne).ne'
    have h2' : Complex.normSq DenB ≠ 0 := (Complex.normSq_pos.mpr hdenB_ne).ne'
    field_simp [h1, hD3_pos.ne', h2']
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have h1mq2 : 0 < 1 - P.q2Ind := by linarith [P.hp2_lt]
  have h2m : 0 < 2 - P.q1 * (1 - P.q2Ind * P.q3Ind) := by
    have hprod : 0 < P.q2Ind * P.q3Ind := mul_pos hq2_pos hq3_pos
    have h1m : 1 - P.q2Ind * P.q3Ind < 1 := by linarith
    have hq1_le : P.q1 * (1 - P.q2Ind * P.q3Ind) < P.q1 * 1 := mul_lt_mul_of_pos_left h1m P.q1_pos
    linarith [P.q1_le_one]
  have hnum_pos : 0 < P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) *
      (2 - P.q1 * (1 - P.q2Ind * P.q3Ind)) := by
    have := P.q1_pos; have := P.hp2_pos; have := P.hp3_pos
    positivity
  have hden_pos : 0 < Complex.normSq x * D3 * Complex.normSq DenB :=
    mul_pos (mul_pos (Complex.normSq_pos.mpr hx_ne) hD3_pos) (Complex.normSq_pos.mpr hdenB_ne)
  exact mul_pos (mul_pos (div_pos hnum_pos hden_pos) (sq_pos_of_pos hv_pos)) hxim

/-- Universal independent-queue super-barrier monomial identity (eq. (18), Geometric). -/
theorem thm2_part2_geometric (hB1 : P.Branch1) (S : StationaryQuadrants P)
    {x : ℂ} {y : ℝ} (hxim : 0 < x.im) (hy0 : 0 < y) (hy1 : y < 1)
    (hR : kernelR P .geometric x (y : ℂ) = 0)
    (H2hat : ℂ)
    (hbc : (P.bcCoeff x (y : ℂ) * H2hat).im = (P.bcRhs x (y : ℂ)).im)
    (hdenG_ne : ((P.c : ℂ) * ((y⁻¹ - 1 : ℝ) : ℂ) - (P.s2 : ℂ) * (x⁻¹ - 1)) *
        (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * (x⁻¹ - 1)) ≠ 0) :
    let u := x⁻¹ - 1
    let v := y⁻¹ - 1
    let DenG := ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u) *
      (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * u)
    (P.bcCoeff x (y : ℂ) * (P.H2Ind .geometric x - H2hat)).im =
      (P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) *
        (2 - P.q1 * (1 - P.q2Ind) * (1 - P.q3Ind))) /
      (Complex.normSq x * (1 + v) * Complex.normSq DenG) *
      v ^ 2 * x.im ∧
    0 < (P.bcCoeff x (y : ℂ) * (P.H2Ind .geometric x - H2hat)).im := by
  rcases prop1_part2 hB1 S with
    ⟨_, _, _, _, _, _, _, _, hq2_pos, hq2_lt, hq3_pos, hq3_lt, ha2_eq, ha3_eq, _⟩
  have hlam2_eq : P.lam2 = P.q1 * P.q2Ind * (1 - P.q3Ind) := by rw [P.lam2_eq, ha2_eq]; ring
  have hlam3_eq : P.lam3 = P.q1 * P.q3Ind * (1 - P.q2Ind) := by rw [P.lam3_eq, ha3_eq]; ring
  have hx_ne : x ≠ 0 := fun h => by rw [h] at hxim; simp at hxim
  set u := x⁻¹ - 1
  set v := y⁻¹ - 1
  have hv_pos : 0 < v := by dsimp only [v]; linarith [(one_lt_inv₀ hy0).mpr hy1]
  have h1pv_pos : 0 < 1 + v := by linarith
  set DenG := ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u) *
    (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * u)
  have hcv_ne := (P.cv_sub_s2u_im_pos x (y := y) hxim).2.2
  have hp2c : (P.p2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hp2_pos.ne'
  have hfac2_ne : (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * u) ≠ 0 :=
    fun h => hdenG_ne (mul_eq_zero_of_right _ h)
  have hH2_u : P.H2Ind .geometric x =
      (P.q2Ind : ℂ) / (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * u) := by
    unfold H2Ind gInd
    have hden_eq : (P.p2 : ℂ) * (1 - ((P.q2Ind / P.p2 : ℝ) : ℂ) * x) =
        x * (((P.p2 - P.q2Ind : ℝ) : ℂ) + (P.p2 : ℂ) * u) := by
      dsimp only [u]; push_cast
      field_simp [hx_ne, hp2c]; ring
    rw [hden_eq, mul_comm (P.q2Ind : ℂ) x, mul_div_mul_left _ _ hx_ne]
  have hv_cast : ((y : ℂ)⁻¹ - 1) = (v : ℂ) := by dsimp only [v]; push_cast; rfl
  have hL_eq : (1 : ℂ) + P.bcCoeff x (y : ℂ) * P.H2Ind .geometric x - P.bcRhs x (y : ℂ) =
      (((P.q1 * P.p2 * P.p3 * (v - P.q2Ind) : ℝ) : ℂ) * u +
       ((P.q1 * P.p2 * P.p3 * (1 - P.q2Ind) * v : ℝ) : ℂ)) / DenG := by
    rw [hH2_u]
    unfold bcCoeff bcRhs
    dsimp only
    rw [hv_cast]
    dsimp only [DenG]
    have hcv_ne' : (P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * u ≠ 0 := hcv_ne
    rw [mobius_combine hcv_ne' hfac2_ne]
    congr 1
    unfold c s2 s3; push_cast; ring
  have hquad : ((P.s2 * (1 + v) : ℝ) : ℂ) * u ^ 2 +
      (((P.s2 - P.lam2) + ((P.s2 - P.lam2) + (P.s3 - P.lam3) - P.lam2 * P.lam3) * v + P.s3 * v ^ 2 : ℝ) : ℂ) * u +
      ((v * ((P.s3 - P.lam3) + P.s3 * v) : ℝ) : ℂ) = 0 := by
    unfold kernelR arrivalPGF at hR
    have hv_cast : ((y : ℂ)⁻¹ - 1) = (v : ℂ) := by dsimp only [v]; push_cast; rfl
    rw [mul_inv, inv_inv, inv_inv, hv_cast] at hR
    have hx_eq : x = (1 + u)⁻¹ := by dsimp only [u]; rw [add_sub_cancel, inv_inv]
    have hy_eq : (y : ℂ) = (1 + (v : ℂ))⁻¹ := by rw [← hv_cast, add_sub_cancel, inv_inv]
    have h1pu_ne : (1 : ℂ) + u ≠ 0 := by dsimp only [u]; simpa using inv_ne_zero hx_ne
    have h1pv_ne : (1 : ℂ) + (v : ℂ) ≠ 0 := by exact_mod_cast h1pv_pos.ne'
    have h1 : (1 + (P.lam2 : ℂ) * (1 - x)) * (1 + u) = 1 + (1 + (P.lam2 : ℂ)) * u := by
      rw [hx_eq]; field_simp [h1pu_ne]; ring
    have h2' : (1 + (P.lam3 : ℂ) * (1 - (y : ℂ))) * (1 + (v : ℂ)) =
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
        _ = _ := by rw [h1, h2']
    rw [hrew] at hmul
    push_cast
    linear_combination -hmul
  set Wg := P.p2 * v * (P.q1 * P.p3 * (1 + v) - P.lam3)
  set D1 := (Wg + P.q2Ind * P.s2 * (1 + v) - P.p2 * P.lam2 * (1 + (1 + P.lam3) * v)) / (1 + v)
  set D0 := (Wg - P.q2Ind * P.c * v * (1 + v)) / (1 + v)
  have hDenG_lin : DenG = (D1 : ℂ) * u + (D0 : ℂ) := by
    have h1pvc : (1 : ℂ) + (v : ℂ) ≠ 0 := by exact_mod_cast h1pv_pos.ne'
    apply mul_left_cancel₀ h1pvc
    have hlin : ((1 : ℂ) + (v : ℂ)) * DenG - ((1 : ℂ) + (v : ℂ)) * ((D1 : ℂ) * u + (D0 : ℂ)) =
        -(P.p2 : ℂ) * (((P.s2 * (1 + v) : ℝ) : ℂ) * u ^ 2 +
          (((P.s2 - P.lam2) + ((P.s2 - P.lam2) + (P.s3 - P.lam3) - P.lam2 * P.lam3) * v + P.s3 * v ^ 2 : ℝ) : ℂ) * u +
          ((v * ((P.s3 - P.lam3) + P.s3 * v) : ℝ) : ℂ)) := by
      dsimp only [DenG, D1, D0, Wg]
      push_cast
      field_simp [h1pvc]
      unfold c s2 s3; push_cast; ring
    rw [hquad, mul_zero] at hlin
    linear_combination hlin
  set L1 := P.q1 * P.p2 * P.p3 * (v - P.q2Ind)
  set L0 := P.q1 * P.p2 * P.p3 * (1 - P.q2Ind) * v
  have him_step : (P.bcCoeff x (y : ℂ) * (P.H2Ind .geometric x - H2hat)).im =
      (((L1 : ℂ) * u + (L0 : ℂ)) / ((D1 : ℂ) * u + (D0 : ℂ))).im := by
    rw [← hDenG_lin, ← hL_eq]
    simp only [mul_sub, Complex.sub_im, Complex.add_im, Complex.one_im, zero_add]
    linarith
  have hDenLin_ne : (D1 : ℂ) * u + (D0 : ℂ) ≠ 0 := by rwa [← hDenG_lin]
  rw [him_step, im_mobius_u L1 L0 D1 D0 hx_ne hDenLin_ne, ← hDenG_lin]
  have hmonomial : L0 * D1 - L1 * D0 =
      (P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) *
        (2 - P.q1 * (1 - P.q2Ind) * (1 - P.q3Ind))) * v ^ 2 / (1 + v) := by
    dsimp only [L0, L1, D1, D0, Wg]
    field_simp [h1pv_pos.ne']
    rw [hlam2_eq, hlam3_eq]
    unfold s2 c
    ring
  have hEq : (L0 * D1 - L1 * D0) * x.im / (Complex.normSq x * Complex.normSq DenG) =
      (P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) *
        (2 - P.q1 * (1 - P.q2Ind) * (1 - P.q3Ind))) /
      (Complex.normSq x * (1 + v) * Complex.normSq DenG) * v ^ 2 * x.im := by
    rw [hmonomial]
    have h1 : Complex.normSq x ≠ 0 := (Complex.normSq_pos.mpr hx_ne).ne'
    have h2' : Complex.normSq DenG ≠ 0 := (Complex.normSq_pos.mpr hdenG_ne).ne'
    field_simp [h1, h1pv_pos.ne', h2']
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have h1mq2 : 0 < 1 - P.q2Ind := by linarith [P.hp2_lt]
  have h1mq3 : 0 < 1 - P.q3Ind := by linarith [P.hp3_lt]
  have h2m : 0 < 2 - P.q1 * (1 - P.q2Ind) * (1 - P.q3Ind) := by
    have hprod : (1 - P.q2Ind) * (1 - P.q3Ind) < 1 := by
      calc (1 - P.q2Ind) * (1 - P.q3Ind) < 1 * (1 - P.q3Ind) :=
            mul_lt_mul_of_pos_right (by linarith) h1mq3
        _ < 1 := by linarith
    have hq1_le : P.q1 * ((1 - P.q2Ind) * (1 - P.q3Ind)) < P.q1 * 1 :=
      mul_lt_mul_of_pos_left hprod P.q1_pos
    linarith [P.q1_le_one, show P.q1 * (1 - P.q2Ind) * (1 - P.q3Ind) =
      P.q1 * ((1 - P.q2Ind) * (1 - P.q3Ind)) by ring]
  have hnum_pos : 0 < P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) *
      (2 - P.q1 * (1 - P.q2Ind) * (1 - P.q3Ind)) := by
    have := P.q1_pos; have := P.hp2_pos; have := P.hp3_pos
    positivity
  have hden_pos : 0 < Complex.normSq x * (1 + v) * Complex.normSq DenG :=
    mul_pos (mul_pos (Complex.normSq_pos.mpr hx_ne) h1pv_pos) (Complex.normSq_pos.mpr hdenG_ne)
  exact mul_pos (mul_pos (div_pos hnum_pos hden_pos) (sq_pos_of_pos hv_pos)) hxim

/-! ### Part 3: Pure-Dirichlet Antidiagonal Specialization (`p₂ + p₃ = 1`) -/

theorem thm2_part3_antidiagonal (hB1 : P.Branch1) (S : StationaryQuadrants P)
    (hanti : P.p2 + P.p3 = 1) :
    (∀ (x y : ℂ), (P.c : ℂ) * (y⁻¹ - 1) - (P.s2 : ℂ) * (x⁻¹ - 1) ≠ 0 →
      P.bcCoeff x y = (((1 - P.p2) / P.p2 : ℝ) : ℂ)) ∧
    S.pi00 = (P.p2 - P.q2Ind) * (P.p3 - P.q3Ind) / (P.p2 * P.p3) := by
  have hp3_eq : P.p3 = 1 - P.p2 := by linarith
  rcases prop1_part2 hB1 S with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, ha2_eq, ha3_eq, _⟩
  constructor
  · intro x y hden
    unfold bcCoeff
    dsimp only
    have hnum : (P.s3 : ℂ) * (y⁻¹ - 1) - (P.c : ℂ) * (x⁻¹ - 1) =
        (((1 - P.p2) / P.p2 : ℝ) : ℂ) * ((P.c : ℂ) * (y⁻¹ - 1) - (P.s2 : ℂ) * (x⁻¹ - 1)) := by
      unfold c s2 s3
      rw [hp3_eq]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr P.hp2_pos.ne']
      ring
    rw [hnum, mul_div_cancel_right₀ _ hden]
  · -- `π₀₀ = 1 - a₂/p₂ - a₃/p₃ = (p₂ - q₂)(p₃ - q₃) / (p₂ p₃)`
    have hpi00 : S.pi00 = 1 - P.a2 / P.p2 - P.a3 / P.p3 := by
      have hsum := S.hsum
      have hb2 := S.hbal2
      have hb3 := S.hbal3
      have hp2 := P.hp2_pos.ne'
      have hp3 := P.hp3_pos.ne'
      field_simp [hp2, hp3]
      linear_combination P.p2 * P.p3 * hsum + P.p3 * hb2 + P.p2 * hb3 - P.p2 * P.p3 * S.pi11 * hanti
    rw [hpi00, ha2_eq, ha3_eq]
    field_simp [P.hp2_pos.ne', P.hp3_pos.ne']
    linear_combination P.q2Ind * P.q3Ind * hanti

/-- Pure-Dirichlet Bernoulli identity on the 4D antidiagonal `p₂ + p₃ = 1` (eq. (19)). -/
theorem thm2_part3_antidiagonal_bernoulli (hB1 : P.Branch1) (S : StationaryQuadrants P)
    (hanti : P.p2 + P.p3 = 1)
    {x : ℂ} {y : ℝ} (hxim : 0 < x.im) (hy0 : 0 < y) (hy1 : y < 1)
    (hR : kernelR P .bernoulli x (y : ℂ) = 0)
    (hnormSq : Complex.normSq x = P.coeffC .bernoulli y / P.coeffA .bernoulli y)
    (H2hat : ℂ)
    (hbc : (P.bcCoeff x (y : ℂ) * H2hat).im = (P.bcRhs x (y : ℂ)).im)
    (hdenB_ne : ((P.c : ℂ) * ((y⁻¹ - 1 : ℝ) : ℂ) - (P.s2 : ℂ) * (x⁻¹ - 1)) *
        (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * (x⁻¹ - 1)) ≠ 0) :
    let v := y⁻¹ - 1
    let Dv := (1 + (1 - P.lam3) * v) / v * P.coeffA .bernoulli y *
      Complex.normSq ((((1 - P.p2) * v + P.p2 : ℝ) : ℂ) * x - (P.p2 : ℂ))
    (P.H2Ind .bernoulli x - H2hat).im =
      (P.p2 * P.q1 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) * (2 - P.q1 * (1 - P.q2Ind * P.q3Ind))) /
      ((1 - P.lam2) * Dv * Complex.normSq ((1 : ℂ) - (P.gInd .bernoulli : ℂ) * x)) *
      v * x.im ∧
    0 < (P.H2Ind .bernoulli x - H2hat).im := by
  have hx_ne : x ≠ 0 := fun h => by rw [h] at hxim; simp at hxim
  have hp3_eq : P.p3 = 1 - P.p2 := by linarith
  have h1mp2 : 0 < 1 - P.p2 := by linarith [P.hp2_lt]
  have h1ml2 : 0 < 1 - P.lam2 := by linarith [P.lam2_lt_one hB1]
  have h1ml3 : 0 < 1 - P.lam3 := by linarith [P.lam3_lt_one hB1]
  set v := y⁻¹ - 1
  have hv_pos : 0 < v := by dsimp only [v]; linarith [(one_lt_inv₀ hy0).mpr hy1]
  have hAy_pos : 0 < P.coeffA .bernoulli y := coeffA_pos_of_mem_Ioc .bernoulli hy0 hy1.le
  have hcv_ne := (P.cv_sub_s2u_im_pos x (y := y) hxim).2.2
  have hcoeff := (thm2_part3_antidiagonal hB1 S hanti).1 x (y : ℂ) (by
    have hv_cast : ((y : ℂ)⁻¹ - 1) = (v : ℂ) := by dsimp only [v]; push_cast; rfl
    rw [hv_cast]; exact hcv_ne)
  have hmain := thm2_part2_bernoulli hB1 S hxim hy0 hy1 hR H2hat hbc hdenB_ne
  have him_coeff : (P.bcCoeff x (y : ℂ) * (P.H2Ind .bernoulli x - H2hat)).im =
      ((1 - P.p2) / P.p2) * (P.H2Ind .bernoulli x - H2hat).im := by
    rw [hcoeff, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  -- Express `DenB` via `x⁻¹`:
  have h1ml2c : (1 : ℂ) - (P.lam2 : ℂ) ≠ 0 := by exact_mod_cast h1ml2.ne'
  have hp2c : (P.p2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hp2_pos.ne'
  have hDenB_fac : ((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * (x⁻¹ - 1)) *
      (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * (x⁻¹ - 1)) =
      ((P.q1 * P.p2 ^ 2 * (1 - P.lam2) : ℝ) : ℂ) *
      ((((1 - P.p2) * v + P.p2 : ℝ) : ℂ) * x - (P.p2 : ℂ)) *
      ((1 : ℂ) - (P.gInd .bernoulli : ℂ) * x) / x ^ 2 := by
    unfold c s2 gInd
    rw [hp3_eq]
    push_cast
    field_simp [hx_ne, hp2c, h1ml2c]
    ring
  have hnormDenB : Complex.normSq
      (((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * (x⁻¹ - 1)) *
        (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * (x⁻¹ - 1))) =
      (P.q1 * P.p2 ^ 2 * (1 - P.lam2)) ^ 2 *
      Complex.normSq ((((1 - P.p2) * v + P.p2 : ℝ) : ℂ) * x - (P.p2 : ℂ)) *
      Complex.normSq ((1 : ℂ) - (P.gInd .bernoulli : ℂ) * x) / (Complex.normSq x) ^ 2 := by
    rw [hDenB_fac, map_div₀, map_mul, map_mul, Complex.normSq_ofReal, map_pow]
    ring
  have hns_pos : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx_ne
  have hns_DenB_pos : 0 < Complex.normSq
      (((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * (x⁻¹ - 1)) *
        (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * (x⁻¹ - 1))) :=
    Complex.normSq_pos.mpr hdenB_ne
  have hfac_ne1 : Complex.normSq ((((1 - P.p2) * v + P.p2 : ℝ) : ℂ) * x - (P.p2 : ℂ)) ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul, zero_div] at hnormDenB; linarith
  have hfac_ne2 : Complex.normSq ((1 : ℂ) - (P.gInd .bernoulli : ℂ) * x) ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_div] at hnormDenB; linarith
  have hEq : (P.H2Ind .bernoulli x - H2hat).im =
      (P.p2 * P.q1 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) * (2 - P.q1 * (1 - P.q2Ind * P.q3Ind))) /
      ((1 - P.lam2) *
        ((1 + (1 - P.lam3) * v) / v * P.coeffA .bernoulli y *
          Complex.normSq ((((1 - P.p2) * v + P.p2 : ℝ) : ℂ) * x - (P.p2 : ℂ))) *
        Complex.normSq ((1 : ℂ) - (P.gInd .bernoulli : ℂ) * x)) * v * x.im := by
    have h1 : (P.bcCoeff x (y : ℂ) * (P.H2Ind .bernoulli x - H2hat)).im =
        (P.q1 ^ 2 * P.p2 ^ 2 * P.p3 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) *
          (2 - P.q1 * (1 - P.q2Ind * P.q3Ind))) /
        (Complex.normSq x * (1 + (1 - P.lam3) * v) *
          Complex.normSq (((P.c : ℂ) * (v : ℂ) - (P.s2 : ℂ) * (x⁻¹ - 1)) *
            (((P.p2 - P.q2Ind : ℝ) : ℂ) + ((P.p2 * (1 - P.lam2) : ℝ) : ℂ) * (x⁻¹ - 1)))) *
        v ^ 2 * x.im := hmain.1
    rw [him_coeff, hnormDenB] at h1
    have hD3_ne : 1 + (1 - P.lam3) * v ≠ 0 := by positivity
    have hC_eq : P.coeffC .bernoulli y = (1 - P.lam2) * P.q1 * P.p2 ^ 2 := by
      unfold coeffC s2; rw [hp3_eq]; ring
    rw [hC_eq] at hnormSq
    have hmul_eq : (1 - P.p2) / P.p2 * (P.H2Ind .bernoulli x - H2hat).im =
        (1 - P.p2) / P.p2 *
        ((P.p2 * P.q1 * P.q2Ind * P.q3Ind * (1 - P.q2Ind) * (2 - P.q1 * (1 - P.q2Ind * P.q3Ind))) /
        ((1 - P.lam2) *
          ((1 + (1 - P.lam3) * v) / v * P.coeffA .bernoulli y *
            Complex.normSq ((((1 - P.p2) * v + P.p2 : ℝ) : ℂ) * x - (P.p2 : ℂ))) *
          Complex.normSq ((1 : ℂ) - (P.gInd .bernoulli : ℂ) * x)) * v * x.im) := by
      rw [h1, hnormSq]
      rw [hp3_eq]
      field_simp [P.hp2_pos.ne', h1mp2.ne', P.q1_pos.ne', h1ml2.ne', hD3_ne, hv_pos.ne',
        hAy_pos.ne', hfac_ne1, hfac_ne2]
    exact mul_left_cancel₀ (div_ne_zero h1mp2.ne' P.hp2_pos.ne') hmul_eq
  refine ⟨hEq, ?_⟩
  have hpos := hmain.2
  rw [him_coeff] at hpos
  have hcpos : 0 < (1 - P.p2) / P.p2 := div_pos h1mp2 P.hp2_pos
  nlinarith

/-- Every denominator in the pure-Dirichlet expression has the sign
claimed in the printed antidiagonal formula. -/
theorem thm2_part3_antidiagonal_D_pos (hB1 : P.Branch1)
    {x : ℂ} {y : ℝ} (hxim : 0 < x.im) (hy0 : 0 < y) (hy1 : y < 1) :
    let v := y⁻¹ - 1
    0 < (1 + (1 - P.lam3) * v) / v * P.coeffA .bernoulli y *
      Complex.normSq ((((1 - P.p2) * v + P.p2 : ℝ) : ℂ) * x - (P.p2 : ℂ)) := by
  let v := y⁻¹ - 1
  have hv : 0 < v := sub_pos.mpr ((one_lt_inv₀ hy0).mpr hy1)
  have hk : 0 < (1 - P.p2) * v + P.p2 :=
    add_pos (mul_pos (sub_pos.mpr P.hp2_lt) hv) P.hp2_pos
  have hne : ((((1 - P.p2) * v + P.p2 : ℝ) : ℂ) * x - (P.p2 : ℂ)) ≠ 0 := by
    intro hz
    have hh := congrArg Complex.im hz
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero, Complex.zero_im] at hh
    exact (mul_pos hk hxim).ne' hh
  have hnum : 0 < 1 + (1 - P.lam3) * v := by
    have hprod := mul_nonneg (sub_nonneg.mpr (P.lam3_lt_one hB1).le) hv.le
    linarith
  exact mul_pos (mul_pos (div_pos hnum hv) (coeffA_pos_of_mem_Ioc .bernoulli hy0 hy1.le))
    (Complex.normSq_pos.mpr hne)

open Lean Elab Command in
run_cmd do
  for n in [``thm2_part1_pole_margin, ``thm2_H2Ind_im_ofReal,
      ``thm2_part2_denominators_ne, ``thm2_part2_bernoulli, ``thm2_part2_geometric,
      ``thm2_part3_antidiagonal, ``thm2_part3_antidiagonal_bernoulli,
      ``thm2_part3_antidiagonal_D_pos] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end Params3

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
