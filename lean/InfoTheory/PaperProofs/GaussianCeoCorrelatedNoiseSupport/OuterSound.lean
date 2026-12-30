import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.CitedInputs

/-!
# Soundness check of the cited outer bounds against the Gaussian inner bound

The published outer bounds of Lemma 3 enter the paper as the hypotheses `EpiOuterBounds`,
`GenieOuterBound` and `DegradedOuterBound`.  Since every Gaussian Berger–Tung rate pair is
operationally achievable, a correct statement of these bounds must be satisfied by every point of
`gaussBTPoints r c d`.  This module proves exactly that from the closed-form mutual informations
and MMSE, i.e. the inner bound lies inside each recorded outer bound
(`gaussBTPoints_outer_sound`).  This is a meaningful consistency check of the hypotheses: it rules
out a mis-stated bound that would exclude achievable pairs.
-/

open Real

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

noncomputable section

/-- From `½ log₂ W ≤ R` deduce `2^(-2R) ≤ W⁻¹`. -/
lemma rpow_neg_two_le_inv {W R : ℝ} (hW : 0 < W) (h : (1 / 2) * log2 W ≤ R) :
    (2 : ℝ) ^ (-2 * R) ≤ W⁻¹ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' : Real.log W ≤ 2 * R * Real.log 2 := by
    unfold log2 at h
    have := (div_le_iff₀ hl2).1 (by linarith : Real.log W / Real.log 2 ≤ 2 * R)
    linarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log (inv_pos.2 hW),
    Real.log_inv]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- A nonnegative linear functional on `{x ≤ x₀, y ≤ y₀, x y ≤ z}` is maximized at one of the two
corners `(x₀, z/x₀)` and `(z/y₀, y₀)`. -/
lemma lin_le_of_corners {A B x₀ y₀ z x y M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx₀ : 0 < x₀)
    (hy₀ : 0 < y₀) (hz : 0 < z) (hzx : z ≤ x₀ * y₀) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxx : x ≤ x₀)
    (hyy : y ≤ y₀) (hxy : x * y ≤ z) (h1 : A * x₀ + B * (z / x₀) ≤ M)
    (h2 : A * (z / y₀) + B * y₀ ≤ M) : A * x + B * y ≤ M := by
  have hx₁0 : 0 < z / y₀ := div_pos hz hy₀
  have hx₁x₀ : z / y₀ ≤ x₀ := by rw [div_le_iff₀ hy₀]; linarith
  rcases le_or_gt x (z / y₀) with hle | hlt
  · have : A * x + B * y ≤ A * (z / y₀) + B * y₀ :=
      add_le_add (mul_le_mul_of_nonneg_left hle hA) (mul_le_mul_of_nonneg_left hyy hB)
    linarith
  · have hxpos : 0 < x := lt_trans hx₁0 hlt
    have hx₀ne : x₀ ≠ 0 := hx₀.ne'
    have hy₀ne : y₀ ≠ 0 := hy₀.ne'
    have hzne : z ≠ 0 := hz.ne'
    set x₁ := z / y₀ with hx₁
    have hx₁ne : x₁ ≠ 0 := hx₁0.ne'
    set k := B * z / (x₀ * x₁) with hk
    have ek1 : B * (z / x₀) = k * x₁ := by rw [hk]; field_simp
    have ek2 : B * y₀ = k * x₀ := by
      rw [hk, hx₁]; field_simp
    have hyz : y ≤ z / x := by rw [le_div_iff₀ hxpos]; linarith
    have hchord : z / x ≤ z * (x₀ + x₁ - x) / (x₀ * x₁) := by
      rw [div_le_div_iff₀ hxpos (mul_pos hx₀ hx₁0)]
      have h0 : 0 ≤ (x - x₁) * (x₀ - x) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg hz.le h0]
    have ek3 : B * (z * (x₀ + x₁ - x) / (x₀ * x₁)) = k * (x₀ + x₁ - x) := by rw [hk]; ring
    have hBy : B * y ≤ k * (x₀ + x₁ - x) := by
      rw [← ek3]; exact mul_le_mul_of_nonneg_left (hyz.trans hchord) hB
    rcases le_total k A with hkA | hkA
    · have : (A - k) * x ≤ (A - k) * x₀ := mul_le_mul_of_nonneg_left hxx (by linarith)
      nlinarith
    · have : (k - A) * x₁ ≤ (k - A) * x :=
        mul_le_mul_of_nonneg_left hlt.le (by linarith)
      nlinarith

/-- The core algebraic inequality behind the degraded bound: with `p = αb₁`, `q = αb₂`,
`u = 1 + p`, `w = 1 + q` and `S = w + c²u - 2cr = V + q + c²p`, one has
`min(V, c²) (uw - r²) ≤ S²`. -/
lemma degraded_core {r c p q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c) (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    min (1 + c ^ 2 - 2 * r * c) (c ^ 2) * ((1 - r ^ 2) + p + q + p * q) ≤
      ((1 + c ^ 2 - 2 * r * c) + q + c ^ 2 * p) ^ 2 := by
  have hVpos : 0 < 1 + c ^ 2 - 2 * r * c := by nlinarith [sq_nonneg (r - c)]
  rcases le_total (c ^ 2) (1 + c ^ 2 - 2 * r * c) with hcV | hcV
  · rw [min_eq_right hcV]
    have hrc : 2 * r * c ≤ 1 := by linarith
    have e : ((1 + c ^ 2 - 2 * r * c) + q + c ^ 2 * p) ^ 2 - c ^ 2 * ((1 - r ^ 2) + p + q + p * q)
        = (c ^ 2 * p + (1 + c ^ 2 - 2 * r * c) - 1 / 2) ^ 2 + (r * c - 1 / 2) * (r * c - 3 / 2)
          + q * (2 * (1 + c ^ 2 - 2 * r * c) - c ^ 2) + q ^ 2 + c ^ 2 * p * q := by ring
    have t1 : 0 ≤ (r * c - 1 / 2) * (r * c - 3 / 2) := mul_nonneg_of_nonpos_of_nonpos
      (by linarith) (by linarith)
    have t2 : 0 ≤ q * (2 * (1 + c ^ 2 - 2 * r * c) - c ^ 2) := mul_nonneg hq (by linarith)
    have t3 : 0 ≤ c ^ 2 * p * q := by positivity
    have t4 := sq_nonneg (c ^ 2 * p + (1 + c ^ 2 - 2 * r * c) - 1 / 2)
    have t5 := sq_nonneg q
    linarith
  · rw [min_eq_left hcV]
    have hrc : 1 ≤ 2 * r * c := by linarith
    have hpq : 0 ≤ (2 * c ^ 2 - (1 + c ^ 2 - 2 * r * c)) * p * q :=
      mul_nonneg (mul_nonneg (by linarith) hp) hq
    have t3 : 0 ≤ (1 + c ^ 2 - 2 * r * c) * q := mul_nonneg hVpos.le hq
    have t5 := sq_nonneg q
    rcases le_total 1 (2 * c ^ 2) with hc2 | hc2
    · have e : ((1 + c ^ 2 - 2 * r * c) + q + c ^ 2 * p) ^ 2
            - (1 + c ^ 2 - 2 * r * c) * ((1 - r ^ 2) + p + q + p * q)
          = (1 + c ^ 2 - 2 * r * c) * (r - c) ^ 2 + (1 + c ^ 2 - 2 * r * c) * q + q ^ 2
            + (2 * c ^ 2 - (1 + c ^ 2 - 2 * r * c)) * p * q + (c ^ 2 * p) ^ 2
            + (1 + c ^ 2 - 2 * r * c) * p * (2 * c ^ 2 - 1) := by ring
      have t1 : 0 ≤ (1 + c ^ 2 - 2 * r * c) * (r - c) ^ 2 := by positivity
      have t2 : 0 ≤ (1 + c ^ 2 - 2 * r * c) * p * (2 * c ^ 2 - 1) :=
        mul_nonneg (mul_nonneg hVpos.le hp) (by linarith)
      have t4 := sq_nonneg (c ^ 2 * p)
      linarith
    · have hc4 : 0 < 4 * c ^ 4 := by positivity
      have e : 4 * c ^ 4 * (((1 + c ^ 2 - 2 * r * c) + q + c ^ 2 * p) ^ 2
            - (1 + c ^ 2 - 2 * r * c) * ((1 - r ^ 2) + p + q + p * q))
          = (2 * c ^ 4 * p - (1 + c ^ 2 - 2 * r * c) * (1 - 2 * c ^ 2)) ^ 2
            + (1 + c ^ 2 - 2 * r * c) * (2 * c * r - 1) * (2 * c ^ 3 * r + 1 - 3 * c ^ 2)
            + 4 * c ^ 4 * ((1 + c ^ 2 - 2 * r * c) * q + q ^ 2
              + (2 * c ^ 2 - (1 + c ^ 2 - 2 * r * c)) * p * q) := by ring
      have hf2 : 0 ≤ 2 * c ^ 3 * r + 1 - 3 * c ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.2 hrc)]
      have t1 : 0 ≤ (1 + c ^ 2 - 2 * r * c) * (2 * c * r - 1) * (2 * c ^ 3 * r + 1 - 3 * c ^ 2) :=
        mul_nonneg (mul_nonneg hVpos.le (by linarith)) hf2
      have t2 : 0 ≤ 4 * c ^ 4 * ((1 + c ^ 2 - 2 * r * c) * q + q ^ 2
              + (2 * c ^ 2 - (1 + c ^ 2 - 2 * r * c)) * p * q) :=
        mul_nonneg hc4.le (by linarith)
      have t4 := sq_nonneg (2 * c ^ 4 * p - (1 + c ^ 2 - 2 * r * c) * (1 - 2 * c ^ 2))
      have h4 : 0 ≤ 4 * c ^ 4 * (((1 + c ^ 2 - 2 * r * c) + q + c ^ 2 * p) ^ 2
            - (1 + c ^ 2 - 2 * r * c) * ((1 - r ^ 2) + p + q + p * q)) := by linarith
      have h5 : 0 ≤ ((1 + c ^ 2 - 2 * r * c) + q + c ^ 2 * p) ^ 2
            - (1 + c ^ 2 - 2 * r * c) * ((1 - r ^ 2) + p + q + p * q) := by
        by_contra hneg
        push_neg at hneg
        have := mul_neg_of_pos_of_neg hc4 hneg
        linarith
      linarith

/-- Genie corner `(x₀, z/x₀)` with `x₀ = (1+b₂)/Z`, `z = 1/Z`. -/
lemma genie_corner1 {r c b₁ b₂ Z S g : ℝ} (hr1 : r < 1) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (hZdef : Z = 1 + b₁ + b₂ + (1 - r ^ 2) * b₁ * b₂)
    (hSdef : S = (1 + (1 - r ^ 2) * b₂) + c ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * c * r)
    (hr0 : 0 < r) (hg1 : r ^ 2 ≤ g) (hg2 : g ≤ 1) :
    (1 - g) * ((1 + b₂) / Z) + c ^ 2 * (1 - r ^ 2 / g) * (1 / Z / ((1 + b₂) / Z)) ≤ S / Z := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg1
  have hZ0 : 0 < Z := by
    rw [hZdef]; have : 0 ≤ (1 - r ^ 2) * b₁ * b₂ := by positivity
    linarith
  have hβ : 0 < 1 + b₂ := by linarith
  have hgne : g ≠ 0 := hg0.ne'
  have hZne : Z ≠ 0 := hZ0.ne'
  have hβne : 1 + b₂ ≠ 0 := hβ.ne'
  have ez : 1 / Z / ((1 + b₂) / Z) = 1 / (1 + b₂) := by field_simp
  have hBg : c ^ 2 * (1 - r ^ 2 / g) = c ^ 2 * (g - r ^ 2) / g := by field_simp
  rw [ez, hBg]
  have key : (1 - g) * g * (1 + b₂) ^ 2 + c ^ 2 * (g - r ^ 2) * Z ≤ S * g * (1 + b₂) := by
    have e : S * g * (1 + b₂) - (1 - g) * g * (1 + b₂) ^ 2 - c ^ 2 * (g - r ^ 2) * Z
        = c ^ 2 * r ^ 2 * b₁ * ((1 - g) + (1 - r ^ 2) * b₂)
          + (1 + b₂) * ((g - c * r) ^ 2 + g * (g - r ^ 2) * b₂) := by
      rw [hSdef, hZdef]; ring
    have t1 : 0 ≤ c ^ 2 * r ^ 2 * b₁ * ((1 - g) + (1 - r ^ 2) * b₂) := by
      apply mul_nonneg (by positivity)
      have := mul_nonneg hα.le hb₂
      linarith
    have t2 : 0 ≤ (1 + b₂) * ((g - c * r) ^ 2 + g * (g - r ^ 2) * b₂) := by
      apply mul_nonneg hβ.le
      have : 0 ≤ g * (g - r ^ 2) * b₂ := mul_nonneg (mul_nonneg hg0.le (by linarith)) hb₂
      nlinarith [sq_nonneg (g - c * r)]
    linarith
  have eL : (1 - g) * ((1 + b₂) / Z) + c ^ 2 * (g - r ^ 2) / g * (1 / (1 + b₂))
      = ((1 - g) * g * (1 + b₂) ^ 2 + c ^ 2 * (g - r ^ 2) * Z) / (Z * g * (1 + b₂)) := by
    field_simp
    try ring
  have eR : S / Z = S * g * (1 + b₂) / (Z * g * (1 + b₂)) := by
    field_simp
    try ring
  rw [eL, eR]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- Genie corner `(z/y₀, y₀)` with `y₀ = (1+b₁)/Z`, `z = 1/Z`. -/
lemma genie_corner2 {r c b₁ b₂ Z S g : ℝ} (hr1 : r < 1) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (hZdef : Z = 1 + b₁ + b₂ + (1 - r ^ 2) * b₁ * b₂)
    (hSdef : S = (1 + (1 - r ^ 2) * b₂) + c ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * c * r)
    (hr0 : 0 < r) (hg1 : r ^ 2 ≤ g) (hg2 : g ≤ 1) :
    (1 - g) * (1 / Z / ((1 + b₁) / Z)) + c ^ 2 * (1 - r ^ 2 / g) * ((1 + b₁) / Z) ≤ S / Z := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg1
  have hZ0 : 0 < Z := by
    rw [hZdef]; have : 0 ≤ (1 - r ^ 2) * b₁ * b₂ := by positivity
    linarith
  have hγ : 0 < 1 + b₁ := by linarith
  have hgne : g ≠ 0 := hg0.ne'
  have hZne : Z ≠ 0 := hZ0.ne'
  have hγne : 1 + b₁ ≠ 0 := hγ.ne'
  have ez : 1 / Z / ((1 + b₁) / Z) = 1 / (1 + b₁) := by field_simp
  have hBg : c ^ 2 * (1 - r ^ 2 / g) = c ^ 2 * (g - r ^ 2) / g := by field_simp
  rw [ez, hBg]
  have key : (1 - g) * g * Z + c ^ 2 * (g - r ^ 2) * (1 + b₁) ^ 2 ≤ S * g * (1 + b₁) := by
    have e : S * g * (1 + b₁) - (1 - g) * g * Z - c ^ 2 * (g - r ^ 2) * (1 + b₁) ^ 2
        = g * b₂ * (g - r ^ 2 + g * (1 - r ^ 2) * b₁)
          + (1 + b₁) * ((g - c * r) ^ 2 + c ^ 2 * r ^ 2 * (1 - g) * b₁) := by
      rw [hSdef, hZdef]; ring
    have t1 : 0 ≤ g * b₂ * (g - r ^ 2 + g * (1 - r ^ 2) * b₁) := by
      apply mul_nonneg (mul_nonneg hg0.le hb₂)
      have : 0 ≤ g * (1 - r ^ 2) * b₁ := by positivity
      linarith
    have t2 : 0 ≤ (1 + b₁) * ((g - c * r) ^ 2 + c ^ 2 * r ^ 2 * (1 - g) * b₁) := by
      apply mul_nonneg hγ.le
      have : 0 ≤ c ^ 2 * r ^ 2 * (1 - g) * b₁ := mul_nonneg (by nlinarith [sq_nonneg (c * r)]) hb₁
      nlinarith [sq_nonneg (g - c * r)]
    linarith
  have eL : (1 - g) * (1 / (1 + b₁)) + c ^ 2 * (g - r ^ 2) / g * ((1 + b₁) / Z)
      = ((1 - g) * g * Z + c ^ 2 * (g - r ^ 2) * (1 + b₁) ^ 2) / (Z * g * (1 + b₁)) := by
    field_simp
    try ring
  have eR : S / Z = S * g * (1 + b₁) / (Z * g * (1 + b₁)) := by
    field_simp
    try ring
  rw [eL, eR]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- The two EPI bounds for a Gaussian test channel. -/
lemma outer_sound_epi {r c d b₁ b₂ Z S x y : ℝ} (hr1 : r < 1) (hr0 : 0 < r)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hZ0 : 0 < Z)
    (hSdef : S = (1 + (1 - r ^ 2) * b₂) + c ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * c * r)
    (hxb : x ≤ (1 + b₂) / Z) (hyb : y ≤ (1 + b₁) / Z) (hxy : x * y ≤ 1 / Z) (hd : S / Z ≤ d) :
    EpiOuterBounds r c d x y := by
  unfold EpiOuterBounds
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  constructor
  · have e : x * ((1 - r ^ 2) + (r - c) ^ 2 * y) = (1 - r ^ 2) * x + (r - c) ^ 2 * (x * y) := by
      ring
    have h1 : (1 - r ^ 2) * x + (r - c) ^ 2 * (x * y) ≤
        (1 - r ^ 2) * ((1 + b₂) / Z) + (r - c) ^ 2 * (1 / Z) :=
      add_le_add (mul_le_mul_of_nonneg_left hxb hα.le)
        (mul_le_mul_of_nonneg_left hxy (sq_nonneg _))
    have h2 : (1 - r ^ 2) * ((1 + b₂) / Z) + (r - c) ^ 2 * (1 / Z) ≤ S / Z := by
      rw [show (1 - r ^ 2) * ((1 + b₂) / Z) + (r - c) ^ 2 * (1 / Z)
          = ((1 - r ^ 2) * (1 + b₂) + (r - c) ^ 2) / Z by ring]
      apply div_le_div_of_nonneg_right _ hZ0.le
      have : 0 ≤ c ^ 2 * (1 - r ^ 2) * b₁ := by positivity
      rw [hSdef]; nlinarith
    rw [e]; linarith
  · have e : y * (c ^ 2 * (1 - r ^ 2) + (1 - r * c) ^ 2 * x)
        = c ^ 2 * (1 - r ^ 2) * y + (1 - r * c) ^ 2 * (x * y) := by ring
    have h1 : c ^ 2 * (1 - r ^ 2) * y + (1 - r * c) ^ 2 * (x * y) ≤
        c ^ 2 * (1 - r ^ 2) * ((1 + b₁) / Z) + (1 - r * c) ^ 2 * (1 / Z) :=
      add_le_add (mul_le_mul_of_nonneg_left hyb (by positivity))
        (mul_le_mul_of_nonneg_left hxy (sq_nonneg _))
    have h2 : c ^ 2 * (1 - r ^ 2) * ((1 + b₁) / Z) + (1 - r * c) ^ 2 * (1 / Z) ≤ S / Z := by
      rw [show c ^ 2 * (1 - r ^ 2) * ((1 + b₁) / Z) + (1 - r * c) ^ 2 * (1 / Z)
          = (c ^ 2 * (1 - r ^ 2) * (1 + b₁) + (1 - r * c) ^ 2) / Z by ring]
      apply div_le_div_of_nonneg_right _ hZ0.le
      have : 0 ≤ (1 - r ^ 2) * b₂ := by positivity
      rw [hSdef]; nlinarith
    rw [e]; linarith

/-- The genie bound for a Gaussian test channel. -/
lemma outer_sound_genie {r c d b₁ b₂ Z S x y : ℝ} (hr1 : r < 1) (hr0 : 0 < r)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hZdef : Z = 1 + b₁ + b₂ + (1 - r ^ 2) * b₁ * b₂)
    (hSdef : S = (1 + (1 - r ^ 2) * b₂) + c ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * c * r)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxb : x ≤ (1 + b₂) / Z) (hyb : y ≤ (1 + b₁) / Z) (hxy : x * y ≤ 1 / Z) (hd : S / Z ≤ d) :
    GenieOuterBound r c d x y := by
  unfold GenieOuterBound
  intro g hg1 hg2
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg1
  have hZ0 : 0 < Z := by
    rw [hZdef]
    have : 0 < 1 - r ^ 2 := by nlinarith
    have : 0 ≤ (1 - r ^ 2) * b₁ * b₂ := by positivity
    linarith
  have hβ : 0 < 1 + b₂ := by linarith
  have hγ : 0 < 1 + b₁ := by linarith
  have hA : 0 ≤ 1 - g := by linarith
  have hB : 0 ≤ c ^ 2 * (1 - r ^ 2 / g) := by
    apply mul_nonneg (sq_nonneg c)
    rw [sub_nonneg, div_le_one hg0]; exact hg1
  have hZle : Z ≤ (1 + b₂) * (1 + b₁) := by
    rw [hZdef]
    have : 0 ≤ r ^ 2 * b₁ * b₂ := by positivity
    nlinarith
  have hzx : 1 / Z ≤ (1 + b₂) / Z * ((1 + b₁) / Z) := by
    rw [div_mul_div_comm, div_le_div_iff₀ hZ0 (by positivity)]
    nlinarith
  exact (lin_le_of_corners hA hB (div_pos hβ hZ0) (div_pos hγ hZ0) (by positivity) hzx hx hy
    hxb hyb hxy (genie_corner1 hr1 hb₁ hb₂ hZdef hSdef hr0 hg1 hg2)
    (genie_corner2 hr1 hb₁ hb₂ hZdef hSdef hr0 hg1 hg2)).trans hd

/-- The degraded bound for a Gaussian test channel. -/
lemma outer_sound_degraded {r c d b₁ b₂ Z S x y : ℝ} (hr1 : r < 1) (hr0 : 0 < r) (hc : 0 < c)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hZdef : Z = 1 + b₁ + b₂ + (1 - r ^ 2) * b₁ * b₂)
    (hSdef : S = (1 + (1 - r ^ 2) * b₂) + c ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * c * r)
    (hS0 : 0 < S) (hxy : x * y ≤ 1 / Z) (hd : S / Z ≤ d) :
    DegradedOuterBound r c d x y := by
  unfold DegradedOuterBound
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hZ0 : 0 < Z := by
    rw [hZdef]
    have : 0 ≤ (1 - r ^ 2) * b₁ * b₂ := by positivity
    linarith
  have hVpos : 0 < 1 + c ^ 2 - 2 * r * c := by nlinarith [sq_nonneg (r - c)]
  have core := degraded_core (p := (1 - r ^ 2) * b₁) (q := (1 - r ^ 2) * b₂) hr0 hr1 hc
    (by positivity) (by positivity)
  have hm0 : 0 ≤ min (1 + c ^ 2 - 2 * r * c) (c ^ 2) := le_min hVpos.le (sq_nonneg c)
  have hαZ : (1 - r ^ 2) * Z = (1 - r ^ 2) + (1 - r ^ 2) * b₁ + (1 - r ^ 2) * b₂
      + (1 - r ^ 2) * b₁ * ((1 - r ^ 2) * b₂) := by rw [hZdef]; ring
  have hSq : S = (1 + c ^ 2 - 2 * r * c) + (1 - r ^ 2) * b₂ + c ^ 2 * ((1 - r ^ 2) * b₁) := by
    rw [hSdef]; ring
  have h1 : (1 - r ^ 2) * x * y * min (1 + c ^ 2 - 2 * r * c) (c ^ 2) ≤
      (1 - r ^ 2) * (1 / Z) * min (1 + c ^ 2 - 2 * r * c) (c ^ 2) := by
    have := mul_le_mul_of_nonneg_left hxy hα.le
    have := mul_le_mul_of_nonneg_right this hm0
    linarith [mul_assoc (1 - r ^ 2) x y]
  have h2 : (1 - r ^ 2) * (1 / Z) * min (1 + c ^ 2 - 2 * r * c) (c ^ 2) ≤ (S / Z) ^ 2 := by
    have hZne : Z ≠ 0 := hZ0.ne'
    rw [div_pow, show (1 - r ^ 2) * (1 / Z) * min (1 + c ^ 2 - 2 * r * c) (c ^ 2)
        = (1 - r ^ 2) * Z * min (1 + c ^ 2 - 2 * r * c) (c ^ 2) / Z ^ 2 by field_simp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [hαZ, hSq]; linarith
  have h3 : (S / Z) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  linarith

/-- **Inner ⊆ outer, in exponential rate variables.**  If `x ≤ (1+b₂)/Z`, `y ≤ (1+b₁)/Z` and
`x y ≤ 1/Z` for a Gaussian test channel with precisions `b₁, b₂` and MMSE at most `d`, then
`(x, y)` satisfies the three cited outer bounds. -/
theorem outer_sound_xy {r c d b₁ b₂ x y : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxb : x ≤ (1 + b₂) / faceZ r b₁ b₂) (hyb : y ≤ (1 + b₁) / faceZ r b₁ b₂)
    (hxy : x * y ≤ 1 / faceZ r b₁ b₂) (hd : btDist r c b₁ b₂ ≤ d) :
    EpiOuterBounds r c d x y ∧ GenieOuterBound r c d x y ∧ DegradedOuterBound r c d x y := by
  have hα : 0 < 1 - r ^ 2 := by nlinarith
  have hZdef : faceZ r b₁ b₂ = 1 + b₁ + b₂ + (1 - r ^ 2) * b₁ * b₂ := rfl
  have hZ0 : 0 < faceZ r b₁ b₂ := by
    rw [hZdef]
    have : 0 ≤ (1 - r ^ 2) * b₁ * b₂ := by positivity
    linarith
  have hSdef : (1 + (1 - r ^ 2) * b₂) + c ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * c * r =
      (1 + (1 - r ^ 2) * b₂) + c ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * c * r := rfl
  have hS0 : 0 < (1 + (1 - r ^ 2) * b₂) + c ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * c * r := by
    have : 0 ≤ (1 - r ^ 2) * b₂ + c ^ 2 * (1 - r ^ 2) * b₁ := by positivity
    nlinarith [sq_nonneg (r - c)]
  have hd' : ((1 + (1 - r ^ 2) * b₂) + c ^ 2 * (1 + (1 - r ^ 2) * b₁) - 2 * c * r) /
      faceZ r b₁ b₂ ≤ d := hd
  exact ⟨outer_sound_epi hr1 hr0 hb₁ hb₂ hZ0 hSdef hxb hyb hxy hd',
    outer_sound_genie hr1 hr0 hb₁ hb₂ hZdef hSdef hx hy hxb hyb hxy hd',
    outer_sound_degraded hr1 hr0 hc hb₁ hb₂ hZdef hSdef hS0 hxy hd'⟩

/-- **The Gaussian Berger–Tung inner bound satisfies every cited outer bound.**  For every rate
pair `R ∈ gaussBTPoints r c d`, the exponential rates `x = 2^(-2R₁)`, `y = 2^(-2R₂)` satisfy
`EpiOuterBounds`, `GenieOuterBound` and `DegradedOuterBound`.  Hence the hypotheses recorded in
`CitedInputs` are consistent with (contain) the achievable Gaussian region. -/
theorem gaussBTPoints_outer_sound {r c d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    {R : ℝ × ℝ} (hR : R ∈ gaussBTPoints r c d) :
    EpiOuterBounds r c d ((2 : ℝ) ^ (-2 * R.1)) ((2 : ℝ) ^ (-2 * R.2)) ∧
      GenieOuterBound r c d ((2 : ℝ) ^ (-2 * R.1)) ((2 : ℝ) ^ (-2 * R.2)) ∧
      DegradedOuterBound r c d ((2 : ℝ) ^ (-2 * R.1)) ((2 : ℝ) ^ (-2 * R.2)) := by
  obtain ⟨b₁, b₂, hb₁, hb₂, e1, e2, e3, e4⟩ := hR
  have hZ1 : 1 ≤ faceZ r b₁ b₂ := by
    unfold faceZ
    have : 0 ≤ (1 - r ^ 2) * b₁ * b₂ := by
      have : 0 < 1 - r ^ 2 := by nlinarith
      positivity
    linarith
  have hZ0 : 0 < faceZ r b₁ b₂ := by linarith
  have hβ : 0 < 1 + b₂ := by linarith
  have hγ : 0 < 1 + b₁ := by linarith
  have hx := rpow_neg_two_le_inv (div_pos hZ0 hβ) e1
  have hy := rpow_neg_two_le_inv (div_pos hZ0 hγ) e2
  have hs := rpow_neg_two_le_inv hZ0 e3
  rw [inv_div] at hx hy
  have hxy : (2 : ℝ) ^ (-2 * R.1) * (2 : ℝ) ^ (-2 * R.2) ≤ 1 / faceZ r b₁ b₂ := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -2 * R.1 + -2 * R.2 = -2 * (R.1 + R.2)
      by ring, one_div]
    exact hs
  exact outer_sound_xy hr0 hr1 hc hb₁ hb₂ (by positivity) (by positivity) hx hy hxy e4

end

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
