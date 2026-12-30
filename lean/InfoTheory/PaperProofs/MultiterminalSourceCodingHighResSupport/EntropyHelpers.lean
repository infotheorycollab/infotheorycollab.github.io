import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.Definitions

/-!
# Auxiliary Entropy & Divergence Inequalities

Includes:
- **Lemma 2 (`lem:h-scale`)**: `0 ≤ h(a s) - a h(s) ≤ (1 - a) log₂(1 / (1 - s))` for `a ∈ (0, 1]`, `s ∈ [0, 1)`.
- Tangent-line, quadratic lower bound, and scaling bounds on `φ(x) = 1 - h((1 + x) / 2)`.
- Elementary log inequality `(1 + x) ln(1 + x) ≤ x + x²` for `x > -1`.
- Binary KL lower bound `KL(Bern(m) || Bern(q)) ≥ max(0, m log₂(1/q) - 1)`.
- `I(X; Y) ≤ log₂(1 + χ²) ≤ χ² / ln 2` for discrete distributions.
-/

open scoped BigOperators
open Real Set InfoTheory InfoTheory.Bridge InfoTheory.Known

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. Lemma 2 (`lem:h-scale`): Binary Entropy Scaling Bound -/

/-- Natural-log version of Lemma 2: `0 ≤ h_nat(a s) - a h_nat(s) ≤ (1 - a) (-ln(1 - s))`. -/
theorem binEntropy_scale_bound {a s : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 ≤ Real.binEntropy (a * s) - a * Real.binEntropy s ∧
    Real.binEntropy (a * s) - a * Real.binEntropy s ≤ (1 - a) * (-Real.log (1 - s)) := by
  rcases hs0.eq_or_lt with rfl | hspos
  · simp
  have has0 : 0 < a * s := mul_pos ha0 hspos
  have has1 : a * s < 1 := by nlinarith
  have h1s : 0 < 1 - s := by linarith
  have h1as : 0 < 1 - a * s := by linarith
  constructor
  · -- Lower bound: concavity of `Real.binEntropy` on `[0, 1]` between `0` and `s`
    have hc := Real.strictConcave_binEntropy.concaveOn
    have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hmems : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hs1.le⟩
    have hcomb := hc.2 hmem0 hmems (by linarith : 0 ≤ 1 - a) ha0.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.binEntropy_zero] at hcomb
    linarith
  · -- Upper bound: direct algebra using `ln u ≤ u - 1`
    -- `h_nat(as) - a h_nat(s) + (1 - a) ln(1 - s)`
    -- `= -as ln(as) - (1-as) ln(1-as) + a s ln s + a (1-s) ln(1-s) + (1-a) ln(1-s)`
    -- `= -as ln a + (1 - as) ln((1 - s)/(1 - as))`
    -- Wait: let's check sign!
    -- `h_nat(as) - a h_nat(s) - (1 - a)(-ln(1-s))`
    -- `= -as ln(a) - (1 - as) ln(1 - as) + (1 - a s) ln(1 - s)`
    -- `= a s ln(1/a) + (1 - a s) ln((1 - s) / (1 - a s))`
    -- `≤ a s (1/a - 1) + (1 - a s) ((1 - s)/(1 - a s) - 1)`
    -- `= s(1 - a) + (1 - s - (1 - a s)) = s(1 - a) - s(1 - a) = 0`!
    -- That is a 3-line elementary proof without even needing calculus!
    have heq : ∀ r : ℝ, Real.binEntropy r = -(r * Real.log r) - (1 - r) * Real.log (1 - r) := by
      intro r; simp [Real.binEntropy, Real.log_inv]; ring
    rw [heq (a * s), heq s]
    have hlog_as : Real.log (a * s) = Real.log a + Real.log s :=
      Real.log_mul ha0.ne' hspos.ne'
    have h1 : a * s * Real.log (1 / a) ≤ a * s * (1 / a - 1) := by
      refine mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) has0.le
    have h2 : (1 - a * s) * Real.log ((1 - s) / (1 - a * s)) ≤
        (1 - a * s) * ((1 - s) / (1 - a * s) - 1) := by
      refine mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos h1s h1as)) h1as.le
    rw [Real.log_div one_ne_zero ha0.ne', Real.log_one, zero_sub] at h1
    rw [Real.log_div h1s.ne' h1as.ne'] at h2
    have hr1 : a * s * (1 / a - 1) = s - a * s := by field_simp [ha0.ne']
    have hr2 : (1 - a * s) * ((1 - s) / (1 - a * s) - 1) = a * s - s := by
      field_simp [h1as.ne']; ring
    rw [hr1] at h1
    rw [hr2] at h2
    rw [hlog_as]
    linarith

/-- **Lemma 2 (`lem:h-scale`)**: For every `a ∈ (0, 1]` and `s ∈ [0, 1)`,
    `0 ≤ h(a s) - a h(s) ≤ (1 - a) log₂(1 / (1 - s))`. -/
theorem h_scale_bound {a s : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 ≤ binaryEntropy (a * s) - a * binaryEntropy s ∧
    binaryEntropy (a * s) - a * binaryEntropy s ≤ (1 - a) * log2 (1 / (1 - s)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have has0 : 0 ≤ a * s := mul_nonneg ha0.le hs0
  have has1 : a * s ≤ 1 := by nlinarith
  rw [binaryEntropy_eq_binEntropy has0 has1, binaryEntropy_eq_binEntropy hs0 hs1.le]
  have ⟨hl, hu⟩ := binEntropy_scale_bound ha0 ha1 hs0 hs1
  have h1s : 0 < 1 - s := by linarith
  have hlog_inv : log2 (1 / (1 - s)) = (-Real.log (1 - s)) / Real.log 2 := by
    unfold log2
    rw [Real.log_div one_ne_zero h1s.ne', Real.log_one, zero_sub]
  rw [hlog_inv]
  constructor
  · have : Real.binEntropy (a * s) / Real.log 2 - a * (Real.binEntropy s / Real.log 2) =
        (Real.binEntropy (a * s) - a * Real.binEntropy s) / Real.log 2 := by ring
    rw [this]; exact div_nonneg hl hlog2.le
  · have : Real.binEntropy (a * s) / Real.log 2 - a * (Real.binEntropy s / Real.log 2) =
        (Real.binEntropy (a * s) - a * Real.binEntropy s) / Real.log 2 := by ring
    rw [this, show (1 - a) * (-Real.log (1 - s) / Real.log 2) =
        ((1 - a) * -Real.log (1 - s)) / Real.log 2 by ring]
    exact div_le_div_of_nonneg_right hu hlog2.le

/-! ### 2. Elementary Log and Entropy Bounds -/

/-- `(1 + x) ln(1 + x) ≤ x + x²` for all `x > -1`. -/
theorem one_add_mul_log_le_add_sq {x : ℝ} (hx : -1 < x) :
    (1 + x) * Real.log (1 + x) ≤ x + x ^ 2 := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos hpos
  have h2 := mul_le_mul_of_nonneg_left h hpos.le
  nlinarith

/-- `ψ_nats(x) ≤ x + x²` for all `x ≥ -1`. -/
theorem psiNats_le_add_sq {x : ℝ} (hx : -1 ≤ x) :
    psiNats x ≤ x + x ^ 2 := by
  unfold psiNats
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · rw [if_neg (by linarith)]
    exact one_add_mul_log_le_add_sq hlt

/-- `ψ_bits(x) * ln 2 = ψ_nats(x)`. -/
theorem psiBits_mul_log_two (x : ℝ) : psiBits x * Real.log 2 = psiNats x := by
  unfold psiBits psiNats log2
  split_ifs with h
  · simp
  · have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hlog2]

/-- `phiNats x = log 2 - Real.binEntropy ((1 + x) / 2)` for `x ∈ [-1, 1]`. -/
theorem phiNats_eq {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    phiNats x = Real.log 2 - Real.binEntropy ((1 + x) / 2) := by
  unfold phiNats phiBits
  rw [binaryEntropy_eq_binEntropy (by linarith) (by linarith)]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]

/-- `phiNats x = ((1 + x) ln(1 + x) + (1 - x) ln(1 - x)) / 2` for `x ∈ (-1, 1)`. -/
theorem phiNats_eq_half_sum {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    phiNats x = ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / 2 := by
  rw [phiNats_eq hx1.le hx2.le]
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have heq : Real.binEntropy ((1 + x) / 2) =
      -(((1 + x) / 2) * Real.log ((1 + x) / 2)) - ((1 - x) / 2) * Real.log ((1 - x) / 2) := by
    unfold Real.binEntropy
    rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring, Real.log_inv, Real.log_inv]; ring
  rw [heq, Real.log_div h1.ne' two_ne_zero, Real.log_div h2.ne' two_ne_zero]
  ring

/-- `phiNats (-x) = phiNats x`. -/
theorem phiNats_neg (x : ℝ) : phiNats (-x) = phiNats x := by
  unfold phiNats phiBits
  have : (1 + -x) / 2 = 1 - (1 + x) / 2 := by ring
  rw [this, ← binaryEntropy_symm]

/-- `phiNats 0 = 0`. -/
theorem phiNats_zero : phiNats 0 = 0 := by
  unfold phiNats phiBits
  norm_num [binaryEntropy_half]

/-- `phiNats 1 = Real.log 2`. -/
theorem phiNats_one : phiNats 1 = Real.log 2 := by
  rw [phiNats_eq (by norm_num) le_rfl]
  norm_num [Real.binEntropy]

/-- `phiNats x ≥ x² / 2` for all `x ∈ [-1, 1]` (Pinsker / quadratic lower bound). -/
theorem phiNats_ge_half_sq {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    x ^ 2 / 2 ≤ phiNats x := by
  suffices h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ^ 2 / 2 ≤ phiNats t by
    rcases le_total 0 x with hx | hx
    · exact h x hx hx2
    · have := h (-x) (by linarith) (by linarith)
      rw [phiNats_neg] at this; linarith [show (-x) ^ 2 = x ^ 2 by ring]
  intro t ht0 ht1
  rcases ht1.eq_or_lt with rfl | htlt
  · rw [phiNats_one]
    have := Real.log_two_gt_d9
    linarith
  let f : ℝ → ℝ := fun u =>
    ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2 - u ^ 2 / 2
  have hf_eq : ∀ u ∈ Ico (0 : ℝ) 1, f u = phiNats u - u ^ 2 / 2 := fun u hu => by
    dsimp only [f]; rw [phiNats_eq_half_sum (by linarith [hu.1]) hu.2]
  have hf_deriv : ∀ u ∈ Ico (0 : ℝ) 1,
      HasDerivAt f ((Real.log (1 + u) - Real.log (1 - u)) / 2 - u) u := by
    intro u hu
    have h1 : 0 < 1 + u := by linarith [hu.1]
    have h2 : 0 < 1 - u := by linarith [hu.2]
    have hd1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + u) + 1) u := by
      have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 u := (hasDerivAt_id u).const_add 1
      have hb : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + u)) u := ha.log h1.ne'
      convert ha.mul hb using 1
      field_simp [h1.ne']
    have hd2 : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-Real.log (1 - u) - 1) u := by
      have ha : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - u)) u := ha.log h2.ne'
      convert ha.mul hb using 1
      field_simp [h2.ne']; ring
    have hd3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) u u := by
      convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1; ring
    convert ((hd1.add hd2).div_const (2 : ℝ)).sub hd3 using 1
    ring
  have hf'_nonneg : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ (Real.log (1 + u) - Real.log (1 - u)) / 2 - u := by
    intro u hu
    let g : ℝ → ℝ := fun y => (Real.log (1 + y) - Real.log (1 - y)) / 2 - y
    have hg_deriv : ∀ y ∈ Icc (0 : ℝ) u, HasDerivAt g (y ^ 2 / (1 - y ^ 2)) y := by
      intro y hy
      have h1 : 0 < 1 + y := by linarith [hy.1]
      have h2 : 0 < 1 - y := by linarith [hy.2, hu.2]
      have hne : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2, hu.2]
      have ha := ((hasDerivAt_id y).const_add 1).log h1.ne'
      have hb := ((hasDerivAt_id y).const_sub 1).log h2.ne'
      have htot := ((ha.sub hb).div_const 2).sub (hasDerivAt_id y)
      convert htot using 1
      · ext z; simp [g, Pi.sub_apply, div_eq_mul_inv]
      · simp only [id]; field_simp [h1.ne', h2.ne', hne]; ring
    have hg_mono : MonotoneOn g (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · intro y hy; exact (hg_deriv y hy).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Icc] at hy
        exact (hg_deriv y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy
        rw [(hg_deriv y ⟨hy.1.le, hy.2.le⟩).deriv]
        exact div_nonneg (sq_nonneg y) (by nlinarith [hy.1, hy.2, hu.2])
    have hg0 : g 0 = 0 := by simp [g]
    have := hg_mono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
    rwa [hg0] at this
  have hf_mono : MonotoneOn f (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro y hy; exact (hf_deriv y ⟨hy.1, lt_of_le_of_lt hy.2 htlt⟩).continuousAt.continuousWithinAt
    · intro y hy; rw [interior_Icc] at hy
      exact (hf_deriv y ⟨hy.1.le, lt_trans hy.2 htlt⟩).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Icc] at hy
      have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1.le, lt_trans hy.2 htlt⟩
      rw [(hf_deriv y hy').deriv]
      exact hf'_nonneg y hy'
  have hf0 : f 0 = 0 := by simp [f]
  have hft := hf_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [hf0, hf_eq t ⟨ht0, htlt⟩] at hft
  linarith

/-- `φ(x) ≥ x² / (2 ln 2)` for `x ∈ [-1, 1]`. -/
theorem phiBits_ge_sq_div {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    x ^ 2 / (2 * Real.log 2) ≤ phiBits x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := phiNats_ge_half_sq hx1 hx2
  unfold phiNats at h
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Helper: `artanh(ρ y) ≤ ρ artanh(y)` for `ρ ∈ (0, 1)` and `y ∈ [0, 1)`. -/
private lemma artanh_scale_le {ρ y : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (Real.log (1 + ρ * y) - Real.log (1 - ρ * y)) / 2 ≤
      ρ * ((Real.log (1 + y) - Real.log (1 - y)) / 2) := by
  let g : ℝ → ℝ := fun z =>
    ρ * ((Real.log (1 + z) - Real.log (1 - z)) / 2) -
    ((Real.log (1 + ρ * z) - Real.log (1 - ρ * z)) / 2)
  have hg_deriv : ∀ z ∈ Icc (0 : ℝ) y,
      HasDerivAt g (ρ * (1 / (1 - z ^ 2) - 1 / (1 - (ρ * z) ^ 2))) z := by
    intro z hz
    have h1 : 0 < 1 + z := by linarith [hz.1]
    have h2 : 0 < 1 - z := by linarith [hz.2, hy1]
    have h3 : 0 < 1 + ρ * z := by nlinarith [hz.1]
    have h4 : 0 < 1 - ρ * z := by nlinarith [hz.2, hy1]
    have hne1 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2, hy1]
    have hne2 : 1 - (ρ * z) ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2, hy1]
    have ha := ((hasDerivAt_id z).const_add 1).log h1.ne'
    have hb := ((hasDerivAt_id z).const_sub 1).log h2.ne'
    have hc := (((hasDerivAt_id z).const_mul ρ).const_add 1).log h3.ne'
    have hd := (((hasDerivAt_id z).const_mul ρ).const_sub 1).log h4.ne'
    have htot := (((ha.sub hb).div_const 2).const_mul ρ).sub ((hc.sub hd).div_const 2)
    convert htot using 1
    · ext w; simp [g, Pi.sub_apply, div_eq_mul_inv]
    · simp only [id]
      rw [show (1 - z ^ 2) = (1 + z) * (1 - z) by ring,
          show (1 - (ρ * z) ^ 2) = (1 + ρ * z) * (1 - ρ * z) by ring]
      field_simp [h1.ne', h2.ne', h3.ne', h4.ne']; ring
  have hg_mono : MonotoneOn g (Icc 0 y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) ?_ ?_ ?_
    · intro z hz; exact (hg_deriv z hz).continuousAt.continuousWithinAt
    · intro z hz; rw [interior_Icc] at hz
      exact (hg_deriv z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt
    · intro z hz; rw [interior_Icc] at hz
      rw [(hg_deriv z ⟨hz.1.le, hz.2.le⟩).deriv]
      have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
      have hden1 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2, hy1]
      have hden2 : 0 < 1 - (ρ * z) ^ 2 := by nlinarith [hz.1, hz.2, hy1, hρsq, sq_nonneg z]
      refine mul_nonneg hρ0.le ?_
      rw [sub_nonneg, one_div_le_one_div hden2 hden1]
      nlinarith [sq_nonneg z]
  have hg0 : g 0 = 0 := by simp [g]
  have := hg_mono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  rw [hg0] at this; dsimp only [g] at this; linarith

/-- Scaling inequality: `φ_nats(ρ x) ≤ ρ² φ_nats(x)` for `ρ ∈ [0, 1]` and `x ∈ [-1, 1]`. -/
theorem phiNats_scale_le {ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    phiNats (ρ * x) ≤ ρ ^ 2 * phiNats x := by
  suffices h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → phiNats (ρ * t) ≤ ρ ^ 2 * phiNats t by
    rcases le_total 0 x with hx | hx
    · exact h x hx hx2
    · have := h (-x) (by linarith) (by linarith)
      rw [show ρ * -x = -(ρ * x) by ring, phiNats_neg, phiNats_neg] at this
      exact this
  intro t ht0 ht1
  rcases hρ0.eq_or_lt with rfl | hρpos
  · simp [phiNats_zero]
  rcases hρ1.eq_or_lt with rfl | hρlt
  · simp
  rcases ht0.eq_or_lt with rfl | htpos
  · simp [phiNats_zero]
  have hlt_case : ∀ u : ℝ, 0 < u → u < 1 → phiNats (ρ * u) ≤ ρ ^ 2 * phiNats u := by
    intro u hu0 hu1
    let D : ℝ → ℝ := fun y =>
      ρ ^ 2 * (((1 + y) * Real.log (1 + y) + (1 - y) * Real.log (1 - y)) / 2) -
      (((1 + ρ * y) * Real.log (1 + ρ * y) + (1 - ρ * y) * Real.log (1 - ρ * y)) / 2)
    have hD_deriv : ∀ y ∈ Ico (0 : ℝ) 1,
        HasDerivAt D (ρ ^ 2 * ((Real.log (1 + y) - Real.log (1 - y)) / 2) -
          ρ * ((Real.log (1 + ρ * y) - Real.log (1 - ρ * y)) / 2)) y := by
      intro y hy
      have h1 : 0 < 1 + y := by linarith [hy.1]
      have h2 : 0 < 1 - y := by linarith [hy.2]
      have h3 : 0 < 1 + ρ * y := by nlinarith [hy.1]
      have h4 : 0 < 1 - ρ * y := by nlinarith [hy.2]
      have hd_base : ∀ (c : ℝ) (hc1 : 0 < 1 + c * y) (hc2 : 0 < 1 - c * y),
          HasDerivAt (fun z => ((1 + c * z) * Real.log (1 + c * z) +
              (1 - c * z) * Real.log (1 - c * z)) / 2)
            (c * ((Real.log (1 + c * y) - Real.log (1 - c * y)) / 2)) y := by
        intro c hc1 hc2
        have ha : HasDerivAt (fun z => 1 + c * z) c y := by
          simpa using ((hasDerivAt_id y).const_mul c).const_add (1 : ℝ)
        have hb : HasDerivAt (fun z => 1 - c * z) (-c) y := by
          simpa using ((hasDerivAt_id y).const_mul c).const_sub (1 : ℝ)
        have hd1 : HasDerivAt (fun z => (1 + c * z) * Real.log (1 + c * z))
            (c * Real.log (1 + c * y) + c) y := by
          convert ha.mul (ha.log hc1.ne') using 1; field_simp [hc1.ne']
        have hd2 : HasDerivAt (fun z => (1 - c * z) * Real.log (1 - c * z))
            (-c * Real.log (1 - c * y) - c) y := by
          convert hb.mul (hb.log hc2.ne') using 1; field_simp [hc2.ne']; ring
        convert (hd1.add hd2).div_const (2 : ℝ) using 1; ring
      have hA := (hd_base 1 (by simpa using h1) (by simpa using h2)).const_mul (ρ ^ 2)
      have hB := hd_base ρ h3 h4
      have hAB := hA.sub hB
      have hfun : ((fun z => ρ ^ 2 * (((1 + 1 * z) * Real.log (1 + 1 * z) +
          (1 - 1 * z) * Real.log (1 - 1 * z)) / 2)) -
          (fun z => ((1 + ρ * z) * Real.log (1 + ρ * z) +
          (1 - ρ * z) * Real.log (1 - ρ * z)) / 2)) = D := by
        ext z; simp only [D, Pi.sub_apply, one_mul]
      rw [hfun] at hAB
      simpa only [one_mul] using hAB
    have hD_mono : MonotoneOn D (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · intro y hy; exact (hD_deriv y ⟨hy.1, lt_of_le_of_lt hy.2 hu1⟩).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Icc] at hy
        exact (hD_deriv y ⟨hy.1.le, lt_trans hy.2 hu1⟩).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy
        have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1.le, lt_trans hy.2 hu1⟩
        rw [(hD_deriv y hy').deriv]
        have hsc := artanh_scale_le hρpos hρlt hy'.1 hy'.2
        nlinarith
    have hD0 : D 0 = 0 := by simp [D]
    have hDu := hD_mono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
    rw [hD0] at hDu
    rw [phiNats_eq_half_sum (by nlinarith) (by nlinarith), phiNats_eq_half_sum (by linarith) hu1]
    dsimp only [D] at hDu; linarith
  rcases ht1.eq_or_lt with rfl | htlt
  · -- Limit `u → 1⁻` using `phiNats_eq` and continuity of `Real.binEntropy`
    have hcont : Continuous (fun u : ℝ => ρ ^ 2 * (Real.log 2 - Real.binEntropy ((1 + u) / 2)) -
        (Real.log 2 - Real.binEntropy ((1 + ρ * u) / 2))) := by
      have h1 : Continuous (fun u : ℝ => Real.binEntropy ((1 + u) / 2)) :=
        Real.binEntropy_continuous.comp ((continuous_const.add continuous_id).div_const 2)
      have h2 : Continuous (fun u : ℝ => Real.binEntropy ((1 + ρ * u) / 2)) :=
        Real.binEntropy_continuous.comp ((continuous_const.add (continuous_const.mul continuous_id)).div_const 2)
      exact (continuous_const.mul (continuous_const.sub h1)).sub (continuous_const.sub h2)
    have hge : 0 ≤ ρ ^ 2 * (Real.log 2 - Real.binEntropy ((1 + 1) / 2)) -
        (Real.log 2 - Real.binEntropy ((1 + ρ * 1) / 2)) := by
      refine ge_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))) ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with u hu
      have h := hlt_case u hu.1 hu.2
      rw [phiNats_eq (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2]),
          phiNats_eq (by linarith [hu.1]) hu.2.le] at h
      linarith
    rw [phiNats_eq (by linarith) (by linarith), phiNats_eq (by norm_num) le_rfl]
    linarith
  · exact hlt_case t htpos htlt

/-- Bits version: `φ(ρ x) ≤ ρ² φ(x)` for `ρ ∈ [0, 1]`, `x ∈ [-1, 1]`. -/
theorem phiBits_scale_le {ρ x : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    phiBits (ρ * x) ≤ ρ ^ 2 * phiBits x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := phiNats_scale_le hρ0 hρ1 hx1 hx2
  unfold phiNats at h
  nlinarith

/-- Binary entropy tangent-line inequality in bits:
    `h(q) ≤ h(p) + (q - p) log₂((1 - p) / p)` for `p ∈ (0, 1)`, `q ∈ [0, 1]`. -/
theorem binaryEntropy_le_tangent_bits {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryEntropy q ≤ binaryEntropy p + (q - p) * log2 ((1 - p) / p) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [binaryEntropy_eq_binEntropy hq0 hq1, binaryEntropy_eq_binEntropy hp0.le hp1.le]
  have htan := InfoTheory.PaperProofs.DsbsBergerTungSumRateGap.binEntropy_le_tangent hp0 hp1 hq0 hq1
  unfold log2
  rw [Real.log_div (by linarith) hp0.ne']
  rw [show Real.binEntropy p / Real.log 2 + (q - p) * ((Real.log (1 - p) - Real.log p) / Real.log 2) =
      (Real.binEntropy p + (q - p) * (Real.log (1 - p) - Real.log p)) / Real.log 2 by ring]
  exact div_le_div_of_nonneg_right htan hlog2.le

/-- Binary KL lower bound: `KL(Bern(m) || Bern(q)) ≥ max(0, m log₂(1/q) - 1)` for `m ∈ [0, 1]`, `q ∈ (0, 1)`. -/
theorem kl_bernoulli_ge_max {m q : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    max 0 (m * log2 (1 / q) - 1) ≤
      klDivergence (ProbDist.bernoulli m hm0 hm1) (ProbDist.bernoulli q hq0.le hq1.le) := by
  have hac : AbsCont (ProbDist.bernoulli m hm0 hm1) (ProbDist.bernoulli q hq0.le hq1.le) := by
    intro b hb
    cases b <;> simp [ProbDist.bernoulli] at hb <;> linarith
  have hnn : 0 ≤ klDivergence (ProbDist.bernoulli m hm0 hm1) (ProbDist.bernoulli q hq0.le hq1.le) :=
    klDivergence_nonneg _ _ hac
  refine max_le hnn ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Expand `KL(Bern(m) || Bern(q)) = -h(m) - m log₂ q - (1 - m) log₂(1 - q)`
  have hexp : klDivergence (ProbDist.bernoulli m hm0 hm1) (ProbDist.bernoulli q hq0.le hq1.le) =
      -binaryEntropy m + m * log2 (1 / q) + (1 - m) * log2 (1 / (1 - q)) := by
    unfold klDivergence binaryEntropy negPLogP ProbDist.bernoulli
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    have h1q : 0 < 1 - q := by linarith
    have ht1 : (if m ≤ 0 then (0 : ℝ) else m * log2 (m / q)) =
        -(if m ≤ 0 then 0 else -m * log2 m) + m * log2 (1 / q) := by
      split_ifs with h
      · have hm : m = 0 := le_antisymm h hm0
        simp [hm]
      · push_neg at h
        unfold log2
        rw [Real.log_div h.ne' hq0.ne', Real.log_div one_ne_zero hq0.ne', Real.log_one]
        ring
    have ht2 : (if 1 - m ≤ 0 then (0 : ℝ) else (1 - m) * log2 ((1 - m) / (1 - q))) =
        -(if 1 - m ≤ 0 then 0 else -(1 - m) * log2 (1 - m)) + (1 - m) * log2 (1 / (1 - q)) := by
      split_ifs with h
      · have hm : 1 - m = 0 := le_antisymm h (by linarith)
        simp [hm]
      · push_neg at h
        unfold log2
        rw [Real.log_div h.ne' h1q.ne', Real.log_div one_ne_zero h1q.ne', Real.log_one]
        ring
    linarith
  rw [hexp]
  have hhm : binaryEntropy m ≤ 1 := binaryEntropy_le_one hm0 hm1
  have h1q_ge : 0 ≤ (1 - m) * log2 (1 / (1 - q)) := by
    refine mul_nonneg (by linarith) ?_
    unfold log2
    refine div_nonneg (Real.log_nonneg ?_) hlog2.le
    rw [one_le_div (by linarith)]; linarith
  linarith

/-- KL divergence is bounded by `log₂(1 + χ²)` and by `χ² / ln 2` when `P ≪ Q`. -/
theorem klDivergence_le_log2_one_add_chiSq {α : Type*} [Fintype α] (P Q : ProbDist α)
    (hac : AbsCont P Q) :
    klDivergence P Q ≤ log2 (1 + chiSqDivergence P Q) ∧
    log2 (1 + chiSqDivergence P Q) ≤ chiSqDivergence P Q / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hchi_nn : 0 ≤ chiSqDivergence P Q := by
    unfold chiSqDivergence
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs with h
    · exact le_rfl
    · push_neg at h; exact div_nonneg (sq_nonneg _) h.le
  -- `1 + χ²(P || Q) = ∑_{Q(a) > 0} P(a)² / Q(a)`
  have hchi_eq : 1 + chiSqDivergence P Q =
      ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * (P.pmf a / Q.pmf a) := by
    have h1 : ∀ a : α, (if Q.pmf a ≤ 0 then (0 : ℝ) else (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a) =
        (if P.pmf a ≤ 0 then 0 else P.pmf a * (P.pmf a / Q.pmf a)) - 2 * P.pmf a + Q.pmf a := by
      intro a
      by_cases hq : Q.pmf a ≤ 0
      · have hq0 : Q.pmf a = 0 := le_antisymm hq (Q.nonneg a)
        have hp0 : P.pmf a = 0 := hac a hq0
        simp [hq0, hp0]
      · push_neg at hq
        rw [if_neg (not_le.mpr hq)]
        by_cases hp : P.pmf a ≤ 0
        · have hp0 : P.pmf a = 0 := le_antisymm hp (P.nonneg a)
          rw [if_pos hp, hp0]; field_simp [hq.ne']; ring
        · rw [if_neg hp]; field_simp [hq.ne']; ring
    unfold chiSqDivergence
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.sum_one, Q.sum_one]
    ring
  -- By `ln(u) ≤ u - 1` applied to `u = (P(a)/Q(a)) / (1 + χ²)`:
  have h1c : 0 < 1 + chiSqDivergence P Q := by linarith
  have hkl_le : klDivergence P Q ≤ log2 (1 + chiSqDivergence P Q) := by
    suffices h : Real.log 2 * klDivergence P Q ≤ Real.log (1 + chiSqDivergence P Q) by
      unfold log2; rw [le_div_iff₀ hlog2]; linarith
    have hmul : Real.log 2 * klDivergence P Q =
        ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (P.pmf a / Q.pmf a) := by
      unfold klDivergence log2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · simp
      · field_simp [hlog2.ne']
    rw [hmul]
    have hsub : (∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (P.pmf a / Q.pmf a)) -
        Real.log (1 + chiSqDivergence P Q) ≤ 0 := by
      have hP1 : Real.log (1 + chiSqDivergence P Q) =
          ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (1 + chiSqDivergence P Q) := by
        have : ∀ a : α, (if P.pmf a ≤ 0 then (0 : ℝ) else P.pmf a * Real.log (1 + chiSqDivergence P Q)) =
            P.pmf a * Real.log (1 + chiSqDivergence P Q) := fun a => by
          split_ifs with h
          · have : P.pmf a = 0 := le_antisymm h (P.nonneg a); simp [this]
          · rfl
        simp_rw [this, ← Finset.sum_mul, P.sum_one, one_mul]
      rw [hP1, ← Finset.sum_sub_distrib]
      calc ∑ a : α, ((if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (P.pmf a / Q.pmf a)) -
              (if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (1 + chiSqDivergence P Q)))
          ≤ ∑ a : α, (if P.pmf a ≤ 0 then 0 else
              P.pmf a * ((P.pmf a / Q.pmf a) / (1 + chiSqDivergence P Q) - 1)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            split_ifs with hp
            · simp
            · push_neg at hp
              have hqpos : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg a) fun h0 =>
                hp.ne' (hac a h0.symm)
              have hratio : 0 < (P.pmf a / Q.pmf a) / (1 + chiSqDivergence P Q) := by positivity
              have hlog := Real.log_le_sub_one_of_pos hratio
              rw [Real.log_div (div_pos hp hqpos).ne' h1c.ne'] at hlog
              have := mul_le_mul_of_nonneg_left hlog hp.le
              linarith
        _ = 0 := by
            have : ∀ a : α, (if P.pmf a ≤ 0 then (0 : ℝ) else
                P.pmf a * ((P.pmf a / Q.pmf a) / (1 + chiSqDivergence P Q) - 1)) =
                (if P.pmf a ≤ 0 then 0 else P.pmf a * (P.pmf a / Q.pmf a)) /
                  (1 + chiSqDivergence P Q) - P.pmf a := fun a => by
              split_ifs with hp
              · have hp0 : P.pmf a = 0 := le_antisymm hp (P.nonneg a); simp [hp0]
              · ring
            simp_rw [this]
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hchi_eq, div_self h1c.ne', P.sum_one,
              sub_self]
    linarith
  refine ⟨hkl_le, ?_⟩
  unfold log2
  exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos h1c]) hlog2.le

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
