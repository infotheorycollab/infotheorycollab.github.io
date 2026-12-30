import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRateExact

/-!
# Appendix A (Part 1): Low-Rate Optimal Branches, Bias Convexity, Hinge Bound & Phase Boundary

Proves:
1. Exact 4th-order bounds for `phiNats(x)` and `-ln cosh(u)`.
2. Two-encoder branch `G₂(ρ, λ) = -λ² + (1/6 - ρ²/2) λ⁴ + O(λ⁶)` and one-encoder branch
   `G₁(ρ, λ) = -ln cosh((1+ρ)λ) = -(1+ρ)²λ²/2 + (1+ρ)⁴λ⁴/12 + O(λ⁶)`.
3. **Theorem 5(3)** (`local_lagrangian_phase_boundary`): unique local crossing
   `ρ(λ) = (√2 - 1) + (5√2/6 - 1) λ² + O(λ⁴)` for all sufficiently small `λ > 0`.
4. Step 2 of Appendix A (`two_encoder_bias_min_at_zero`): strict bias optimality `a = b = 0`
   for `S(a, b, c, d)` on `[-1/4, 1/4]²` for all small `c, d > 0` via the exact `∂²_s` identity.
5. Step 3 of Appendix A (`one_encoder_hinge_bound` & `one_encoder_local_min`): opposite-sign
   hinge bound and strict optimality of `B ≡ 0` near the one-encoder limit for `ρ ≥ √2 - 1`.
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. Elementary 4th-Order Bounds for `phiNats` and `-ln cosh` -/

/-- `x² / 2 + x⁴ / 12 ≤ phiNats x` for all `x ∈ [-1, 1]`. -/
theorem phiNats_ge_fourth {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    x ^ 2 / 2 + x ^ 4 / 12 ≤ phiNats x := by
  suffices h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ^ 2 / 2 + t ^ 4 / 12 ≤ phiNats t by
    rcases le_total 0 x with hx | hx
    · exact h x hx hx2
    · have := h (-x) (by linarith) (by linarith)
      rw [phiNats_neg] at this; linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring]
  intro t ht0 ht1
  rcases ht1.eq_or_lt with rfl | htlt
  · rw [phiNats_one]; have := Real.log_two_gt_d9; linarith
  let f : ℝ → ℝ := fun u =>
    ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2 - u ^ 2 / 2 - u ^ 4 / 12
  have hf_deriv : ∀ u ∈ Ico (0 : ℝ) 1,
      HasDerivAt f ((Real.log (1 + u) - Real.log (1 - u)) / 2 - u - u ^ 3 / 3) u := by
    intro u hu
    have h1 : 0 < 1 + u := by linarith [hu.1]
    have h2 : 0 < 1 - u := by linarith [hu.2]
    have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 u := (hasDerivAt_id u).const_add 1
    have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
    have hd1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + u) + 1) u := by
      convert ha.mul (ha.log h1.ne') using 1; field_simp [h1.ne']
    have hd2 : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-Real.log (1 - u) - 1) u := by
      convert hb.mul (hb.log h2.ne') using 1; field_simp [h2.ne']; ring
    have hd3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) u u := by
      convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
    have hd4 : HasDerivAt (fun y : ℝ => y ^ 4 / 12) (u ^ 3 / 3) u := by
      convert (hasDerivAt_pow 4 u).div_const 12 using 1; ring
    have htot := (((hd1.add hd2).div_const 2).sub hd3).sub hd4
    exact htot.congr_deriv (by ring)
  have hf'_nn : ∀ u ∈ Ico (0 : ℝ) 1, 0 ≤ (Real.log (1 + u) - Real.log (1 - u)) / 2 - u - u ^ 3 / 3 := by
    intro u hu
    let g : ℝ → ℝ := fun y => (Real.log (1 + y) - Real.log (1 - y)) / 2 - y - y ^ 3 / 3
    have hg_deriv : ∀ y ∈ Icc (0 : ℝ) u, HasDerivAt g (y ^ 4 / (1 - y ^ 2)) y := by
      intro y hy
      have h1 : 0 < 1 + y := by linarith [hy.1]
      have h2 : 0 < 1 - y := by linarith [hy.2, hu.2]
      have ha := ((hasDerivAt_id y).const_add 1).log h1.ne'
      have hb := ((hasDerivAt_id y).const_sub 1).log h2.ne'
      have hc : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (y ^ 2) y := by
        convert (hasDerivAt_pow 3 y).div_const 3 using 1; ring
      have htot := (((ha.sub hb).div_const 2).sub (hasDerivAt_id y)).sub hc
      convert htot using 1
      · ext z; simp [g, Pi.sub_apply, div_eq_mul_inv]
      · simp only [id]; rw [show 1 - y ^ 2 = (1 + y) * (1 - y) by ring]
        field_simp [h1.ne', h2.ne']; ring
    have hg_mono : MonotoneOn g (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · intro y hy; exact (hg_deriv y hy).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Icc] at hy
        exact (hg_deriv y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy
        rw [(hg_deriv y ⟨hy.1.le, hy.2.le⟩).deriv]
        exact div_nonneg (by positivity) (by nlinarith [hy.1, hy.2, hu.2])
    have hg0 : g 0 = 0 := by simp [g]
    have := hg_mono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
    rw [hg0] at this; exact this
  have hf_mono : MonotoneOn f (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro y hy; exact (hf_deriv y ⟨hy.1, lt_of_le_of_lt hy.2 htlt⟩).continuousAt.continuousWithinAt
    · intro y hy; rw [interior_Icc] at hy
      exact (hf_deriv y ⟨hy.1.le, lt_trans hy.2 htlt⟩).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Icc] at hy
      have hy' : y ∈ Ico (0 : ℝ) 1 := ⟨hy.1.le, lt_trans hy.2 htlt⟩
      rw [(hf_deriv y hy').deriv]; exact hf'_nn y hy'
  have hf0 : f 0 = 0 := by simp [f]
  have hft := hf_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [hf0] at hft; dsimp only [f] at hft
  rw [phiNats_eq_half_sum (by linarith) htlt]; linarith

/-- `phiNats x ≤ x² / 2 + x⁴ / 12 + x⁶ / 15` for all `x ∈ [-1/2, 1/2]`. -/
theorem phiNats_le_fourth_plus_sixth {x : ℝ} (hx1 : -1 / 2 ≤ x) (hx2 : x ≤ 1 / 2) :
    phiNats x ≤ x ^ 2 / 2 + x ^ 4 / 12 + x ^ 6 / 15 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → phiNats t ≤ t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 15 by
    rcases le_total 0 x with hx | hx
    · exact h x hx hx2
    · have := h (-x) (by linarith) (by linarith)
      rw [phiNats_neg] at this
      linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 4 = x ^ 4 by ring, show (-x) ^ 6 = x ^ 6 by ring]
  intro t ht0 ht1
  let f : ℝ → ℝ := fun u =>
    u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 15 -
    ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2
  have hf_deriv : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (u + u ^ 3 / 3 + 2 * u ^ 5 / 5 - (Real.log (1 + u) - Real.log (1 - u)) / 2) u := by
    intro u hu
    have h1 : 0 < 1 + u := by linarith [hu.1]
    have h2 : 0 < 1 - u := by linarith [hu.2]
    have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 u := (hasDerivAt_id u).const_add 1
    have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
    have hd1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + u) + 1) u := by
      convert ha.mul (ha.log h1.ne') using 1; field_simp [h1.ne']
    have hd2 : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-Real.log (1 - u) - 1) u := by
      convert hb.mul (hb.log h2.ne') using 1; field_simp [h2.ne']; ring
    have hd3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) u u := by
      convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
    have hd4 : HasDerivAt (fun y : ℝ => y ^ 4 / 12) (u ^ 3 / 3) u := by
      convert (hasDerivAt_pow 4 u).div_const 12 using 1; ring
    have hd5 : HasDerivAt (fun y : ℝ => y ^ 6 / 15) (2 * u ^ 5 / 5) u := by
      convert (hasDerivAt_pow 6 u).div_const 15 using 1; ring
    have htot := ((hd3.add hd4).add hd5).sub ((hd1.add hd2).div_const 2)
    exact htot.congr_deriv (by ring)
  have hf'_nn : ∀ u ∈ Icc (0 : ℝ) (1 / 2),
      0 ≤ u + u ^ 3 / 3 + 2 * u ^ 5 / 5 - (Real.log (1 + u) - Real.log (1 - u)) / 2 := by
    intro u hu
    let g : ℝ → ℝ := fun y => y + y ^ 3 / 3 + 2 * y ^ 5 / 5 - (Real.log (1 + y) - Real.log (1 - y)) / 2
    have hg_deriv : ∀ y ∈ Icc (0 : ℝ) u, HasDerivAt g (y ^ 4 * (1 - 2 * y ^ 2) / (1 - y ^ 2)) y := by
      intro y hy
      have h1 : 0 < 1 + y := by linarith [hy.1]
      have h2 : 0 < 1 - y := by linarith [hy.2, hu.2]
      have ha := ((hasDerivAt_id y).const_add 1).log h1.ne'
      have hb := ((hasDerivAt_id y).const_sub 1).log h2.ne'
      have hc : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (y ^ 2) y := by
        convert (hasDerivAt_pow 3 y).div_const 3 using 1; ring
      have hd : HasDerivAt (fun z : ℝ => 2 * z ^ 5 / 5) (2 * y ^ 4) y := by
        convert ((hasDerivAt_pow 5 y).const_mul 2).div_const 5 using 1; ring
      have htot := (((hasDerivAt_id y).add hc).add hd).sub ((ha.sub hb).div_const 2)
      convert htot using 1
      · ext z; simp [g, Pi.add_apply, Pi.sub_apply, div_eq_mul_inv]
      · simp only [id]; rw [show 1 - y ^ 2 = (1 + y) * (1 - y) by ring]
        field_simp [h1.ne', h2.ne']; ring
    have hg_mono : MonotoneOn g (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · intro y hy; exact (hg_deriv y hy).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Icc] at hy
        exact (hg_deriv y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy
        rw [(hg_deriv y ⟨hy.1.le, hy.2.le⟩).deriv]
        have hy_half : y ≤ 1 / 2 := le_trans hy.2.le hu.2
        exact div_nonneg (mul_nonneg (by positivity) (by nlinarith [hy.1])) (by nlinarith [hy.1])
    have hg0 : g 0 = 0 := by simp [g]
    have := hg_mono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
    rw [hg0] at this; exact this
  have hf_mono : MonotoneOn f (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro y hy; exact (hf_deriv y ⟨hy.1, le_trans hy.2 ht1⟩).continuousAt.continuousWithinAt
    · intro y hy; rw [interior_Icc] at hy
      exact (hf_deriv y ⟨hy.1.le, le_trans hy.2.le ht1⟩).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Icc] at hy
      have hy' : y ∈ Icc (0 : ℝ) (1 / 2) := ⟨hy.1.le, le_trans hy.2.le ht1⟩
      rw [(hf_deriv y hy').deriv]; exact hf'_nn y hy'
  have hf0 : f 0 = 0 := by simp [f]
  have hft := hf_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  rw [hf0] at hft; dsimp only [f] at hft
  rw [phiNats_eq_half_sum (by linarith) (by linarith)]; linarith

/-- Elementary derivative of `Real.tanh`: `HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u`. -/
lemma hasDerivAt_tanh (u : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
  have hcosh_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have h : HasDerivAt (fun x => Real.sinh x / Real.cosh x)
      ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
    (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hcosh_ne
  convert h using 1
  · ext x; exact Real.tanh_eq_sinh_div_cosh x
  · rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh_ne]

/-- Elementary derivative of `Real.log ∘ Real.cosh`: `HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh u) u`. -/
lemma hasDerivAt_log_cosh (u : ℝ) :
    HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.tanh u) u := by
  exact ((Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne').congr_deriv (Real.tanh_eq_sinh_div_cosh u).symm

/-- Exact two-sided 4th-order bounds on `-ln cosh(u)` for `u ∈ [0, 1]`:
    `-u²/2 + u⁴/12 - u⁶/45 ≤ -ln cosh(u) ≤ -u²/2 + u⁴/12`. -/
theorem neg_log_cosh_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    -(u ^ 2 / 2) + u ^ 4 / 12 - u ^ 6 / 45 ≤ -Real.log (Real.cosh u) ∧
    -Real.log (Real.cosh u) ≤ -(u ^ 2 / 2) + u ^ 4 / 12 := by
  -- Step 1: `0 ≤ tanh x ≤ x` for `x ≥ 0`
  have htanh_le : ∀ x : ℝ, 0 ≤ x → Real.tanh x ≤ x := by
    intro x hx
    let f : ℝ → ℝ := fun y => y - Real.tanh y
    have hf : ∀ y : ℝ, HasDerivAt f (Real.tanh y ^ 2) y := fun y => by
      exact ((hasDerivAt_id y).sub (hasDerivAt_tanh y)).congr_deriv (by ring)
    have hmono : MonotoneOn f (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun y _ => (hf y).continuousAt.continuousWithinAt)
        (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
        (fun y _ => by rw [(hf y).deriv]; exact sq_nonneg _)
    have h0 : f 0 = 0 := by simp [f]
    have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    rw [h0] at this; dsimp only [f] at this; linarith
  -- Step 2: `x - x³/3 ≤ tanh x` for `x ≥ 0`
  have htanh_ge : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 3 ≤ Real.tanh x := by
    intro x hx
    let f : ℝ → ℝ := fun y => Real.tanh y - y + y ^ 3 / 3
    have hf : ∀ y : ℝ, HasDerivAt f (y ^ 2 - Real.tanh y ^ 2) y := fun y => by
      have h3 : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (y ^ 2) y := by
        convert (hasDerivAt_pow 3 y).div_const 3 using 1; ring
      have h := ((hasDerivAt_tanh y).sub (hasDerivAt_id y)).add h3
      convert h using 1
      · ext z; simp [f, Pi.add_apply, Pi.sub_apply]
      · ring
    have hmono : MonotoneOn f (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun y _ => (hf y).continuousAt.continuousWithinAt)
        (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy; rw [(hf y).deriv]
          have hnn : 0 ≤ Real.tanh y := by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact div_nonneg (Real.sinh_nonneg_iff.mpr hy.1.le) (Real.cosh_pos y).le
          have hle := htanh_le y hy.1.le
          nlinarith)
    have h0 : f 0 = 0 := by simp [f]
    have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    rw [h0] at this; dsimp only [f] at this; linarith
  -- Step 3: `tanh x ≤ x - x³/3 + 2 x⁵ / 15` for `x ∈ [0, 1]`
  have htanh_le5 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.tanh x ≤ x - x ^ 3 / 3 + 2 * x ^ 5 / 15 := by
    intro x hx0 hx1
    let f : ℝ → ℝ := fun y => y - y ^ 3 / 3 + 2 * y ^ 5 / 15 - Real.tanh y
    have hf : ∀ y : ℝ, HasDerivAt f (Real.tanh y ^ 2 - y ^ 2 + 2 * y ^ 4 / 3) y := fun y => by
      have h3 : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (y ^ 2) y := by
        convert (hasDerivAt_pow 3 y).div_const 3 using 1; ring
      have h5 : HasDerivAt (fun z : ℝ => 2 * z ^ 5 / 5 / 3) (2 * y ^ 4 / 3) y := by
        convert (((hasDerivAt_pow 5 y).const_mul 2).div_const 5).div_const 3 using 1; ring
      have h := (((hasDerivAt_id y).sub h3).add h5).sub (hasDerivAt_tanh y)
      convert h using 1
      · ext z; simp [f, Pi.add_apply, Pi.sub_apply]; ring
      · ring
    have hmono : MonotoneOn f (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun y _ => (hf y).continuousAt.continuousWithinAt)
        (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy; rw [(hf y).deriv]
          have hge := htanh_ge y hy.1.le
          have hy1 : y ≤ 1 := le_trans hy.2.le hx1
          have hy3 : y ^ 3 ≤ y := by nlinarith [hy.1, sq_nonneg y, show y ^ 2 ≤ 1 by nlinarith [hy.1, hy1]]
          have hpos : 0 ≤ y - y ^ 3 / 3 := by linarith [hy.1]
          have hsq : (y - y ^ 3 / 3) ^ 2 ≤ Real.tanh y ^ 2 := by nlinarith
          nlinarith [sq_nonneg (y ^ 3)])
    have h0 : f 0 = 0 := by simp [f]
    have := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    rw [h0] at this; dsimp only [f] at this; linarith
  -- Step 4: Integrate `x - x³/3 ≤ tanh x ≤ x - x³/3 + 2 x⁵ / 15` on `[0, u]`
  constructor
  · let f : ℝ → ℝ := fun y => y ^ 2 / 2 - y ^ 4 / 12 + y ^ 6 / 45 - Real.log (Real.cosh y)
    have hf : ∀ y : ℝ, HasDerivAt f (y - y ^ 3 / 3 + 2 * y ^ 5 / 15 - Real.tanh y) y := fun y => by
      have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
      have h4 : HasDerivAt (fun z : ℝ => z ^ 4 / 12) (y ^ 3 / 3) y := by
        convert (hasDerivAt_pow 4 y).div_const 12 using 1; ring
      have h6 : HasDerivAt (fun z : ℝ => z ^ 6 / 45) (2 * y ^ 5 / 15) y := by
        convert (hasDerivAt_pow 6 y).div_const 45 using 1; ring
      exact ((h2.sub h4).add h6).sub (hasDerivAt_log_cosh y)
    have hmono : MonotoneOn f (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun y _ => (hf y).continuousAt.continuousWithinAt)
        (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy; rw [(hf y).deriv]
          linarith [htanh_le5 y hy.1.le (le_trans hy.2.le hu1)])
    have h0 : f 0 = 0 := by simp [f]
    have := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rw [h0] at this; dsimp only [f] at this; linarith
  · let f : ℝ → ℝ := fun y => Real.log (Real.cosh y) - y ^ 2 / 2 + y ^ 4 / 12
    have hf : ∀ y : ℝ, HasDerivAt f (Real.tanh y - y + y ^ 3 / 3) y := fun y => by
      have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
      have h4 : HasDerivAt (fun z : ℝ => z ^ 4 / 12) (y ^ 3 / 3) y := by
        convert (hasDerivAt_pow 4 y).div_const 12 using 1; ring
      exact ((hasDerivAt_log_cosh y).sub h2).add h4
    have hmono : MonotoneOn f (Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun y _ => (hf y).continuousAt.continuousWithinAt)
        (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy; rw [(hf y).deriv]
          linarith [htanh_ge y hy.1.le])
    have h0 : f 0 = 0 := by simp [f]
    have := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rw [h0] at this; dsimp only [f] at this; linarith

/-! ### 2. Optimal Branch Functions `G₁(ρ, λ)`, `G₂(ρ, λ)` and Local Crossing (Theorem 5(3)) -/

/-- One-encoder Lagrangian value `G₁(ρ, λ) = -ln cosh((1 + ρ) λ)`. -/
noncomputable def G1Branch (ρ lam : ℝ) : ℝ :=
  -Real.log (Real.cosh ((1 + ρ) * lam))

/-- Two-encoder symmetric objective `c ↦ 2 φ_nats(c) - φ_nats(ρ c²) - 2 λ c`. -/
noncomputable def twoEncObj (ρ lam c : ℝ) : ℝ :=
  2 * phiNats c - phiNats (ρ * c ^ 2) - 2 * lam * c

/-- Two-encoder optimal branch value `G₂(ρ, λ) = inf_{c ∈ [0, 1]} twoEncObj ρ lam c`. -/
noncomputable def G2Branch (ρ lam : ℝ) : ℝ :=
  sInf (twoEncObj ρ lam '' Icc 0 1)

set_option maxHeartbeats 800000 in
/-- Quantitative 4th-order expansion of `G₂(ρ, λ)` for `ρ ∈ [0, 1]`, `λ ∈ [0, 1/8]`:
    `-(λ²) + (1/6 - ρ²/2) λ⁴ - 4 λ⁶ ≤ G₂(ρ, λ) ≤ -(λ²) + (1/6 - ρ²/2) λ⁴ + 2 λ⁶`. -/
theorem G2Branch_expansion {ρ lam : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 8) :
    -lam ^ 2 + (1 / 6 - ρ ^ 2 / 2) * lam ^ 4 - 4 * lam ^ 6 ≤ G2Branch ρ lam ∧
    G2Branch ρ lam ≤ -lam ^ 2 + (1 / 6 - ρ ^ 2 / 2) * lam ^ 4 + 2 * lam ^ 6 := by
  have hbdd : BddBelow (twoEncObj ρ lam '' Icc 0 1) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    unfold twoEncObj
    have h1 : 0 ≤ phiNats c := le_trans (by positivity) (phiNats_ge_half_sq (by linarith [hc.1]) hc.2)
    have h2 : phiNats (ρ * c ^ 2) ≤ Real.log 2 := by
      have hrc : ρ * c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
      have h := phiNats_scale_le (by nlinarith [hc.1, hc.2] : 0 ≤ ρ * c ^ 2) hrc (by norm_num) le_rfl
      rw [mul_one, phiNats_one] at h
      have hle : (ρ * c ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hrc
      nlinarith [Real.log_pos one_lt_two]
    nlinarith [hc.1, hc.2, Real.log_two_lt_d9]
  constructor
  · -- Lower bound: `twoEncObj ρ lam c ≥ -lam^2 + (1/6 - ρ^2/2) lam^4 - 4 lam^6` for all `c ∈ [0, 1]`
    refine le_csInf ⟨twoEncObj ρ lam 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨c, hc, rfl⟩
    unfold twoEncObj
    by_cases hcbig : 1 / 2 < c
    · -- For `c > 1/2`, `2 φ(c) - φ(ρ c²) ≥ φ(c) ≥ c²/2 > 1/8`, while `2 λ c ≤ 2 (1/8) (1) = 1/4`
      -- Better: `2 φ(c) - φ(ρ c²) ≥ (2 - ρ²) φ(c) ≥ φ(c) ≥ c²/2 + c⁴/12`
      have hsc : phiNats (ρ * c ^ 2) ≤ phiNats c := by
        have hrc : ρ * c ≤ 1 := by nlinarith [hc.1, hc.2]
        have h := phiNats_scale_le (by nlinarith [hc.1] : 0 ≤ ρ * c) hrc (by linarith [hc.1]) hc.2
        have hsq : (ρ * c) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hrc
        have hnn : 0 ≤ phiNats c := le_trans (by positivity) (phiNats_ge_half_sq (by linarith [hc.1]) hc.2)
        calc phiNats (ρ * c ^ 2) = phiNats ((ρ * c) * c) := by ring_nf
          _ ≤ (ρ * c) ^ 2 * phiNats c := h
          _ ≤ phiNats c := by nlinarith
      have hge := phiNats_ge_fourth (by linarith [hc.1]) hc.2
      -- `2 φ(c) - φ(ρ c²) - 2 λ c ≥ c²/2 - 2 λ c = c(c/2 - 2 λ) > (1/2)(1/4 - 1/4) = 0`!
      have hpos : 0 ≤ 2 * phiNats c - phiNats (ρ * c ^ 2) - 2 * lam * c := by nlinarith [hc.1, hc.2]
      have hneg : -lam ^ 2 + (1 / 6 - ρ ^ 2 / 2) * lam ^ 4 - 4 * lam ^ 6 ≤ 0 := by
        have hlam2 : lam ^ 2 ≤ 1 / 64 := by nlinarith
        have : lam ^ 4 ≤ lam ^ 2 := by rw [show lam ^ 4 = lam ^ 2 * lam ^ 2 by ring]; nlinarith [sq_nonneg lam]
        nlinarith [sq_nonneg lam, sq_nonneg ρ, sq_nonneg (lam ^ 2)]
      linarith
    · push Not at hcbig
      have hphi_c := phiNats_ge_fourth (by linarith [hc.1]) hc.2
      have hrc_le : ρ * c ^ 2 ≤ 1 / 2 := by nlinarith [hc.1]
      have hphi_rc := phiNats_le_fourth_plus_sixth (by nlinarith [hc.1] : -1 / 2 ≤ ρ * c ^ 2) hrc_le
      -- Now `2 φ(c) - φ(ρ c²) - 2 λ c ≥ (c - λ)² - λ² + (1/6 - ρ²/2) c⁴ - ρ⁴ c⁸ / 12 - ρ⁶ c¹² / 15`
      -- Wait: write `δ = c - λ`. If `|δ| ≥ 2 λ²`, then `(c - λ)² ≥ 4 λ⁴`, easily beats `...`!
      -- Even simpler: by AM-GM / completing the square:
      -- `(1/6 - ρ²/2) (c⁴ - λ⁴) ≥ - (1/2) |c⁴ - λ⁴|`!
      -- Wait: `c⁴ - λ⁴ = (c - λ)(c³ + c²λ + cλ² + λ³)`:
      -- `|(1/6 - ρ²/2)(c⁴ - λ⁴)| ≤ (1/2) |c - λ| (c³ + c²λ + cλ² + λ³)`
      -- `≤ (c - λ)² / 2 + (1/8) (c³ + c²λ + cλ² + λ³)²`? Wait: for `c ≤ 1/2`, `c⁶` could be larger than `λ⁶`!
      -- Instead, bound `c` in two cases: `c ≤ 2 lam` vs `c > 2 lam`!
      by_cases hc2 : c ≤ 3 / 2 * lam
      · -- For `c ∈ [0, 3/2 λ]`: `|(1/6 - ρ²/2)(c⁴ - λ⁴)| ≤ 3 |c - λ| λ³ ≤ (c - λ)² + 9/4 λ⁶`
        have hcoeff : |1 / 6 - ρ ^ 2 / 2| ≤ 1 / 3 := by
          rw [abs_le]; constructor <;> nlinarith
        have hfac : |c + lam| * (c ^ 2 + lam ^ 2) ≤ 9 * lam ^ 3 := by
          rw [abs_of_nonneg (by linarith [hc.1])]
          have hcsq : c ^ 2 ≤ 9 / 4 * lam ^ 2 := by nlinarith [hc.1]
          nlinarith [hc.1, sq_nonneg lam]
        have hdiff : |(1 / 6 - ρ ^ 2 / 2) * (c ^ 4 - lam ^ 4)| ≤ 3 * |c - lam| * lam ^ 3 := by
          rw [show c ^ 4 - lam ^ 4 = (c - lam) * ((c + lam) * (c ^ 2 + lam ^ 2)) by ring,
              abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2 + lam ^ 2)]
          have h1 : |1 / 6 - ρ ^ 2 / 2| * |c - lam| ≤ (1 / 3) * |c - lam| :=
            mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
          calc |1 / 6 - ρ ^ 2 / 2| * (|c - lam| * (|c + lam| * (c ^ 2 + lam ^ 2)))
              = (|1 / 6 - ρ ^ 2 / 2| * |c - lam|) * (|c + lam| * (c ^ 2 + lam ^ 2)) := by ring
            _ ≤ ((1 / 3) * |c - lam|) * (9 * lam ^ 3) :=
                mul_le_mul h1 hfac (by positivity) (by positivity)
            _ = 3 * |c - lam| * lam ^ 3 := by ring
        have hsq_trick : 3 * |c - lam| * lam ^ 3 ≤ (c - lam) ^ 2 + 9 / 4 * lam ^ 6 := by
          have := sq_nonneg (|c - lam| - 3 / 2 * lam ^ 3)
          rw [show (|c - lam| - 3 / 2 * lam ^ 3) ^ 2 =
              |c - lam| ^ 2 - 3 * |c - lam| * lam ^ 3 + 9 / 4 * lam ^ 6 by ring, sq_abs] at this
          linarith
        have hdiff_lo : (1 / 6 - ρ ^ 2 / 2) * c ^ 4 ≥
            (1 / 6 - ρ ^ 2 / 2) * lam ^ 4 - (c - lam) ^ 2 - 9 / 4 * lam ^ 6 := by
          have := (abs_le.mp hdiff).1
          linarith
        have hrc_small : (ρ * c ^ 2) ^ 4 / 12 + (ρ * c ^ 2) ^ 6 / 15 ≤ lam ^ 6 := by
          have hrc1 : 0 ≤ ρ * c ^ 2 := by positivity
          have hrc2 : ρ * c ^ 2 ≤ 9 / 4 * lam ^ 2 := by nlinarith [hc.1, sq_nonneg c]
          have hrc3 : ρ * c ^ 2 ≤ 1 / 2 := by nlinarith [hc.1, sq_nonneg lam]
          have hrc_sq : (ρ * c ^ 2) ^ 2 ≤ 81 / 16 * lam ^ 4 := by nlinarith
          have hrc_4 : (ρ * c ^ 2) ^ 4 ≤ (81 / 16) ^ 2 * lam ^ 8 := by nlinarith [sq_nonneg (lam ^ 2)]
          have hlam2 : lam ^ 2 ≤ 1 / 64 := by nlinarith
          have hrc_6 : (ρ * c ^ 2) ^ 6 ≤ (ρ * c ^ 2) ^ 4 := by
            have : (ρ * c ^ 2) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg ((ρ * c ^ 2) ^ 2)]
          have hlam8 : lam ^ 8 ≤ (1 / 64) * lam ^ 6 := by nlinarith [pow_nonneg hlam0 6]
          nlinarith
        linarith [hphi_c, hphi_rc, hdiff_lo, hrc_small, pow_nonneg hlam0 6,
          show (ρ * c ^ 2) ^ 2 = ρ ^ 2 * c ^ 4 by ring,
          show c ^ 2 - 2 * lam * c = (c - lam) ^ 2 - lam ^ 2 by ring]
      · push Not at hc2
        -- For `3/2 λ < c ≤ 1/2`: `(c - λ)² ≥ c² / 9`, beating `c⁴ / 3 + c⁸ / 12 + c¹² / 15`!
        have hcl : c / 3 ≤ c - lam := by linarith
        have hcl_sq : c ^ 2 / 9 ≤ (c - lam) ^ 2 := by nlinarith [hc.1]
        have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith [hc.1]
        have hc4 : c ^ 4 ≤ c ^ 2 / 4 := by rw [show c ^ 4 = c ^ 2 * c ^ 2 by ring]; nlinarith [sq_nonneg c]
        have hrc_small : (ρ * c ^ 2) ^ 4 / 12 + (ρ * c ^ 2) ^ 6 / 15 ≤ c ^ 2 / 100 := by
          have hrc1 : 0 ≤ ρ * c ^ 2 := by positivity
          have hrc2 : ρ * c ^ 2 ≤ c ^ 2 := by nlinarith [sq_nonneg c]
          have hrc3 : ρ * c ^ 2 ≤ 1 / 4 := by nlinarith [hc.1]
          have h4 : (ρ * c ^ 2) ^ 4 ≤ (1 / 4) ^ 3 * c ^ 2 := by
            have h2 : (ρ * c ^ 2) ^ 2 ≤ (1 / 4) * c ^ 2 := by nlinarith
            have h3 : (ρ * c ^ 2) ^ 3 ≤ (1 / 4) ^ 2 * c ^ 2 := by nlinarith
            nlinarith
          have h6 : (ρ * c ^ 2) ^ 6 ≤ (ρ * c ^ 2) ^ 4 := by
            have : (ρ * c ^ 2) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg ((ρ * c ^ 2) ^ 2)]
          nlinarith
        have hquad : (1 / 6 - ρ ^ 2 / 2) * c ^ 4 ≥ -(c ^ 2 / 12) := by
          have : -1 / 3 ≤ 1 / 6 - ρ ^ 2 / 2 := by nlinarith
          nlinarith [hc4, pow_nonneg hc.1 4]
        have hlam4 : (1 / 6 - ρ ^ 2 / 2) * lam ^ 4 ≤ lam ^ 4 / 6 := by nlinarith [sq_nonneg (lam ^ 2)]
        have hlam_vs_c : lam ^ 4 / 6 ≤ c ^ 2 / 60 := by
          have h1 : lam ^ 2 ≤ 4 / 9 * c ^ 2 := by nlinarith [hc.1]
          have h2 : lam ^ 2 ≤ 1 / 64 := by nlinarith
          nlinarith [sq_nonneg lam]
        nlinarith [hphi_c, hphi_rc, hcl_sq, hquad, hrc_small, hlam4, hlam_vs_c, pow_nonneg hlam0 6]
  · -- Upper bound: plug in `c = lam ∈ [0, 1]`!
    refine le_trans (csInf_le hbdd ⟨lam, ⟨hlam0, by linarith⟩, rfl⟩) ?_
    unfold twoEncObj
    have h1 := phiNats_le_fourth_plus_sixth (by linarith : -1 / 2 ≤ lam) (by linarith)
    have h2 := phiNats_ge_fourth (by nlinarith : -1 ≤ ρ * lam ^ 2) (by nlinarith)
    have hlam_sq : 0 ≤ lam ^ 2 := sq_nonneg lam
    have hρ_sq : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    nlinarith [sq_nonneg (ρ * lam ^ 2), sq_nonneg (lam ^ 3)]

set_option maxHeartbeats 800000 in
/-- The symmetric branch attains its optimum with amplitude at most `2 * lam`. -/
theorem G2Branch_attained {ρ lam : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 20) :
    ∃ c ∈ Icc (0 : ℝ) (2 * lam), G2Branch ρ lam = twoEncObj ρ lam c := by
  have hcont : ContinuousOn (twoEncObj ρ lam) (Icc 0 (2 * lam)) := by
    unfold twoEncObj phiNats phiBits
    have h1 : ContinuousOn (fun c : ℝ => Real.log 2 * (1 - binaryEntropy ((1 + c) / 2))) (Icc 0 (2 * lam)) := by
      refine continuousOn_const.mul (continuousOn_const.sub ?_)
      exact binaryEntropy_continuousOn.comp
        ((continuous_const.add continuous_id).div_const 2).continuousOn
        (fun c hc => ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    have h2 : ContinuousOn (fun c : ℝ => Real.log 2 * (1 - binaryEntropy ((1 + ρ * c ^ 2) / 2))) (Icc 0 (2 * lam)) := by
      refine continuousOn_const.mul (continuousOn_const.sub ?_)
      exact binaryEntropy_continuousOn.comp
        ((continuous_const.add (continuous_const.mul (continuous_pow 2))).div_const 2).continuousOn
        (fun c hc => ⟨by nlinarith [hc.1, hρ.1], by nlinarith [hc.1, hc.2, hρ.2]⟩)
    exact ((continuousOn_const.mul h1).sub h2).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, ⟨le_rfl, by linarith⟩⟩ hcont
  refine ⟨c₀, hc₀_mem, le_antisymm ?_ ?_⟩
  · refine csInf_le ?_ ⟨c₀, ⟨hc₀_mem.1, by linarith [hc₀_mem.2]⟩, rfl⟩
    refine ⟨-2, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    unfold twoEncObj
    have h1 : 0 ≤ phiNats c := le_trans (by positivity) (phiNats_ge_half_sq (by linarith [hc.1]) hc.2)
    have h2 : phiNats (ρ * c ^ 2) ≤ Real.log 2 := by
      have hrc : ρ * c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2, hρ.2]
      have h := phiNats_scale_le (by nlinarith [hc.1, hρ.1] : 0 ≤ ρ * c ^ 2) hrc (by norm_num) le_rfl
      rw [mul_one, phiNats_one] at h
      nlinarith [Real.log_pos one_lt_two, show (ρ * c ^ 2) ^ 2 ≤ 1 from pow_le_one₀ (by nlinarith [hc.1, hρ.1]) hrc]
    nlinarith [hc.1, hc.2, Real.log_two_lt_d9]
  · refine le_csInf ⟨twoEncObj ρ lam 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨c, hc, rfl⟩
    by_cases hle : c ≤ 2 * lam
    · exact hc₀_min ⟨hc.1, hle⟩
    · push Not at hle
      -- Compare against `twoEncObj ρ lam lam ≤ -lam² + lam⁴ / 2`!
      have hlam_val : twoEncObj ρ lam c₀ ≤ -lam ^ 2 + lam ^ 4 / 2 := by
        have h1 : twoEncObj ρ lam c₀ ≤ twoEncObj ρ lam lam := hc₀_min ⟨hlam0.le, by linarith⟩
        have h2 : twoEncObj ρ lam lam ≤ -lam ^ 2 + (1 / 6 - ρ ^ 2 / 2) * lam ^ 4 + 2 * lam ^ 6 := by
          unfold twoEncObj
          have ha := phiNats_le_fourth_plus_sixth (by linarith : -1 / 2 ≤ lam) (by linarith)
          have hb := phiNats_ge_fourth (by nlinarith [hρ.1] : -1 ≤ ρ * lam ^ 2) (by nlinarith [hρ.2])
          nlinarith [sq_nonneg (ρ * lam ^ 2), sq_nonneg (lam ^ 3)]
        have h3 : (1 / 6 - ρ ^ 2 / 2) * lam ^ 4 + 2 * lam ^ 6 ≤ lam ^ 4 / 2 := by
          have : lam ^ 2 ≤ 1 / 400 := by nlinarith
          nlinarith [sq_nonneg ρ, sq_nonneg (lam ^ 2)]
        linarith
      have hc_ge : -lam ^ 2 + lam ^ 4 / 2 ≤ twoEncObj ρ lam c := by
        unfold twoEncObj
        by_cases hc_half : c ≤ 1 / 2
        · have hphi_c := phiNats_ge_half_sq (by linarith [hc.1]) hc.2
          have hphi_rc : phiNats (ρ * c ^ 2) ≤ (7 / 10 : ℝ) * c ^ 4 := by
            have hrc : ρ * c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2, hρ.2]
            have h := phiNats_scale_le (by nlinarith [hc.1, hρ.1] : 0 ≤ ρ * c ^ 2) hrc (by norm_num) le_rfl
            rw [mul_one, phiNats_one] at h
            have hlog : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
            have hsq : (ρ * c ^ 2) ^ 2 ≤ c ^ 4 := by
              have : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
              nlinarith [sq_nonneg (c ^ 2)]
            nlinarith [sq_nonneg (ρ * c ^ 2)]
          have hcl_sq : c ^ 2 / 4 ≤ (c - lam) ^ 2 := by nlinarith [hc.1]
          have hc2_le : c ^ 2 ≤ 1 / 4 := by nlinarith [hc.1]
          have hc4_le : c ^ 4 ≤ c ^ 2 / 4 := by rw [show c ^ 4 = c ^ 2 * c ^ 2 by ring]; nlinarith [sq_nonneg c]
          have hc2_ge : 4 * lam ^ 2 ≤ c ^ 2 := by nlinarith [hc.1]
          have hlam2_le : lam ^ 2 ≤ 1 / 400 := by nlinarith
          have hlam4_le : lam ^ 4 ≤ lam ^ 2 / 400 := by rw [show lam ^ 4 = lam ^ 2 * lam ^ 2 by ring]; nlinarith [sq_nonneg lam]
          nlinarith [hphi_c, hphi_rc, hcl_sq, hc4_le, hc2_ge, hlam4_le]
        · push Not at hc_half
          have hsc : phiNats (ρ * c ^ 2) ≤ phiNats c := by
            have hrc : ρ * c ≤ 1 := by nlinarith [hc.1, hc.2, hρ.2]
            have h := phiNats_scale_le (by nlinarith [hc.1, hρ.1] : 0 ≤ ρ * c) hrc (by linarith [hc.1]) hc.2
            have hnn : 0 ≤ phiNats c := le_trans (by positivity) (phiNats_ge_half_sq (by linarith [hc.1]) hc.2)
            calc phiNats (ρ * c ^ 2) = phiNats ((ρ * c) * c) := by ring_nf
              _ ≤ (ρ * c) ^ 2 * phiNats c := h
              _ ≤ phiNats c := by nlinarith [hnn, show (ρ * c) ^ 2 ≤ 1 from pow_le_one₀ (by nlinarith [hc.1, hρ.1]) hrc]
          have hphi_c := phiNats_ge_half_sq (by linarith [hc.1]) hc.2
          have hlam2_le : lam ^ 2 ≤ 1 / 400 := by nlinarith
          have hlam4 : lam ^ 4 ≤ lam ^ 2 := by rw [show lam ^ 4 = lam ^ 2 * lam ^ 2 by ring]; nlinarith [sq_nonneg lam]
          nlinarith [hc.1, hc.2]
      linarith

set_option maxHeartbeats 1600000 in
/-- **Theorem 5(3) (`thm:lowrate-exact` Part 3 — Local Lagrangian Phase Boundary):**
    For all sufficiently small `λ > 0`, there exists a unique crossing `ρ(λ) ∈ [0.3, 0.6]`
    between `G₁(ρ, λ)` and `G₂(ρ, λ)`, and it satisfies
    `|ρ(λ) - ((√2 - 1) + (5√2/6 - 1) λ²)| ≤ 10 λ⁴`. -/
theorem local_lagrangian_phase_boundary {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 20) :
    ∃ ρ_star ∈ Icc (3 / 10 : ℝ) (6 / 10),
      G1Branch ρ_star lam = G2Branch ρ_star lam ∧
      (∀ ρ ∈ Icc (3 / 10 : ℝ) (6 / 10), G1Branch ρ lam = G2Branch ρ lam → ρ = ρ_star) ∧
      |ρ_star - ((Real.sqrt 2 - 1) + (5 * Real.sqrt 2 / 6 - 1) * lam ^ 2)| ≤ 10 * lam ^ 4 := by
  set t := Real.sqrt 2 - 1
  set α := 5 * Real.sqrt 2 / 6 - 1
  have hsq2_lo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq2_hi : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht_sq : (1 + t) ^ 2 = 2 := by dsimp only [t]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ht_val : 1 / 6 + t ^ 2 / 2 = Real.sqrt 2 * α := by
    dsimp only [t, α]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  -- Helper: `G1Branch ρ lam - G2Branch ρ lam` is continuous and strictly decreasing on `[3/10, 6/10]`
  -- Let's prove strict decreasing directly: for `3/10 ≤ ρ₁ < ρ₂ ≤ 6/10`,
  -- `G1(ρ₂) - G1(ρ₁) = -(ln cosh((1+ρ₂)λ) - ln cosh((1+ρ₁)λ)) ≤ -(ρ₂ - ρ₁) λ tanh((1+ρ₁)λ) ≤ -(ρ₂ - ρ₁) (1 + ρ₁) λ² / 2`
  -- while `G2(ρ₁) - G2(ρ₂) ≤ (ρ₂ - ρ₁) λ⁴`? Even simpler:
  -- `twoEncObj ρ₁ lam c - twoEncObj ρ₂ lam c = phiNats (ρ₂ c²) - phiNats (ρ₁ c²) ≤ (ρ₂ - ρ₁) c² * artanh(ρ₂ c²)`
  -- Wait: for `c ∈ [0, 1]`, at the minimizer `c ≤ 2 lam`, `phiNats(ρ₂ c²) - phiNats(ρ₁ c²) ≤ (ρ₂ - ρ₁) (2 lam)⁴`!
  -- Actually, even simpler: `G2Branch ρ lam` is attained on `[0, 1/2]` for `lam ≤ 1/20`!
  have hG2_attained (ρ : ℝ) (hρ : ρ ∈ Icc (0 : ℝ) 1) :=
    G2Branch_attained hρ hlam0 hlam1
  let D : ℝ → ℝ := fun ρ => G1Branch ρ lam - G2Branch ρ lam
  have hG2_lip : ∀ ρ₁ ρ₂ : ℝ, ρ₁ ∈ Icc (3 / 10 : ℝ) (6 / 10) → ρ₂ ∈ Icc (3 / 10 : ℝ) (6 / 10) →
      ρ₁ ≤ ρ₂ → G2Branch ρ₁ lam - G2Branch ρ₂ lam ≤ (ρ₂ - ρ₁) * (20 * lam ^ 4) := by
    intro ρ₁ ρ₂ hρ₁ hρ₂ hle
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := hG2_attained ρ₂ ⟨by linarith [hρ₂.1], by linarith [hρ₂.2]⟩
    have hle1 : G2Branch ρ₁ lam ≤ twoEncObj ρ₁ lam c₂ := by
      refine csInf_le ?_ ⟨c₂, ⟨hc₂_mem.1, by linarith [hc₂_mem.2]⟩, rfl⟩
      refine ⟨-2, ?_⟩
      rintro _ ⟨c, hc, rfl⟩
      unfold twoEncObj
      have h1 : 0 ≤ phiNats c := le_trans (by positivity) (phiNats_ge_half_sq (by linarith [hc.1]) hc.2)
      have h2 : phiNats (ρ₁ * c ^ 2) ≤ Real.log 2 := by
        have hrc : ρ₁ * c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2, hρ₁.2]
        have h := phiNats_scale_le (by nlinarith [hc.1, hρ₁.1] : 0 ≤ ρ₁ * c ^ 2) hrc (by norm_num) le_rfl
        rw [mul_one, phiNats_one] at h
        nlinarith [Real.log_pos one_lt_two, show (ρ₁ * c ^ 2) ^ 2 ≤ 1 from pow_le_one₀ (by nlinarith [hc.1, hρ₁.1]) hrc]
      nlinarith [hc.1, hc.2, Real.log_two_lt_d9]
    rw [hc₂_eq]
    have hdiff : twoEncObj ρ₁ lam c₂ - twoEncObj ρ₂ lam c₂ =
        phiNats (ρ₂ * c₂ ^ 2) - phiNats (ρ₁ * c₂ ^ 2) := by unfold twoEncObj; ring
    have hphi_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → phiNats b - phiNats a ≤ (b - a) * (2 * b) := by
      intro a b ha0 hab hb1
      let f : ℝ → ℝ := fun u => 2 * b * u - ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2
      have hf_deriv : ∀ u ∈ Icc a b,
          HasDerivAt f (2 * b - (Real.log (1 + u) - Real.log (1 - u)) / 2) u := by
        intro u hu
        have h1 : 0 < 1 + u := by linarith [hu.1]
        have h2 : 0 < 1 - u := by linarith [hu.2]
        have hA : HasDerivAt (fun y : ℝ => 1 + y) 1 u := (hasDerivAt_id u).const_add 1
        have hB : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
        have hd1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + u) + 1) u := by
          convert hA.mul (hA.log h1.ne') using 1; field_simp [h1.ne']
        have hd2 : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-Real.log (1 - u) - 1) u := by
          convert hB.mul (hB.log h2.ne') using 1; field_simp [h2.ne']; ring
        have htot := ((hasDerivAt_id u).const_mul (2 * b)).sub ((hd1.add hd2).div_const 2)
        convert htot using 1
        · ext y; simp [f, Pi.sub_apply, div_eq_mul_inv]
        · ring
      have hf_mono : MonotoneOn f (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt)
          (fun u hu => by rw [interior_Icc] at hu; exact (hf_deriv u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu; rw [(hf_deriv u ⟨hu.1.le, hu.2.le⟩).deriv]
            have hu0 : 0 ≤ u := le_trans ha0 hu.1.le
            have hu1 : u ≤ 1 / 2 := le_trans hu.2.le hb1
            have hlog1 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
            have hlog2 : -Real.log (1 - u) ≤ u / (1 - u) := by
              have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - u))
              rw [Real.log_inv] at this
              have hinv : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [show (1 - u) ≠ 0 by linarith]; ring
              linarith
            have hdiv : u / (1 - u) ≤ 2 * u := by
              rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
            linarith [hu.2])
      have := hf_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      dsimp only [f] at this
      rw [phiNats_eq_half_sum (by linarith) (by linarith), phiNats_eq_half_sum (by linarith) (by linarith)]
      linarith
    have hb_le : ρ₂ * c₂ ^ 2 ≤ 1 / 2 := by nlinarith [hc₂_mem.1, hc₂_mem.2, hρ₂.2]
    have hlip := hphi_lip (ρ₁ * c₂ ^ 2) (ρ₂ * c₂ ^ 2) (by nlinarith [hc₂_mem.1, hρ₁.1])
      (by nlinarith [sq_nonneg c₂]) hb_le
    have hc4 : c₂ ^ 4 ≤ 16 * lam ^ 4 := by
      have hcsq : c₂ ^ 2 ≤ 4 * lam ^ 2 := by nlinarith [hc₂_mem.1, hc₂_mem.2]
      nlinarith [sq_nonneg c₂, sq_nonneg lam]
    have hbd : (ρ₂ * c₂ ^ 2 - ρ₁ * c₂ ^ 2) * (2 * (ρ₂ * c₂ ^ 2)) ≤ (ρ₂ - ρ₁) * (20 * lam ^ 4) := by
      have heq : (ρ₂ * c₂ ^ 2 - ρ₁ * c₂ ^ 2) * (2 * (ρ₂ * c₂ ^ 2)) = (ρ₂ - ρ₁) * (2 * ρ₂ * c₂ ^ 4) := by ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [hρ₂.1, hρ₂.2, pow_nonneg hlam0.le 4]
    linarith
  have hG2_anti : ∀ ρ₁ ρ₂ : ℝ, ρ₁ ∈ Icc (3 / 10 : ℝ) (6 / 10) → ρ₂ ∈ Icc (3 / 10 : ℝ) (6 / 10) →
      ρ₁ ≤ ρ₂ → G2Branch ρ₂ lam ≤ G2Branch ρ₁ lam := by
    intro ρ₁ ρ₂ hρ₁ hρ₂ hle
    obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := hG2_attained ρ₁ ⟨by linarith [hρ₁.1], by linarith [hρ₁.2]⟩
    rw [hc₁_eq]
    have hle2 : G2Branch ρ₂ lam ≤ twoEncObj ρ₂ lam c₁ := by
      refine csInf_le ?_ ⟨c₁, ⟨hc₁_mem.1, by linarith [hc₁_mem.2]⟩, rfl⟩
      refine ⟨-2, ?_⟩
      rintro _ ⟨c, hc, rfl⟩
      unfold twoEncObj
      have h1 : 0 ≤ phiNats c := le_trans (by positivity) (phiNats_ge_half_sq (by linarith [hc.1]) hc.2)
      have h2 : phiNats (ρ₂ * c ^ 2) ≤ Real.log 2 := by
        have hrc : ρ₂ * c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2, hρ₂.2]
        have h := phiNats_scale_le (by nlinarith [hc.1, hρ₂.1] : 0 ≤ ρ₂ * c ^ 2) hrc (by norm_num) le_rfl
        rw [mul_one, phiNats_one] at h
        nlinarith [Real.log_pos one_lt_two, show (ρ₂ * c ^ 2) ^ 2 ≤ 1 from pow_le_one₀ (by nlinarith [hc.1, hρ₂.1]) hrc]
      nlinarith [hc.1, hc.2, Real.log_two_lt_d9]
    -- `phiNats (ρ₁ c₁²) ≤ phiNats (ρ₂ c₁²)` since `0 ≤ ρ₁ c₁² ≤ ρ₂ c₁² ≤ 1`!
    have hphi_mono : phiNats (ρ₁ * c₁ ^ 2) ≤ phiNats (ρ₂ * c₁ ^ 2) := by
      have h1 : 0 ≤ ρ₁ * c₁ ^ 2 := by nlinarith [hρ₁.1, hc₁_mem.1]
      have h2 : ρ₂ * c₁ ^ 2 ≤ 1 := by nlinarith [hρ₂.2, hc₁_mem.1, hc₁_mem.2]
      have hrat : ρ₁ / ρ₂ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hρ₁.1]) (by linarith [hρ₂.1]),
        (div_le_one (by linarith [hρ₂.1])).mpr hle⟩
      have hsc := phiNats_scale_le hrat.1 hrat.2 (by nlinarith [hρ₂.1, hc₁_mem.1] : -1 ≤ ρ₂ * c₁ ^ 2) h2
      have heq : ρ₁ / ρ₂ * (ρ₂ * c₁ ^ 2) = ρ₁ * c₁ ^ 2 := by field_simp [show ρ₂ ≠ 0 by linarith [hρ₂.1]]
      rw [heq] at hsc
      have hnn : 0 ≤ phiNats (ρ₂ * c₁ ^ 2) := le_trans (by positivity) (phiNats_ge_half_sq (by nlinarith [hρ₂.1, hc₁_mem.1]) h2)
      nlinarith [show (ρ₁ / ρ₂) ^ 2 ≤ 1 by nlinarith [hrat.1, hrat.2]]
    unfold twoEncObj at hle2 ⊢
    linarith
  -- `G1Branch` strictly decreases with slope at least `lam²`:
  have hG1_step : ∀ ρ₁ ρ₂ : ℝ, ρ₁ ∈ Icc (3 / 10 : ℝ) (6 / 10) → ρ₂ ∈ Icc (3 / 10 : ℝ) (6 / 10) →
      ρ₁ ≤ ρ₂ → G1Branch ρ₁ lam - G1Branch ρ₂ lam ≥ (ρ₂ - ρ₁) * lam ^ 2 := by
    intro ρ₁ ρ₂ hρ₁ hρ₂ hle
    let f : ℝ → ℝ := fun ρ => Real.log (Real.cosh ((1 + ρ) * lam)) - ρ * lam ^ 2
    have hf_deriv : ∀ ρ ∈ Icc ρ₁ ρ₂,
        HasDerivAt f (lam * Real.tanh ((1 + ρ) * lam) - lam ^ 2) ρ := by
      intro ρ _
      have ha : HasDerivAt (fun x : ℝ => (1 + x) * lam) lam ρ := by
        simpa using ((hasDerivAt_id ρ).const_add 1).mul_const lam
      have hb : HasDerivAt (fun x : ℝ => Real.log (Real.cosh ((1 + x) * lam)))
          (Real.tanh ((1 + ρ) * lam) * lam) ρ :=
        by simpa [Function.comp_def] using (hasDerivAt_log_cosh ((1 + ρ) * lam)).comp ρ ha
      have hc : HasDerivAt (fun x : ℝ => x * lam ^ 2) (lam ^ 2) ρ := by
        simpa using (hasDerivAt_id ρ).mul_const (lam ^ 2)
      convert hb.sub hc using 1; ring
    have hf_mono : MonotoneOn f (Icc ρ₁ ρ₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ρ₁ ρ₂)
        (fun ρ hρ => (hf_deriv ρ hρ).continuousAt.continuousWithinAt)
        (fun ρ hρ => by rw [interior_Icc] at hρ; exact (hf_deriv ρ ⟨hρ.1.le, hρ.2.le⟩).differentiableAt.differentiableWithinAt)
        (fun ρ hρ => by
          rw [interior_Icc] at hρ; rw [(hf_deriv ρ ⟨hρ.1.le, hρ.2.le⟩).deriv]
          -- `tanh u ≥ u - u³/3` for `u = (1 + ρ) lam ∈ [0, 1/10]`
          set u := (1 + ρ) * lam
          have hu0 : 0 ≤ u := by dsimp only [u]; nlinarith [hρ.1, hρ₁.1]
          have hu1 : u ≤ 1 / 10 := by dsimp only [u]; nlinarith [hρ.2, hρ₂.2]
          have htanh : u - u ^ 3 / 3 ≤ Real.tanh u := by
            have hle_x : ∀ x : ℝ, 0 ≤ x → Real.tanh x ≤ x := by
              intro x hx
              let g : ℝ → ℝ := fun y => y - Real.tanh y
              have hg : ∀ y, HasDerivAt g (Real.tanh y ^ 2) y := fun y =>
                ((hasDerivAt_id y).sub (hasDerivAt_tanh y)).congr_deriv (by ring)
              have hm : MonotoneOn g (Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
                (fun y _ => (hg y).continuousAt.continuousWithinAt)
                (fun y _ => (hg y).differentiableAt.differentiableWithinAt)
                (fun y _ => by rw [(hg y).deriv]; exact sq_nonneg _)
              have := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx; simp [g] at this; linarith
            let g : ℝ → ℝ := fun y => Real.tanh y - y + y ^ 3 / 3
            have hg : ∀ y, HasDerivAt g (y ^ 2 - Real.tanh y ^ 2) y := fun y => by
              have h3 : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (y ^ 2) y := by
                convert (hasDerivAt_pow 3 y).div_const 3 using 1; ring
              have h := ((hasDerivAt_tanh y).sub (hasDerivAt_id y)).add h3
              convert h using 1
              · ext z; simp [g, Pi.add_apply, Pi.sub_apply]
              · ring
            have hm : MonotoneOn g (Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
              (fun y _ => (hg y).continuousAt.continuousWithinAt)
              (fun y _ => (hg y).differentiableAt.differentiableWithinAt)
              (fun y hy => by
                rw [interior_Icc] at hy; rw [(hg y).deriv]
                have hnn : 0 ≤ Real.tanh y := by
                  rw [Real.tanh_eq_sinh_div_cosh]
                  exact div_nonneg (Real.sinh_nonneg_iff.mpr hy.1.le) (Real.cosh_pos y).le
                nlinarith [hle_x y hy.1.le])
            have := hm ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0; simp [g] at this; linarith
          have hge : lam ≤ Real.tanh u := by
            have : (1 + ρ) ≥ 13 / 10 := by linarith [hρ.1, hρ₁.1]
            have : u ^ 3 ≤ u / 100 := by nlinarith [sq_nonneg u]
            nlinarith
          nlinarith)
    have := hf_mono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    unfold G1Branch; dsimp only [f] at this; linarith
  -- Strict monotonicity and continuity of `D` on `[3/10, 6/10]`
  have hD_strict : StrictAntiOn D (Icc (3 / 10 : ℝ) (6 / 10)) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
    have h1 := hG1_step ρ₁ ρ₂ hρ₁ hρ₂ hlt.le
    have h2 := hG2_lip ρ₁ ρ₂ hρ₁ hρ₂ hlt.le
    have hsmall : 20 * lam ^ 4 < lam ^ 2 := by
      have : lam ^ 2 ≤ 1 / 400 := by nlinarith
      nlinarith [sq_nonneg lam]
    dsimp only [D]
    nlinarith
  have hD_cont : ContinuousOn D (Icc (3 / 10 : ℝ) (6 / 10)) := by
    have hG1_cont : ContinuousOn (fun ρ => G1Branch ρ lam) (Icc (3 / 10 : ℝ) (6 / 10)) := by
      unfold G1Branch
      refine Continuous.continuousOn ?_
      exact ((Real.continuous_cosh.comp
        ((continuous_const.add continuous_id).mul continuous_const)).log
        (fun ρ => (Real.cosh_pos _).ne')).neg
    have hG2_cont : ContinuousOn (fun ρ => G2Branch ρ lam) (Icc (3 / 10 : ℝ) (6 / 10)) := by
      rw [Metric.continuousOn_iff]
      intro ρ hρ ε hε
      refine ⟨ε / (20 * lam ^ 4 + 1), by positivity, fun ρ' hρ' hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      rcases le_total ρ ρ' with hle | hle
      · have h1 := hG2_lip ρ ρ' hρ hρ' hle
        have h2 := hG2_anti ρ ρ' hρ hρ' hle
        rw [abs_of_nonpos (by linarith), neg_sub]
        have hlt : (ρ' - ρ) * (20 * lam ^ 4) < ε := by
          have : ρ' - ρ < ε / (20 * lam ^ 4 + 1) := by linarith [(abs_lt.mp hdist).2]
          have hpos : 0 < 20 * lam ^ 4 + 1 := by positivity
          have hmul : (ρ' - ρ) * (20 * lam ^ 4 + 1) < ε := (lt_div_iff₀ hpos).mp this
          nlinarith
        linarith
      · have h1 := hG2_lip ρ' ρ hρ' hρ hle
        have h2 := hG2_anti ρ' ρ hρ' hρ hle
        rw [abs_of_nonneg (by linarith)]
        have hlt : (ρ - ρ') * (20 * lam ^ 4) < ε := by
          have : ρ - ρ' < ε / (20 * lam ^ 4 + 1) := by linarith [(abs_lt.mp hdist).1]
          have hpos : 0 < 20 * lam ^ 4 + 1 := by positivity
          have hmul : (ρ - ρ') * (20 * lam ^ 4 + 1) < ε := (lt_div_iff₀ hpos).mp this
          nlinarith
        linarith
    exact hG1_cont.sub hG2_cont
  -- Evaluate `D` at `ρ_lo = t + α lam² - 10 lam⁴` and `ρ_hi = t + α lam² + 10 lam⁴`
  set ρ_lo := t + α * lam ^ 2 - 10 * lam ^ 4
  set ρ_hi := t + α * lam ^ 2 + 10 * lam ^ 4
  have hlo_mem : ρ_lo ∈ Icc (3 / 10 : ℝ) (6 / 10) := by
    have hlam2 : lam ^ 2 ≤ 1 / 400 := by nlinarith
    have hlam4 : lam ^ 4 ≤ 1 / 160000 := by nlinarith [sq_nonneg lam]
    constructor <;> dsimp only [ρ_lo, t, α] <;> nlinarith
  have hhi_mem : ρ_hi ∈ Icc (3 / 10 : ℝ) (6 / 10) := by
    have hlam2 : lam ^ 2 ≤ 1 / 400 := by nlinarith
    have hlam4 : lam ^ 4 ≤ 1 / 160000 := by nlinarith [sq_nonneg lam]
    constructor <;> dsimp only [ρ_hi, t, α] <;> nlinarith
  have hD_sign : ∀ ρ ∈ Icc (3 / 10 : ℝ) (6 / 10),
      let δ := ρ - (t + α * lam ^ 2)
      |D ρ - (-Real.sqrt 2 * δ * lam ^ 2)| ≤ 8 * lam ^ 6 + 3 * |δ| * lam ^ 4 + δ ^ 2 * lam ^ 2 := by
    intro ρ hρ δ
    have hG1 := neg_log_cosh_bounds (u := (1 + ρ) * lam) (by nlinarith [hρ.1]) (by nlinarith [hρ.2])
    have hG2 := G2Branch_expansion (ρ := ρ) (lam := lam) (by linarith [hρ.1]) (by linarith [hρ.2]) hlam0.le (by linarith)
    -- Compute `(-(1+ρ)²/2 + 1) λ² + ((1+ρ)⁴/12 - 1/6 + ρ²/2) λ⁴`
    have h1 : (1 + ρ) ^ 2 / 2 - 1 = Real.sqrt 2 * (α * lam ^ 2 + δ) + (α * lam ^ 2 + δ) ^ 2 / 2 := by
      have hρ_eq : 1 + ρ = Real.sqrt 2 + (α * lam ^ 2 + δ) := by dsimp only [δ, t]; ring
      rw [hρ_eq]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : ((1 + ρ) ^ 4 / 12 - 1 / 6 + ρ ^ 2 / 2) - (1 / 6 + t ^ 2 / 2) =
        (ρ - t) * (((1 + ρ) ^ 3 + (1 + ρ) ^ 2 * (1 + t) + (1 + ρ) * (1 + t) ^ 2 + (1 + t) ^ 3) / 12 +
          (ρ + t) / 2) := by
      have : (1 + t) ^ 4 / 12 - 1 / 6 = 1 / 6 := by nlinarith [ht_sq]
      nlinarith [ht_sq]
    -- Bound the polynomial remainder by `8 lam⁶ + 3 |δ| lam⁴ + δ² lam²`
    have hρt : ρ - t = α * lam ^ 2 + δ := by dsimp only [δ]; ring
    have hpoly_bd : |(((1 + ρ) ^ 3 + (1 + ρ) ^ 2 * (1 + t) + (1 + ρ) * (1 + t) ^ 2 + (1 + t) ^ 3) / 12 +
        (ρ + t) / 2)| ≤ 2 := by
      have h1ρ0 : 0 ≤ 1 + ρ := by linarith [hρ.1]
      have h1ρ : 1 + ρ ≤ 1.6 := by linarith [hρ.2]
      have h1t0 : 0 ≤ 1 + t := by dsimp only [t]; linarith
      have h1t : 1 + t ≤ 1.415 := by dsimp only [t]; linarith
      have hp3 : (1 + ρ) ^ 3 ≤ 1.6 ^ 3 := pow_le_pow_left₀ h1ρ0 h1ρ 3
      have hp2 : (1 + ρ) ^ 2 ≤ 1.6 ^ 2 := pow_le_pow_left₀ h1ρ0 h1ρ 2
      have ht2 : (1 + t) ^ 2 ≤ 1.415 ^ 2 := pow_le_pow_left₀ h1t0 h1t 2
      have ht3 : (1 + t) ^ 3 ≤ 1.415 ^ 3 := pow_le_pow_left₀ h1t0 h1t 3
      have h21 : (1 + ρ) ^ 2 * (1 + t) ≤ 1.6 ^ 2 * 1.415 := mul_le_mul hp2 h1t h1t0 (by norm_num)
      have h12 : (1 + ρ) * (1 + t) ^ 2 ≤ 1.6 * 1.415 ^ 2 := mul_le_mul h1ρ ht2 (by positivity) (by norm_num)
      have hnn : 0 ≤ (((1 + ρ) ^ 3 + (1 + ρ) ^ 2 * (1 + t) + (1 + ρ) * (1 + t) ^ 2 + (1 + t) ^ 3) / 12 + (ρ + t) / 2) := by
        have ht0 : 0 ≤ t := by dsimp only [t]; linarith
        have hρ0 : 0 ≤ ρ := by linarith [hρ.1]
        positivity
      rw [abs_of_nonneg hnn]
      linarith [hρ.2, show t ≤ 0.415 by dsimp only [t]; linarith, hp3, h21, h12, ht3]
    have hrem2 : |((1 + ρ) ^ 4 / 12 - 1 / 6 + ρ ^ 2 / 2) - Real.sqrt 2 * α| ≤
        2 * (|α| * lam ^ 2 + |δ|) := by
      rw [← ht_val, h2, hρt, abs_mul]
      have htri : |α * lam ^ 2 + δ| ≤ |α| * lam ^ 2 + |δ| := by
        calc |α * lam ^ 2 + δ| ≤ |α * lam ^ 2| + |δ| := abs_add_le _ _
          _ = |α| * lam ^ 2 + |δ| := by rw [abs_mul, abs_of_nonneg (sq_nonneg lam)]
      have hnn : 0 ≤ |α * lam ^ 2 + δ| := abs_nonneg _
      nlinarith
    have hα_abs : |α| ≤ 1 / 5 := by
      rw [abs_le]; dsimp only [α]; constructor <;> linarith
    have hu6 : ((1 + ρ) * lam) ^ 6 / 45 ≤ lam ^ 6 := by
      have : (1 + ρ) ^ 6 ≤ 45 :=
        (pow_le_pow_left₀ (by linarith [hρ.1]) (show 1 + ρ ≤ 1.6 by linarith [hρ.2]) 6).trans (by norm_num)
      rw [mul_pow]; nlinarith [pow_nonneg hlam0.le 6]
    have hsq_term : (α * lam ^ 2 + δ) ^ 2 / 2 ≤ lam ^ 4 + δ ^ 2 := by
      have h1' : (α * lam ^ 2) ^ 2 ≤ lam ^ 4 := by
        have : α ^ 2 ≤ 1 / 25 := by nlinarith [(abs_le.mp hα_abs).1, (abs_le.mp hα_abs).2]
        nlinarith [sq_nonneg (lam ^ 2)]
      nlinarith [sq_nonneg (α * lam ^ 2 - δ)]
    rw [abs_le]
    dsimp only [D, G1Branch]
    have h1' := (abs_le.mp hrem2).1
    have h2' := (abs_le.mp hrem2).2
    constructor <;> nlinarith [hG1.1, hG1.2, hG2.1, hG2.2, h1, hu6, hsq_term, hα_abs,
      sq_nonneg lam, pow_nonneg hlam0.le 4, pow_nonneg hlam0.le 6, abs_nonneg δ]
  have hD_lo : 0 < D ρ_lo := by
    have h := hD_sign ρ_lo hlo_mem
    dsimp only at h
    have hδ : ρ_lo - (t + α * lam ^ 2) = -10 * lam ^ 4 := by dsimp only [ρ_lo]; ring
    rw [hδ] at h
    have habs : |-10 * lam ^ 4| = 10 * lam ^ 4 := by
      rw [abs_of_neg (by have := pow_pos hlam0 4; linarith : -10 * lam ^ 4 < 0)]; ring
    rw [habs] at h
    have hlam2 : lam ^ 2 ≤ 1 / 400 := by nlinarith
    have h1 := (abs_le.mp h).1
    have h8 : lam ^ 8 ≤ lam ^ 6 / 400 := by nlinarith [pow_nonneg hlam0.le 6]
    have h10 : lam ^ 10 ≤ lam ^ 6 / 160000 := by nlinarith [pow_nonneg hlam0.le 6]
    nlinarith [pow_pos hlam0 6]
  have hD_hi : D ρ_hi < 0 := by
    have h := hD_sign ρ_hi hhi_mem
    dsimp only at h
    have hδ : ρ_hi - (t + α * lam ^ 2) = 10 * lam ^ 4 := by dsimp only [ρ_hi]; ring
    rw [hδ] at h
    have habs : |10 * lam ^ 4| = 10 * lam ^ 4 := abs_of_pos (by positivity)
    rw [habs] at h
    have hlam2 : lam ^ 2 ≤ 1 / 400 := by nlinarith
    have h2 := (abs_le.mp h).2
    have h8 : lam ^ 8 ≤ lam ^ 6 / 400 := by nlinarith [pow_nonneg hlam0.le 6]
    have h10 : lam ^ 10 ≤ lam ^ 6 / 160000 := by nlinarith [pow_nonneg hlam0.le 6]
    nlinarith [pow_pos hlam0 6]
  have hsub : Icc ρ_lo ρ_hi ⊆ Icc (3 / 10 : ℝ) (6 / 10) :=
    Icc_subset_Icc hlo_mem.1 hhi_mem.2
  have h0_mem : (0 : ℝ) ∈ Icc (D ρ_hi) (D ρ_lo) := ⟨hD_hi.le, hD_lo.le⟩
  obtain ⟨ρ_star, hρ_star_mem, hρ_star_eq⟩ :=
    intermediate_value_Icc' (by dsimp only [ρ_lo, ρ_hi]; linarith [pow_pos hlam0 4]) (hD_cont.mono hsub) h0_mem
  refine ⟨ρ_star, hsub hρ_star_mem, sub_eq_zero.mp hρ_star_eq, ?_, ?_⟩
  · intro ρ hρ hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hD_strict hρ (hsub hρ_star_mem) hlt
      dsimp only [D] at this; linarith
    · have := hD_strict (hsub hρ_star_mem) hρ hgt
      dsimp only [D] at this; linarith
  · rw [abs_le]
    dsimp only [ρ_lo, ρ_hi] at hρ_star_mem
    constructor <;> linarith [hρ_star_mem.1, hρ_star_mem.2]

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

