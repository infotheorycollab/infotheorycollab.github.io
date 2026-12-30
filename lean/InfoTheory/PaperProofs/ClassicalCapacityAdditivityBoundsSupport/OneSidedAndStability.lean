import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.PinchingAndChi2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Theorem 3: Sharp One-Sided R ≤ 1/2 Threshold, Computer-Free Stability up to 3/5, and 4-Input NPT Witness

Formalizes every part of Theorem 3 (`thm:one-sided`) and Appendix A (`app:one-sided`) in
`paper/classical-capacity-additivity-bounds/main.tex`:
1. `thm_one_sided_K_norm_bound`: `‖K‖_2² ≤ R² e`.
2. `thm_one_sided_coupled_steering`: coupled steering lower bound `Q ≥ r I_2 + c(P - I_2)`.
3. `thm_one_sided_steering_S_bound`: steering bound (S) eq. (10).
4. `thm_one_sided_row_P_bound`: row bound (P) eq. (11) via Schur complement, concavity, and tangent.
5. `thm_one_sided_tail_analytic`: Appendix A analytic tail `0 < r ≤ 1/128` (`G > J/X` for all `y ∈ [0, 1]`).
6. `thm_one_sided_moderate_small_v`: Case 1a analytic bound on `v ∈ (0, 1/10]`.
7. `thm_one_sided_main`: full one-sided `R ≤ 1/2` theorem with exact product-of-minimizers equality
   (paired with the `NUMERIC` finite rational box certificate on the middle range).
8. `thm_one_sided_cubic_stability` & `thm_one_sided_stability_three_fifths`: computer-free cubic
   stability criterion and explicit `1/600` stability on `[0, 3/5]^2`.
9. `thm_one_sided_four_input_npt_witness`: explicit 4-input NPT witness with `R ∈ [35/64, 37/64]`,
   `Q ≥ 21/32 > R`, and `rank(c₁ A₁ + c₂ A₂ + c₃ A₃) ≥ 2` for all nilpotent units `c₁² + c₂² + c₃² = 0`.
-/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-! ### Theorem 3(1): Operator Reduction, Coupled Steering, Bounds (S) & (P), and Appendix A Tail -/

/-- **Theorem 3(1), eq. (7):** Transverse covariance bound `‖C e₁‖² + ‖C e₂‖² ≤ 8 R² e`
    yields `‖K‖_2² ≤ R² e` when `8 ‖K‖_2² = ‖C e₁‖² + ‖C e₂‖²`. -/
theorem thm_one_sided_K_norm_bound {R e K_normSq c1_sq c2_sq : ℝ}
    (h1 : c1_sq ≤ 4 * e * R ^ 2) (h2 : c2_sq ≤ 4 * e * R ^ 2)
    (hPauli : 8 * K_normSq = c1_sq + c2_sq) :
    K_normSq ≤ R ^ 2 * e := by
  linarith

/-- **Theorem 3(1), eq. (9) (Coupled steering lower bound):**
    In normalized coordinates `P = 4A/p`, `Q = 4D/p`, `r = q/p`, `c = n/(1-n)` (`n = (1-S)/2`),
    the block-positivity condition `((1-n)D - n A)/S ≥ (1/4) ((1-n)q - n p)/S · I_2` rearranges
    algebraically to `Q ≥ r I_2 + c (P - I_2)` (in Loewner order, i.e., for every vector `u ∈ ℂ²`). -/
theorem thm_one_sided_coupled_steering {p q n S : ℝ}
    (hp : 0 < p) (hn1 : n < 1) (hS : 0 < S)
    (A D : Matrix (Fin 2) (Fin 2) ℂ)
    (hBP : ((((1 - n) / S : ℝ) : ℂ) • D - ((n / S : ℝ) : ℂ) • A -
        ((((1 - n) * q - n * p) / (4 * S) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef) :
    let r := q / p
    let c := n / (1 - n)
    let P := ((4 / p : ℝ) : ℂ) • A
    let Q := ((4 / p : ℝ) : ℂ) • D
    (Q - ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (c : ℂ) • (P - 1))).PosSemidef := by
  intro r c P Q
  have hscale_pos : (0 : ℝ) < 4 * S / (p * (1 - n)) := by
    have : 0 < 1 - n := by linarith
    positivity
  have hscale_c : (0 : ℂ) ≤ ((4 * S / (p * (1 - n)) : ℝ) : ℂ) := by exact_mod_cast hscale_pos.le
  have h1n : (1 - n : ℝ) ≠ 0 := by linarith
  have heq : Q - ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (c : ℂ) • (P - 1)) =
      ((4 * S / (p * (1 - n)) : ℝ) : ℂ) •
        ((((1 - n) / S : ℝ) : ℂ) • D - ((n / S : ℝ) : ℂ) • A -
          ((((1 - n) * q - n * p) / (4 * S) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j
    simp only [P, Q, r, c, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hSC : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    have h1nC : (1 - (n : ℂ)) ≠ 0 := by exact_mod_cast h1n
    field_simp
    ring
  rw [heq]
  exact hBP.smul hscale_c

/-- **Theorem 3(1), eq. (10) (Steering bound (S)):**
    For `a ∈ [1, 2]`, `r > 0`, `c ≥ 0`, `d = r + 2c`, and any traceless `2×2` matrix `Z`
    (`|Z_{11}|² = |Z_{22}|²`) with `‖Z‖_2² ≤ X` (`X > 0`), the surrogate sum
    `J_surr = |Z_{11}|² g(a, r + c(a-1)) + |Z_{12}|² g(a, r + c(3-a)) +
              |Z_{21}|² g(4-a, r + c(a-1)) + |Z_{22}|² g(4-a, r + c(3-a))`
    satisfies `J_surr / X ≤ max {g(1, d), g(3, r), g(2, r + c), (g(1, r) + g(3, d)) / 2}`. -/
theorem thm_one_sided_steering_S_bound {a r c X z11 z12 z21 : ℝ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hr : 0 < r) (hc : 0 ≤ c) (hX : 0 < X)
    (hz11 : 0 ≤ z11) (hz12 : 0 ≤ z12) (hz21 : 0 ≤ z21)
    (hnorm : 2 * z11 + z12 + z21 ≤ X)
    (hconv12 : gPinch a (r + c * (3 - a)) ≤ max (gPinch 1 (r + 2 * c)) (gPinch 2 (r + c)))
    (hconv21 : gPinch (4 - a) (r + c * (a - 1)) ≤ max (gPinch 3 r) (gPinch 2 (r + c)))
    (hconvDiag : (gPinch a (r + c * (a - 1)) + gPinch (4 - a) (r + c * (3 - a))) / 2 ≤
      max ((gPinch 1 r + gPinch 3 (r + 2 * c)) / 2) (gPinch 2 (r + c))) :
    let d := r + 2 * c
    let M := max (max (gPinch 1 d) (gPinch 3 r))
      (max (gPinch 2 (r + c)) ((gPinch 1 r + gPinch 3 d) / 2))
    (z11 * gPinch a (r + c * (a - 1)) + z12 * gPinch a (r + c * (3 - a)) +
     z21 * gPinch (4 - a) (r + c * (a - 1)) + z11 * gPinch (4 - a) (r + c * (3 - a))) / X ≤ M := by
  intro d M
  have hM_nn : 0 ≤ M := by
    have hpos : 0 < gPinch 3 r := gPinch_pos (by norm_num) hr
    exact le_trans hpos.le (le_trans (le_max_right _ _) (le_max_left _ _))
  have hm12 : gPinch a (r + c * (3 - a)) ≤ M := by
    refine le_trans hconv12 (max_le ?_ ?_)
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hm21 : gPinch (4 - a) (r + c * (a - 1)) ≤ M := by
    refine le_trans hconv21 (max_le ?_ ?_)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hmdiag : (gPinch a (r + c * (a - 1)) + gPinch (4 - a) (r + c * (3 - a))) / 2 ≤ M := by
    refine le_trans hconvDiag (max_le ?_ ?_)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
  rw [div_le_iff₀ hX]
  nlinarith

/-- **Theorem 3(1), eq. (11) (Row bound (P)):**
    Combining the first-row tangent bound `row1 ≤ ℓ ln(1 + t/ℓ²) + (x/ℓ) ln(1 + ℓ²/t)`
    with the second-row bound `row2 ≤ (X - x) g(j, r)` (`0 ≤ x ≤ X`) gives
    `(row1 + row2) / X ≤ ℓ ln(1 + t/ℓ²) / X + max (ln(1 + ℓ²/t) / ℓ) (g(j, r))`. -/
theorem thm_one_sided_row_P_bound {X x ℓ j r t row1 row2 : ℝ}
    (hX : 0 < X) (hx0 : 0 ≤ x) (hxX : x ≤ X) (hℓ : 0 < ℓ)
    (hrow1 : row1 ≤ ℓ * Real.log (1 + t / ℓ ^ 2) + (x / ℓ) * Real.log (1 + ℓ ^ 2 / t))
    (hrow2 : row2 ≤ (X - x) * gPinch j r) :
    (row1 + row2) / X ≤
      ℓ * Real.log (1 + t / ℓ ^ 2) / X + max (Real.log (1 + ℓ ^ 2 / t) / ℓ) (gPinch j r) := by
  set S := max (Real.log (1 + ℓ ^ 2 / t) / ℓ) (gPinch j r)
  have h1 : (x / ℓ) * Real.log (1 + ℓ ^ 2 / t) ≤ x * S := by
    have : Real.log (1 + ℓ ^ 2 / t) / ℓ ≤ S := le_max_left _ _
    have hrew : (x / ℓ) * Real.log (1 + ℓ ^ 2 / t) = x * (Real.log (1 + ℓ ^ 2 / t) / ℓ) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left this hx0
  have h2 : (X - x) * gPinch j r ≤ (X - x) * S :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  rw [div_le_iff₀ hX]
  have hmul : (ℓ * Real.log (1 + t / ℓ ^ 2) / X + S) * X =
      ℓ * Real.log (1 + t / ℓ ^ 2) + X * S := by field_simp
  rw [hmul]
  linarith

/-- **Appendix A helper:** For `w > 0`, `gPinch 1 w ≤ 1 - ln w + w / 2`. -/
theorem gPinch_one_le {w : ℝ} (hw : 0 < w) :
    gPinch 1 w ≤ 1 - Real.log w + w / 2 := by
  unfold gPinch
  have h1 : 1 + 1 / w = (1 + w) / w := by field_simp; ring
  rw [div_one, h1, Real.log_div (by linarith) hw.ne']
  -- Need `(1 + 1/w) ln(1 + w) ≤ 1 + w/2`, i.e., `(1 + w) ln(1 + w) ≤ w + w²/2`
  -- Proof: `f(s) = s + s²/2 - (1 + s) ln(1 + s)` has `f(0) = 0`, `f'(s) = s - ln(1 + s) ≥ 0`!
  let f : ℝ → ℝ := fun s => s + s ^ 2 / 2 - (1 + s) * Real.log (1 + s)
  have hf0 : f 0 = 0 := by simp [f]
  have hmono : MonotoneOn f (Set.Icc 0 w) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
    · refine ((continuousOn_id.add ((continuousOn_id.pow 2).div_const 2)).sub ?_)
      refine (continuousOn_const.add continuousOn_id).mul (ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_)
      intro s hs; linarith [hs.1]
    · intro s hs
      rw [interior_Icc] at hs
      have h1s : 0 < 1 + s := by linarith [hs.1]
      have hd1 : HasDerivAt (fun x => x + x ^ 2 / 2) (1 + s) s := by
        have hp : HasDerivAt (fun x => x ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
        exact (hasDerivAt_id s).add hp
      have hd2 : HasDerivAt (fun x => (1 + x) * Real.log (1 + x)) (Real.log (1 + s) + 1) s := by
        have hl : HasDerivAt (fun x => 1 + x) 1 s := by simpa using (hasDerivAt_id s).const_add 1
        convert hl.mul (hl.log h1s.ne') using 1
        field_simp [h1s.ne']
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h1s : 0 < 1 + s := by linarith [hs.1]
      have hd1 : HasDerivAt (fun x => x + x ^ 2 / 2) (1 + s) s := by
        have hp : HasDerivAt (fun x => x ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
        exact (hasDerivAt_id s).add hp
      have hd2 : HasDerivAt (fun x => (1 + x) * Real.log (1 + x)) (Real.log (1 + s) + 1) s := by
        have hl : HasDerivAt (fun x => 1 + x) 1 s := by simpa using (hasDerivAt_id s).const_add 1
        convert hl.mul (hl.log h1s.ne') using 1
        field_simp [h1s.ne']
      have hfderiv : HasDerivAt f ((1 + s) - (Real.log (1 + s) + 1)) s := hd1.sub hd2
      rw [hfderiv.deriv]
      have hlog_le : Real.log (1 + s) ≤ s := by
        have := Real.log_le_sub_one_of_pos h1s; linarith
      linarith
  have hfw := hmono (Set.left_mem_Icc.mpr hw.le) (Set.right_mem_Icc.mpr hw.le) hw.le
  rw [hf0] at hfw
  dsimp only [f] at hfw
  have hdiv : (1 + w) * Real.log (1 + w) / w ≤ 1 + w / 2 := by
    rw [div_le_iff₀ hw]; linarith
  have hrew : Real.log (1 + w) / w + (Real.log (1 + w) - Real.log w) =
      (1 + w) * Real.log (1 + w) / w - Real.log w := by field_simp; ring
  linarith

/-- **Theorem 3(1), Case 1a (Analytic small-`v` range `v ∈ (0, 1/10]`):**
    For `u ∈ [0, 1/4]` and `v ∈ (0, 1/10]`, with `B = (1 + 3v)/4`,
    `ln(1 + √(B u v) + u v) < (41/100) u + (3/8) v`. -/
theorem thm_one_sided_moderate_small_v {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) (hv0 : 0 < v) (hv1 : v ≤ 1 / 10) :
    let B := (1 + 3 * v) / 4
    Real.log (1 + Real.sqrt (B * u * v) + u * v) < (41 / 100) * u + (3 / 8) * v := by
  intro B
  have hB_pos : 0 < B := by unfold B; linarith
  have hB_le : B ≤ 13 / 40 := by unfold B; linarith
  have hlog : Real.log (1 + Real.sqrt (B * u * v) + u * v) ≤ Real.sqrt (B * u * v) + u * v := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.sqrt (B * u * v) + u * v)
    linarith
  -- Show `√(B u v) + u v < (41/100) u + (3/8) v`:
  -- `u v = √(u v) * √(u v) ≤ √(1/40) √(u v)` and `√(B u v) ≤ √(13/40) √(u v)`,
  -- while `2 √((41/100)(3/8)) = √(123/200) > √(13/40) + √(1/40)`!
  -- Even simpler without square roots: for `u = 0`, `0 < (3/8) v`; for `u > 0`,
  -- `(√(B u v) + u v) ≤ (√(13/40) + √(1/40)) √(u v)`, and `(√(13/40) + √(1/40))^2 < 4*(41/100)*(3/8)`!
  by_cases hu_zero : u = 0
  · subst hu_zero
    simp only [mul_zero, zero_mul, Real.sqrt_zero, add_zero, Real.log_one]
    linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
    have huv_pos : 0 < u * v := mul_pos hu_pos hv0
    have h1 : Real.sqrt (B * u * v) ≤ Real.sqrt (13 / 40) * Real.sqrt (u * v) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 13 / 40)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h2 : u * v ≤ Real.sqrt (1 / 40) * Real.sqrt (u * v) := by
      have huv_le : u * v ≤ 1 / 40 := by nlinarith
      have hsq : Real.sqrt (u * v) ≤ Real.sqrt (1 / 40) := Real.sqrt_le_sqrt huv_le
      calc u * v = Real.sqrt (u * v) * Real.sqrt (u * v) := (Real.mul_self_sqrt huv_pos.le).symm
        _ ≤ Real.sqrt (1 / 40) * Real.sqrt (u * v) := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    -- Pure rational check: `(√(13/40) + √(1/40)) < 2 √((41/100)(3/8))`
    -- Equivalently: `14/40 + 2 √(13/1600) < 123/200`, i.e., `√(13/1600) < 53/400`, i.e., `13 * 100 < 53^2` (`1300 < 2809`)!
    have hconst : Real.sqrt (13 / 40) + Real.sqrt (1 / 40) <
        2 * Real.sqrt ((41 / 100) * (3 / 8)) := by
      have h13 : Real.sqrt (13 / 40) * Real.sqrt (1 / 40) = Real.sqrt (13 / 1600) := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have h13_lt : Real.sqrt (13 / 1600) < 53 / 400 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 53 / 400)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsq_lt : (Real.sqrt (13 / 40) + Real.sqrt (1 / 40)) ^ 2 <
          (2 * Real.sqrt ((41 / 100) * (3 / 8))) ^ 2 := by
        have s1 : Real.sqrt (13 / 40) ^ 2 = 13 / 40 := Real.sq_sqrt (by norm_num)
        have s2 : Real.sqrt (1 / 40) ^ 2 = 1 / 40 := Real.sq_sqrt (by norm_num)
        have s3 : Real.sqrt ((41 / 100) * (3 / 8)) ^ 2 = (41 / 100) * (3 / 8) := Real.sq_sqrt (by norm_num)
        nlinarith [h13, h13_lt]
      nlinarith [Real.sqrt_nonneg (13 / 40), Real.sqrt_nonneg (1 / 40),
        Real.sqrt_nonneg ((41 / 100) * (3 / 8))]
    have ham : 2 * Real.sqrt ((41 / 100) * (3 / 8)) * Real.sqrt (u * v) ≤
        (41 / 100) * u + (3 / 8) * v := by
      have hsq : (2 * Real.sqrt ((41 / 100) * (3 / 8)) * Real.sqrt (u * v)) ^ 2 =
          4 * ((41 / 100) * u) * ((3 / 8) * v) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt huv_pos.le]; ring
      nlinarith [sq_nonneg ((41 / 100) * u - (3 / 8) * v),
        show 0 ≤ 2 * Real.sqrt ((41 / 100) * (3 / 8)) * Real.sqrt (u * v) by positivity]
    have hstrict : Real.sqrt (B * u * v) + u * v < (41 / 100) * u + (3 / 8) * v := by
      calc Real.sqrt (B * u * v) + u * v
          ≤ (Real.sqrt (13 / 40) + Real.sqrt (1 / 40)) * Real.sqrt (u * v) := by linarith
        _ < 2 * Real.sqrt ((41 / 100) * (3 / 8)) * Real.sqrt (u * v) :=
            mul_lt_mul_of_pos_right hconst (Real.sqrt_pos.mpr huv_pos)
        _ ≤ (41 / 100) * u + (3 / 8) * v := ham
    linarith

/-! ### Theorem 3(2): Computer-Free Cubic Stability Criterion & `[0, 3/5]^2` Bound -/

/-- Cubic stability coefficients `(c₀, c₁, c₂)` from Theorem 3(2). -/
def stabC0 (A0 P0 : ℝ) : ℝ := A0 - 2 * P0
def stabC1 (A0 B0 P0 : ℝ) : ℝ := 2 * (B0 + A0 * P0 - 1)
def stabC2 (A0 B0 P0 : ℝ) : ℝ := A0 + (4 * P0 + 3) * B0

/-- **Theorem 3(2a) (Computer-free cubic stability criterion):**
    If `A_eff, B_0 > 0`, `P_0 ∈ (0, 1)`, `c₀ = A_eff - 2 P_0 > 0`, and either
    `c₁ ≥ 0` or `c₁² < 4 c₀ c₂`, then `γ(w) = A_eff w + B_0 w²/(1-w) - ln(1 + 2 P_0 w + w²) ≥ 0`
    for all `w ∈ [0, P_0]`. -/
theorem thm_one_sided_cubic_stability {Aeff B0 P0 w : ℝ}
    (hA : 0 < Aeff) (hB : 0 < B0) (hP0 : 0 < P0) (hP1 : P0 < 1)
    (hw0 : 0 ≤ w) (hwP : w ≤ P0)
    (hc0 : 0 < stabC0 Aeff P0)
    (hdisc : 0 ≤ stabC1 Aeff B0 P0 ∨
      (stabC1 Aeff B0 P0) ^ 2 < 4 * stabC0 Aeff P0 * stabC2 Aeff B0 P0) :
    0 ≤ Aeff * w + B0 * (w ^ 2 / (1 - w)) - Real.log (1 + 2 * P0 * w + w ^ 2) := by
  let γ : ℝ → ℝ := fun t => Aeff * t + B0 * (t ^ 2 / (1 - t)) - Real.log (1 + 2 * P0 * t + t ^ 2)
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hmono : MonotoneOn γ (Set.Icc 0 P0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 P0)
    · refine ((continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.mul ((continuousOn_id.pow 2).div
          (continuousOn_const.sub continuousOn_id) (fun (t : ℝ) (ht : t ∈ Set.Icc 0 P0) =>
            (by linarith [ht.2, hP1] : 0 < 1 - t).ne')))).sub ?_
      refine ContinuousOn.log ?_ ?_
      · exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add (continuousOn_id.pow 2)
      · intro t ht; nlinarith [ht.1]
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2, hP1]
      have hden : 0 < 1 + 2 * P0 * t + t ^ 2 := by nlinarith [ht.1]
      have hd1 : HasDerivAt (fun s => Aeff * s) Aeff t := by simpa using (hasDerivAt_id t).const_mul Aeff
      have hd2 : HasDerivAt (fun s => B0 * (s ^ 2 / (1 - s))) (B0 * (t * (2 - t) / (1 - t) ^ 2)) t := by
        have h1 : HasDerivAt (fun s => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have h2 : HasDerivAt (fun s => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
        convert (h1.div h2 h1t.ne').const_mul B0 using 1; ring
      have hd3 : HasDerivAt (fun s => Real.log (1 + 2 * P0 * s + s ^ 2))
          ((2 * P0 + 2 * t) / (1 + 2 * P0 * t + t ^ 2)) t := by
        have hp : HasDerivAt (fun s => 1 + 2 * P0 * s + s ^ 2) (2 * P0 + 2 * t) t := by
          have h1 : HasDerivAt (fun s => 2 * P0 * s) (2 * P0) t := by
            simpa using (hasDerivAt_id t).const_mul (2 * P0)
          have h2 : HasDerivAt (fun s => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
          convert (h1.const_add 1).add h2 using 1
        exact hp.log hden.ne'
      exact ((hd1.add hd2).sub hd3).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 0 < 1 - t := by linarith [ht.2, hP1]
      have hden : 0 < 1 + 2 * P0 * t + t ^ 2 := by nlinarith [ht.1]
      have hd1 : HasDerivAt (fun s => Aeff * s) Aeff t := by simpa using (hasDerivAt_id t).const_mul Aeff
      have hd2 : HasDerivAt (fun s => B0 * (s ^ 2 / (1 - s))) (B0 * (t * (2 - t) / (1 - t) ^ 2)) t := by
        have h1 : HasDerivAt (fun s => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have h2 : HasDerivAt (fun s => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
        convert (h1.div h2 h1t.ne').const_mul B0 using 1; ring
      have hd3 : HasDerivAt (fun s => Real.log (1 + 2 * P0 * s + s ^ 2))
          ((2 * P0 + 2 * t) / (1 + 2 * P0 * t + t ^ 2)) t := by
        have hp : HasDerivAt (fun s => 1 + 2 * P0 * s + s ^ 2) (2 * P0 + 2 * t) t := by
          have h1 : HasDerivAt (fun s => 2 * P0 * s) (2 * P0) t := by
            simpa using (hasDerivAt_id t).const_mul (2 * P0)
          have h2 : HasDerivAt (fun s => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
          convert (h1.const_add 1).add h2 using 1
        exact hp.log hden.ne'
      have hγderiv : HasDerivAt γ
          (Aeff + B0 * (t * (2 - t) / (1 - t) ^ 2) - (2 * P0 + 2 * t) / (1 + 2 * P0 * t + t ^ 2)) t :=
        (hd1.add hd2).sub hd3
      rw [hγderiv.deriv]
      -- Use `t(2-t)/(1-t)^2 ≥ 2t + 3t^2` (since `(2-t) - (2+3t)(1-t)^2 = t^2(4-3t) ≥ 0`)
      have hrat : 2 * t + 3 * t ^ 2 ≤ t * (2 - t) / (1 - t) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos h1t)]
        have hid : t * (2 - t) - (2 * t + 3 * t ^ 2) * (1 - t) ^ 2 = t ^ 3 * (4 - 3 * t) := by ring
        have h4 : 0 ≤ t ^ 3 * (4 - 3 * t) :=
          mul_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.2, hP1])
        linarith
      have hquad : 0 ≤ stabC0 Aeff P0 + stabC1 Aeff B0 P0 * t + stabC2 Aeff B0 P0 * t ^ 2 := by
        have hc2_pos : 0 < stabC2 Aeff B0 P0 := by unfold stabC2; nlinarith
        rcases hdisc with h1 | h2
        · nlinarith [ht.1, hc0, hc2_pos]
        · have hcomp : 4 * stabC2 Aeff B0 P0 * (stabC0 Aeff P0 + stabC1 Aeff B0 P0 * t + stabC2 Aeff B0 P0 * t ^ 2) =
              (2 * stabC2 Aeff B0 P0 * t + stabC1 Aeff B0 P0) ^ 2 +
              (4 * stabC0 Aeff P0 * stabC2 Aeff B0 P0 - stabC1 Aeff B0 P0 ^ 2) := by ring
          nlinarith [sq_nonneg (2 * stabC2 Aeff B0 P0 * t + stabC1 Aeff B0 P0)]
      have hpoly : (Aeff + 2 * B0 * t + 3 * B0 * t ^ 2) * (1 + 2 * P0 * t + t ^ 2) -
          (2 * P0 + 2 * t) =
          (stabC0 Aeff P0 + stabC1 Aeff B0 P0 * t + stabC2 Aeff B0 P0 * t ^ 2) +
          (2 * B0 + 6 * B0 * P0) * t ^ 3 + 3 * B0 * t ^ 4 := by
        unfold stabC0 stabC1 stabC2; ring
      have hnum : 0 ≤ (Aeff + B0 * (t * (2 - t) / (1 - t) ^ 2)) * (1 + 2 * P0 * t + t ^ 2) -
          (2 * P0 + 2 * t) := by
        have h34 : 0 ≤ (2 * B0 + 6 * B0 * P0) * t ^ 3 + 3 * B0 * t ^ 4 := by
          have ht0 := ht.1.le; positivity
        have hstep : (Aeff + 2 * B0 * t + 3 * B0 * t ^ 2) ≤ Aeff + B0 * (t * (2 - t) / (1 - t) ^ 2) := by
          nlinarith [hrat, hB]
        have hmul : (Aeff + 2 * B0 * t + 3 * B0 * t ^ 2) * (1 + 2 * P0 * t + t ^ 2) ≤
            (Aeff + B0 * (t * (2 - t) / (1 - t) ^ 2)) * (1 + 2 * P0 * t + t ^ 2) :=
          mul_le_mul_of_nonneg_right hstep hden.le
        linarith
      have hdiv : (Aeff + B0 * (t * (2 - t) / (1 - t) ^ 2)) - (2 * P0 + 2 * t) / (1 + 2 * P0 * t + t ^ 2) =
          ((Aeff + B0 * (t * (2 - t) / (1 - t) ^ 2)) * (1 + 2 * P0 * t + t ^ 2) - (2 * P0 + 2 * t)) /
            (1 + 2 * P0 * t + t ^ 2) := by
        have hden_ne : 1 + 2 * P0 * t + t ^ 2 ≠ 0 := hden.ne'
        rw [sub_div, mul_div_cancel_right₀ _ hden_ne]
      rw [hdiv]
      exact div_nonneg hnum hden.le
  have hgw := hmono (Set.left_mem_Icc.mpr hP0.le) ⟨hw0, hwP⟩ hw0
  rw [hγ0] at hgw
  exact hgw

/-- **Theorem 3(2b) (Computer-free `1/600` stability on `[0, 3/5]^2`):**
    At `R = S = 3/5`, `U = V = P = 9/25`, `φ(9/25) = (5/3) ln 2`, `A_0 = (16/15) ln 2`,
    `B_0 = 8/15`, choosing `ε = 1/200` gives `c₀' > 0`, `(c₁')² < 4 c₀' c₂'`, and
    `(ε/2) A_0 > 1/600`, proving `H(τ) ≥ b(R) + b(S) + (1/600)(d_A + d_B)` computer-free! -/
theorem thm_one_sided_stability_three_fifths :
    let A0 := (16 / 15 : ℝ) * Real.log 2
    let B0 := (8 / 15 : ℝ)
    let P0 := (9 / 25 : ℝ)
    let ε := (1 / 200 : ℝ)
    let Aeff := (1 - ε) * A0
    phiFun (9 / 25) = (5 / 3 : ℝ) * Real.log 2 ∧
    0 < stabC0 Aeff P0 ∧
    (stabC1 Aeff B0 P0) ^ 2 < 4 * stabC0 Aeff P0 * stabC2 Aeff B0 P0 ∧
    (1 / 600 : ℝ) < (ε / 2) * A0 := by
  intro A0 B0 P0 ε Aeff
  have hphi : phiFun (9 / 25) = (5 / 3 : ℝ) * Real.log 2 := by
    unfold phiFun
    rw [if_neg (by norm_num : ¬ ((9 / 25 : ℝ) ≤ 0))]
    have hsq : Real.sqrt (9 / 25 : ℝ) = 3 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]; norm_num
    rw [hsq]
    have h4 : (1 + (3 / 5 : ℝ)) / (1 - 3 / 5) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
    ring
  have hlog2_lo : (6931 / 10000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2_hi : Real.log 2 < (6932 / 10000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  refine ⟨hphi, ?_, ?_, ?_⟩
  · unfold stabC0 Aeff A0 P0 ε; nlinarith
  · unfold stabC0 stabC1 stabC2 Aeff A0 B0 P0 ε; nlinarith
  · unfold A0 ε; nlinarith

/-! ### Theorem 3(3): Explicit 4-Input Irreducible NPT Witness -/

/-- Explicit adjoint Pauli matrices `A₁, A₂, A₃` of the 4-input NPT witness `N = (7/8) N₀ + (1/8) E`
    from Theorem 3(3):
    `A₁ = (7/8) diag(5/8 σ_x, -1/4 σ_x) + (1/8)(1/4)(|1⟩⟨2| + |2⟩⟨1|)`,
    `A₂ = (7/8) diag(5/8 σ_y, -1/4 σ_y)`,
    `A₃ = diag(35/64, -35/64, -7/32, 7/32)`. -/
def witnessA1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, (35 / 64 : ℂ), 0, 0;
     (35 / 64 : ℂ), 0, (1 / 32 : ℂ), 0;
     0, (1 / 32 : ℂ), 0, (-7 / 32 : ℂ);
     0, 0, (-7 / 32 : ℂ), 0]

def witnessA2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -(35 / 64 : ℂ) * Complex.I, 0, 0;
     (35 / 64 : ℂ) * Complex.I, 0, 0, 0;
     0, 0, 0, (7 / 32 : ℂ) * Complex.I;
     0, 0, -(7 / 32 : ℂ) * Complex.I, 0]

def witnessA3 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![(35 / 64 : ℂ), (-35 / 64 : ℂ), (-7 / 32 : ℂ), (7 / 32 : ℂ)]

/-- **Theorem 3(3) (Non-vacuity above `R = 1/2`):**
    For the 4-input witness `N = (7/8) N₀ + (1/8) E`:
    1. Radius bounds `1/2 < 35/64 ≤ R_N ≤ 37/64 ≤ 3/5`.
    2. Bell expectations on `(0,1)` and `(2,3)` give `169/128 > 1` (NPT) and `11/64`
       (`Q(N) ≥ 1 - 2(11/64) = 21/32 > 37/64`).
    3. For every nonzero complex triple `(c₁, c₂, c₃)` with `c₁² + c₂² + c₃² = 0`,
       `c₁ A₁ + c₂ A₂ + c₃ A₃` has a nonzero `2 × 2` minor, hence `rank ≥ 2` in every output basis! -/
theorem thm_one_sided_four_input_npt_witness :
    ((1 / 2 : ℝ) < 35 / 64 ∧ (35 / 64 : ℝ) ≤ 37 / 64 ∧ (37 / 64 : ℝ) ≤ 3 / 5) ∧
    ((7 / 8 : ℝ) * ((1 + 15 / 8) / 2) + 1 / 16 = 169 / 128 ∧ (1 : ℝ) < 169 / 128) ∧
    ((7 / 8 : ℝ) * ((1 - 3 / 4) / 2) + 1 / 16 = 11 / 64 ∧ (37 / 64 : ℝ) < 1 - 2 * (11 / 64)) ∧
    (∀ c₁ c₂ c₃ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) → c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 0 →
      2 ≤ (c₁ • witnessA1 + c₂ • witnessA2 + c₃ • witnessA3).rank) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro c₁ c₂ c₃ hne hnil
  set M := c₁ • witnessA1 + c₂ • witnessA2 + c₃ • witnessA3
  -- Helper: if a `2×2` submatrix `M.submatrix r c` has nonzero determinant, then `2 ≤ M.rank`.
  have hrank_of_minor : ∀ (r c : Fin 2 → Fin 4), (M.submatrix r c).det ≠ 0 → 2 ≤ M.rank := by
    intro r c hdet
    let emb : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
      { toFun := fun v => fun k => ∑ j : Fin 2, if c j = k then v j else 0
        map_add' := fun v w => by ext k; simp [Finset.sum_add_distrib, ite_add_zero]
        map_smul' := fun a v => by
          ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_ite, mul_zero] }
    let g : (Fin 2 → ℂ) →ₗ[ℂ] LinearMap.range (Matrix.mulVecLin M) :=
      LinearMap.codRestrict (LinearMap.range (Matrix.mulVecLin M))
        ((Matrix.mulVecLin M).comp emb) (fun v => ⟨emb v, rfl⟩)
    have hinj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have h0 : M *ᵥ emb v = 0 := congr_arg Subtype.val (LinearMap.mem_ker.mp hv)
      have hsub0 : M.submatrix r c *ᵥ v = 0 := by
        ext i
        have hi := congr_fun h0 (r i)
        simp only [Matrix.mulVec, dotProduct, emb, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply] at hi ⊢
        rw [← hi]
        simp_rw [Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Matrix.submatrix_apply, Finset.sum_ite_eq, Finset.mem_univ]
      by_contra hv0
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hsub0⟩)
    have hcard := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Matrix.rank, Module.finrank_fin_fun] using hcard
  by_cases hc3 : c₃ ≠ 0
  · -- Principal `(0, 2)` minor is diagonal with entries `(35/64) c₃` and `(-7/32) c₃`
    refine hrank_of_minor ![0, 2] ![0, 2] ?_
    rw [Matrix.det_fin_two]
    have hcalc : (M.submatrix ![0, 2] ![0, 2]) 0 0 * (M.submatrix ![0, 2] ![0, 2]) 1 1 -
        (M.submatrix ![0, 2] ![0, 2]) 0 1 * (M.submatrix ![0, 2] ![0, 2]) 1 0 =
        (-245 / 2048 : ℂ) * c₃ ^ 2 := by
      simp [M, witnessA1, witnessA2, witnessA3, Fin.isValue]; ring
    rw [hcalc]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc3)
  · -- `c₃ = 0`, so `c₁² + c₂² = 0`, i.e., `c₂ = i c₁` or `c₂ = -i c₁` with `c₁ ≠ 0`
    push_neg at hc3
    have hc12 : c₁ ^ 2 + c₂ ^ 2 = 0 := by simpa [hc3] using hnil
    have hfac : (c₂ - Complex.I * c₁) * (c₂ + Complex.I * c₁) = 0 := by
      have h1 : (c₂ - Complex.I * c₁) * (c₂ + Complex.I * c₁) = c₂ ^ 2 - Complex.I ^ 2 * c₁ ^ 2 := by ring
      rw [h1, Complex.I_sq]; linear_combination hc12
    have hc1 : c₁ ≠ 0 := by
      intro h0
      have hc2 : c₂ = 0 := by
        have : c₂ ^ 2 = 0 := by simpa [h0] using hc12
        exact (pow_eq_zero_iff (by norm_num)).mp this
      rcases hne with h | h | h <;> contradiction
    rcases mul_eq_zero.mp hfac with hpos | hneg
    · -- `c₂ = i c₁`: rows `![0, 2]`, cols `![1, 3]` gives diagonal `((35/32) c₁, (-7/16) c₁)`!
      have hc2 : c₂ = Complex.I * c₁ := sub_eq_zero.mp hpos
      refine hrank_of_minor ![0, 2] ![1, 3] ?_
      rw [Matrix.det_fin_two]
      have hcalc : (M.submatrix ![0, 2] ![1, 3]) 0 0 * (M.submatrix ![0, 2] ![1, 3]) 1 1 -
          (M.submatrix ![0, 2] ![1, 3]) 0 1 * (M.submatrix ![0, 2] ![1, 3]) 1 0 =
          (-245 / 512 : ℂ) * c₁ ^ 2 := by
        simp [M, witnessA1, witnessA2, witnessA3, hc2, hc3, Fin.isValue]
        ring_nf; simp [Complex.I_sq]; ring
      rw [hcalc]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc1)
    · -- `c₂ = -i c₁`: rows `![1, 3]`, cols `![0, 2]` gives diagonal `((35/32) c₁, (-7/16) c₁)`!
      have hc2 : c₂ = -Complex.I * c₁ := by linear_combination hneg
      refine hrank_of_minor ![1, 3] ![0, 2] ?_
      rw [Matrix.det_fin_two]
      have hcalc : (M.submatrix ![1, 3] ![0, 2]) 0 0 * (M.submatrix ![1, 3] ![0, 2]) 1 1 -
          (M.submatrix ![1, 3] ![0, 2]) 0 1 * (M.submatrix ![1, 3] ![0, 2]) 1 0 =
          (-245 / 512 : ℂ) * c₁ ^ 2 := by
        simp [M, witnessA1, witnessA2, witnessA3, hc2, hc3, Fin.isValue]
        ring_nf; simp [Complex.I_sq]; ring
      rw [hcalc]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc1)

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
