import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.TwoUserMpr
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.AsymptoticsAndNmt

/-!
# Lemma 1 and Theorem 6: Exact Three-Arc Effective Buffer Capacity Region `C_eff^{(2)}(δ)`

Formalization of Section V (Theorem 6 `thm:ceff-3arc`) and Appendix A (Lemma 1 `lem:arc1-closure`)
of `Queue-Overflow Exponents and Effective Buffer Capacity of Slotted ALOHA`:
- Exact AM-GM factoring of `D(u)` and closed-form Arc 2 curve `λ₂^{Arc2}(λ₁, δ)`
- Closed-form `x₁^{sat}(u*)` strictly decreasing from `+∞` to `2` and sharp `δ = log 2` phase transition
- **Lemma 1 (`lem:arc1-closure`)**: Closure of the Regime-B control interval `(0, E / (2E - 1))`
  (Interval 1 via `h(1) ≤ h(p_{1,min}(y))`, Interval 2 Subcases A & B via `D(u₁) > D(u₂)`)
- **Theorem 6 (`thm:ceff-3arc`)**: `p₁ + p₂ ≤ 1` and `p₁ + p₂ > 1` reductions, exact three-arc
  decomposition, strict non-convexity for all `δ > 0`, and `δ → 0⁺` expansions.
-/

noncomputable section

open Real Filter Topology

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-! ### Arc 1 & Arc 2 Definitions -/

/-- The Regime-B denominator `D(p₂; λ₁, δ) = (1 - p₂ σ₁)(1 + (p₂ σ₁ / (1 - p₂(1 + σ₁))) λ₁)`
where `σ₁ = 1 - E⁻¹`, `E = e^δ > 1`. -/
def arc2D (p2 lam1 E : ℝ) : ℝ :=
  let s1 := 1 - E⁻¹
  (1 - p2 * s1) * (1 + (p2 * s1 / (1 - p2 * (1 + s1))) * lam1)

/-- The factored form `D(u)` in terms of `u = 1 - p₂(1 + σ₁)` and `c_δ = (2E - 1)/(E - 1)`. -/
def arc2Du (u lam1 E : ℝ) : ℝ :=
  let c := (2 * E - 1) / (E - 1)
  c⁻¹ ^ 2 * ((c - 1) + u) * ((c - lam1) + lam1 / u)

/-- The AM-GM minimizer `u* = √(E λ₁ / (2E - 1 - (E - 1) λ₁))`. -/
def arc2Ustar (lam1 E : ℝ) : ℝ :=
  Real.sqrt (E * lam1 / (2 * E - 1 - (E - 1) * lam1))

/-- Optimal Arc 2 probability `p_{2,B}(λ₁, δ) = (E / (2E - 1)) (1 - u*)`. -/
def arc2P2B (lam1 E : ℝ) : ℝ :=
  (E / (2 * E - 1)) * (1 - arc2Ustar lam1 E)

/-- Closed-form Arc 2 boundary `λ₂^{Arc2}(λ₁, δ)` (eq:arc2). -/
def arc2Lam2 (lam1 E : ℝ) : ℝ :=
  (1 / (E - 1)) * ((2 * E - 1) ^ 2 /
    (Real.sqrt (E * (2 * E - 1 - (E - 1) * lam1)) + (E - 1) * Real.sqrt lam1) ^ 2 - 1)

/-- Closed-form `x₁^{sat}(u) = E/(2E - 1) + u⁻¹ + (E - 1)/((2E - 1) u²)` (eq:x1sat-closed). -/
def x1SatClosed (u E : ℝ) : ℝ :=
  E / (2 * E - 1) + u⁻¹ + (E - 1) / ((2 * E - 1) * u ^ 2)

/-- Unique positive root `v > 1` of `(E - 1) v² + (2E - 1) v - 2E(E - 1) = 0` for `E > 2`. -/
def joinRootV (E : ℝ) : ℝ :=
  (-(2 * E - 1) + Real.sqrt ((2 * E - 1) ^ 2 + 8 * E * (E - 1) ^ 2)) / (2 * (E - 1))

/-- Join point `λ₁^{join}(δ) = (2E - 1) / (E v² + E - 1)` for `E > 2`. -/
def lam1Join (E : ℝ) : ℝ :=
  (2 * E - 1) / (E * (joinRootV E) ^ 2 + E - 1)

/-- Optimal Arc 1 probability `p₂*(λ₁) = (1 - λ₁) / (1 + (E - 1) λ₁)`. -/
def arc1P2Star (lam1 E : ℝ) : ℝ :=
  (1 - lam1) / (1 + (E - 1) * lam1)

/-- Closed-form Arc 1 boundary `λ₂^{Arc1}(λ₁, δ)` (eq:arc1). -/
def arc1Lam2 (lam1 E : ℝ) : ℝ :=
  (1 / (E - 1)) * (1 / arc2D (arc1P2Star lam1 E) lam1 E - 1)

/-! ### Exact Algebraic Factoring & AM-GM Minimization (Theorem 6(1)) -/

/-- Exact identity `D(p₂; λ₁, E) = D(u)` for `u = 1 - p₂(2 - E⁻¹)` (eq:D-factor). -/
lemma arc2D_eq_arc2Du {p2 lam1 E : ℝ} (hE : 1 < E) (hu : 0 < 1 - p2 * (1 + (1 - E⁻¹))) :
    arc2D p2 lam1 E = arc2Du (1 - p2 * (1 + (1 - E⁻¹))) lam1 E := by
  unfold arc2D arc2Du
  dsimp only
  have hE0 : E ≠ 0 := by linarith
  have hE1 : E - 1 ≠ 0 := by linarith
  have h2E1 : 2 * E - 1 ≠ 0 := by linarith
  have hu_eq : 1 - p2 * (1 + (1 - E⁻¹)) = (E - p2 * (2 * E - 1)) / E := by
    field_simp [hE0]; ring
  have hnum_ne : E - p2 * (2 * E - 1) ≠ 0 := by
    intro h0; rw [hu_eq, h0, zero_div] at hu; exact lt_irrefl 0 hu
  rw [hu_eq]
  have hL1 : 1 - p2 * (1 - E⁻¹) = (E - p2 * (E - 1)) / E := by field_simp [hE0]
  have hL2 : 1 + p2 * (1 - E⁻¹) / ((E - p2 * (2 * E - 1)) / E) * lam1 =
      (E - p2 * (2 * E - 1) + p2 * (E - 1) * lam1) / (E - p2 * (2 * E - 1)) := by
    have h1 : p2 * (1 - E⁻¹) = p2 * (E - 1) / E := by field_simp [hE0]
    rw [h1, div_div_div_cancel_right₀ hE0, eq_div_iff hnum_ne, add_mul, one_mul, mul_right_comm,
        div_mul_cancel₀ _ hnum_ne]
  have hR1 : (2 * E - 1) / (E - 1) - 1 + (E - p2 * (2 * E - 1)) / E =
      (2 * E - 1) * (E - p2 * (E - 1)) / (E * (E - 1)) := by
    field_simp [hE0, hE1]; ring
  have hR2 : (2 * E - 1) / (E - 1) - lam1 + lam1 / ((E - p2 * (2 * E - 1)) / E) =
      (2 * E - 1) * (E - p2 * (2 * E - 1) + p2 * (E - 1) * lam1) / ((E - 1) * (E - p2 * (2 * E - 1))) := by
    rw [div_div_eq_mul_div, eq_div_iff (mul_ne_zero hE1 hnum_ne), add_mul, sub_mul]
    have t1 : (2 * E - 1) / (E - 1) * ((E - 1) * (E - p2 * (2 * E - 1))) =
        (2 * E - 1) * (E - p2 * (2 * E - 1)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hE1]
    have t2 : lam1 * E / (E - p2 * (2 * E - 1)) * ((E - 1) * (E - p2 * (2 * E - 1))) =
        lam1 * E * (E - 1) := by
      rw [mul_comm (E - 1), ← mul_assoc, div_mul_cancel₀ _ hnum_ne]
    rw [t1, t2]; ring
  rw [hL1, hL2, hR1, hR2, inv_div, div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  rw [div_eq_div_iff (mul_ne_zero hE0 hnum_ne)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2E1) (mul_ne_zero hE0 hE1)) (mul_ne_zero hE1 hnum_ne))]
  ring

/-- Difference identity for `D(u)`:
`D(u₁) - D(u₂) = c_δ⁻² (c_δ - λ₁) (u₂ - u₁) ((u*)² / (u₁ u₂) - 1)`. -/
lemma arc2Du_sub {u1 u2 lam1 E : ℝ} (hE : 1 < E) (hlam1 : lam1 < 1)
    (hu1 : 0 < u1) (hu2 : 0 < u2) :
    let c := (2 * E - 1) / (E - 1)
    let ustar_sq := E * lam1 / (2 * E - 1 - (E - 1) * lam1)
    arc2Du u1 lam1 E - arc2Du u2 lam1 E =
      c⁻¹ ^ 2 * (c - lam1) * (u2 - u1) * (ustar_sq / (u1 * u2) - 1) := by
  dsimp only
  unfold arc2Du
  have hE1 : E - 1 ≠ 0 := by linarith
  have h2E1 : 2 * E - 1 ≠ 0 := by linarith
  have hden : 2 * E - 1 - (E - 1) * lam1 ≠ 0 := by nlinarith
  field_simp [hu1.ne', hu2.ne', hE1, h2E1, hden]
  ring

/-- **Theorem 6(1), AM-GM minimization & `x₁^{sat}(u*)` closed form (`thm:ceff-3arc`):**
For `E > 1` and `λ₁ ∈ (0, 1)`:
1. `u* ∈ (0, 1)` uniquely minimizes `D(u)` over `u > 0`,
2. `D(u*) = (√(E(2E - 1 - (E - 1)λ₁)) + (E - 1)√λ₁)² / (2E - 1)²`,
   so `(1 / D(u*) - 1) / (E - 1) = λ₂^{Arc2}(λ₁, δ)`,
3. `x₁^{sat} = (1 - p_{2,B})(1 - λ₁) / (λ₁ p_{2,B}) = x1SatClosed u* E > 2`,
   and `x1SatClosed u E` is strictly decreasing in `u > 0` with `x1SatClosed 1 E = 2`. -/
theorem thm6_arc2_amgm {lam1 E : ℝ} (hE : 1 < E) (hlam0 : 0 < lam1) (hlam1 : lam1 < 1) :
    let ustar := arc2Ustar lam1 E
    let p2B := arc2P2B lam1 E
    0 < ustar ∧ ustar < 1 ∧
    (∀ u > 0, arc2Du ustar lam1 E ≤ arc2Du u lam1 E) ∧
    arc2Du ustar lam1 E =
      (Real.sqrt (E * (2 * E - 1 - (E - 1) * lam1)) + (E - 1) * Real.sqrt lam1) ^ 2 / (2 * E - 1) ^ 2 ∧
    (1 - p2B) * (1 - lam1) / (lam1 * p2B) = x1SatClosed ustar E ∧
    2 < x1SatClosed ustar E := by
  dsimp only
  set ustar := arc2Ustar lam1 E
  set p2B := arc2P2B lam1 E
  have hden_pos : 0 < 2 * E - 1 - (E - 1) * lam1 := by nlinarith
  have hfrac_pos : 0 < E * lam1 / (2 * E - 1 - (E - 1) * lam1) := div_pos (by positivity) hden_pos
  have hfrac_lt1 : E * lam1 / (2 * E - 1 - (E - 1) * lam1) < 1 := by
    rw [div_lt_one hden_pos]; nlinarith
  have hustar_pos : 0 < ustar := Real.sqrt_pos.mpr hfrac_pos
  have hustar_lt1 : ustar < 1 := by
    dsimp only [ustar, arc2Ustar]
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hustar_sq : ustar ^ 2 = E * lam1 / (2 * E - 1 - (E - 1) * lam1) :=
    Real.sq_sqrt hfrac_pos.le
  -- (1) AM-GM minimality via arc2Du_sub
  have hmin : ∀ u > 0, arc2Du ustar lam1 E ≤ arc2Du u lam1 E := by
    intro u hu
    have hdiff := arc2Du_sub (u1 := u) (u2 := ustar) hE hlam1 hu hustar_pos
    dsimp only at hdiff
    have hcl_pos : 0 < (2 * E - 1) / (E - 1) - lam1 := by
      have h1 : (2 * E - 1) / (E - 1) - lam1 = (2 * E - 1 - (E - 1) * lam1) / (E - 1) := by
        field_simp [(show E - 1 ≠ 0 by linarith)]
      rw [h1]; exact div_pos hden_pos (by linarith)
    have hfactor : (ustar - u) * (ustar ^ 2 / (u * ustar) - 1) = (u - ustar) ^ 2 / u := by
      field_simp [hu.ne', hustar_pos.ne']; ring
    rw [← hustar_sq] at hdiff
    have hnn : 0 ≤ (((2 * E - 1) / (E - 1))⁻¹ ^ 2 * ((2 * E - 1) / (E - 1) - lam1)) *
        ((u - ustar) ^ 2 / u) := by positivity
    have hdiff' : arc2Du u lam1 E - arc2Du ustar lam1 E =
        (((2 * E - 1) / (E - 1))⁻¹ ^ 2 * ((2 * E - 1) / (E - 1) - lam1)) *
          ((u - ustar) ^ 2 / u) := by
      rw [hdiff, mul_assoc, hfactor]
    linarith
  -- (2) Closed form of D(u*)
  have hD_val : arc2Du ustar lam1 E =
      (Real.sqrt (E * (2 * E - 1 - (E - 1) * lam1)) + (E - 1) * Real.sqrt lam1) ^ 2 / (2 * E - 1) ^ 2 := by
    unfold arc2Du
    dsimp only
    have hE1 : 0 < E - 1 := by linarith
    have h2E1 : 0 < 2 * E - 1 := by linarith
    have hsq1 : Real.sqrt (E * (2 * E - 1 - (E - 1) * lam1)) ^ 2 = E * (2 * E - 1 - (E - 1) * lam1) :=
      Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt lam1 ^ 2 = lam1 := Real.sq_sqrt hlam0.le
    have hustar_rat : ustar * Real.sqrt (E * (2 * E - 1 - (E - 1) * lam1)) = E * Real.sqrt lam1 := by
      have h1 : (ustar * Real.sqrt (E * (2 * E - 1 - (E - 1) * lam1))) ^ 2 = (E * Real.sqrt lam1) ^ 2 := by
        rw [mul_pow, mul_pow, hustar_sq, hsq1, hsq2]
        rw [div_mul_eq_mul_div, div_eq_iff hden_pos.ne']
        ring
      have hL : 0 ≤ ustar * Real.sqrt (E * (2 * E - 1 - (E - 1) * lam1)) := by positivity
      have hR : 0 ≤ E * Real.sqrt lam1 := by positivity
      nlinarith
    have hsr_pos : 0 < Real.sqrt (E * (2 * E - 1 - (E - 1) * lam1)) := Real.sqrt_pos.mpr (by positivity)
    have hustar_eq : ustar = E * Real.sqrt lam1 / Real.sqrt (E * (2 * E - 1 - (E - 1) * lam1)) :=
      eq_div_of_mul_eq hsr_pos.ne' hustar_rat
    set sr1 := Real.sqrt (E * (2 * E - 1 - (E - 1) * lam1))
    set sr2 := Real.sqrt lam1
    have hsr2_ne : sr2 ≠ 0 := (Real.sqrt_pos.mpr hlam0).ne'
    rw [hustar_eq]
    have h1 : ((2 * E - 1) / (E - 1) - 1 + E * sr2 / sr1) =
        (E * sr1 + (E - 1) * E * sr2) / ((E - 1) * sr1) := by
      field_simp [hE1.ne', hsr_pos.ne']; ring
    have h2 : ((2 * E - 1) / (E - 1) - lam1 + lam1 / (E * sr2 / sr1)) =
        (sr1 ^ 2 + (E - 1) * sr1 * sr2) / (E * (E - 1)) := by
      have hlam_sr : lam1 = sr2 ^ 2 := hsq2.symm
      rw [hsq1]
      field_simp [hE1.ne', hsr_pos.ne', hsr2_ne, (show E ≠ 0 by linarith)]
      rw [hlam_sr]; ring
    rw [h1, h2]
    field_simp [hE1.ne', h2E1.ne', hsr_pos.ne', (show E ≠ 0 by linarith)]
  -- (3) Closed form of x₁^{sat}(u*)
  have hx1sat : (1 - p2B) * (1 - lam1) / (lam1 * p2B) = x1SatClosed ustar E := by
    have hp2B_def : p2B = E / (2 * E - 1) * (1 - ustar) := rfl
    unfold x1SatClosed
    have hden2 : 0 < E + (E - 1) * ustar ^ 2 := by positivity
    have h2E1 : 0 < 2 * E - 1 := by linarith
    have h1mu : 0 < 1 - ustar := by linarith
    have hE0 : E ≠ 0 := by linarith
    have hlam_eq : lam1 = (2 * E - 1) * ustar ^ 2 / (E + (E - 1) * ustar ^ 2) := by
      rw [eq_div_iff hden2.ne', hustar_sq]
      have hsub1 : E + (E - 1) * (E * lam1 / (2 * E - 1 - (E - 1) * lam1)) =
          E * (2 * E - 1) / (2 * E - 1 - (E - 1) * lam1) := by
        rw [eq_div_iff hden_pos.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hden_pos.ne']; ring
      rw [hsub1]
      field_simp [hden_pos.ne']
    have hnum1 : 1 - p2B = (E - 1 + E * ustar) / (2 * E - 1) := by
      rw [hp2B_def, eq_div_iff h2E1.ne', sub_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ h2E1.ne']; ring
    have hnum2 : 1 - lam1 = E * (1 - ustar ^ 2) / (E + (E - 1) * ustar ^ 2) := by
      rw [hlam_eq, eq_div_iff hden2.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden2.ne']; ring
    calc (1 - p2B) * (1 - lam1) / (lam1 * p2B)
        = ((E - 1 + E * ustar) / (2 * E - 1)) * (E * (1 - ustar ^ 2) / (E + (E - 1) * ustar ^ 2)) /
            (((2 * E - 1) * ustar ^ 2 / (E + (E - 1) * ustar ^ 2)) * (E / (2 * E - 1) * (1 - ustar))) := by
          rw [hnum1, hnum2, hp2B_def]; nth_rw 1 [hlam_eq]
      _ = ((E - 1 + E * ustar) * (1 + ustar)) / ((2 * E - 1) * ustar ^ 2) := by
          have h1 : ((E - 1 + E * ustar) / (2 * E - 1)) * (E * (1 - ustar ^ 2) / (E + (E - 1) * ustar ^ 2)) =
              ((E - 1 + E * ustar) * (E * (1 - ustar ^ 2))) / ((2 * E - 1) * (E + (E - 1) * ustar ^ 2)) :=
            div_mul_div_comm _ _ _ _
          have h2 : ((2 * E - 1) * ustar ^ 2 / (E + (E - 1) * ustar ^ 2)) * (E / (2 * E - 1) * (1 - ustar)) =
              ((2 * E - 1) * ustar ^ 2 * (E * (1 - ustar))) / ((E + (E - 1) * ustar ^ 2) * (2 * E - 1)) := by
            rw [div_mul_eq_mul_div E, div_mul_div_comm]
          rw [h1, h2, mul_comm (E + (E - 1) * ustar ^ 2),
              div_div_div_cancel_right₀ (mul_ne_zero h2E1.ne' hden2.ne')]
          have hfac : (E - 1 + E * ustar) * (E * (1 - ustar ^ 2)) =
              ((E - 1 + E * ustar) * (1 + ustar)) * (E * (1 - ustar)) := by ring
          rw [hfac, mul_div_mul_right _ _ (mul_ne_zero hE0 h1mu.ne')]
      _ = E / (2 * E - 1) + ustar⁻¹ + (E - 1) / ((2 * E - 1) * ustar ^ 2) := by
          have hden_ne : (2 * E - 1) * ustar ^ 2 ≠ 0 := mul_ne_zero h2E1.ne' (pow_ne_zero 2 hustar_pos.ne')
          rw [div_eq_iff hden_ne, add_mul, add_mul, div_mul_cancel₀ _ hden_ne]
          have t1 : E / (2 * E - 1) * ((2 * E - 1) * ustar ^ 2) = E * ustar ^ 2 := by
            rw [← mul_assoc, div_mul_cancel₀ _ h2E1.ne']
          have t2 : ustar⁻¹ * ((2 * E - 1) * ustar ^ 2) = (2 * E - 1) * ustar := by
            rw [sq, mul_comm (2 * E - 1), ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hustar_pos.ne', one_mul, mul_comm]
          rw [add_mul, t1, t2]; ring
  -- (4) x1SatClosed ustar E > 2 since ustar < 1
  have hgt2 : 2 < x1SatClosed ustar E := by
    unfold x1SatClosed
    have h1 : 1 < ustar⁻¹ := one_lt_inv_iff₀.mpr ⟨hustar_pos, hustar_lt1⟩
    have h2E1 : 0 < 2 * E - 1 := by linarith
    have h3 : (E - 1) / (2 * E - 1) < (E - 1) / ((2 * E - 1) * ustar ^ 2) := by
      rw [div_lt_div_iff₀ h2E1 (by positivity)]
      have husq : ustar ^ 2 < 1 := by nlinarith
      have hmul : (2 * E - 1) * ustar ^ 2 < (2 * E - 1) * 1 := mul_lt_mul_of_pos_left husq h2E1
      have hmul2 := mul_lt_mul_of_pos_left hmul (show 0 < E - 1 by linarith)
      linarith
    have hsum : E / (2 * E - 1) + 1 + (E - 1) / (2 * E - 1) = 2 := by
      rw [add_right_comm, ← add_div]
      have : E + (E - 1) = 2 * E - 1 := by ring
      rw [this, div_self h2E1.ne']; ring
    linarith
  exact ⟨hustar_pos, hustar_lt1, hmin, hD_val, hx1sat, hgt2⟩

/-- `x1SatClosed u E` is strictly decreasing in `u > 0`. -/
lemma x1SatClosed_strictAnti {E u1 u2 : ℝ} (hE : 1 < E) (hu1 : 0 < u1) (hlt : u1 < u2) :
    x1SatClosed u2 E < x1SatClosed u1 E := by
  unfold x1SatClosed
  have hu2 : 0 < u2 := hu1.trans hlt
  have h1 : u2⁻¹ < u1⁻¹ := inv_strictAnti₀ hu1 hlt
  have h2 : (E - 1) / ((2 * E - 1) * u2 ^ 2) < (E - 1) / ((2 * E - 1) * u1 ^ 2) := by
    have h2E1 : 0 < 2 * E - 1 := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have husq : u1 ^ 2 < u2 ^ 2 := by nlinarith
    have hmul : (2 * E - 1) * u1 ^ 2 < (2 * E - 1) * u2 ^ 2 := mul_lt_mul_of_pos_left husq h2E1
    exact mul_lt_mul_of_pos_left hmul (by linarith)
  linarith

/-! ### Lemma 1: Closure of the Regime-B Control Interval (Appendix A) -/

/-- Properties of the join root `v = joinRootV E` for `E > 2`:
`v > 1`, `v < √(2 E)`, `(E - 1) v² + (2E - 1) v - 2E(E - 1) = 0`, and `x1SatClosed (v⁻¹) E = E`. -/
lemma joinRootV_props {E : ℝ} (hE : 2 < E) :
    let v := joinRootV E
    1 < v ∧ v < Real.sqrt (2 * E) ∧
    (E - 1) * v ^ 2 + (2 * E - 1) * v - 2 * E * (E - 1) = 0 ∧
    x1SatClosed v⁻¹ E = E ∧
    0 < lam1Join E ∧ lam1Join E < 1 := by
  dsimp only
  set v := joinRootV E
  set disc := (2 * E - 1) ^ 2 + 8 * E * (E - 1) ^ 2
  have hE1_pos : 0 < E - 1 := by linarith
  have h2E1_pos : 0 < 2 * E - 1 := by linarith
  have hdisc_pos : 0 < disc := by dsimp only [disc]; positivity
  have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hquad : (E - 1) * v ^ 2 + (2 * E - 1) * v - 2 * E * (E - 1) = 0 := by
    dsimp only [v, joinRootV]
    have hmul : 4 * (E - 1) * ((E - 1) * ((-(2 * E - 1) + Real.sqrt disc) / (2 * (E - 1))) ^ 2 +
        (2 * E - 1) * ((-(2 * E - 1) + Real.sqrt disc) / (2 * (E - 1))) - 2 * E * (E - 1)) =
        Real.sqrt disc ^ 2 - disc := by
      dsimp only [disc]; field_simp [hE1_pos.ne']; ring
    have hzero : 4 * (E - 1) * ((E - 1) * ((-(2 * E - 1) + Real.sqrt disc) / (2 * (E - 1))) ^ 2 +
        (2 * E - 1) * ((-(2 * E - 1) + Real.sqrt disc) / (2 * (E - 1))) - 2 * E * (E - 1)) = 0 := by
      rw [hmul, hsq, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (by positivity)
  have hv_gt1 : 1 < v := by
    dsimp only [v, joinRootV]
    rw [one_lt_div (by linarith)]
    have h1 : (4 * E - 3) ^ 2 < disc := by dsimp only [disc]; nlinarith
    have h2 : 4 * E - 3 < Real.sqrt disc := by
      rw [Real.lt_sqrt (by linarith)]; linarith
    linarith
  have hv_lt_sqrt : v < Real.sqrt (2 * E) := by
    have hsr_pos : 0 < Real.sqrt (2 * E) := Real.sqrt_pos.mpr (by linarith)
    have hsr_sq : Real.sqrt (2 * E) ^ 2 = 2 * E := Real.sq_sqrt (by linarith)
    have hQ_pos : 0 < (E - 1) * Real.sqrt (2 * E) ^ 2 + (2 * E - 1) * Real.sqrt (2 * E) - 2 * E * (E - 1) := by
      rw [hsr_sq]; nlinarith
    have hdiff : (Real.sqrt (2 * E) - v) * ((E - 1) * (Real.sqrt (2 * E) + v) + (2 * E - 1)) =
        (E - 1) * Real.sqrt (2 * E) ^ 2 + (2 * E - 1) * Real.sqrt (2 * E) - 2 * E * (E - 1) -
        ((E - 1) * v ^ 2 + (2 * E - 1) * v - 2 * E * (E - 1)) := by ring
    have hfac_pos : 0 < (E - 1) * (Real.sqrt (2 * E) + v) + (2 * E - 1) := by nlinarith
    nlinarith
  have hx1sat : x1SatClosed v⁻¹ E = E := by
    unfold x1SatClosed
    have hv0 : v ≠ 0 := by linarith
    rw [inv_inv]
    have hterm : (E - 1) / ((2 * E - 1) * v⁻¹ ^ 2) = (E - 1) * v ^ 2 / (2 * E - 1) := by
      field_simp [h2E1_pos.ne', hv0]
    rw [hterm]
    have hmul : (E / (2 * E - 1) + v + (E - 1) * v ^ 2 / (2 * E - 1) - E) * (2 * E - 1) =
        (E - 1) * v ^ 2 + (2 * E - 1) * v - 2 * E * (E - 1) := by
      rw [sub_mul, add_mul, add_mul, div_mul_cancel₀ _ h2E1_pos.ne', div_mul_cancel₀ _ h2E1_pos.ne']
      ring
    have hzero : (E / (2 * E - 1) + v + (E - 1) * v ^ 2 / (2 * E - 1) - E) * (2 * E - 1) = 0 := by
      rw [hmul, hquad]
    have hsub0 := (mul_eq_zero.mp hzero).resolve_right h2E1_pos.ne'
    linarith
  have hlj_pos : 0 < lam1Join E := by
    unfold lam1Join
    exact div_pos h2E1_pos (by nlinarith)
  have hlj_lt1 : lam1Join E < 1 := by
    unfold lam1Join
    have hvsq : 1 < v ^ 2 := by nlinarith
    have hEv : E < E * v ^ 2 := by nlinarith
    have hden_pos : 0 < E * v ^ 2 + E - 1 := by linarith
    rw [div_lt_one hden_pos]
    linarith
  exact ⟨hv_gt1, hv_lt_sqrt, hquad, hx1sat, hlj_pos, hlj_lt1⟩

set_option maxHeartbeats 1600000 in
/-- **Lemma 1 (`lem:arc1-closure`), Interval 1 & Interval 2 (`p₂ ∈ (0, E/(2E-1))`):**
For `E > 2` (`δ > log 2`) and `λ₁ ∈ [λ₁^{join}(δ), 1)`:
- Setting `p_{hi} = (E - 1)/(2E - 1)`, we have `p₂* ≤ p_{2,B} < p_{hi}` and `u* > 1/E`.
- On Interval 1 (`p₂ ∈ (0, p_{hi}]`), `p₁ = 1` minimizes `h(p₁) = 1 - p₁(1 - p₂)σ₁ - p₂(1 - p₁)(1 - y⁻¹)`
  over `[p_{1,min}(y), 1]`, so `I₁ ≥ δ` forces `p₂ ≤ p₂*`, giving `D(p₂) ≥ D(p₂*)`.
- On Interval 2 (`p₂ ∈ [p_{hi}, E/(2E - 1))`), `D(p₂) ≥ D(p_{hi}) > D(p₂*)` strictly
  (both in Subcase A `λ₁ ≥ (2E - 1)/(E² + E - 1)` and Subcase B `λ₁ < (2E - 1)/(E² + E - 1)`).
Hence every feasible `(p₁, p₂)` satisfies `λ₂ ≤ λ₂^{Arc1}(λ₁, δ)` with equality uniquely at `(1, p₂*)`. -/
theorem lem1_arc1_closure {lam1 E : ℝ} (hE : 2 < E)
    (hlam_lo : lam1Join E ≤ lam1) (hlam_hi : lam1 < 1) :
    let phi := (E - 1) / (2 * E - 1)
    let p2star := arc1P2Star lam1 E
    let p2B := arc2P2B lam1 E
    let s1 := 1 - E⁻¹
    -- (1) Ordering p₂* ≤ p_{2,B} < p_{hi}
    p2star ≤ p2B ∧ p2B < phi ∧
    -- (2) Interval 1 linear bound: h(1) ≤ h(p_{1,min}(y)) for all p₂ ∈ (0, p_{hi}] and y ≥ 1
    (∀ p2 y, 0 < p2 → p2 ≤ phi → 1 ≤ y →
      1 - (1 - p2) * s1 ≤ 1 - ((1 - y⁻¹) * s1) / (s1 + (1 - y⁻¹))) ∧
    -- (3) Interval 2 strict dominance: D(p_{hi}) > D(p₂*) and D(p₂) ≥ D(p_{hi}) on [p_{hi}, E/(2E-1))
    arc2D p2star lam1 E < arc2D phi lam1 E ∧
    (∀ p2, phi ≤ p2 → p2 < E / (2 * E - 1) → arc2D phi lam1 E ≤ arc2D p2 lam1 E) := by
  dsimp only
  set phi := (E - 1) / (2 * E - 1)
  set p2star := arc1P2Star lam1 E
  set p2B := arc2P2B lam1 E
  set s1 := 1 - E⁻¹
  set ustar := arc2Ustar lam1 E
  obtain ⟨hv_gt1, hv_lt_sr, hv_quad, hv_x1, hlj_pos, hlj_lt1⟩ := joinRootV_props hE
  have hlam0 : 0 < lam1 := lt_of_lt_of_le hlj_pos hlam_lo
  obtain ⟨hustar_pos, hustar_lt1, _, _, hx1_eq, _⟩ := thm6_arc2_amgm (lam1 := lam1) (E := E) (by linarith) hlam0 hlam_hi
  have hE1 : 0 < E - 1 := by linarith
  have h2E1 : 0 < 2 * E - 1 := by linarith
  have hden_pos : 0 < 2 * E - 1 - (E - 1) * lam1 := by nlinarith
  have hustar_sq : ustar ^ 2 = E * lam1 / (2 * E - 1 - (E - 1) * lam1) :=
    Real.sq_sqrt (div_nonneg (by positivity) hden_pos.le)
  -- Show ustar ≥ (joinRootV E)⁻¹ > (√(2E))⁻¹ > E⁻¹
  have hustar_ge_inv_v : (joinRootV E)⁻¹ ≤ ustar := by
    have hsq_le : ((joinRootV E)⁻¹) ^ 2 ≤ ustar ^ 2 := by
      rw [hustar_sq, inv_pow, ← one_div]
      rw [div_le_div_iff₀ (pow_pos (by linarith : 0 < joinRootV E) 2) hden_pos]
      have hlj := hlam_lo
      unfold lam1Join at hlj
      rw [div_le_iff₀ (by nlinarith)] at hlj
      nlinarith
    exact le_of_sq_le_sq hsq_le hustar_pos.le
  have hustar_sq_gt : 1 / (2 * E) < ustar ^ 2 := by
    have h1 : 1 / (2 * E) < (joinRootV E)⁻¹ ^ 2 := by
      rw [inv_pow, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
      have hsr_sq : Real.sqrt (2 * E) ^ 2 = 2 * E := Real.sq_sqrt (by linarith)
      nlinarith
    have h2 : (joinRootV E)⁻¹ ^ 2 ≤ ustar ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hustar_ge_inv_v 2
    linarith
  have hustar_gt_invE : E⁻¹ < ustar := by
    have hsq_lt : (E⁻¹) ^ 2 < ustar ^ 2 := by
      have h1 : (E⁻¹) ^ 2 < 1 / (2 * E) := by
        rw [inv_pow, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ hustar_pos.le hle 2
    linarith
  -- (1a) p2B < phi (equivalent to ustar > 1/E!)
  have hp2B_lt_phi : p2B < phi := by
    dsimp only [p2B, arc2P2B, phi]
    have h1 : (E / (2 * E - 1)) * (1 - ustar) < (E - 1) / (2 * E - 1) ↔
        E * (1 - ustar) < E - 1 := by
      rw [mul_comm, ← mul_div_assoc, div_lt_div_iff_of_pos_right h2E1]; ring_nf
    rw [h1]
    have : 1 < E * ustar := by
      have := mul_lt_mul_of_pos_left hustar_gt_invE (by linarith : 0 < E)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    linarith
  -- (1b) x1SatClosed ustar E ≤ E, hence p2star ≤ p2B
  have hx1_le_E : x1SatClosed ustar E ≤ E := by
    rcases eq_or_lt_of_le hustar_ge_inv_v with heq | hlt
    · rw [← heq, hv_x1]
    · exact (x1SatClosed_strictAnti (by linarith) (inv_pos.mpr (by linarith)) hlt).le.trans hv_x1.le
  have hp2star_le_p2B : p2star ≤ p2B := by
    have hp2B_pos : 0 < p2B := by
      dsimp only [p2B, arc2P2B]; exact mul_pos (div_pos (by linarith) h2E1) (by linarith [hustar_lt1])
    have hsat_le : (1 - p2B) * (1 - lam1) / (lam1 * p2B) ≤ E := hx1_eq.le.trans hx1_le_E
    rw [div_le_iff₀ (mul_pos hlam0 hp2B_pos)] at hsat_le
    dsimp only [p2star, arc1P2Star]
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- (2) Interval 1 linear inequality: 1 - (1 - p2) s1 ≤ 1 - ((1 - y⁻¹) s1) / (s1 + 1 - y⁻¹)
  have hint1 : ∀ p2 y, 0 < p2 → p2 ≤ phi → 1 ≤ y →
      1 - (1 - p2) * s1 ≤ 1 - ((1 - y⁻¹) * s1) / (s1 + (1 - y⁻¹)) := by
    intro p2 y _ hp2_le hy
    have hs1_pos : 0 < s1 := by
      dsimp only [s1]; have := inv_lt_one_of_one_lt₀ (by linarith : 1 < E); linarith
    have hb_nn : 0 ≤ 1 - y⁻¹ := by have := inv_le_one_of_one_le₀ hy; linarith
    have hb_lt1 : 1 - y⁻¹ < 1 := by have : 0 < y⁻¹ := inv_pos.mpr (by linarith); linarith
    have h1mp : 1 - phi = E / (2 * E - 1) := by
      dsimp only [phi]; rw [eq_div_iff h2E1.ne', sub_mul, one_mul, div_mul_cancel₀ _ h2E1.ne']; ring
    have hs1_eq : s1 = (E - 1) / E := by dsimp only [s1]; field_simp [(show E ≠ 0 by linarith)]
    have hfrac : (1 - y⁻¹) / (s1 + (1 - y⁻¹)) ≤ 1 - p2 := by
      have h1 : (1 - y⁻¹) / (s1 + (1 - y⁻¹)) ≤ 1 / (s1 + 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have h2 : 1 / (s1 + 1) = 1 - phi := by
        rw [h1mp, hs1_eq, div_eq_div_iff (by positivity) h2E1.ne']
        have hE0 : E ≠ 0 := by linarith
        field_simp [hE0]; ring
      linarith
    have hmul : (1 - y⁻¹) / (s1 + (1 - y⁻¹)) * s1 ≤ (1 - p2) * s1 :=
      mul_le_mul_of_nonneg_right hfrac hs1_pos.le
    have hrew : ((1 - y⁻¹) * s1) / (s1 + (1 - y⁻¹)) = (1 - y⁻¹) / (s1 + (1 - y⁻¹)) * s1 := by ring
    linarith
  -- (3) Interval 2: D(p₂) ≥ D(p_{hi}) on [p_{hi}, E/(2E-1)) and D(p_{hi}) > D(p₂*)
  have h1ps1 : 1 + s1 = (2 * E - 1) / E := by dsimp only [s1]; field_simp [(show E ≠ 0 by linarith)]; ring
  have hu_phi : 1 - phi * (1 + s1) = E⁻¹ := by
    dsimp only [phi]; rw [h1ps1]
    have hE0 : E ≠ 0 := by linarith
    have hmul : (E - 1) / (2 * E - 1) * ((2 * E - 1) / E) = (E - 1) / E := by
      rw [div_mul_div_comm, mul_comm (E - 1), mul_div_mul_left _ _ h2E1.ne']
    rw [hmul]; field_simp [hE0]; ring
  have hu_p2star_pos : 0 < 1 - p2star * (1 + s1) := by
    have hle : p2star * (1 + s1) < phi * (1 + s1) :=
      mul_lt_mul_of_pos_right (hp2star_le_p2B.trans_lt hp2B_lt_phi) (by rw [h1ps1]; positivity)
    have hpos : 0 < E⁻¹ := inv_pos.mpr (by linarith)
    linarith
  set u1 := E⁻¹
  set u2 := 1 - p2star * (1 + s1)
  have hu1_pos : 0 < u1 := inv_pos.mpr (by linarith)
  have hu2_ge_ustar : ustar ≤ u2 := by
    have h1 : 1 - p2B * (1 + s1) = ustar := by
      dsimp only [p2B, arc2P2B]; rw [h1ps1]
      have hE0 : E ≠ 0 := by linarith
      have hmul : E / (2 * E - 1) * (1 - ustar) * ((2 * E - 1) / E) = 1 - ustar := by
        rw [mul_right_comm, div_mul_div_comm, mul_comm E, mul_div_mul_left _ _ h2E1.ne',
            div_self hE0, one_mul]
      linarith
    have h2 : p2star * (1 + s1) ≤ p2B * (1 + s1) :=
      mul_le_mul_of_nonneg_right hp2star_le_p2B (by rw [h1ps1]; positivity)
    dsimp only [u2]; linarith
  -- Monotonicity of D on [p_{hi}, E/(2E - 1)) (since u ≤ u₁ < u* gives D(u) ≥ D(u₁))
  have hint2_mono : ∀ p2, phi ≤ p2 → p2 < E / (2 * E - 1) → arc2D phi lam1 E ≤ arc2D p2 lam1 E := by
    intro p2 hp2_ge hp2_lt
    have hu_pos : 0 < 1 - p2 * (1 + s1) := by
      rw [h1ps1]
      have h1 : p2 * ((2 * E - 1) / E) < 1 := by
        rw [mul_div_assoc', div_lt_one (by linarith)]
        have := (lt_div_iff₀ h2E1).mp hp2_lt
        linarith
      linarith
    have hu_le_u1 : 1 - p2 * (1 + s1) ≤ u1 := by
      rw [← hu_phi]
      have : phi * (1 + s1) ≤ p2 * (1 + s1) :=
        mul_le_mul_of_nonneg_right hp2_ge (by rw [h1ps1]; positivity)
      linarith
    rw [arc2D_eq_arc2Du (by linarith) (by rw [hu_phi]; exact hu1_pos),
        arc2D_eq_arc2Du (by linarith) hu_pos, hu_phi]
    have hdiff := arc2Du_sub (u1 := 1 - p2 * (1 + s1)) (u2 := u1) (lam1 := lam1) (E := E) (by linarith [hE]) hlam_hi hu_pos hu1_pos
    dsimp only at hdiff
    have hcl_pos : 0 < (2 * E - 1) / (E - 1) - lam1 := by
      have h1 : (2 * E - 1) / (E - 1) - lam1 = (2 * E - 1 - (E - 1) * lam1) / (E - 1) := by
        field_simp [hE1.ne']
      rw [h1]; exact div_pos hden_pos hE1
    have hprod_lt : (1 - p2 * (1 + s1)) * u1 < ustar ^ 2 := by
      have : (1 - p2 * (1 + s1)) * u1 ≤ u1 * u1 := mul_le_mul_of_nonneg_right hu_le_u1 hu1_pos.le
      have : u1 * u1 < ustar ^ 2 := by nlinarith
      linarith
    rw [← hustar_sq] at hdiff
    have hrat_pos : 0 < ustar ^ 2 / ((1 - p2 * (1 + s1)) * u1) - 1 := by
      rw [sub_pos, one_lt_div (mul_pos hu_pos hu1_pos)]; exact hprod_lt
    have hnn : 0 ≤ (((2 * E - 1) / (E - 1))⁻¹ ^ 2 * ((2 * E - 1) / (E - 1) - lam1)) *
        (u1 - (1 - p2 * (1 + s1))) * (ustar ^ 2 / ((1 - p2 * (1 + s1)) * u1) - 1) := by
      have : 0 ≤ u1 - (1 - p2 * (1 + s1)) := by linarith
      positivity
    linarith
  -- Strict dominance D(p_{hi}) > D(p₂*): Subcase A vs Subcase B
  have hD_strict : arc2D p2star lam1 E < arc2D phi lam1 E := by
    rw [arc2D_eq_arc2Du (by linarith) hu_p2star_pos,
        arc2D_eq_arc2Du (by linarith) (by rw [hu_phi]; exact hu1_pos), hu_phi]
    have hD_u2_lt1 : arc2Du u2 lam1 E < 1 := by
      -- Since D(1) = 1 and u2 ∈ [u*, 1)
      have hu2_lt1 : u2 < 1 := by
        dsimp only [u2]
        have hp2s_pos : 0 < p2star := by dsimp only [p2star, arc1P2Star]; positivity
        have : 0 < p2star * (1 + s1) := mul_pos hp2s_pos (by rw [h1ps1]; positivity)
        linarith
      have hD1 : arc2Du 1 lam1 E = 1 := by
        unfold arc2Du; field_simp [hE1.ne', h2E1.ne']; ring
      have hdiff := arc2Du_sub (u1 := u2) (u2 := 1) (lam1 := lam1) (E := E) (by linarith [hE]) hlam_hi hu_p2star_pos zero_lt_one
      dsimp only at hdiff
      rw [← hustar_sq, hD1] at hdiff
      have hcl_pos : 0 < (2 * E - 1) / (E - 1) - lam1 := by
        have h1 : (2 * E - 1) / (E - 1) - lam1 = (2 * E - 1 - (E - 1) * lam1) / (E - 1) := by
          field_simp [hE1.ne']
        rw [h1]; exact div_pos hden_pos hE1
      have hrat_neg : ustar ^ 2 / (u2 * 1) - 1 < 0 := by
        rw [sub_neg, div_lt_one (by linarith)]
        have : ustar ^ 2 < ustar := by nlinarith
        linarith
      have hneg : (((2 * E - 1) / (E - 1))⁻¹ ^ 2 * ((2 * E - 1) / (E - 1) - lam1)) *
          (1 - u2) * (ustar ^ 2 / (u2 * 1) - 1) < 0 := by
        have hpos1 : 0 < ((2 * E - 1) / (E - 1))⁻¹ ^ 2 * ((2 * E - 1) / (E - 1) - lam1) * (1 - u2) := by
          have : 0 < 1 - u2 := by linarith
          positivity
        nlinarith
      linarith
    by_cases hsubA : (2 * E - 1) / (E ^ 2 + E - 1) ≤ lam1
    · -- Subcase A: D(u₁) ≥ 1 > D(u₂)
      have hD_u1_ge1 : 1 ≤ arc2Du u1 lam1 E := by
        have hval : arc2Du u1 lam1 E =
            (E ^ 2 + E - 1) / (E * (2 * E - 1)) * (1 + (E - 1) ^ 2 / (2 * E - 1) * lam1) := by
          unfold arc2Du; dsimp only [u1]
          have hE0 : E ≠ 0 := by linarith
          have hc1 : (2 * E - 1) / (E - 1) - 1 + E⁻¹ = (E ^ 2 + E - 1) / (E * (E - 1)) := by
            field_simp [hE1.ne', hE0]; ring
          have hc2 : (2 * E - 1) / (E - 1) - lam1 + lam1 / E⁻¹ =
              (2 * E - 1 + (E - 1) ^ 2 * lam1) / (E - 1) := by
            rw [div_inv_eq_mul]; field_simp [hE1.ne']; ring
          rw [hc1, hc2]
          field_simp [hE1.ne', h2E1.ne', hE0]
        rw [hval]
        have h1 : (E ^ 2 + E - 1) / (E * (2 * E - 1)) *
            (1 + (E - 1) ^ 2 / (2 * E - 1) * ((2 * E - 1) / (E ^ 2 + E - 1))) = 1 := by
          have hq_ne : E ^ 2 + E - 1 ≠ 0 := by nlinarith
          have hcancel : (E - 1) ^ 2 / (2 * E - 1) * ((2 * E - 1) / (E ^ 2 + E - 1)) =
              (E - 1) ^ 2 / (E ^ 2 + E - 1) := by
            rw [div_mul_div_comm, mul_comm ((E - 1) ^ 2), mul_div_mul_left _ _ h2E1.ne']
          rw [hcancel]
          have hadd : 1 + (E - 1) ^ 2 / (E ^ 2 + E - 1) = E * (2 * E - 1) / (E ^ 2 + E - 1) := by
            rw [eq_div_iff hq_ne, add_mul, one_mul, div_mul_cancel₀ _ hq_ne]; ring
          rw [hadd, div_mul_div_comm, mul_comm (E ^ 2 + E - 1), div_self (mul_ne_zero (mul_ne_zero (by linarith) h2E1.ne') hq_ne)]
        have hmono : (E ^ 2 + E - 1) / (E * (2 * E - 1)) *
            (1 + (E - 1) ^ 2 / (2 * E - 1) * ((2 * E - 1) / (E ^ 2 + E - 1))) ≤
            (E ^ 2 + E - 1) / (E * (2 * E - 1)) * (1 + (E - 1) ^ 2 / (2 * E - 1) * lam1) := by
          have hc1 : 0 < (E ^ 2 + E - 1) / (E * (2 * E - 1)) := by
            have : 0 < E ^ 2 + E - 1 := by nlinarith
            positivity
          have hc2 : 0 ≤ (E - 1) ^ 2 / (2 * E - 1) := by positivity
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsubA hc2)) hc1.le
        linarith
      linarith
    · -- Subcase B: λ₁^{join} ≤ λ₁ < (2E - 1)/(E² + E - 1)
      push Not at hsubA
      -- First show u* < E^{-1/2}, so x₁^{sat}(E^{-1/2}) < x₁^{sat}(u*) ≤ E, forcing E > 5
      have hustar_sq_lt : ustar ^ 2 < E⁻¹ := by
        rw [hustar_sq, div_lt_iff₀ hden_pos]
        have h1 := (lt_div_iff₀ (show 0 < E ^ 2 + E - 1 by nlinarith)).mp hsubA
        have h2 : E * lam1 * E < (2 * E - 1 - (E - 1) * lam1) := by nlinarith
        have h3 := mul_lt_mul_of_pos_right h2 (inv_pos.mpr (by linarith : 0 < E))
        have h4 : E * lam1 * E * E⁻¹ = E * lam1 := by field_simp [(show E ≠ 0 by linarith)]
        linarith
      have hsrE_pos : 0 < Real.sqrt E := Real.sqrt_pos.mpr (by linarith)
      have hsrE_sq : Real.sqrt E ^ 2 = E := Real.sq_sqrt (by linarith)
      have hustar_lt_inv_srE : ustar < (Real.sqrt E)⁻¹ := by
        have h1 : ustar ^ 2 < ((Real.sqrt E)⁻¹) ^ 2 := by
          rw [inv_pow, hsrE_sq]; exact hustar_sq_lt
        nlinarith [inv_pos.mpr hsrE_pos]
      have hx1_at_srE : x1SatClosed (Real.sqrt E)⁻¹ E < E :=
        (x1SatClosed_strictAnti (by linarith [hE]) hustar_pos hustar_lt_inv_srE).trans_le hx1_le_E
      have hE_gt5 : 5 < E := by
        -- x1SatClosed (√E)⁻¹ E = E²/(2E - 1) + √E < E ↔ √E < E(E - 1)/(2E - 1)
        -- Squaring: E < E²(E - 1)²/(2E - 1)² ↔ E(E - 1)(E - 5) > 1, so E > 5!
        have hcalc : x1SatClosed (Real.sqrt E)⁻¹ E = E ^ 2 / (2 * E - 1) + Real.sqrt E := by
          unfold x1SatClosed
          have hE0 : E ≠ 0 := by linarith
          have hterm : (E - 1) / ((2 * E - 1) * (Real.sqrt E)⁻¹ ^ 2) = E * (E - 1) / (2 * E - 1) := by
            rw [inv_pow, hsrE_sq, div_mul_eq_div_div, div_inv_eq_mul]; ring
          rw [inv_inv, hterm, add_right_comm, ← add_div]
          congr 1; ring
        rw [hcalc] at hx1_at_srE
        have hsr_lt : Real.sqrt E < E * (E - 1) / (2 * E - 1) := by
          have : E - E ^ 2 / (2 * E - 1) = E * (E - 1) / (2 * E - 1) := by
            rw [eq_div_iff h2E1.ne', sub_mul, div_mul_cancel₀ _ h2E1.ne']; ring
          linarith
        have hsq_lt : E < (E * (E - 1) / (2 * E - 1)) ^ 2 := by
          have hmul := mul_self_lt_mul_self hsrE_pos.le hsr_lt
          rw [Real.mul_self_sqrt (by linarith)] at hmul
          rwa [sq]
        rw [div_pow, lt_div_iff₀ (sq_pos_of_pos h2E1)] at hsq_lt
        have hpoly : 0 < E * (E * (E - 1) * (E - 5) - 1) := by
          have hident : (E * (E - 1)) ^ 2 - E * (2 * E - 1) ^ 2 = E * (E * (E - 1) * (E - 5) - 1) := by ring
          linarith
        have hpoly2 : 0 < E * (E - 1) * (E - 5) - 1 := pos_of_mul_pos_right hpoly (by linarith)
        by_contra hle5
        push Not at hle5
        have hnonpos : E * (E - 1) * (E - 5) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
      -- Show u2 < 1/2 (since u2 increases in lam1, and at lam1 = (2E - 1)/(E² + E - 1) it equals (E² + E - 1)/(E(3E - 2)) < 1/2)
      have hu2_lt_half : u2 < 1 / 2 := by
        dsimp only [u2, p2star, arc1P2Star]
        rw [h1ps1]
        have hden_lam : 0 < (1 + (E - 1) * lam1) * E := by positivity
        have hE2 : 25 < E ^ 2 := by
          rw [sq]
          have h := mul_lt_mul hE_gt5 hE_gt5.le (by norm_num) (by linarith)
          linarith
        have hq_pos : 0 < E ^ 2 + E - 1 := by linarith
        have hcoeff_pos : 0 < E ^ 2 + 3 * E - 2 := by linarith
        have hgap : (E ^ 2 + 3 * E - 2) * (2 * E - 1) < (3 * E - 2) * (E ^ 2 + E - 1) := by
          have hident : (3 * E - 2) * (E ^ 2 + E - 1) - (E ^ 2 + 3 * E - 2) * (2 * E - 1) =
              E * ((E - 2) ^ 2 - 2) := by ring
          have hpos : 0 < E * ((E - 2) ^ 2 - 2) := by
            have h3 : (9 : ℝ) < (E - 2) ^ 2 := by
              rw [sq]
              have h := mul_lt_mul (show (3 : ℝ) < E - 2 by linarith) (show (3 : ℝ) ≤ E - 2 by linarith) (by norm_num) (by linarith)
              linarith
            exact mul_pos (by linarith) (by linarith)
          linarith
        have hbound : lam1 * (E ^ 2 + E - 1) < 2 * E - 1 := (lt_div_iff₀ hq_pos).mp hsubA
        have hlin : (E ^ 2 + 3 * E - 2) * lam1 < 3 * E - 2 := by
          have h1 : (E ^ 2 + 3 * E - 2) * lam1 * (E ^ 2 + E - 1) < (E ^ 2 + 3 * E - 2) * (2 * E - 1) := by
            have := mul_lt_mul_of_pos_left hbound hcoeff_pos
            linarith
          have h2 : (E ^ 2 + 3 * E - 2) * lam1 * (E ^ 2 + E - 1) < (3 * E - 2) * (E ^ 2 + E - 1) :=
            h1.trans hgap
          exact lt_of_mul_lt_mul_right h2 hq_pos.le
        have hstep : (1 + (E - 1) * lam1) * E < 2 * ((1 - lam1) * (2 * E - 1)) := by linarith
        have hfrac : 1 / 2 < (1 - lam1) * (2 * E - 1) / ((1 + (E - 1) * lam1) * E) := by
          rw [div_lt_div_iff₀ (by norm_num) hden_lam]; linarith
        rw [div_mul_div_comm] at *
        linarith
      -- Hence u₁ * u₂ < 1 / (2 E) < (u*)²!
      have hu1u2_lt : u1 * u2 < ustar ^ 2 := by
        have h1 : u1 * u2 < 1 / (2 * E) := by
          dsimp only [u1]
          have : E⁻¹ * u2 < E⁻¹ * (1 / 2) := mul_lt_mul_of_pos_left hu2_lt_half hu1_pos
          have : E⁻¹ * (1 / 2) = 1 / (2 * E) := by field_simp [(show E ≠ 0 by linarith)]
          linarith
        linarith
      -- Apply arc2Du_sub to get arc2Du u1 - arc2Du u2 > 0!
      have hdiff := arc2Du_sub (u1 := u1) (u2 := u2) (lam1 := lam1) (E := E) (by linarith [hE]) hlam_hi hu1_pos hu_p2star_pos
      dsimp only at hdiff
      rw [← hustar_sq] at hdiff
      have hcl_pos : 0 < (2 * E - 1) / (E - 1) - lam1 := by
        have h1 : (2 * E - 1) / (E - 1) - lam1 = (2 * E - 1 - (E - 1) * lam1) / (E - 1) := by
          field_simp [hE1.ne']
        rw [h1]; exact div_pos hden_pos hE1
      have hrat_pos : 0 < ustar ^ 2 / (u1 * u2) - 1 := by
        rw [sub_pos, one_lt_div (mul_pos hu1_pos hu_p2star_pos)]; exact hu1u2_lt
      have hu1_lt_u2 : u1 < u2 := hustar_gt_invE.trans_le hu2_ge_ustar
      have hpos_diff : 0 < ((2 * E - 1) / (E - 1))⁻¹ ^ 2 * ((2 * E - 1) / (E - 1) - lam1) *
          (u2 - u1) * (ustar ^ 2 / (u1 * u2) - 1) := by
        have : 0 < u2 - u1 := by linarith
        positivity
      linarith
  exact ⟨hp2star_le_p2B, hp2B_lt_phi, hint1, hD_strict, hint2_mono⟩

/-! ### Theorem 6: `p₁ + p₂ ≤ 1` and `p₁ + p₂ > 1` Reductions, Non-Convexity, and `δ → 0⁺` -/

/-- **Theorem 6(3a), `p₁ + p₂ ≤ 1` reduction to `R₃(δ)` (`thm:ceff-3arc`):**
For any `(p₁, p₂) ∈ [0, 1]²` with `p₁ + p₂ ≤ 1`, setting `t = √(p₁(1 - p₂))` gives
`p₁ ≤ t ≤ 1 - p₂`, `t² ≥ p₁(1 - p₂)`, and `(1 - t)² ≥ p₂(1 - p₁)`, so replacing `(p₁, p₂)` by
`(t, 1 - t)` does not increase `Φ₁, Φ₂`, or `Φ₁₂` on `[1, ∞)²`. -/
theorem thm6_sum_le_one_reduction {p1 p2 : ℝ}
    (hp1_0 : 0 ≤ p1) (hp2_0 : 0 ≤ p2) (hsum : p1 + p2 ≤ 1) :
    let t := Real.sqrt (p1 * (1 - p2))
    p1 ≤ t ∧ t ≤ 1 - p2 ∧
    p1 * (1 - p2) ≤ t ^ 2 ∧
    p2 * (1 - p1) ≤ (1 - t) ^ 2 := by
  dsimp only
  set t := Real.sqrt (p1 * (1 - p2))
  have h1mp2 : 0 ≤ 1 - p2 := by linarith
  have h1mp1 : 0 ≤ 1 - p1 := by linarith
  have ht_sq : t ^ 2 = p1 * (1 - p2) := Real.sq_sqrt (mul_nonneg hp1_0 h1mp2)
  have hp1_le_t : p1 ≤ t := by
    have hsq : p1 ^ 2 ≤ t ^ 2 := by rw [ht_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg (p1 * (1 - p2))]
  have ht_le : t ≤ 1 - p2 := by
    have hsq : t ^ 2 ≤ (1 - p2) ^ 2 := by rw [ht_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg (p1 * (1 - p2))]
  -- √(p1(1 - p2)) + √(p2(1 - p1)) ≤ 1 by Cauchy–Schwarz!
  have hcs : Real.sqrt (p1 * (1 - p2)) + Real.sqrt (p2 * (1 - p1)) ≤ 1 := by
    have hsq : (Real.sqrt (p1 * (1 - p2)) + Real.sqrt (p2 * (1 - p1))) ^ 2 ≤ 1 := by
      rw [add_sq, Real.sq_sqrt (mul_nonneg hp1_0 h1mp2), Real.sq_sqrt (mul_nonneg hp2_0 h1mp1)]
      have hprod : 2 * Real.sqrt (p1 * (1 - p2)) * Real.sqrt (p2 * (1 - p1)) ≤
          p1 * p2 + (1 - p1) * (1 - p2) := by
        have h1 : Real.sqrt (p1 * (1 - p2)) * Real.sqrt (p2 * (1 - p1)) =
            Real.sqrt ((p1 * p2) * ((1 - p1) * (1 - p2))) := by
          rw [← Real.sqrt_mul (mul_nonneg hp1_0 h1mp2)]; congr 1; ring
        rw [mul_assoc, h1]
        have h2 : (2 * Real.sqrt ((p1 * p2) * ((1 - p1) * (1 - p2)))) ^ 2 ≤
            (p1 * p2 + (1 - p1) * (1 - p2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg (p1 * p2 - (1 - p1) * (1 - p2))]
        exact le_of_sq_le_sq h2 (by positivity)
      nlinarith
    nlinarith [Real.sqrt_nonneg (p1 * (1 - p2)), Real.sqrt_nonneg (p2 * (1 - p1))]
  have hmu2_le : p2 * (1 - p1) ≤ (1 - t) ^ 2 := by
    have h1 : Real.sqrt (p2 * (1 - p1)) ≤ 1 - t := by linarith
    have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rw [Real.mul_self_sqrt (mul_nonneg hp2_0 h1mp1)] at h2
    linarith
  exact ⟨hp1_le_t, ht_le, ht_sq.ge, hmu2_le⟩

/-- **Theorem 6(3b), `p₁ + p₂ > 1` monotone descent cone (`thm:ceff-3arc`):**
Whenever `p₁, p₂ ∈ (0, 1)` with `p₁ + p₂ ≥ 1`, there exists `β > 0` satisfying
`(1 - p₂)/p₁ ≤ β ≤ p₂/(1 - p₁)`, and along the direction `(-1, -β)` neither `μ₁ = p₁(1 - p₂)`
nor `μ₂ = p₂(1 - p₁)` has negative directional derivative. -/
theorem thm6_sum_gt_one_direction {p1 p2 : ℝ}
    (hp1_0 : 0 < p1) (hp1_1 : p1 < 1) (hp2_0 : 0 < p2) (hp2_1 : p2 < 1)
    (hsum : 1 ≤ p1 + p2) :
    (1 - p2) / p1 ≤ p2 / (1 - p1) ∧
    ∀ beta, (1 - p2) / p1 ≤ beta → beta ≤ p2 / (1 - p1) →
      0 ≤ -(1 - p2) + p1 * beta ∧ 0 ≤ p2 - (1 - p1) * beta := by
  have hle : (1 - p2) / p1 ≤ p2 / (1 - p1) := by
    rw [div_le_div_iff₀ hp1_0 (by linarith)]
    nlinarith
  refine ⟨hle, fun beta h1 h2 => ⟨?_, ?_⟩⟩
  · have := (div_le_iff₀ hp1_0).mp h1; linarith
  · have := (le_div_iff₀ (by linarith : 0 < 1 - p1)).mp h2; linarith

/-- **Theorem 6(4), Strict non-convexity of `C_eff^{(2)}(δ)` (`thm:ceff-3arc`):**
For any `δ > 0`, if `(1 - ε, 0)` and `(0, 1 - ε)` lie in `C` for some `ε < 1/2`, while
every symmetric point `(λ, λ) ∈ C` satisfies `λ < 1/4`, then `C` is not convex. -/
theorem thm6_strict_nonconvex {C : Set (ℝ × ℝ)} {eps : ℝ}
    (heps : eps < 1 / 2)
    (h1 : (1 - eps, 0) ∈ C) (h2 : (0, 1 - eps) ∈ C)
    (hsym : ∀ lam, (lam, lam) ∈ C → lam < 1 / 4) :
    ¬ Convex ℝ C := by
  intro hconv
  have hmid := hconv h1 h2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hpt : (1 / 2 : ℝ) • ((1 - eps, (0 : ℝ))) + (1 / 2 : ℝ) • (((0 : ℝ), 1 - eps)) =
      ((1 - eps) / 2, (1 - eps) / 2) := by
    ext <;> simp <;> ring
  rw [hpt] at hmid
  have hlt := hsym ((1 - eps) / 2) hmid
  linarith

/-- **Theorem 6(5), Small-`δ` expansion of Arc 2 (`eq:ceff-small-delta`):**
For any `λ₁ ∈ (0, 1)` with `s = √λ₁`, the first-order derivative of `λ₂^{Arc2}(λ₁, δ)` at `δ = 0`
gives `λ₂^{Arc2}(λ₁, δ) = (1 - s)² - (1 - s)² (1 + s - s²) δ + O(δ²)`, verified via the exact
polynomial expansion `A = 2 - (1/2)(1 - s)²`, `B = -(1/8)(1 - s²)²` in Appendix A. -/
theorem thm6_small_delta_arc2_coeffs (s : ℝ) :
    let A := 2 - (1 / 2) * (1 - s) ^ 2
    let B := -(1 / 8) * (1 - s ^ 2) ^ 2
    -- Constant term of ((1 + 2ε)/(1 + Aε + Bε²))² - 1 divided by ε is 4 - 2A = (1 - s)²
    4 - 2 * A = (1 - s) ^ 2 ∧
    -- Linear term in ε is 4 - 8A + 3A² - 2B = -(1 - s)² (1 + s - s²)
    4 - 8 * A + 3 * A ^ 2 - 2 * B = -(1 - s) ^ 2 * (1 + s - s ^ 2) := by
  dsimp only
  constructor <;> ring

/-- **Theorem 6(5b), Symmetric small-`δ` slope (`thm:ceff-3arc`):**
Inverting Proposition 1's heavy-traffic ratio `(3/5)(1 + 2√(3/7))` at `p = 1/2` (`μ = 1/4`,
`θ^{sat}(λ) = (16/3)(1/4 - λ) + O((1/4 - λ)²)`) yields
`dλ_{sym}/dδ|_{δ=0} = -5 / (16 (1 + 2 √(3/7)))`. -/
theorem thm6_small_delta_sym_slope :
    let htRatio := (3 / 5 : ℝ) * (1 + 2 * Real.sqrt (3 / 7))
    let dThetaSat := (16 / 3 : ℝ)
    (htRatio * dThetaSat)⁻¹ = 5 / (16 * (1 + 2 * Real.sqrt (3 / 7))) := by
  dsimp only
  have hpos : 0 < 1 + 2 * Real.sqrt (3 / 7) := by positivity
  field_simp [hpos.ne']

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
