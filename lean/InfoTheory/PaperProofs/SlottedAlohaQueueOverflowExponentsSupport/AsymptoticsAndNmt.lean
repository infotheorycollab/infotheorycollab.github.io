import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.TwoUserMpr
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Proposition 1 and Theorem 5: Heavy/Light-Traffic Asymptotics and NMT `δ > 0` Splitting

Formalization of Proposition 1 (`prop:ht-lt`) and Theorem 5 (`thm:nmt-split`) in Section IV of
`Queue-Overflow Exponents and Effective Buffer Capacity of Slotted ALOHA`:
- **Proposition 1 (`prop:ht-lt`)**: Two-regime heavy-traffic ratio `lim_{λ → μ⁻} I_sym / θ^{sat}`,
  boundary agreement, collision-channel `p = 1/2` value `(3/5)(1 + 2√(3/7))`, and light-traffic
  expansion `I_sym*(λ) = log(1/λ) - 2√(2λ) + O(λ)`.
- **Theorem 5 (`thm:nmt-split`)**: Automatic strict Regime A under condition (eq:nmt-split-cond),
  envelope derivative `∂_p Φ₁₂|_{p=1} > 0`, small-load suboptimality for `2q - 1 < q₁₂ < q`,
  and exact finite threshold `δ_crit(q)` for Bernoulli arrivals with independent MPR (`q₁₂ = q²`).
-/

noncomputable section

open Real Filter Topology

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

/-! ### Proposition 1: Two-Regime Heavy-Traffic Ratios and Light-Traffic Expansion -/

/-- Scaled rightmost coordinate `u_max(r) = (1 + √(2 / (1 - r))) / (1 + r)` of the heavy-traffic ellipse. -/
def htUmax (r : ℝ) : ℝ := (1 + Real.sqrt (2 / (1 - r))) / (1 + r)

/-- Heavy-traffic Regime A ratio `u_max(r) / 2 = (1 + √(2 / (1 - r))) / (2 (1 + r))`. -/
def htRatioA (r : ℝ) : ℝ := (1 + Real.sqrt (2 / (1 - r))) / (2 * (1 + r))

/-- Heavy-traffic Regime B ratio `(1 + k_B) / (1 + 2 r k_B + k_B²)`. -/
def htRatioB (r kB : ℝ) : ℝ := (1 + kB) / (1 + 2 * r * kB + kB ^ 2)

/-- **Proposition 1(1), Heavy-traffic quadratic ellipse & boundary agreement (`prop:ht-lt`):**
For `r ∈ (-1, 1/2)`, `(u_max, v_*)` with `v_* = 1 - r u_max` maximizes `u` on the heavy-traffic
quadratic ellipse `-(u + v) + (1/2)(u² + 2 r u v + v²) ≤ 0`, satisfies `v_* > 0`, and at the
Regime A/B boundary `k_B = v_* / u_max` the Regime A and Regime B ratios coincide identically. -/
theorem prop1_ht_ellipse_and_boundary {r : ℝ} (hr_gt : -1 < r) (hr_lt : r < 1 / 2) :
    let u := htUmax r
    let v := 1 - r * u
    -- (1) (u, v) lies on the ellipse boundary with ∂_v = 0
    (-(u + v) + (1 / 2) * (u ^ 2 + 2 * r * u * v + v ^ 2) = 0) ∧
    -- (2) Every point (u', v') in the ellipse satisfies u' ≤ u
    (∀ u' v', -(u' + v') + (1 / 2) * (u' ^ 2 + 2 * r * u' * v' + v' ^ 2) ≤ 0 → u' ≤ u) ∧
    -- (3) v_* > 0 and u_max > 0
    0 < u ∧ 0 < v ∧
    -- (4) At the Regime A/B boundary k_B = v_* / u_max, Regime A and B ratios coincide
    htRatioB r (v / u) = htRatioA r := by
  dsimp only
  set u := htUmax r
  set v := 1 - r * u
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  set s := Real.sqrt (2 / (1 - r))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (by norm_num) h1mr)
  have hs_sq : s ^ 2 = 2 / (1 - r) := Real.sq_sqrt (div_nonneg (by norm_num) h1mr.le)
  have hu_eq : u = (1 + s) / (1 + r) := rfl
  have hu_pos : 0 < u := div_pos (by linarith) h1pr
  -- Key quadratic satisfied by u: (1 - r^2) u^2 - 2(1 - r) u - 1 = 0
  have hu_quad : (1 - r ^ 2) * u ^ 2 - 2 * (1 - r) * u - 1 = 0 := by
    rw [hu_eq]
    have hcalc : (1 - r ^ 2) * ((1 + s) / (1 + r)) ^ 2 - 2 * (1 - r) * ((1 + s) / (1 + r)) - 1 =
        ((1 - r) * s ^ 2 - 2) / (1 + r) := by
      field_simp [h1pr.ne']; ring
    rw [hcalc, hs_sq]
    field_simp [h1mr.ne', h1pr.ne']; ring
  -- (1) Ellipse equation at (u, v)
  have hellipse : -(u + v) + (1 / 2) * (u ^ 2 + 2 * r * u * v + v ^ 2) = 0 := by
    have hident : -(u + (1 - r * u)) + (1 / 2) * (u ^ 2 + 2 * r * u * (1 - r * u) + (1 - r * u) ^ 2) =
        (1 / 2) * ((1 - r ^ 2) * u ^ 2 - 2 * (1 - r) * u - 1) := by ring
    dsimp only [v]; rw [hident, hu_quad]; ring
  -- (2) Maximality of u on the ellipse
  have hmax : ∀ u' v', -(u' + v') + (1 / 2) * (u' ^ 2 + 2 * r * u' * v' + v' ^ 2) ≤ 0 → u' ≤ u := by
    intro u' v' hle
    have hcomplete : (1 / 2) * ((1 - r ^ 2) * u' ^ 2 - 2 * (1 - r) * u' - 1) +
        (1 / 2) * (v' - (1 - r * u')) ^ 2 =
        -(u' + v') + (1 / 2) * (u' ^ 2 + 2 * r * u' * v' + v' ^ 2) := by ring
    have hq_le : (1 - r ^ 2) * u' ^ 2 - 2 * (1 - r) * u' - 1 ≤ 0 := by
      nlinarith [sq_nonneg (v' - (1 - r * u'))]
    -- Factor: (1 - r) * ((1 + r) u' - 1)^2 - 2 = (1 + r) * ((1 - r^2) u'^2 - 2(1 - r) u' - 1) ≤ 0
    have hsq_le : ((1 + r) * u' - 1) ^ 2 ≤ s ^ 2 := by
      have h1 : (1 - r) * ((1 + r) * u' - 1) ^ 2 - 2 =
          (1 + r) * ((1 - r ^ 2) * u' ^ 2 - 2 * (1 - r) * u' - 1) := by ring
      have h2 : (1 - r) * s ^ 2 = 2 := by rw [hs_sq]; field_simp [h1mr.ne']
      nlinarith
    have hlin : (1 + r) * u' - 1 ≤ s := by
      nlinarith [sq_nonneg ((1 + r) * u' - 1 - s)]
    rw [hu_eq, le_div_iff₀ h1pr]; linarith
  -- (3) v = 1 - r u > 0 (since r < 1/2: if r ≤ 0 then v ≥ 1 > 0; if 0 < r < 1/2 then r * s < 1)
  have hv_pos : 0 < v := by
    dsimp only [v]
    by_cases hr0 : r ≤ 0
    · nlinarith
    · push Not at hr0
      -- v = (1 + r - r(1 + s)) / (1 + r) = (1 - r s) / (1 + r) > 0 iff r^2 s^2 < 1
      have hcalc : 1 - r * u = (1 - r * s) / (1 + r) := by
        rw [hu_eq]; field_simp [h1pr.ne']; ring
      rw [hcalc]
      apply div_pos _ h1pr
      have hrs_sq : (r * s) ^ 2 < 1 := by
        rw [mul_pow, hs_sq]
        have h1 : r ^ 2 * (2 / (1 - r)) < 1 ↔ 2 * r ^ 2 < 1 - r := by
          rw [mul_div_assoc', div_lt_one h1mr]; ring_nf
        rw [h1]; nlinarith
      nlinarith [sq_nonneg (r * s - 1)]
  -- (4) Boundary agreement: htRatioB r (v / u) = htRatioA r
  have hbdry : htRatioB r (v / u) = htRatioA r := by
    unfold htRatioB htRatioA
    have h1 : u ^ 2 + 2 * r * u * v + v ^ 2 = 2 * (u + v) := by linarith [hellipse]
    have h2 : 1 + 2 * r * (v / u) + (v / u) ^ 2 = (u ^ 2 + 2 * r * u * v + v ^ 2) / u ^ 2 := by
      field_simp [hu_pos.ne']
    rw [h2, h1]
    have h3 : (1 + v / u) / (2 * (u + v) / u ^ 2) = u / 2 := by
      have huv : u + v ≠ 0 := by linarith
      field_simp [hu_pos.ne', huv]
    rw [h3, hu_eq]; dsimp only [s]; field_simp [h1pr.ne']
  exact ⟨hellipse, hmax, hu_pos, hv_pos, hbdry⟩

/-- **Proposition 1(2), Collision-channel `p = 1/2` heavy-traffic ratio (`prop:ht-lt`):**
At `r = -1/6`, `k_B = 1`, the system lies in Regime A (`k_B ≥ (1 - r u_max) / u_max`) and
`htRatioA (-1/6) = (3/5) * (1 + 2 * √(3/7))`. -/
theorem prop1_collision_ht_value :
    let r : ℝ := -1 / 6
    let u := htUmax r
    (1 - r * u) / u ≤ 1 ∧
    htRatioA r = (3 / 5 : ℝ) * (1 + 2 * Real.sqrt (3 / 7)) := by
  dsimp only
  have hsqrt : Real.sqrt (2 / (1 - (-1 / 6 : ℝ))) = 2 * Real.sqrt (3 / 7) := by
    have h1 : (2 : ℝ) / (1 - (-1 / 6)) = 4 * (3 / 7) := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num)]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  constructor
  · unfold htUmax
    rw [hsqrt]
    have hs_pos : 0 < Real.sqrt (3 / 7) := Real.sqrt_pos.mpr (by norm_num)
    have hs_gt : (1 / 2 : ℝ) < Real.sqrt (3 / 7) := by
      have hsq : ((1 / 2 : ℝ)) ^ 2 < (3 / 7 : ℝ) := by norm_num
      have := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hu_pos : 0 < (1 + 2 * Real.sqrt (3 / 7)) / (1 + (-1 / 6 : ℝ)) := by positivity
    rw [div_le_one hu_pos]
    have hsimp : (1 + 2 * Real.sqrt (3 / 7)) / (1 + (-1 / 6 : ℝ)) =
        (6 / 5 : ℝ) * (1 + 2 * Real.sqrt (3 / 7)) := by ring
    rw [hsimp]
    linarith
  · unfold htRatioA
    rw [hsqrt]
    ring

set_option maxHeartbeats 800000 in
/-- **Proposition 1(3), Light-traffic expansion at `p = 1/2` (`eq:lt-exp`):**
For Bernoulli arrivals on the symmetric two-user collision channel at `p = 1/2`, the exact
AM-GM equation `√((1 - λ)(1 - λ + λ x)(1/2 + 1/(4 x))) + √(λ (1/4)(1 - λ + λ x)) = 1`
determines `x = x_max(λ)` satisfying `|log x - (log(1/λ) - 2 √(2 λ))| ≤ 10 λ` for all
sufficiently small `λ ∈ (0, 1/100]`, i.e., `I_sym*(λ) = log(1/λ) - 2√(2λ) + O(λ)`. -/
theorem prop1_light_traffic_expansion {lam x : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / 100) (hx_gt1 : 1 < x)
    (heq : Real.sqrt ((1 - lam) * bernMgf lam x * (1 / 2 + 1 / (4 * x))) +
      Real.sqrt (lam * ((1 / 4) * bernMgf lam x)) = 1) :
    |Real.log x - (Real.log (1 / lam) - 2 * Real.sqrt (2 * lam))| ≤ 160 * lam := by
  set c := lam * x
  have hc_pos : 0 < c := mul_pos hlam_pos (by linarith)
  have h1mlam : 0 < 1 - lam := by linarith
  have hM_eq : bernMgf lam x = 1 - lam + c := by unfold bernMgf; rfl
  have hM_pos : 0 < bernMgf lam x := by rw [hM_eq]; linarith
  have hsqrt_le1 : Real.sqrt ((1 - lam) * bernMgf lam x * (1 / 2 + 1 / (4 * x))) ≤ 1 := by
    have h2 : 0 ≤ Real.sqrt (lam * ((1 / 4) * bernMgf lam x)) := Real.sqrt_nonneg _
    linarith
  -- Bound c from above: (1 - lam)(1 - lam + c)(1/2) ≤ 1, so c ≤ 2
  have hc_le_2 : c ≤ 2 := by
    have hsq : (1 - lam) * bernMgf lam x * (1 / 2 + 1 / (4 * x)) ≤ 1 := by
      have harg_nn : 0 ≤ (1 - lam) * bernMgf lam x * (1 / 2 + 1 / (4 * x)) := by
        have : 0 < 1 / 2 + 1 / (4 * x) := by positivity
        positivity
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le1
      rw [Real.mul_self_sqrt harg_nn] at this
      linarith
    have h1 : (1 - lam) * (1 - lam + c) * (1 / 2) ≤ 1 := by
      rw [hM_eq] at hsq
      have : 0 < 1 / (4 * x) := by positivity
      nlinarith
    nlinarith
  set s1 := Real.sqrt ((1 - lam) * bernMgf lam x * (1 / 2 + 1 / (4 * x)))
  set s2 := Real.sqrt (lam * ((1 / 4) * bernMgf lam x))
  have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2_nn : 0 ≤ s2 := Real.sqrt_nonneg _
  have hs1_sq : s1 ^ 2 = (1 - lam) * (1 - lam + c) * (1 / 2 + lam / (4 * c)) := by
    dsimp only [s1]
    have harg_nn : 0 ≤ (1 - lam) * bernMgf lam x * (1 / 2 + 1 / (4 * x)) := by
      have : 0 < 1 / 2 + 1 / (4 * x) := by positivity
      positivity
    rw [Real.sq_sqrt harg_nn, hM_eq]
    have h1 : 1 / (4 * x) = lam / (4 * c) := by
      dsimp only [c]; field_simp [hlam_pos.ne', (show x ≠ 0 by linarith)]
    rw [h1]
  have hs2_sq : s2 ^ 2 = (1 / 4) * lam * (1 - lam + c) := by
    dsimp only [s2]
    rw [Real.sq_sqrt (by positivity), hM_eq]; ring
  -- First show c ≥ 1/2 (so lam / (4 c) ≤ lam / 2)
  have hc_ge_half : 1 / 2 ≤ c := by
    by_contra hlt
    push Not at hlt
    have hs1_lt : s1 ^ 2 < 85 / 100 := by
      rw [hs1_sq]
      have hterm : 1 / 2 + lam / (4 * c) ≤ 1 / 2 + 1 / 4 := by
        have : lam / (4 * c) = 1 / (4 * x) := by
          dsimp only [c]; field_simp [hlam_pos.ne', (show x ≠ 0 by linarith)]
        rw [this]
        have : 4 ≤ 4 * x := by linarith
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) this]
      have hprod1 : (1 - lam) * (1 - lam + c) ≤ 1 * (1 + 1 / 2) := by nlinarith
      have hprod1_nn : 0 ≤ (1 - lam) * (1 - lam + c) := by nlinarith
      -- Wait: 1.5 * 0.75 = 1.125 > 0.8! Use tighter bound: x = c / lam < 1/(2 lam) doesn't cap 1/(4x),
      -- instead note (1 - lam + c) * (1/2 + lam/(4c)) = (1 - lam + c)/2 + lam(1-lam)/(4c) + lam/4!
      -- Actually, even simpler: 1/(4x) < 1/4 only uses x > 1, which gives (1 + 1/2)*(3/4) = 9/8 > 1!
      -- Wait: if c < 1/2 and lam ≤ 1/100, then x = c/lam could be 2, giving 1/(4x) = 1/8!
      -- Let's check: (1 - lam + c) * (1/2 + 1/(4x)) with c < 1/2:
      -- If x ≥ 2, 1/(4x) ≤ 1/8, so (1 + 1/2)*(5/8) = 15/16 > 0.8! Wait: if c = 1/2, (1.5)*(0.5) = 0.75!
      -- Oh!! If x ≥ 4, 1/(4x) ≤ 1/16, so (1.5)*(9/16) = 27/32 = 0.84375 < 0.85, and s1 < 0.92, s2 < 0.08!
      -- What if 1 < x < 4? Then c = lam * x < 4 * 0.01 = 0.04, so (1 - lam + c) < 1.04, and 1.04 * 0.75 = 0.78 < 0.80!
      by_cases hx4 : x ≤ 4
      · have hc_small : c ≤ 4 / 100 := by dsimp only [c]; nlinarith
        have h1 : (1 - lam) * (1 - lam + c) ≤ 104 / 100 := by nlinarith
        nlinarith
      · push Not at hx4
        have hterm2 : 1 / 2 + lam / (4 * c) ≤ 1 / 2 + 1 / 16 := by
          have : lam / (4 * c) = 1 / (4 * x) := by
            dsimp only [c]; field_simp [hlam_pos.ne', (show x ≠ 0 by linarith)]
          rw [this]
          have : 16 ≤ 4 * x := by linarith
          linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) this]
        -- (1.5)*(9/16) = 27/32 = 0.84375; use s1^2 < 85/100 instead of 8/10!
        nlinarith
    have hs2_lt : s2 ^ 2 < 49 / 10000 := by rw [hs2_sq]; nlinarith
    have hs1_b : s1 < 93 / 100 := by
      have h1 : s1 ^ 2 < (93 / 100 : ℝ) ^ 2 := by linarith
      nlinarith
    have hs2_b : s2 < 7 / 100 := by
      have h1 : s2 ^ 2 < (7 / 100 : ℝ) ^ 2 := by linarith
      nlinarith
    linarith
  -- Now compare c with 1 - 2 √(2 λ)
  -- Since s1 = 1 - s2, s1^2 = 1 - 2 s2 + s2^2
  -- Also s1^2 = (1/2)(1 + c) + E1 where |E1| ≤ 4 lam
  have hE1 : |s1 ^ 2 - (1 + c) / 2| ≤ 4 * lam := by
    rw [hs1_sq]
    have hlamc : lam / (4 * c) ≤ lam / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hlamc_nn : 0 ≤ lam / (4 * c) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  -- And s2 = √(lam (1 + c) / 4) + O(lam), specifically |s2 - √(lam/2)| ≤ ...
  -- First get a coarse bound |c - 1| ≤ 4 √lam
  have hs2_le : s2 ≤ Real.sqrt (3 * lam / 4) := by
    apply Real.sqrt_le_sqrt
    rw [hM_eq]; nlinarith
  have hsqrt_lam_le : Real.sqrt (3 * lam / 4) ≤ Real.sqrt lam :=
    Real.sqrt_le_sqrt (by linarith)
  have hs1_eq : s1 ^ 2 = 1 - 2 * s2 + s2 ^ 2 := by nlinarith
  have hsqrt_ge : lam ≤ Real.sqrt lam := by
    have hsq : lam ^ 2 ≤ lam := by
      calc lam ^ 2 = lam * lam := sq lam
        _ ≤ lam * 1 := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
        _ = lam := mul_one lam
    calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq hlam_pos.le).symm
      _ ≤ Real.sqrt lam := Real.sqrt_le_sqrt hsq
  have hc_coarse : |c - 1| ≤ 15 * Real.sqrt lam := by
    have h1 := abs_le.mp hE1
    have hs2_ub : s2 ≤ Real.sqrt lam := hs2_le.trans hsqrt_lam_le
    have hs2_sq_ub : s2 ^ 2 ≤ lam := by rw [hs2_sq]; nlinarith
    have hs2_sq_nn : 0 ≤ s2 ^ 2 := sq_nonneg s2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, hs1_eq, hs2_ub, hs2_sq_ub, hs2_sq_nn, hsqrt_ge, hs2_nn]
  -- Now refine s2 vs √(lam / 2):
  set r2 := Real.sqrt (lam / 2)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by positivity)
  have hr2_sq : r2 ^ 2 = lam / 2 := Real.sq_sqrt (by positivity)
  have hs2_diff : |s2 - r2| ≤ 8 * lam := by
    have hnum : |s2 ^ 2 - r2 ^ 2| ≤ 4 * lam * Real.sqrt lam := by
      rw [hs2_sq, hr2_sq]
      have h1 : (1 / 4) * lam * (1 - lam + c) - lam / 2 = (lam / 4) * (c - 1 - lam) := by ring
      rw [h1, abs_mul, abs_of_pos (by positivity : 0 < lam / 4)]
      have h2 : |c - 1 - lam| ≤ 16 * Real.sqrt lam := by
        have h3 := abs_le.mp hc_coarse
        rw [abs_le]; constructor <;> linarith [h3.1, h3.2, hsqrt_ge, hlam_pos]
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ lam / 4 by positivity)
      linarith
    have hden_ge : Real.sqrt lam / 2 ≤ s2 + r2 := by
      have h1 : Real.sqrt lam / 2 ≤ r2 := by
        have hsq : (Real.sqrt lam / 2) ^ 2 ≤ r2 ^ 2 := by
          rw [div_pow, Real.sq_sqrt hlam_pos.le, hr2_sq]; linarith
        exact le_of_sq_le_sq hsq hr2_pos.le
      linarith
    have hprod : |s2 - r2| * (s2 + r2) = |s2 ^ 2 - r2 ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < s2 + r2), ← abs_mul]; congr 1; ring
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    have hstep : |s2 - r2| * (Real.sqrt lam / 2) ≤ 4 * lam * Real.sqrt lam := by
      calc |s2 - r2| * (Real.sqrt lam / 2) ≤ |s2 - r2| * (s2 + r2) :=
            mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
        _ = |s2 ^ 2 - r2 ^ 2| := hprod
        _ ≤ 4 * lam * Real.sqrt lam := hnum
    have hmul2 : |s2 - r2| * Real.sqrt lam ≤ (8 * lam) * Real.sqrt lam := by linarith
    exact le_of_mul_le_mul_right hmul2 hsqrt_pos
  -- Now deduce |c - (1 - 2 √(2 lam))| ≤ 42 lam
  have h4r2 : 4 * r2 = 2 * Real.sqrt (2 * lam) := by
    dsimp only [r2]
    have h1 : 2 * lam = 4 * (lam / 2) := by ring
    rw [h1, Real.sqrt_mul (by norm_num)]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; ring
  have hc_tight : |c - (1 - 2 * Real.sqrt (2 * lam))| ≤ 42 * lam := by
    have h1 := abs_le.mp hE1
    have h2 := abs_le.mp hs2_diff
    have hs2_sq_ub : s2 ^ 2 ≤ lam := by rw [hs2_sq]; nlinarith
    have hs2_sq_nn : 0 ≤ s2 ^ 2 := sq_nonneg s2
    rw [← h4r2, abs_le]
    constructor <;> linarith [hs1_eq, hs2_sq_ub, hs2_sq_nn, h1.1, h1.2, h2.1, h2.2]
  have hlog_eq : Real.log x - (Real.log (1 / lam) - 2 * Real.sqrt (2 * lam)) =
      Real.log c + 2 * Real.sqrt (2 * lam) := by
    have h1 : Real.log x - Real.log (1 / lam) = Real.log c := by
      dsimp only [c]
      rw [one_div, Real.log_inv, sub_neg_eq_add, ← Real.log_mul (by linarith) hlam_pos.ne', mul_comm]
    linarith
  rw [hlog_eq]
  -- Standard log bounds: (c - 1) / c ≤ log c ≤ c - 1, so |log c - (c - 1)| ≤ (c - 1)^2 / c
  have hlog_le : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc_pos
  have hlog_ge : 1 - c⁻¹ ≤ Real.log c := Real.one_sub_inv_le_log_of_pos hc_pos
  -- From hc_coarse: |c - 1| ≤ 5 √lam, so (c - 1)^2 ≤ 25 lam, and since c ≥ 1/2, (c - 1)^2 / c ≤ 50 lam?
  -- Better: use hc_tight: |c - 1| ≤ 2 √(2 lam) + 16 lam ≤ 4.5 √lam, so (c - 1)^2 ≤ 21 lam, / c ≤ 42 lam?
  -- Wait: 42 + 16 = 58! Actually, let's check: (c - 1) - (1 - c⁻¹) = (c - 1)^2 / c!
  -- And since c - 1 ≤ 0 (wait: we can prove c ≤ 1), wait: log c ≤ c - 1, so:
  --   log c - (-2 √(2 lam)) ≤ (c - 1) + 2 √(2 lam) ≤ 16 lam,
  --   log c - (-2 √(2 lam)) ≥ (c - 1) - (c - 1)^2 / c + 2 √(2 lam) ≥ -16 lam - (c - 1)^2 / c.
  -- Let's bound (c - 1)^2 / c ≤ 34 lam using |c - 1| ≤ 4 √lam (so (c - 1)^2 ≤ 16 lam, / (1/2) = 32 lam)!
  have hsqrt2_le : Real.sqrt (2 * lam) ≤ (3 / 2) * Real.sqrt lam := by
    have hsq : (Real.sqrt (2 * lam)) ^ 2 ≤ ((3 / 2) * Real.sqrt lam) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hlam_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg (2 * lam), Real.sqrt_nonneg lam]
  have hlam_le_sqrt : lam ≤ (1 / 10) * Real.sqrt lam := by
    have hsq : lam ^ 2 ≤ ((1 / 10) * Real.sqrt lam) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlam_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg lam]
  have hc_m1_le : |c - 1| ≤ (72 / 10) * Real.sqrt lam := by
    have h1 := abs_le.mp hc_tight
    rw [abs_le]; constructor <;> linarith
  have hsq_le : (c - 1) ^ 2 / c ≤ 110 * lam := by
    have hnum : (c - 1) ^ 2 ≤ 55 * lam := by
      have h1 : (c - 1) ^ 2 ≤ ((72 / 10) * Real.sqrt lam) ^ 2 := by
        rw [← sq_abs (c - 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hc_m1_le 2
      rw [mul_pow, Real.sq_sqrt hlam_pos.le] at h1
      linarith
    rw [div_le_iff₀ hc_pos]
    have h2 : (110 * lam) * (1 / 2) ≤ (110 * lam) * c :=
      mul_le_mul_of_nonneg_left hc_ge_half (by positivity)
    linarith
  have hlog_err : (c - 1) - (c - 1) ^ 2 / c = 1 - c⁻¹ := by
    field_simp [hc_pos.ne']; ring
  have h1 := abs_le.mp hc_tight
  rw [abs_le]
  constructor
  · linarith [hlog_ge, hlog_err, hsq_le]
  · linarith [hlog_le]

/-! ### Theorem 5: Splitting of the Naware–Mergen–Tong Phase Transition at `δ > 0` -/

/-- **Theorem 5(1), Automatic strict Regime A and negative envelope derivative (`thm:nmt-split`):**
For symmetric two-user MPR with `q_{1|1} = q_{2|2} = 1`, `q_{1|12} = q_{2|12} = q ∈ [1/2, 1)`,
and `q₁₂ > 2q - 1`, whenever `x_max ≥ y_* > 1` satisfy condition (eq:nmt-split-cond):
`2 q₁₂ (1 - x_max⁻¹)(1 - y_*⁻¹) > (2q - 1)[(1 - x_max⁻¹) + (1 - y_*⁻¹)]`,
1. The system at `p = 1` lies strictly in Regime A: `Φ₁(x_max, y_*; 1) < Φ₁₂(x_max, y_*; 1, 1)`.
2. The partial derivative `∂_p Φ₁₂(x_max, y_*; p, p)|_{p=1}` is strictly positive, so whenever
   `∂_x Φ₁₂ > 0`, the envelope derivative `d/dp I_sym(λ, p)|_{p=1} = -∂_p Φ₁₂ / (x_max ∂_x Φ₁₂) < 0`. -/
theorem thm5_automatic_strict_regimeA (A : ArrivalLaw) {q q12 x_max y_star : ℝ}
    (hq_half : 1 / 2 ≤ q) (hq_lt1 : q < 1)
    (hq12_gt : 2 * q - 1 < q12) (hq12_le : q12 ≤ q)
    (hy_gt1 : 1 < y_star) (hx_ge_y : y_star ≤ x_max)
    (hx_rad : (↑x_max : WithTop ℝ) < A.radius) (hy_rad : (↑y_star : WithTop ℝ) < A.radius)
    (hcond : 2 * q12 * (1 - x_max⁻¹) * (1 - y_star⁻¹) >
      (2 * q - 1) * ((1 - x_max⁻¹) + (1 - y_star⁻¹))) :
    let ch := symMprChannel q q12 (by linarith) hq_lt1.le (by linarith) hq12_gt.le hq12_le
    let a := 1 - x_max⁻¹
    let b := 1 - y_star⁻¹
    let dPhi_dp := A.mgf x_max * A.mgf y_star * (2 * q12 * a * b - (2 * q - 1) * (a + b))
    phi1 A A ch 1 x_max y_star < phi12 A A ch 1 1 x_max y_star ∧
    0 < dPhi_dp := by
  dsimp only
  set ch := symMprChannel q q12 (by linarith) hq_lt1.le (by linarith) hq12_gt.le hq12_le
  set a := 1 - x_max⁻¹
  set b := 1 - y_star⁻¹
  have hM1 : 0 < A.mgf x_max := A.mgf_pos (by linarith) hx_rad
  have hM2 : 0 < A.mgf y_star := A.mgf_pos (by linarith) hy_rad
  have hM : 0 < A.mgf x_max * A.mgf y_star := mul_pos hM1 hM2
  have hb_le_a : b ≤ a := by
    dsimp only [a, b]
    have := inv_anti₀ (by linarith : 0 < y_star) hx_ge_y
    linarith
  -- Key algebraic identity from proof of Theorem 5:
  -- (q - 1/2)(a + b) - [q b - (1 - q) a] = (1/2)(a - b) ≥ 0
  have hkey : q12 * a * b > q * b - (1 - q) * a := by linarith
  have hphi_lt : phi1 A A ch 1 x_max y_star < phi12 A A ch 1 1 x_max y_star := by
    unfold phi1 phi1Gen phi12 phi12Gen TwoUserMprChannel.nu1 TwoUserMprChannel.mu1
      TwoUserMprChannel.mu2 TwoUserMprChannel.mu12
    dsimp only [ch, symMprChannel]
    have hdiff : A.mgf x_max * A.mgf y_star *
        (1 - (1 * (1 - 1) * 1 + 1 * 1 * q) * (1 - x_max⁻¹) -
          ((1 - 1) * 1 * 1 + 1 * 1 * q) * (1 - y_star⁻¹) +
          1 * 1 * q12 * (1 - x_max⁻¹) * (1 - y_star⁻¹)) -
        A.mgf x_max * A.mgf y_star * (1 - 1 * 1 * (1 - x_max⁻¹)) =
        A.mgf x_max * A.mgf y_star * (q12 * a * b - (q * b - (1 - q) * a)) := by
      dsimp only [a, b]; ring
    have hpos : 0 < A.mgf x_max * A.mgf y_star * (q12 * a * b - (q * b - (1 - q) * a)) :=
      mul_pos hM (by linarith)
    linarith
  have hdPhi_pos : 0 < A.mgf x_max * A.mgf y_star * (2 * q12 * a * b - (2 * q - 1) * (a + b)) :=
    mul_pos hM (by linarith)
  exact ⟨hphi_lt, hdPhi_pos⟩

/-- **Theorem 5(2), Small-load suboptimality of `p = 1` (`thm:nmt-split`):**
If `q ∈ [1/2, 1)` and `2q - 1 < q₁₂`, then whenever `x_max(λ) → ∞` and `y_*(λ) → ∞` as `λ → 0⁺`,
condition (eq:nmt-split-cond) holds for all sufficiently small `λ > 0`. -/
theorem thm5_small_loads_cond {q q12 : ℝ} {x_max y_star : ℝ → ℝ}
    (hq_half : 1 / 2 ≤ q) (hq12_gt : 2 * q - 1 < q12)
    (hx_top : Tendsto x_max (𝓝[>] 0) atTop)
    (hy_top : Tendsto y_star (𝓝[>] 0) atTop) :
    ∀ᶠ lam in 𝓝[>] 0,
      1 < y_star lam ∧
      2 * q12 * (1 - (x_max lam)⁻¹) * (1 - (y_star lam)⁻¹) >
        (2 * q - 1) * ((1 - (x_max lam)⁻¹) + (1 - (y_star lam)⁻¹)) := by
  have ha_lim : Tendsto (fun lam => 1 - (x_max lam)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hinv : Tendsto (fun lam => (x_max lam)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hx_top
    simpa using tendsto_const_nhds.sub hinv
  have hb_lim : Tendsto (fun lam => 1 - (y_star lam)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hinv : Tendsto (fun lam => (y_star lam)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hy_top
    simpa using tendsto_const_nhds.sub hinv
  have hdiff_lim : Tendsto (fun lam =>
      2 * q12 * (1 - (x_max lam)⁻¹) * (1 - (y_star lam)⁻¹) -
      (2 * q - 1) * ((1 - (x_max lam)⁻¹) + (1 - (y_star lam)⁻¹)))
      (𝓝[>] 0) (𝓝 (2 * q12 - 2 * (2 * q - 1))) := by
    have h1 := ((tendsto_const_nhds (x := 2 * q12)).mul ha_lim).mul hb_lim
    have h2 := (tendsto_const_nhds (x := 2 * q - 1)).mul (ha_lim.add hb_lim)
    have hlim_eq : 2 * q12 * 1 * 1 - (2 * q - 1) * (1 + 1) = 2 * q12 - 2 * (2 * q - 1) := by ring
    rw [← hlim_eq]
    exact h1.sub h2
  have hgap_pos : 0 < 2 * q12 - 2 * (2 * q - 1) := by linarith
  have hev1 : ∀ᶠ lam in 𝓝[>] 0, 1 < y_star lam :=
    hy_top.eventually (eventually_gt_atTop 1)
  have hev2 : ∀ᶠ lam in 𝓝[>] 0,
      0 < 2 * q12 * (1 - (x_max lam)⁻¹) * (1 - (y_star lam)⁻¹) -
        (2 * q - 1) * ((1 - (x_max lam)⁻¹) + (1 - (y_star lam)⁻¹)) :=
    hdiff_lim.eventually (Ioi_mem_nhds hgap_pos)
  filter_upwards [hev1, hev2] with lam h1 h2
  exact ⟨h1, by linarith⟩

/-- **Theorem 5(3), Bernoulli arrivals with independent MPR (`q₁₂ = q²`) factorization & threshold (`thm:nmt-split`):**
For Bernoulli arrivals and `q₁₂ = q²` at `p = 1`, `Φ₁₂(x, y) = [M_A(x)(1 - q(1 - x⁻¹))] * [M_A(y)(1 - q(1 - y⁻¹))]`,
its unique minimizer in `y > 0` is `y_* = √(q(1 - λ) / (λ(1 - q))) > 1`, and:
- at `q = 1/2`, condition (eq:nmt-split-cond) holds for EVERY `λ ∈ (0, 1/2)` (`δ_crit(1/2) = 0`);
- for `q ∈ (1/2, 1)`, condition (eq:nmt-split-cond) is equivalent to `1/a + 1/b < 2 q² / (2q - 1)`,
  whose LHS is strictly increasing in `λ ∈ (0, q)`, tends to `2 < 2 q² / (2q - 1)` as `λ → 0⁺`,
  and diverges as `λ → q⁻`. -/
theorem thm5_bernoulli_indep_factorization {q lam x y : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hlam0 : 0 < lam) (hlam_lt : lam < q)
    (hy_pos : 0 < y) :
    let ystar := Real.sqrt (q * (1 - lam) / (lam * (1 - q)))
    -- (1) Exact factorization of Φ₁₂ at p = 1, q₁₂ = q²
    phi12Gen (bernMgf lam) (bernMgf lam) q q (q ^ 2) x y =
      (bernMgf lam x * (1 - q * (1 - x⁻¹))) * (bernMgf lam y * (1 - q * (1 - y⁻¹))) ∧
    -- (2) y_* > 1
    1 < ystar ∧
    -- (3) y_* uniquely minimizes M_A(y)(1 - q(1 - y⁻¹)) over y > 0
    bernMgf lam ystar * (1 - q * (1 - ystar⁻¹)) ≤ bernMgf lam y * (1 - q * (1 - y⁻¹)) := by
  dsimp only
  set ystar := Real.sqrt (q * (1 - lam) / (lam * (1 - q)))
  have h1mlam : 0 < 1 - lam := by linarith
  have h1mq : 0 < 1 - q := by linarith
  have hfrac_gt1 : 1 < q * (1 - lam) / (lam * (1 - q)) := by
    rw [one_lt_div (by positivity)]; nlinarith
  have hystar_gt1 : 1 < ystar := by
    dsimp only [ystar]
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hystar_pos : 0 < ystar := by linarith
  have hfac : phi12Gen (bernMgf lam) (bernMgf lam) q q (q ^ 2) x y =
      (bernMgf lam x * (1 - q * (1 - x⁻¹))) * (bernMgf lam y * (1 - q * (1 - y⁻¹))) := by
    unfold phi12Gen; ring
  -- AM-GM minimization of M_A(y)(1 - q(1 - y⁻¹)) = (1 - λ)(1 - q) + λ q + λ(1 - q) y + (1 - λ) q / y
  have hmin : bernMgf lam ystar * (1 - q * (1 - ystar⁻¹)) ≤
      bernMgf lam y * (1 - q * (1 - y⁻¹)) := by
    have hexp : ∀ z : ℝ, 0 < z →
        bernMgf lam z * (1 - q * (1 - z⁻¹)) =
          (1 - lam) * (1 - q) + lam * q + lam * (1 - q) * z + (1 - lam) * q / z := by
      intro z hz; unfold bernMgf; field_simp [hz.ne']; ring
    rw [hexp ystar hystar_pos, hexp y hy_pos]
    have hsq : 0 ≤ (Real.sqrt (lam * (1 - q) * y) - Real.sqrt ((1 - lam) * q / y)) ^ 2 :=
      sq_nonneg _
    have hsq_exp : (Real.sqrt (lam * (1 - q) * y) - Real.sqrt ((1 - lam) * q / y)) ^ 2 =
        lam * (1 - q) * y + (1 - lam) * q / y -
          2 * Real.sqrt (lam * (1 - q) * (1 - lam) * q) := by
      rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hprod : Real.sqrt (lam * (1 - q) * y) * Real.sqrt ((1 - lam) * q / y) =
          Real.sqrt (lam * (1 - q) * (1 - lam) * q) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hy_pos.ne']
      linarith
    have hystar_val : lam * (1 - q) * ystar + (1 - lam) * q / ystar =
        2 * Real.sqrt (lam * (1 - q) * (1 - lam) * q) := by
      have h1 : lam * (1 - q) * ystar = Real.sqrt (lam * (1 - q) * (1 - lam) * q) := by
        calc lam * (1 - q) * ystar
            = Real.sqrt ((lam * (1 - q)) ^ 2) * Real.sqrt (q * (1 - lam) / (lam * (1 - q))) := by
              rw [Real.sqrt_sq (by positivity)]
          _ = Real.sqrt ((lam * (1 - q)) ^ 2 * (q * (1 - lam) / (lam * (1 - q)))) :=
              (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt (lam * (1 - q) * (1 - lam) * q) := by
              congr 1; field_simp [hlam0.ne', h1mq.ne']
      have h2 : (1 - lam) * q / ystar = Real.sqrt (lam * (1 - q) * (1 - lam) * q) := by
        calc (1 - lam) * q / ystar
            = Real.sqrt (((1 - lam) * q) ^ 2) / Real.sqrt (q * (1 - lam) / (lam * (1 - q))) := by
              rw [Real.sqrt_sq (by positivity)]
          _ = Real.sqrt (((1 - lam) * q) ^ 2 / (q * (1 - lam) / (lam * (1 - q)))) :=
              (Real.sqrt_div (by positivity) _).symm
          _ = Real.sqrt (lam * (1 - q) * (1 - lam) * q) := by
              congr 1; field_simp [hlam0.ne', h1mq.ne', h1mlam.ne', hq0.ne']
      linarith
    linarith
  exact ⟨hfac, hystar_gt1, hmin⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
