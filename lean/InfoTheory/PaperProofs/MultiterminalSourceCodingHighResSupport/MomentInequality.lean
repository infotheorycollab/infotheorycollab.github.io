import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.Definitions

/-!
# Theorem 4 (`thm:moment`): Sharp Independent Absolute-Moment Inequality

Proves that for any independent, finitely supported, zero-mean real random variables `A, B`
and any `ρ ∈ [0, 1]`,
  `(E|A + ρ B| + E|ρ A + B|)² ≤ 4 κ(ρ) (E A² + E B²)`,
where `κ(ρ) = max(1/2, (1 + ρ)² / 4)` (equivalently `F_ρ ≤ g_ρ √Svar` with `g_ρ = max(√2, 1 + ρ)`),
and proves sharpness at every `ρ ∈ [0, 1]` with phase transition at `ρ_* = √2 - 1`.
-/

open scoped BigOperators
open Real InfoTheory

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. Step 1: Two-Point Zero-Mean Laws at `t = √2 - 1` -/

set_option maxHeartbeats 800000 in
/-- For a two-point zero-mean variable taking `+x > 0` with prob `P` and `-y < 0` with prob `1 - P`
    (so `P x = (1 - P) y`), express `x, y` in terms of `σ = √(E A²)` and `P ∈ (0, 1)`:
    `x = σ √((1 - P) / P)`, `y = σ √(P / (1 - P))`.
    Here we work directly with `σ_A, σ_B ≥ 0` and `P, Q ∈ (0, 1)` via
    `A_+ = σ_A √((1 - P) / P)`, `A_- = -σ_A √(P / (1 - P))`. -/
private lemma two_point_at_rhoStar_normalized
    {P Q σA σB : ℝ} (hP0 : 0 < P) (hP1 : P < 1) (hQ0 : 0 < Q) (hQ1 : Q < 1)
    (hσA : 0 ≤ σA) (hσB : 0 ≤ σB) :
    let t := rhoStar
    let xA := σA * Real.sqrt ((1 - P) / P)
    let yA := -σA * Real.sqrt (P / (1 - P))
    let xB := σB * Real.sqrt ((1 - Q) / Q)
    let yB := -σB * Real.sqrt (Q / (1 - Q))
    let F :=
      P * Q * (|xA + t * xB| + |t * xA + xB|) +
      P * (1 - Q) * (|xA + t * yB| + |t * xA + yB|) +
      (1 - P) * Q * (|yA + t * xB| + |t * yA + xB|) +
      (1 - P) * (1 - Q) * (|yA + t * yB| + |t * yA + yB|)
    F ≤ Real.sqrt 2 * Real.sqrt (σA ^ 2 + σB ^ 2) := by
  intro t xA yA xB yB F
  set u := 2 * Real.sqrt (P * (1 - P))
  set v := 2 * Real.sqrt (Q * (1 - Q))
  have ht0 : 0 < t := rhoStar_pos
  have ht1 : t < 1 := rhoStar_lt_one
  have ht_id : 2 * t + t ^ 2 = 1 := rhoStar_ident
  have h1t_sq : (1 + t) ^ 2 = 2 := one_add_rhoStar_sq
  have h1P : 0 < 1 - P := by linarith
  have h1Q : 0 < 1 - Q := by linarith
  -- Key identities: `P * xA = -(1 - P) * yA = σA * u / 2`
  have hPxA : P * xA = σA * u / 2 := by
    dsimp only [xA, u]
    have h1 : P * Real.sqrt ((1 - P) / P) = Real.sqrt (P * (1 - P)) := by
      have hsqP : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP0).ne'
      calc P * Real.sqrt ((1 - P) / P)
          = Real.sqrt P * (Real.sqrt P * (Real.sqrt (1 - P) / Real.sqrt P)) := by
            rw [Real.sqrt_div h1P.le, ← mul_assoc, Real.mul_self_sqrt hP0.le]
        _ = Real.sqrt P * Real.sqrt (1 - P) := by rw [mul_div_cancel₀ _ hsqP]
        _ = Real.sqrt (P * (1 - P)) := by rw [← Real.sqrt_mul hP0.le]
    calc P * (σA * Real.sqrt ((1 - P) / P)) = σA * (P * Real.sqrt ((1 - P) / P)) := by ring
      _ = σA * Real.sqrt (P * (1 - P)) := by rw [h1]
      _ = σA * (2 * Real.sqrt (P * (1 - P))) / 2 := by ring
  have h1PyA : (1 - P) * yA = -(σA * u / 2) := by
    dsimp only [yA, u]
    have h1 : (1 - P) * Real.sqrt (P / (1 - P)) = Real.sqrt (P * (1 - P)) := by
      have hsq : Real.sqrt (1 - P) ≠ 0 := (Real.sqrt_pos.mpr h1P).ne'
      calc (1 - P) * Real.sqrt (P / (1 - P))
          = Real.sqrt (1 - P) * (Real.sqrt (1 - P) * (Real.sqrt P / Real.sqrt (1 - P))) := by
            rw [Real.sqrt_div hP0.le, ← mul_assoc, Real.mul_self_sqrt h1P.le]
        _ = Real.sqrt (1 - P) * Real.sqrt P := by rw [mul_div_cancel₀ _ hsq]
        _ = Real.sqrt (P * (1 - P)) := by rw [← Real.sqrt_mul h1P.le, mul_comm]
    calc (1 - P) * (-σA * Real.sqrt (P / (1 - P)))
        = -σA * ((1 - P) * Real.sqrt (P / (1 - P))) := by ring
      _ = -σA * Real.sqrt (P * (1 - P)) := by rw [h1]
      _ = -(σA * (2 * Real.sqrt (P * (1 - P))) / 2) := by ring
  have hQxB : Q * xB = σB * v / 2 := by
    dsimp only [xB, v]
    have h1 : Q * Real.sqrt ((1 - Q) / Q) = Real.sqrt (Q * (1 - Q)) := by
      have hsqQ : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ0).ne'
      calc Q * Real.sqrt ((1 - Q) / Q)
          = Real.sqrt Q * (Real.sqrt Q * (Real.sqrt (1 - Q) / Real.sqrt Q)) := by
            rw [Real.sqrt_div h1Q.le, ← mul_assoc, Real.mul_self_sqrt hQ0.le]
        _ = Real.sqrt Q * Real.sqrt (1 - Q) := by rw [mul_div_cancel₀ _ hsqQ]
        _ = Real.sqrt (Q * (1 - Q)) := by rw [← Real.sqrt_mul hQ0.le]
    calc Q * (σB * Real.sqrt ((1 - Q) / Q)) = σB * (Q * Real.sqrt ((1 - Q) / Q)) := by ring
      _ = σB * Real.sqrt (Q * (1 - Q)) := by rw [h1]
      _ = σB * (2 * Real.sqrt (Q * (1 - Q))) / 2 := by ring
  have h1QyB : (1 - Q) * yB = -(σB * v / 2) := by
    dsimp only [yB, v]
    have h1 : (1 - Q) * Real.sqrt (Q / (1 - Q)) = Real.sqrt (Q * (1 - Q)) := by
      have hsq : Real.sqrt (1 - Q) ≠ 0 := (Real.sqrt_pos.mpr h1Q).ne'
      calc (1 - Q) * Real.sqrt (Q / (1 - Q))
          = Real.sqrt (1 - Q) * (Real.sqrt (1 - Q) * (Real.sqrt Q / Real.sqrt (1 - Q))) := by
            rw [Real.sqrt_div hQ0.le, ← mul_assoc, Real.mul_self_sqrt h1Q.le]
        _ = Real.sqrt (1 - Q) * Real.sqrt Q := by rw [mul_div_cancel₀ _ hsq]
        _ = Real.sqrt (Q * (1 - Q)) := by rw [← Real.sqrt_mul h1Q.le, mul_comm]
    calc (1 - Q) * (-σB * Real.sqrt (Q / (1 - Q)))
        = -σB * ((1 - Q) * Real.sqrt (Q / (1 - Q))) := by ring
      _ = -σB * Real.sqrt (Q * (1 - Q)) := by rw [h1]
      _ = -(σB * (2 * Real.sqrt (Q * (1 - Q))) / 2) := by ring
  -- Signs at `(+, +)` and `(-, -)` are fixed:
  have hxA_nn : 0 ≤ xA := mul_nonneg hσA (Real.sqrt_nonneg _)
  have hxB_nn : 0 ≤ xB := mul_nonneg hσB (Real.sqrt_nonneg _)
  have hyA_np : yA ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσA) (Real.sqrt_nonneg _)
  have hyB_np : yB ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσB) (Real.sqrt_nonneg _)
  have habs_pp1 : |xA + t * xB| = xA + t * xB := abs_of_nonneg (by nlinarith)
  have habs_pp2 : |t * xA + xB| = t * xA + xB := abs_of_nonneg (by nlinarith)
  have habs_mm1 : |yA + t * yB| = -(yA + t * yB) := abs_of_nonpos (by nlinarith)
  have habs_mm2 : |t * yA + yB| = -(t * yA + yB) := abs_of_nonpos (by nlinarith)
  -- Helper: Cauchy-Schwarz `αA * σA + αB * σB ≤ √2 * √(σA² + σB²)` whenever `αA² + αB² ≤ 2`.
  have hCS : ∀ αA αB : ℝ, αA ^ 2 + αB ^ 2 ≤ 2 →
      αA * σA + αB * σB ≤ Real.sqrt 2 * Real.sqrt (σA ^ 2 + σB ^ 2) := by
    intro αA αB hα
    have h1 : (αA * σA + αB * σB) ^ 2 ≤ (αA ^ 2 + αB ^ 2) * (σA ^ 2 + σB ^ 2) := by
      nlinarith [sq_nonneg (αA * σB - αB * σA)]
    have h2 : (αA * σA + αB * σB) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (σA ^ 2 + σB ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg σA, sq_nonneg σB]
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h3
    exact le_trans (le_abs_self _) (by rwa [← Real.sqrt_sq_eq_abs])
  -- Helper for the 4 key orbit inequalities `αA² + αB² ≤ 2`:
  have hu_sq : u ^ 2 = 4 * P * (1 - P) := by
    dsimp only [u]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hP0.le h1P.le)]; ring
  have hv_sq : v ^ 2 = 4 * Q * (1 - Q) := by
    dsimp only [v]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hQ0.le h1Q.le)]; ring
  have hu_le : u ^ 2 ≤ 1 := by rw [hu_sq]; nlinarith [sq_nonneg (2 * P - 1)]
  have hv_le : v ^ 2 ≤ 1 := by rw [hv_sq]; nlinarith [sq_nonneg (2 * Q - 1)]
  -- Case `(a, AND)` bound for any `p₀, q₀ ∈ (0, 1)`:
  -- `4 p₀ (1 - p₀) (1 + t q₀)² + 4 q₀ (1 - q₀) p₀² ≤ 2`
  have haAND : ∀ p₀ q₀ : ℝ, 0 ≤ p₀ → p₀ ≤ 1 → 0 ≤ q₀ → q₀ ≤ 1 →
      4 * p₀ * (1 - p₀) * (1 + t * q₀) ^ 2 + 4 * q₀ * (1 - q₀) * p₀ ^ 2 ≤ 2 := by
    intro p₀ q₀ hp0 hp1 hq0 hq1
    clear xA yA xB yB F u v hPxA h1PyA hQxB h1QyB hxA_nn hxB_nn hyA_np hyB_np
      habs_pp1 habs_pp2 habs_mm1 habs_mm2 hCS hu_sq hv_sq hu_le hv_le
    set L := (1 + t * q₀) ^ 2
    set M := q₀ * (1 - q₀)
    have hL1 : 1 ≤ L := by dsimp only [L]; nlinarith [mul_nonneg ht0.le hq0]
    have hM14 : M ≤ 1 / 4 := by dsimp only [M]; nlinarith [sq_nonneg (2 * q₀ - 1)]
    have hLM : 0 < L - M := by linarith
    -- Key factorization: `L * (2 - L) ≥ 2 * M`
    have h2L : 2 - L = (1 - q₀) * (1 + t ^ 2 * q₀) := by
      dsimp only [L]; linear_combination -q₀ * ht_id
    have hkey : 2 * M ≤ L * (2 - L) := by
      rw [h2L]
      have h1 : 1 + q₀ ≤ (1 + t * q₀) ^ 2 * (1 + t ^ 2 * q₀) := by
        have hpos : 0 ≤ t ^ 2 * q₀ := by positivity
        have h2 : (1 + t * q₀) ^ 2 * (1 + t ^ 2 * q₀) - (1 + (2 * t + t ^ 2) * q₀) =
            t ^ 2 * q₀ ^ 2 * (1 + 2 * t + t ^ 2 * q₀) := by ring
        have hnn : 0 ≤ t ^ 2 * q₀ ^ 2 * (1 + 2 * t + t ^ 2 * q₀) := by positivity
        linarith [show (2 * t + t ^ 2) * q₀ = q₀ by rw [ht_id, one_mul]]
      dsimp only [L, M]
      nlinarith [h1, show 0 ≤ 1 - q₀ by linarith, show 2 * q₀ ≤ 1 + q₀ by linarith]
    have hquad : 2 * (L - M) * (2 - (4 * p₀ * (1 - p₀) * L + 4 * M * p₀ ^ 2)) =
        2 * (2 * (L - M) * p₀ - L) ^ 2 + 2 * (L * (2 - L) - 2 * M) := by ring
    have hnn : 0 ≤ 2 * (2 * (L - M) * p₀ - L) ^ 2 + 2 * (L * (2 - L) - 2 * M) := by
      linarith [sq_nonneg (2 * (L - M) * p₀ - L)]
    have hprod_nn : 0 ≤ 2 * (L - M) * (2 - (4 * p₀ * (1 - p₀) * L + 4 * M * p₀ ^ 2)) := by linarith
    have hge0 : 0 ≤ 2 - (4 * p₀ * (1 - p₀) * L + 4 * M * p₀ ^ 2) :=
      nonneg_of_mul_nonneg_right hprod_nn (by linarith)
    dsimp only [L, M] at hge0; linarith
  -- Case `(AND, AND)` bound: `8 p₀ q₀ (p₀ + q₀ - 2 p₀ q₀) ≤ 2`
  have hANDAND : ∀ p₀ q₀ : ℝ, 0 ≤ p₀ → p₀ ≤ 1 → 0 ≤ q₀ → q₀ ≤ 1 →
      4 * p₀ * (1 - p₀) * (1 + t) ^ 2 * q₀ ^ 2 + 4 * q₀ * (1 - q₀) * (1 + t) ^ 2 * p₀ ^ 2 ≤ 2 := by
    intro p₀ q₀ hp0 hp1 hq0 hq1
    rw [h1t_sq]
    have h1 : p₀ + q₀ - 2 * p₀ * q₀ ≤ 1 - p₀ * q₀ := by nlinarith
    have h2 : 4 * (p₀ * q₀) * (1 - p₀ * q₀) ≤ 1 := by nlinarith [sq_nonneg (2 * (p₀ * q₀) - 1)]
    nlinarith [mul_nonneg hp0 hq0]
  -- Now split on the 4 signs at `(+, -)` and `(-, +)`!
  -- Note: at `(+, -)`, `(xA + t * yB) - (t * xA + yB) = (1 - t) * (xA - yB) ≥ 0`,
  -- so `t * xA + yB ≥ 0 → xA + t * yB ≥ 0`.
  -- At `(-, +)`, `(yA + t * xB) - (t * yA + xB) = (1 - t) * (yA - xB) ≤ 0`,
  -- so `yA + t * xB ≥ 0 → t * yA + xB ≥ 0`.
  have hpm_ord : t * xA + yB ≤ xA + t * yB := by nlinarith
  have hmp_ord : yA + t * xB ≤ t * yA + xB := by nlinarith
  -- Each of the 9 admissible sign combinations simplifies `F` to `αA * σA + αB * σB`!
  -- Let's evaluate `F` using `hPxA, h1PyA, hQxB, h1QyB` in each branch.
  have hF_eval : ∀ s1 t1 s2 t2 : ℝ,
      |xA + t * yB| = s1 * (xA + t * yB) →
      |t * xA + yB| = t1 * (t * xA + yB) →
      |yA + t * xB| = s2 * (yA + t * xB) →
      |t * yA + xB| = t2 * (t * yA + xB) →
      F = ((Q * (1 + t) + (1 - Q) * (s1 + t * t1) - Q * (s2 + t * t2) + (1 - Q) * (1 + t)) / 2 * u) * σA +
          ((P * (1 + t) - P * (t * s1 + t1) + (1 - P) * (t * s2 + t2) + (1 - P) * (1 + t)) / 2 * v) * σB := by
    intro s1 t1 s2 t2 hs1 ht1' hs2 ht2'
    dsimp only [F]
    rw [habs_pp1, habs_pp2, habs_mm1, habs_mm2, hs1, ht1', hs2, ht2']
    linear_combination
      (Q * (1 + t) + (1 - Q) * (s1 + t * t1)) * hPxA +
      (Q * (s2 + t * t2) - (1 - Q) * (1 + t)) * h1PyA +
      (P * (1 + t) + (1 - P) * (t * s2 + t2)) * hQxB +
      (P * (t * s1 + t1) - (1 - P) * (1 + t)) * h1QyB
  -- Now do a clean 3×3 case split on the signs of `(xA + t*yB, t*xA + yB)` and `(yA + t*xB, t*yA + xB)`!
  -- Branch 1: `t*xA + yB ≥ 0` (so `s1 = 1, t1 = 1`)
  -- Branch 2: `t*xA + yB < 0 ≤ xA + t*yB` (so `s1 = 1, t1 = -1`)
  -- Branch 3: `xA + t*yB < 0` (so `s1 = -1, t1 = -1`)
  -- Symmetrically for `(yA + t*xB, t*yA + xB)`:
  -- Branch A: `yA + t*xB ≥ 0` (so `s2 = 1, t2 = 1`)
  -- Branch B: `yA + t*xB < 0 ≤ t*yA + xB` (so `s2 = -1, t2 = 1`)
  -- Branch C: `t*yA + xB < 0` (so `s2 = -1, t2 = -1`)
  by_cases h1 : 0 ≤ t * xA + yB
  · have h1' : 0 ≤ xA + t * yB := le_trans h1 hpm_ord
    by_cases h2 : 0 ≤ yA + t * xB
    · -- (1, 1, 1, 1) = (OR, OR)
      have h2' : 0 ≤ t * yA + xB := le_trans h2 hmp_ord
      rw [hF_eval 1 1 1 1 (by rw [one_mul]; exact abs_of_nonneg h1')
        (by rw [one_mul]; exact abs_of_nonneg h1)
        (by rw [one_mul]; exact abs_of_nonneg h2)
        (by rw [one_mul]; exact abs_of_nonneg h2')]
      refine hCS _ _ ?_
      have := hANDAND (1 - P) (1 - Q) h1P.le (by linarith) h1Q.le (by linarith)
      have heq : ((Q * (1 + t) + (1 - Q) * (1 + t * 1) - Q * (1 + t * 1) + (1 - Q) * (1 + t)) / 2 * u) ^ 2 +
          ((P * (1 + t) - P * (t * 1 + 1) + (1 - P) * (t * 1 + 1) + (1 - P) * (1 + t)) / 2 * v) ^ 2 =
          4 * (1 - P) * (1 - (1 - P)) * (1 + t) ^ 2 * (1 - Q) ^ 2 +
          4 * (1 - Q) * (1 - (1 - Q)) * (1 + t) ^ 2 * (1 - P) ^ 2 := by
        linear_combination (1 - Q) ^ 2 * (1 + t) ^ 2 * hu_sq + (1 - P) ^ 2 * (1 + t) ^ 2 * hv_sq
      linarith
    · push_neg at h2
      by_cases h2' : 0 ≤ t * yA + xB
      · -- (1, 1, -1, 1) = (a, OR)
        rw [hF_eval 1 1 (-1) 1 (by rw [one_mul]; exact abs_of_nonneg h1')
          (by rw [one_mul]; exact abs_of_nonneg h1)
          (by rw [neg_one_mul]; exact abs_of_neg h2)
          (by rw [one_mul]; exact abs_of_nonneg h2')]
        refine hCS _ _ ?_
        have := haAND (1 - P) (1 - Q) h1P.le (by linarith) h1Q.le (by linarith)
        have heq : ((Q * (1 + t) + (1 - Q) * (1 + t * 1) - Q * (-1 + t * 1) + (1 - Q) * (1 + t)) / 2 * u) ^ 2 +
            ((P * (1 + t) - P * (t * 1 + 1) + (1 - P) * (t * -1 + 1) + (1 - P) * (1 + t)) / 2 * v) ^ 2 =
            4 * (1 - P) * (1 - (1 - P)) * (1 + t * (1 - Q)) ^ 2 +
            4 * (1 - Q) * (1 - (1 - Q)) * (1 - P) ^ 2 := by
          linear_combination (1 + t * (1 - Q)) ^ 2 * hu_sq + (1 - P) ^ 2 * hv_sq
        linarith
      · -- (1, 1, -1, -1) = (a, a)
        push_neg at h2'
        rw [hF_eval 1 1 (-1) (-1) (by rw [one_mul]; exact abs_of_nonneg h1')
          (by rw [one_mul]; exact abs_of_nonneg h1)
          (by rw [neg_one_mul]; exact abs_of_neg h2)
          (by rw [neg_one_mul]; exact abs_of_neg h2')]
        refine hCS _ _ ?_
        have heq : ((Q * (1 + t) + (1 - Q) * (1 + t * 1) - Q * (-1 + t * -1) + (1 - Q) * (1 + t)) / 2 * u) ^ 2 +
            ((P * (1 + t) - P * (t * 1 + 1) + (1 - P) * (t * -1 + -1) + (1 - P) * (1 + t)) / 2 * v) ^ 2 =
            (1 + t) ^ 2 * u ^ 2 := by ring
        rw [heq, h1t_sq]; linarith
  · push_neg at h1
    by_cases h1' : 0 ≤ xA + t * yB
    · by_cases h2 : 0 ≤ yA + t * xB
      · -- (1, -1, 1, 1) = (OR, b)
        have h2' : 0 ≤ t * yA + xB := le_trans h2 hmp_ord
        rw [hF_eval 1 (-1) 1 1 (by rw [one_mul]; exact abs_of_nonneg h1')
          (by rw [neg_one_mul]; exact abs_of_neg h1)
          (by rw [one_mul]; exact abs_of_nonneg h2)
          (by rw [one_mul]; exact abs_of_nonneg h2')]
        refine hCS _ _ ?_
        have := haAND (1 - Q) (1 - P) h1Q.le (by linarith) h1P.le (by linarith)
        have heq : ((Q * (1 + t) + (1 - Q) * (1 + t * -1) - Q * (1 + t * 1) + (1 - Q) * (1 + t)) / 2 * u) ^ 2 +
            ((P * (1 + t) - P * (t * 1 + -1) + (1 - P) * (t * 1 + 1) + (1 - P) * (1 + t)) / 2 * v) ^ 2 =
            4 * (1 - Q) * (1 - (1 - Q)) * (1 + t * (1 - P)) ^ 2 +
            4 * (1 - P) * (1 - (1 - P)) * (1 - Q) ^ 2 := by
          linear_combination (1 - Q) ^ 2 * hu_sq + (1 + t * (1 - P)) ^ 2 * hv_sq
        linarith
      · push_neg at h2
        by_cases h2' : 0 ≤ t * yA + xB
        · -- (1, -1, -1, 1) = (a, b)
          rw [hF_eval 1 (-1) (-1) 1 (by rw [one_mul]; exact abs_of_nonneg h1')
            (by rw [neg_one_mul]; exact abs_of_neg h1)
            (by rw [neg_one_mul]; exact abs_of_neg h2)
            (by rw [one_mul]; exact abs_of_nonneg h2')]
          refine hCS _ _ ?_
          have heq : ((Q * (1 + t) + (1 - Q) * (1 + t * -1) - Q * (-1 + t * 1) + (1 - Q) * (1 + t)) / 2 * u) ^ 2 +
              ((P * (1 + t) - P * (t * 1 + -1) + (1 - P) * (t * -1 + 1) + (1 - P) * (1 + t)) / 2 * v) ^ 2 =
              u ^ 2 + v ^ 2 := by ring
          linarith
        · -- (1, -1, -1, -1) = (a, AND)
          push_neg at h2'
          rw [hF_eval 1 (-1) (-1) (-1) (by rw [one_mul]; exact abs_of_nonneg h1')
            (by rw [neg_one_mul]; exact abs_of_neg h1)
            (by rw [neg_one_mul]; exact abs_of_neg h2)
            (by rw [neg_one_mul]; exact abs_of_neg h2')]
          refine hCS _ _ ?_
          have := haAND P Q hP0.le hP1.le hQ0.le hQ1.le
          have heq : ((Q * (1 + t) + (1 - Q) * (1 + t * -1) - Q * (-1 + t * -1) + (1 - Q) * (1 + t)) / 2 * u) ^ 2 +
              ((P * (1 + t) - P * (t * 1 + -1) + (1 - P) * (t * -1 + -1) + (1 - P) * (1 + t)) / 2 * v) ^ 2 =
              4 * P * (1 - P) * (1 + t * Q) ^ 2 + 4 * Q * (1 - Q) * P ^ 2 := by
            linear_combination (1 + t * Q) ^ 2 * hu_sq + P ^ 2 * hv_sq
          linarith
    · push_neg at h1'
      by_cases h2 : 0 ≤ yA + t * xB
      · -- (-1, -1, 1, 1) = (b, b)
        have h2' : 0 ≤ t * yA + xB := le_trans h2 hmp_ord
        rw [hF_eval (-1) (-1) 1 1 (by rw [neg_one_mul]; exact abs_of_neg h1')
          (by rw [neg_one_mul]; exact abs_of_neg h1)
          (by rw [one_mul]; exact abs_of_nonneg h2)
          (by rw [one_mul]; exact abs_of_nonneg h2')]
        refine hCS _ _ ?_
        have heq : ((Q * (1 + t) + (1 - Q) * (-1 + t * -1) - Q * (1 + t * 1) + (1 - Q) * (1 + t)) / 2 * u) ^ 2 +
            ((P * (1 + t) - P * (t * -1 + -1) + (1 - P) * (t * 1 + 1) + (1 - P) * (1 + t)) / 2 * v) ^ 2 =
            (1 + t) ^ 2 * v ^ 2 := by ring
        rw [heq, h1t_sq]; linarith
      · push_neg at h2
        by_cases h2' : 0 ≤ t * yA + xB
        · -- (-1, -1, -1, 1) = (AND, b)
          rw [hF_eval (-1) (-1) (-1) 1 (by rw [neg_one_mul]; exact abs_of_neg h1')
            (by rw [neg_one_mul]; exact abs_of_neg h1)
            (by rw [neg_one_mul]; exact abs_of_neg h2)
            (by rw [one_mul]; exact abs_of_nonneg h2')]
          refine hCS _ _ ?_
          have := haAND Q P hQ0.le hQ1.le hP0.le hP1.le
          have heq : ((Q * (1 + t) + (1 - Q) * (-1 + t * -1) - Q * (-1 + t * 1) + (1 - Q) * (1 + t)) / 2 * u) ^ 2 +
              ((P * (1 + t) - P * (t * -1 + -1) + (1 - P) * (t * -1 + 1) + (1 - P) * (1 + t)) / 2 * v) ^ 2 =
              4 * Q * (1 - Q) * (1 + t * P) ^ 2 + 4 * P * (1 - P) * Q ^ 2 := by
            linear_combination Q ^ 2 * hu_sq + (1 + t * P) ^ 2 * hv_sq
          linarith
        · -- (-1, -1, -1, -1) = (AND, AND)
          push_neg at h2'
          rw [hF_eval (-1) (-1) (-1) (-1) (by rw [neg_one_mul]; exact abs_of_neg h1')
            (by rw [neg_one_mul]; exact abs_of_neg h1)
            (by rw [neg_one_mul]; exact abs_of_neg h2)
            (by rw [neg_one_mul]; exact abs_of_neg h2')]
          refine hCS _ _ ?_
          have := hANDAND P Q hP0.le hP1.le hQ0.le hQ1.le
          have heq : ((Q * (1 + t) + (1 - Q) * (-1 + t * -1) - Q * (-1 + t * -1) + (1 - Q) * (1 + t)) / 2 * u) ^ 2 +
              ((P * (1 + t) - P * (t * -1 + -1) + (1 - P) * (t * -1 + -1) + (1 - P) * (1 + t)) / 2 * v) ^ 2 =
              4 * P * (1 - P) * (1 + t) ^ 2 * Q ^ 2 + 4 * Q * (1 - Q) * (1 + t) ^ 2 * P ^ 2 := by
            linear_combination Q ^ 2 * (1 + t) ^ 2 * hu_sq + P ^ 2 * (1 + t) ^ 2 * hv_sq
          linarith

set_option maxHeartbeats 800000 in
/-- Two-point (or degenerate-at-0) law at `ρ = t = √2 - 1`. -/
private lemma two_point_or_zero_at_rhoStar
    {x₁ y₁ x₂ y₂ p₁ p₂ : ℝ}
    (hp1_0 : 0 ≤ p₁) (hp1_1 : p₁ ≤ 1) (hp2_0 : 0 ≤ p₂) (hp2_1 : p₂ ≤ 1)
    (hm1 : p₁ * x₁ + (1 - p₁) * y₁ = 0) (hm2 : p₂ * x₂ + (1 - p₂) * y₂ = 0) :
    let t := rhoStar
    let F :=
      p₁ * p₂ * (|x₁ + t * x₂| + |t * x₁ + x₂|) +
      p₁ * (1 - p₂) * (|x₁ + t * y₂| + |t * x₁ + y₂|) +
      (1 - p₁) * p₂ * (|y₁ + t * x₂| + |t * y₁ + x₂|) +
      (1 - p₁) * (1 - p₂) * (|y₁ + t * y₂| + |t * y₁ + y₂|)
    let Svar := (p₁ * x₁ ^ 2 + (1 - p₁) * y₁ ^ 2) + (p₂ * x₂ ^ 2 + (1 - p₂) * y₂ ^ 2)
    F ≤ Real.sqrt 2 * Real.sqrt Svar := by
  intro t F Svar
  have h1t : 1 + t = Real.sqrt 2 := by unfold t rhoStar; ring
  have hvar1_nn : 0 ≤ p₁ * x₁ ^ 2 + (1 - p₁) * y₁ ^ 2 := by
    nlinarith [sq_nonneg x₁, sq_nonneg y₁]
  have hvar2_nn : 0 ≤ p₂ * x₂ ^ 2 + (1 - p₂) * y₂ ^ 2 := by
    nlinarith [sq_nonneg x₂, sq_nonneg y₂]
  -- Helper when one variable is a.s. zero
  have hdegB : p₂ * x₂ ^ 2 + (1 - p₂) * y₂ ^ 2 = 0 → F ≤ Real.sqrt 2 * Real.sqrt Svar := by
    intro h0
    have hx2 : p₂ * x₂ = 0 := by
      rcases hp2_0.eq_or_lt with h | h
      · simp [← h]
      · have : x₂ ^ 2 = 0 := by nlinarith [sq_nonneg x₂, sq_nonneg y₂]
        simp [sq_eq_zero_iff.mp this]
    have hy2 : (1 - p₂) * y₂ = 0 := by linarith
    have hx2' : p₂ * |x₂| = 0 := by
      rw [← abs_of_nonneg hp2_0, ← abs_mul, hx2, abs_zero]
    have hy2' : (1 - p₂) * |y₂| = 0 := by
      rw [← abs_of_nonneg (show 0 ≤ 1 - p₂ by linarith), ← abs_mul, hy2, abs_zero]
    have hF_eq : F = (1 + t) * (p₁ * |x₁| + (1 - p₁) * |y₁|) := by
      -- On every term with `p₂ > 0`, `x₂ = 0`; on every term with `1 - p₂ > 0`, `y₂ = 0`.
      have hterm : ∀ a b c : ℝ, 0 ≤ c → c * b = 0 →
          c * (|a + t * b| + |t * a + b|) = c * ((1 + t) * |a|) := by
        intro a b c hc hcb
        rcases mul_eq_zero.mp hcb with hc0 | hb0
        · simp [hc0]
        · rw [hb0, mul_zero, add_zero, add_zero, abs_mul, abs_of_pos rhoStar_pos]; ring
      have hA := hterm x₁ x₂ p₂ hp2_0 hx2
      have hB := hterm x₁ y₂ (1 - p₂) (by linarith) hy2
      have hC := hterm y₁ x₂ p₂ hp2_0 hx2
      have hD := hterm y₁ y₂ (1 - p₂) (by linarith) hy2
      dsimp only [F]
      linear_combination p₁ * hA + p₁ * hB + (1 - p₁) * hC + (1 - p₁) * hD
    rw [hF_eq, h1t]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
    have hcs : (p₁ * |x₁| + (1 - p₁) * |y₁|) ^ 2 ≤ p₁ * x₁ ^ 2 + (1 - p₁) * y₁ ^ 2 := by
      have : p₁ * x₁ ^ 2 + (1 - p₁) * y₁ ^ 2 - (p₁ * |x₁| + (1 - p₁) * |y₁|) ^ 2 =
          p₁ * (1 - p₁) * (|x₁| - |y₁|) ^ 2 := by
        rw [← sq_abs x₁, ← sq_abs y₁]; ring
      nlinarith [sq_nonneg (|x₁| - |y₁|), mul_nonneg hp1_0 (show 0 ≤ 1 - p₁ by linarith)]
    have hle : p₁ * |x₁| + (1 - p₁) * |y₁| ≤ Real.sqrt (p₁ * x₁ ^ 2 + (1 - p₁) * y₁ ^ 2) := by
      rw [← Real.sqrt_sq (add_nonneg (mul_nonneg hp1_0 (abs_nonneg _))
        (mul_nonneg (by linarith) (abs_nonneg _)))]
      exact Real.sqrt_le_sqrt hcs
    exact le_trans hle (Real.sqrt_le_sqrt (by dsimp only [Svar]; linarith))
  have hdegA : p₁ * x₁ ^ 2 + (1 - p₁) * y₁ ^ 2 = 0 → F ≤ Real.sqrt 2 * Real.sqrt Svar := by
    intro h0
    have hx1 : p₁ * x₁ = 0 := by
      rcases hp1_0.eq_or_lt with h | h
      · simp [← h]
      · have : x₁ ^ 2 = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
        simp [sq_eq_zero_iff.mp this]
    have hy1 : (1 - p₁) * y₁ = 0 := by linarith
    have hF_eq : F = (1 + t) * (p₂ * |x₂| + (1 - p₂) * |y₂|) := by
      have hterm : ∀ a b c : ℝ, 0 ≤ c → c * a = 0 →
          c * (|a + t * b| + |t * a + b|) = c * ((1 + t) * |b|) := by
        intro a b c hc hca
        rcases mul_eq_zero.mp hca with hc0 | ha0
        · simp [hc0]
        · rw [ha0, mul_zero, zero_add, zero_add, abs_mul, abs_of_pos rhoStar_pos]; ring
      have hA := hterm x₁ x₂ p₁ hp1_0 hx1
      have hB := hterm x₁ y₂ p₁ hp1_0 hx1
      have hC := hterm y₁ x₂ (1 - p₁) (by linarith) hy1
      have hD := hterm y₁ y₂ (1 - p₁) (by linarith) hy1
      dsimp only [F]
      linear_combination p₂ * hA + (1 - p₂) * hB + p₂ * hC + (1 - p₂) * hD
    rw [hF_eq, h1t]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
    have hcs : (p₂ * |x₂| + (1 - p₂) * |y₂|) ^ 2 ≤ p₂ * x₂ ^ 2 + (1 - p₂) * y₂ ^ 2 := by
      have : p₂ * x₂ ^ 2 + (1 - p₂) * y₂ ^ 2 - (p₂ * |x₂| + (1 - p₂) * |y₂|) ^ 2 =
          p₂ * (1 - p₂) * (|x₂| - |y₂|) ^ 2 := by
        rw [← sq_abs x₂, ← sq_abs y₂]; ring
      nlinarith [sq_nonneg (|x₂| - |y₂|), mul_nonneg hp2_0 (show 0 ≤ 1 - p₂ by linarith)]
    have hle : p₂ * |x₂| + (1 - p₂) * |y₂| ≤ Real.sqrt (p₂ * x₂ ^ 2 + (1 - p₂) * y₂ ^ 2) := by
      rw [← Real.sqrt_sq (add_nonneg (mul_nonneg hp2_0 (abs_nonneg _))
        (mul_nonneg (by linarith) (abs_nonneg _)))]
      exact Real.sqrt_le_sqrt hcs
    exact le_trans hle (Real.sqrt_le_sqrt (by dsimp only [Svar]; linarith))
  -- Nondegenerate case: both variances > 0, so `p₁, p₂ ∈ (0, 1)` and `x₁, y₁` have opposite signs!
  by_cases hA0 : p₁ * x₁ ^ 2 + (1 - p₁) * y₁ ^ 2 = 0
  · exact hdegA hA0
  by_cases hB0 : p₂ * x₂ ^ 2 + (1 - p₂) * y₂ ^ 2 = 0
  · exact hdegB hB0
  have hApos : 0 < p₁ * x₁ ^ 2 + (1 - p₁) * y₁ ^ 2 := lt_of_le_of_ne hvar1_nn (Ne.symm hA0)
  have hBpos : 0 < p₂ * x₂ ^ 2 + (1 - p₂) * y₂ ^ 2 := lt_of_le_of_ne hvar2_nn (Ne.symm hB0)
  have hp1_pos : 0 < p₁ := by
    rcases hp1_0.eq_or_lt with rfl | h
    · simp at hm1; subst hm1; simp at hApos
    · exact h
  have hp1_lt : p₁ < 1 := by
    rcases hp1_1.eq_or_lt with rfl | h
    · simp at hm1; subst hm1; simp at hApos
    · exact h
  have hp2_pos : 0 < p₂ := by
    rcases hp2_0.eq_or_lt with rfl | h
    · simp at hm2; subst hm2; simp at hBpos
    · exact h
  have hp2_lt : p₂ < 1 := by
    rcases hp2_1.eq_or_lt with rfl | h
    · simp at hm2; subst hm2; simp at hBpos
    · exact h
  -- Reduce to `x₁ > 0` and `x₂ > 0` by swapping `(x₁, y₁, p₁) ↔ (y₁, x₁, 1 - p₁)` if needed
  have hmain : ∀ (a₁ b₁ a₂ b₂ q₁ q₂ : ℝ),
      0 < q₁ → q₁ < 1 → 0 < q₂ → q₂ < 1 →
      0 < a₁ → 0 < a₂ →
      q₁ * a₁ + (1 - q₁) * b₁ = 0 → q₂ * a₂ + (1 - q₂) * b₂ = 0 →
      q₁ * q₂ * (|a₁ + t * a₂| + |t * a₁ + a₂|) +
      q₁ * (1 - q₂) * (|a₁ + t * b₂| + |t * a₁ + b₂|) +
      (1 - q₁) * q₂ * (|b₁ + t * a₂| + |t * b₁ + a₂|) +
      (1 - q₁) * (1 - q₂) * (|b₁ + t * b₂| + |t * b₁ + b₂|) ≤
      Real.sqrt 2 * Real.sqrt ((q₁ * a₁ ^ 2 + (1 - q₁) * b₁ ^ 2) + (q₂ * a₂ ^ 2 + (1 - q₂) * b₂ ^ 2)) := by
    intro a₁ b₁ a₂ b₂ q₁ q₂ hq1_0 hq1_1 hq2_0 hq2_1 ha1 ha2 hmA hmB
    set σA := Real.sqrt (q₁ * a₁ ^ 2 + (1 - q₁) * b₁ ^ 2)
    set σB := Real.sqrt (q₂ * a₂ ^ 2 + (1 - q₂) * b₂ ^ 2)
    have h1q1 : 0 < 1 - q₁ := by linarith
    have h1q2 : 0 < 1 - q₂ := by linarith
    have hσA_sq : σA ^ 2 = q₁ * a₁ ^ 2 + (1 - q₁) * b₁ ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg a₁, sq_nonneg b₁])
    have hσB_sq : σB ^ 2 = q₂ * a₂ ^ 2 + (1 - q₂) * b₂ ^ 2 :=
      Real.sq_sqrt (by nlinarith [sq_nonneg a₂, sq_nonneg b₂])
    have hb1 : b₁ = -a₁ * q₁ / (1 - q₁) := by
      rw [eq_div_iff h1q1.ne']; linarith
    have hb2 : b₂ = -a₂ * q₂ / (1 - q₂) := by
      rw [eq_div_iff h1q2.ne']; linarith
    have ha1_eq : a₁ = σA * Real.sqrt ((1 - q₁) / q₁) := by
      have hsq : σA ^ 2 * ((1 - q₁) / q₁) = a₁ ^ 2 := by
        rw [hσA_sq, hb1]; field_simp [hq1_0.ne', h1q1.ne']; ring
      have hpos : 0 ≤ σA * Real.sqrt ((1 - q₁) / q₁) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq ha1.le, ← Real.sqrt_sq hpos, mul_pow,
          Real.sq_sqrt (div_nonneg h1q1.le hq1_0.le), hsq]
    have hb1_eq : b₁ = -σA * Real.sqrt (q₁ / (1 - q₁)) := by
      rw [hb1, ha1_eq]
      have h1 : Real.sqrt ((1 - q₁) / q₁) * q₁ / (1 - q₁) = Real.sqrt (q₁ / (1 - q₁)) := by
        rw [Real.sqrt_div h1q1.le, Real.sqrt_div hq1_0.le]
        have hsq1 : Real.sqrt q₁ ≠ 0 := (Real.sqrt_pos.mpr hq1_0).ne'
        have hsq2 : Real.sqrt (1 - q₁) ≠ 0 := (Real.sqrt_pos.mpr h1q1).ne'
        field_simp [hsq1, hsq2, h1q1.ne']
        nlinarith [Real.mul_self_sqrt hq1_0.le, Real.mul_self_sqrt h1q1.le]
      calc -(σA * Real.sqrt ((1 - q₁) / q₁)) * q₁ / (1 - q₁)
          = -σA * (Real.sqrt ((1 - q₁) / q₁) * q₁ / (1 - q₁)) := by ring
        _ = -σA * Real.sqrt (q₁ / (1 - q₁)) := by rw [h1]
    have ha2_eq : a₂ = σB * Real.sqrt ((1 - q₂) / q₂) := by
      have hsq : σB ^ 2 * ((1 - q₂) / q₂) = a₂ ^ 2 := by
        rw [hσB_sq, hb2]; field_simp [hq2_0.ne', h1q2.ne']; ring
      have hpos : 0 ≤ σB * Real.sqrt ((1 - q₂) / q₂) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq ha2.le, ← Real.sqrt_sq hpos, mul_pow,
          Real.sq_sqrt (div_nonneg h1q2.le hq2_0.le), hsq]
    have hb2_eq : b₂ = -σB * Real.sqrt (q₂ / (1 - q₂)) := by
      rw [hb2, ha2_eq]
      have h1 : Real.sqrt ((1 - q₂) / q₂) * q₂ / (1 - q₂) = Real.sqrt (q₂ / (1 - q₂)) := by
        rw [Real.sqrt_div h1q2.le, Real.sqrt_div hq2_0.le]
        have hsq1 : Real.sqrt q₂ ≠ 0 := (Real.sqrt_pos.mpr hq2_0).ne'
        have hsq2 : Real.sqrt (1 - q₂) ≠ 0 := (Real.sqrt_pos.mpr h1q2).ne'
        field_simp [hsq1, hsq2, h1q2.ne']
        nlinarith [Real.mul_self_sqrt hq2_0.le, Real.mul_self_sqrt h1q2.le]
      calc -(σB * Real.sqrt ((1 - q₂) / q₂)) * q₂ / (1 - q₂)
          = -σB * (Real.sqrt ((1 - q₂) / q₂) * q₂ / (1 - q₂)) := by ring
        _ = -σB * Real.sqrt (q₂ / (1 - q₂)) := by rw [h1]
    have hnorm := two_point_at_rhoStar_normalized hq1_0 hq1_1 hq2_0 hq2_1
      (Real.sqrt_nonneg (q₁ * a₁ ^ 2 + (1 - q₁) * b₁ ^ 2))
      (Real.sqrt_nonneg (q₂ * a₂ ^ 2 + (1 - q₂) * b₂ ^ 2))
    rw [← ha1_eq, ← hb1_eq, ← ha2_eq, ← hb2_eq, hσA_sq, hσB_sq] at hnorm
    exact hnorm
  have hx1_ne : x₁ ≠ 0 := by
    intro h; subst h; simp at hm1
    rcases hm1 with h1 | h2
    · linarith
    · rw [h2] at hApos; simp at hApos
  have hx2_ne : x₂ ≠ 0 := by
    intro h; subst h; simp at hm2
    rcases hm2 with h1 | h2
    · linarith
    · rw [h2] at hBpos; simp at hBpos
  rcases lt_or_gt_of_ne hx1_ne with hx1_lt | hx1_gt
  · have hy1_gt : 0 < y₁ := by nlinarith
    rcases lt_or_gt_of_ne hx2_ne with hx2_lt | hx2_gt
    · have hy2_gt : 0 < y₂ := by nlinarith
      have h := hmain y₁ x₁ y₂ x₂ (1 - p₁) (1 - p₂) (by linarith) (by linarith) (by linarith) (by linarith)
        hy1_gt hy2_gt (by linarith) (by linarith)
      simp only [sub_sub_cancel] at h
      have hF : F = (1 - p₁) * (1 - p₂) * (|y₁ + t * y₂| + |t * y₁ + y₂|) +
          (1 - p₁) * p₂ * (|y₁ + t * x₂| + |t * y₁ + x₂|) +
          p₁ * (1 - p₂) * (|x₁ + t * y₂| + |t * x₁ + y₂|) +
          p₁ * p₂ * (|x₁ + t * x₂| + |t * x₁ + x₂|) := by dsimp only [F]; ring
      have hS : Svar = ((1 - p₁) * y₁ ^ 2 + p₁ * x₁ ^ 2) + ((1 - p₂) * y₂ ^ 2 + p₂ * x₂ ^ 2) := by
        dsimp only [Svar]; ring
      rw [hF, hS]; exact h
    · have h := hmain y₁ x₁ x₂ y₂ (1 - p₁) p₂ (by linarith) (by linarith) hp2_pos hp2_lt
        hy1_gt hx2_gt (by linarith) hm2
      simp only [sub_sub_cancel] at h
      have hF : F = (1 - p₁) * p₂ * (|y₁ + t * x₂| + |t * y₁ + x₂|) +
          (1 - p₁) * (1 - p₂) * (|y₁ + t * y₂| + |t * y₁ + y₂|) +
          p₁ * p₂ * (|x₁ + t * x₂| + |t * x₁ + x₂|) +
          p₁ * (1 - p₂) * (|x₁ + t * y₂| + |t * x₁ + y₂|) := by dsimp only [F]; ring
      have hS : Svar = ((1 - p₁) * y₁ ^ 2 + p₁ * x₁ ^ 2) + (p₂ * x₂ ^ 2 + (1 - p₂) * y₂ ^ 2) := by
        dsimp only [Svar]; ring
      rw [hF, hS]; exact h
  · rcases lt_or_gt_of_ne hx2_ne with hx2_lt | hx2_gt
    · have hy2_gt : 0 < y₂ := by nlinarith
      have h := hmain x₁ y₁ y₂ x₂ p₁ (1 - p₂) hp1_pos hp1_lt (by linarith) (by linarith)
        hx1_gt hy2_gt hm1 (by linarith)
      simp only [sub_sub_cancel] at h
      have hF : F = p₁ * (1 - p₂) * (|x₁ + t * y₂| + |t * x₁ + y₂|) +
          p₁ * p₂ * (|x₁ + t * x₂| + |t * x₁ + x₂|) +
          (1 - p₁) * (1 - p₂) * (|y₁ + t * y₂| + |t * y₁ + y₂|) +
          (1 - p₁) * p₂ * (|y₁ + t * x₂| + |t * y₁ + x₂|) := by dsimp only [F]; ring
      have hS : Svar = (p₁ * x₁ ^ 2 + (1 - p₁) * y₁ ^ 2) + ((1 - p₂) * y₂ ^ 2 + p₂ * x₂ ^ 2) := by
        dsimp only [Svar]; ring
      rw [hF, hS]; exact h
    · exact hmain x₁ y₁ x₂ y₂ p₁ p₂ hp1_pos hp1_lt hp2_pos hp2_lt hx1_gt hx2_gt hm1 hm2

/-! ### 2. Step 2: General Finite-Support Zero-Mean Laws at `t = √2 - 1` -/

private lemma probDist_l1_le_l2 {ι : Type*} [Fintype ι] (P : ProbDist ι) (f : ι → ℝ) :
    (∑ i : ι, P.pmf i * |f i|) ≤ Real.sqrt (∑ i : ι, P.pmf i * f i ^ 2) := by
  have hnn : 0 ≤ ∑ i : ι, P.pmf i * |f i| :=
    Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (abs_nonneg _)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (P.pmf i)) (fun i => Real.sqrt (P.pmf i) * |f i|)
  have hL : (∑ i : ι, Real.sqrt (P.pmf i) * (Real.sqrt (P.pmf i) * |f i|)) =
      ∑ i : ι, P.pmf i * |f i| := by
    refine Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (P.nonneg i)]
  have hR1 : (∑ i : ι, Real.sqrt (P.pmf i) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (P.nonneg _)]; exact P.sum_one
  have hR2 : (∑ i : ι, (Real.sqrt (P.pmf i) * |f i|) ^ 2) = ∑ i : ι, P.pmf i * f i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (P.nonneg i), sq_abs]
  rw [hL, hR1, hR2, one_mul] at h; exact h

private lemma zero_mean_two_point_decomp {ι : Type*} [Fintype ι] (P : ProbDist ι) (f : ι → ℝ)
    (hf0 : ∑ i : ι, P.pmf i * f i = 0) :
    ∃ (K : Type) (_ : Fintype K) (w x y q : K → ℝ),
      (∀ k, 0 ≤ w k) ∧ (∑ k : K, w k = 1) ∧
      (∀ k, 0 ≤ q k ∧ q k ≤ 1) ∧
      (∀ k, q k * x k + (1 - q k) * y k = 0) ∧
      (∀ (g : ℝ → ℝ), ∑ i : ι, P.pmf i * g (f i) =
        ∑ k : K, w k * (q k * g (x k) + (1 - q k) * g (y k))) := by
    classical
    set m := ∑ i : ι, if 0 < f i then P.pmf i * f i else 0
    have hm_nn : 0 ≤ m := Finset.sum_nonneg fun i _ => by
      split_ifs with h; exact mul_nonneg (P.nonneg i) h.le; exact le_rfl
    have hm_neg : m = ∑ j : ι, if f j < 0 then P.pmf j * (-f j) else 0 := by
      have hsplit : ∀ i : ι, P.pmf i * f i =
          (if 0 < f i then P.pmf i * f i else 0) - (if f i < 0 then P.pmf i * (-f i) else 0) := by
        intro i
        rcases lt_trichotomy (f i) 0 with h | h | h
        · simp [h, not_lt.mpr h.le]
        · simp [h]
        · simp [h, not_lt.mpr h.le]
      have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hsplit i)
      rw [hf0, Finset.sum_sub_distrib] at this
      linarith
    by_cases hm0 : m = 0
    · -- `f = 0` on support of `P`
      have hzero : ∀ i : ι, P.pmf i * f i = 0 := by
        intro i
        rcases lt_trichotomy (f i) 0 with h | h | h
        · have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
            split_ifs with hj; exact mul_nonneg (P.nonneg j) (by linarith); exact le_rfl)).mp
            (hm_neg.symm.trans hm0) i (Finset.mem_univ i)
          simp [h] at hterm
          rcases hterm with hp | hf'
          · simp [hp]
          · linarith
        · simp [h]
        · have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
            split_ifs with hj; exact mul_nonneg (P.nonneg j) hj.le; exact le_rfl)).mp
            hm0 i (Finset.mem_univ i)
          simp [h] at hterm
          rcases hterm with hp | hf'
          · simp [hp]
          · linarith
      refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1 / 2,
        fun _ => zero_le_one, by simp, fun _ => by norm_num, fun _ => by norm_num, fun g => ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
      have : ∀ i : ι, P.pmf i * g (f i) = P.pmf i * g 0 := fun i => by
        rcases mul_eq_zero.mp (hzero i) with hp | hfi
        · simp [hp]
        · rw [hfi]
      simp_rw [this, ← Finset.sum_mul, P.sum_one]
      ring
    · have hmpos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
      -- Index by `Option (Fin (Fintype.card ι) × Fin (Fintype.card ι))` so `K : Type`
      let e := (Fintype.equivFin ι).symm
      let w : Option (Fin (Fintype.card ι) × Fin (Fintype.card ι)) → ℝ
        | none => ∑ i : ι, if f i = 0 then P.pmf i else 0
        | some (i, j) =>
            if 0 < f (e i) ∧ f (e j) < 0 then
              P.pmf (e i) * P.pmf (e j) * (f (e i) - f (e j)) / m
            else 0
      let x : Option (Fin (Fintype.card ι) × Fin (Fintype.card ι)) → ℝ
        | none => 0
        | some (i, j) => if 0 < f (e i) ∧ f (e j) < 0 then f (e i) else 0
      let y : Option (Fin (Fintype.card ι) × Fin (Fintype.card ι)) → ℝ
        | none => 0
        | some (i, j) => if 0 < f (e i) ∧ f (e j) < 0 then f (e j) else 0
      let q : Option (Fin (Fintype.card ι) × Fin (Fintype.card ι)) → ℝ
        | none => 1 / 2
        | some (i, j) =>
            if 0 < f (e i) ∧ f (e j) < 0 then (-f (e j)) / (f (e i) - f (e j)) else 1 / 2
      have hkey_g : ∀ (g : ℝ → ℝ),
          ∑ k, w k * (q k * g (x k) + (1 - q k) * g (y k)) = ∑ i : ι, P.pmf i * g (f i) := by
        intro g
        rw [Fintype.sum_option, Fintype.sum_prod_type]
        have hnone : w none * (q none * g (x none) + (1 - q none) * g (y none)) =
            ∑ i : ι, if f i = 0 then P.pmf i * g (f i) else 0 := by
          simp only [w, q, x, y]
          have : (1 / 2 : ℝ) * g 0 + (1 - 1 / 2) * g 0 = g 0 := by ring
          rw [this, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by split_ifs with h <;> simp [h]
        have hsome : (∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
            w (some (i, j)) * (q (some (i, j)) * g (x (some (i, j))) +
              (1 - q (some (i, j))) * g (y (some (i, j))))) =
            (∑ i : ι, if 0 < f i then P.pmf i * g (f i) else 0) +
            (∑ j : ι, if f j < 0 then P.pmf j * g (f j) else 0) := by
          have hterm : ∀ i j,
              w (some (i, j)) * (q (some (i, j)) * g (x (some (i, j))) +
                (1 - q (some (i, j))) * g (y (some (i, j)))) =
              (if 0 < f (e i) then P.pmf (e i) * g (f (e i)) else 0) *
                ((if f (e j) < 0 then P.pmf (e j) * (-f (e j)) else 0) / m) +
              ((if 0 < f (e i) then P.pmf (e i) * f (e i) else 0) / m) *
                (if f (e j) < 0 then P.pmf (e j) * g (f (e j)) else 0) := by
            intro i j
            simp only [w, q, x, y]
            by_cases hi : 0 < f (e i)
            · by_cases hj : f (e j) < 0
              · have hdiff : 0 < f (e i) - f (e j) := by linarith
                simp only [hi, hj, and_self, ↓reduceIte]
                field_simp [hmpos.ne', hdiff.ne']
                ring
              · simp [hi, hj]
            · simp [hi]
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          · simp_rw [← Finset.mul_sum, ← Finset.sum_div]
            have hsum_j : ∑ j : Fin (Fintype.card ι),
                (if f (e j) < 0 then P.pmf (e j) * (-f (e j)) else 0) = m := by
              rw [Fintype.sum_equiv e _ (fun a => if f a < 0 then P.pmf a * (-f a) else 0) (fun _ => rfl)]
              exact hm_neg.symm
            rw [hsum_j, div_self hmpos.ne']
            simp_rw [mul_one]
            exact Fintype.sum_equiv e _ (fun a => if 0 < f a then P.pmf a * g (f a) else 0) (fun _ => rfl)
          · rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul, ← Finset.sum_div]
            have hsum_i : ∑ i : Fin (Fintype.card ι),
                (if 0 < f (e i) then P.pmf (e i) * f (e i) else 0) = m :=
              Fintype.sum_equiv e _ (fun a => if 0 < f a then P.pmf a * f a else 0) (fun _ => rfl)
            rw [hsum_i, div_self hmpos.ne']
            simp_rw [one_mul]
            exact Fintype.sum_equiv e _ (fun a => if f a < 0 then P.pmf a * g (f a) else 0) (fun _ => rfl)
        rw [hnone, hsome, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases lt_trichotomy (f i) 0 with h | h | h
        · simp [h, h.ne, not_lt.mpr h.le]
        · simp [h]
        · simp [h, h.ne', not_lt.mpr h.le]
      refine ⟨Option (Fin (Fintype.card ι) × Fin (Fintype.card ι)), inferInstance,
        w, x, y, q, ?_, ?_, ?_, ?_, fun g => (hkey_g g).symm⟩
      · rintro (_ | ⟨i, j⟩)
        · exact Finset.sum_nonneg fun i _ => by split_ifs; exact P.nonneg i; exact le_rfl
        · dsimp only [w]
          split_ifs with h
          · exact div_nonneg (mul_nonneg (mul_nonneg (P.nonneg _) (P.nonneg _)) (by linarith [h.1, h.2])) hmpos.le
          · exact le_rfl
      · have := hkey_g (fun _ => 1)
        simp only [mul_one, add_sub_cancel, P.sum_one] at this
        exact this
      · rintro (_ | ⟨i, j⟩)
        · norm_num [q]
        · dsimp only [q]
          split_ifs with h
          · have hdiff : 0 < f (e i) - f (e j) := by linarith [h.1, h.2]
            exact ⟨div_nonneg (by linarith [h.2]) hdiff.le, (div_le_one hdiff).mpr (by linarith [h.1])⟩
          · norm_num
      · rintro (_ | ⟨i, j⟩)
        · norm_num [q, x, y]
        · dsimp only [q, x, y]
          split_ifs with h
          · have hdiff : 0 < f (e i) - f (e j) := by linarith [h.1, h.2]
            field_simp [hdiff.ne']; ring
          · ring

/-- Step 2: Extension from two-point zero-mean laws to arbitrary finite-support zero-mean laws
    at `ρ = t = √2 - 1` via explicit two-point mixture decomposition and concavity of `√·`. -/
theorem moment_ineq_at_rhoStar {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P₁ : ProbDist ι₁) (P₂ : ProbDist ι₂) (a : ι₁ → ℝ) (b : ι₂ → ℝ)
    (ha0 : ∑ i : ι₁, P₁.pmf i * a i = 0) (hb0 : ∑ j : ι₂, P₂.pmf j * b j = 0) :
    let t := rhoStar
    let F := ∑ i : ι₁, ∑ j : ι₂, P₁.pmf i * P₂.pmf j * (|a i + t * b j| + |t * a i + b j|)
    let Svar := (∑ i : ι₁, P₁.pmf i * a i ^ 2) + (∑ j : ι₂, P₂.pmf j * b j ^ 2)
    F ≤ Real.sqrt 2 * Real.sqrt Svar := by
  classical
  intro t F Svar
  obtain ⟨K₁, _, w₁, x₁, y₁, q₁, hw1_0, hw1_1, hq1, hm1, hrep1⟩ := zero_mean_two_point_decomp P₁ a ha0
  obtain ⟨K₂, _, w₂, x₂, y₂, q₂, hw2_0, hw2_1, hq2, hm2, hrep2⟩ := zero_mean_two_point_decomp P₂ b hb0
  -- Express `F` as the product mixture of two-point `F_{k₁, k₂}`
  have hF_mix : F = ∑ k₁ : K₁, ∑ k₂ : K₂, (w₁ k₁ * w₂ k₂) *
      (q₁ k₁ * q₂ k₂ * (|x₁ k₁ + t * x₂ k₂| + |t * x₁ k₁ + x₂ k₂|) +
       q₁ k₁ * (1 - q₂ k₂) * (|x₁ k₁ + t * y₂ k₂| + |t * x₁ k₁ + y₂ k₂|) +
       (1 - q₁ k₁) * q₂ k₂ * (|y₁ k₁ + t * x₂ k₂| + |t * y₁ k₁ + x₂ k₂|) +
       (1 - q₁ k₁) * (1 - q₂ k₂) * (|y₁ k₁ + t * y₂ k₂| + |t * y₁ k₁ + y₂ k₂|)) := by
    -- Apply `hrep2` inside `i`, then `hrep1` outside!
    have hinner : ∀ i : ι₁,
        ∑ j : ι₂, P₂.pmf j * (|a i + t * b j| + |t * a i + b j|) =
        ∑ k₂ : K₂, w₂ k₂ * (q₂ k₂ * (|a i + t * x₂ k₂| + |t * a i + x₂ k₂|) +
          (1 - q₂ k₂) * (|a i + t * y₂ k₂| + |t * a i + y₂ k₂|)) := fun i =>
      hrep2 (fun z => |a i + t * z| + |t * a i + z|)
    have hstep1 : F = ∑ i : ι₁, P₁.pmf i *
        (∑ k₂ : K₂, w₂ k₂ * (q₂ k₂ * (|a i + t * x₂ k₂| + |t * a i + x₂ k₂|) +
          (1 - q₂ k₂) * (|a i + t * y₂ k₂| + |t * a i + y₂ k₂|))) := by
      dsimp only [F]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hinner i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hstep1, hrep1 (fun z => ∑ k₂ : K₂, w₂ k₂ *
      (q₂ k₂ * (|z + t * x₂ k₂| + |t * z + x₂ k₂|) +
       (1 - q₂ k₂) * (|z + t * y₂ k₂| + |t * z + y₂ k₂|)))]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  -- Express `Svar` as the product mixture of two-point `Svar_{k₁, k₂}`
  have hSvar_mix : Svar = ∑ k₁ : K₁, ∑ k₂ : K₂, (w₁ k₁ * w₂ k₂) *
      ((q₁ k₁ * x₁ k₁ ^ 2 + (1 - q₁ k₁) * y₁ k₁ ^ 2) +
       (q₂ k₂ * x₂ k₂ ^ 2 + (1 - q₂ k₂) * y₂ k₂ ^ 2)) := by
    have h1 := hrep1 (fun z => z ^ 2)
    have h2 := hrep2 (fun z => z ^ 2)
    dsimp only [Svar]
    rw [h1, h2]
    have hA : (∑ k₁ : K₁, ∑ k₂ : K₂, (w₁ k₁ * w₂ k₂) * (q₁ k₁ * x₁ k₁ ^ 2 + (1 - q₁ k₁) * y₁ k₁ ^ 2)) =
        ∑ k₁ : K₁, w₁ k₁ * (q₁ k₁ * x₁ k₁ ^ 2 + (1 - q₁ k₁) * y₁ k₁ ^ 2) := by
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      have : ∀ k₂ : K₂, (w₁ k₁ * w₂ k₂) * (q₁ k₁ * x₁ k₁ ^ 2 + (1 - q₁ k₁) * y₁ k₁ ^ 2) =
          w₂ k₂ * (w₁ k₁ * (q₁ k₁ * x₁ k₁ ^ 2 + (1 - q₁ k₁) * y₁ k₁ ^ 2)) := fun k₂ => by ring
      simp_rw [this, ← Finset.sum_mul, hw2_1, one_mul]
    have hB : (∑ k₁ : K₁, ∑ k₂ : K₂, (w₁ k₁ * w₂ k₂) * (q₂ k₂ * x₂ k₂ ^ 2 + (1 - q₂ k₂) * y₂ k₂ ^ 2)) =
        ∑ k₂ : K₂, w₂ k₂ * (q₂ k₂ * x₂ k₂ ^ 2 + (1 - q₂ k₂) * y₂ k₂ ^ 2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      have : ∀ k₁ : K₁, (w₁ k₁ * w₂ k₂) * (q₂ k₂ * x₂ k₂ ^ 2 + (1 - q₂ k₂) * y₂ k₂ ^ 2) =
          w₁ k₁ * (w₂ k₂ * (q₂ k₂ * x₂ k₂ ^ 2 + (1 - q₂ k₂) * y₂ k₂ ^ 2)) := fun k₁ => by ring
      simp_rw [this, ← Finset.sum_mul, hw1_1, one_mul]
    rw [← hA, ← hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  -- Apply `two_point_or_zero_at_rhoStar` to each `(k₁, k₂)` and Cauchy-Schwarz / Jensen for `√·`!
  let s : K₁ × K₂ → ℝ := fun k =>
    (q₁ k.1 * x₁ k.1 ^ 2 + (1 - q₁ k.1) * y₁ k.1 ^ 2) +
    (q₂ k.2 * x₂ k.2 ^ 2 + (1 - q₂ k.2) * y₂ k.2 ^ 2)
  have hs_nn : ∀ k, 0 ≤ s k := fun k => by
    dsimp only [s]
    have h1 := (hq1 k.1).1; have h2 := (hq1 k.1).2
    have h3 := (hq2 k.2).1; have h4 := (hq2 k.2).2
    nlinarith [sq_nonneg (x₁ k.1), sq_nonneg (y₁ k.1), sq_nonneg (x₂ k.2), sq_nonneg (y₂ k.2)]
  have hstep_sum : F ≤ Real.sqrt 2 * ∑ k : K₁ × K₂, (w₁ k.1 * w₂ k.2) * Real.sqrt (s k) := by
    rw [hF_mix, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₂ _ => ?_
    have htp := two_point_or_zero_at_rhoStar (hq1 k₁).1 (hq1 k₁).2 (hq2 k₂).1 (hq2 k₂).2
      (hm1 k₁) (hm2 k₂)
    have hw_nn : 0 ≤ w₁ k₁ * w₂ k₂ := mul_nonneg (hw1_0 k₁) (hw2_0 k₂)
    calc (w₁ k₁ * w₂ k₂) * _
        ≤ (w₁ k₁ * w₂ k₂) * (Real.sqrt 2 * Real.sqrt (s (k₁, k₂))) :=
          mul_le_mul_of_nonneg_left htp hw_nn
      _ = Real.sqrt 2 * ((w₁ k₁ * w₂ k₂) * Real.sqrt (s (k₁, k₂))) := by ring
  -- Cauchy-Schwarz: `(∑ w_k √(s_k))² ≤ (∑ w_k) (∑ w_k s_k) = Svar`
  have hw_sum : ∑ k : K₁ × K₂, w₁ k.1 * w₂ k.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hw2_1, mul_one, hw1_1]
  have hcs : (∑ k : K₁ × K₂, (w₁ k.1 * w₂ k.2) * Real.sqrt (s k)) ≤ Real.sqrt Svar := by
    have hsum_nn : 0 ≤ ∑ k : K₁ × K₂, (w₁ k.1 * w₂ k.2) * Real.sqrt (s k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hw1_0 k.1) (hw2_0 k.2)) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hsum_nn]
    refine Real.sqrt_le_sqrt ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : K₁ × K₂ => Real.sqrt (w₁ k.1 * w₂ k.2))
      (fun k : K₁ × K₂ => Real.sqrt (w₁ k.1 * w₂ k.2) * Real.sqrt (s k))
    have hL : (∑ k : K₁ × K₂, Real.sqrt (w₁ k.1 * w₂ k.2) * (Real.sqrt (w₁ k.1 * w₂ k.2) * Real.sqrt (s k))) =
        ∑ k : K₁ × K₂, (w₁ k.1 * w₂ k.2) * Real.sqrt (s k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (hw1_0 k.1) (hw2_0 k.2))]
    have hR1 : (∑ k : K₁ × K₂, Real.sqrt (w₁ k.1 * w₂ k.2) ^ 2) = 1 := by
      simp_rw [Real.sq_sqrt (mul_nonneg (hw1_0 _) (hw2_0 _))]
      exact hw_sum
    have hR2 : (∑ k : K₁ × K₂, (Real.sqrt (w₁ k.1 * w₂ k.2) * Real.sqrt (s k)) ^ 2) = Svar := by
      rw [hSvar_mix, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hw1_0 k₁) (hw2_0 k₂)), Real.sq_sqrt (hs_nn (k₁, k₂))]
    rw [hL, hR1, hR2, one_mul] at h
    exact h
  exact le_trans hstep_sum (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg 2))

/-! ### 3. Step 3: Theorem 4 (`thm:moment`) for All `ρ ∈ [0, 1]` and Sharpness -/

/-- **Theorem 4 (`thm:moment`)**: Sharp Independent Absolute-Moment Inequality.
    For all independent finitely supported zero-mean real random variables `A, B` and `ρ ∈ [0, 1]`,
    `F_ρ ≤ g_ρ √Svar` and equivalently `F_ρ² ≤ 4 κ(ρ) Svar`. -/
theorem sharp_abs_moment_ineq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P₁ : ProbDist ι₁) (P₂ : ProbDist ι₂) (a : ι₁ → ℝ) (b : ι₂ → ℝ)
    (ha0 : ∑ i : ι₁, P₁.pmf i * a i = 0) (hb0 : ∑ j : ι₂, P₂.pmf j * b j = 0)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let F := ∑ i : ι₁, ∑ j : ι₂, P₁.pmf i * P₂.pmf j * (|a i + ρ * b j| + |ρ * a i + b j|)
    let Svar := (∑ i : ι₁, P₁.pmf i * a i ^ 2) + (∑ j : ι₂, P₂.pmf j * b j ^ 2)
    F ≤ gRho ρ * Real.sqrt Svar ∧ F ^ 2 ≤ 4 * kappa ρ * Svar := by
  intro F Svar
  have hSvar_nn : 0 ≤ Svar := add_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (P₁.nonneg i) (sq_nonneg _))
    (Finset.sum_nonneg fun j _ => mul_nonneg (P₂.nonneg j) (sq_nonneg _))
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (P₁.nonneg i) (P₂.nonneg j)) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hmain : F ≤ gRho ρ * Real.sqrt Svar := by
    have ht0 : 0 < rhoStar := rhoStar_pos
    have hFt := moment_ineq_at_rhoStar P₁ P₂ a b ha0 hb0
    rcases le_total ρ rhoStar with hle | hge
    · -- `ρ ∈ [0, t]`: convexity of `r ↦ F_r` on `[0, t]` between `F_0` and `F_t`.
      have hF0 : (∑ i : ι₁, ∑ j : ι₂, P₁.pmf i * P₂.pmf j * (|a i| + |b j|)) ≤
          Real.sqrt 2 * Real.sqrt Svar := by
        -- `F_0 = E|A| + E|B| ≤ √(E A²) + √(E B²) ≤ √2 √(E A² + E B²)`
        have hsum0 : (∑ i : ι₁, ∑ j : ι₂, P₁.pmf i * P₂.pmf j * (|a i| + |b j|)) =
            (∑ i : ι₁, P₁.pmf i * |a i|) + (∑ j : ι₂, P₂.pmf j * |b j|) := by
          have h1 : ∀ i j, P₁.pmf i * P₂.pmf j * (|a i| + |b j|) =
              P₂.pmf j * (P₁.pmf i * |a i|) + P₁.pmf i * (P₂.pmf j * |b j|) := fun i j => by ring
          simp_rw [h1, Finset.sum_add_distrib]
          congr 1
          · refine (Finset.sum_congr rfl fun i _ => ?_).trans rfl
            rw [← Finset.sum_mul, P₂.sum_one, one_mul]
          · rw [Finset.sum_comm]
            refine (Finset.sum_congr rfl fun j _ => ?_).trans rfl
            rw [← Finset.sum_mul, P₁.sum_one, one_mul]
        rw [hsum0]
        -- Cauchy-Schwarz for `E|A| ≤ √(E A²)`
        set sA := Real.sqrt (∑ i : ι₁, P₁.pmf i * a i ^ 2)
        set sB := Real.sqrt (∑ j : ι₂, P₂.pmf j * b j ^ 2)
        have h1 := probDist_l1_le_l2 P₁ a
        have h2 := probDist_l1_le_l2 P₂ b
        have h3 : (sA + sB) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt Svar) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hSvar_nn]
          have hA : sA ^ 2 = ∑ i : ι₁, P₁.pmf i * a i ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (P₁.nonneg i) (sq_nonneg _))
          have hB : sB ^ 2 = ∑ j : ι₂, P₂.pmf j * b j ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun j _ => mul_nonneg (P₂.nonneg j) (sq_nonneg _))
          dsimp only [Svar]; nlinarith [sq_nonneg (sA - sB)]
        have h4 : sA + sB ≤ Real.sqrt 2 * Real.sqrt Svar := by
          have := Real.sqrt_le_sqrt h3
          rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
               Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at this
        linarith
      -- Write `ρ = (1 - α) * 0 + α * t` with `α = ρ / t ∈ [0, 1]`
      set α := ρ / rhoStar
      have hα0 : 0 ≤ α := div_nonneg hρ0 ht0.le
      have hα1 : α ≤ 1 := (div_le_one ht0).mpr hle
      have hconv : F ≤ (1 - α) * (∑ i : ι₁, ∑ j : ι₂, P₁.pmf i * P₂.pmf j * (|a i| + |b j|)) +
          α * (∑ i : ι₁, ∑ j : ι₂, P₁.pmf i * P₂.pmf j * (|a i + rhoStar * b j| + |rhoStar * a i + b j|)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hnn := mul_nonneg (P₁.nonneg i) (P₂.nonneg j)
        have h1 : |a i + ρ * b j| ≤ (1 - α) * |a i| + α * |a i + rhoStar * b j| := by
          have heq : a i + ρ * b j = (1 - α) * a i + α * (a i + rhoStar * b j) := by
            dsimp only [α]; field_simp [ht0.ne']; ring
          rw [heq]
          calc |(1 - α) * a i + α * (a i + rhoStar * b j)|
              ≤ |(1 - α) * a i| + |α * (a i + rhoStar * b j)| := abs_add_le _ _
            _ = (1 - α) * |a i| + α * |a i + rhoStar * b j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hα0]
        have h2 : |ρ * a i + b j| ≤ (1 - α) * |b j| + α * |rhoStar * a i + b j| := by
          have heq : ρ * a i + b j = (1 - α) * b j + α * (rhoStar * a i + b j) := by
            dsimp only [α]; field_simp [ht0.ne']; ring
          rw [heq]
          calc |(1 - α) * b j + α * (rhoStar * a i + b j)|
              ≤ |(1 - α) * b j| + |α * (rhoStar * a i + b j)| := abs_add_le _ _
            _ = (1 - α) * |b j| + α * |rhoStar * a i + b j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hα0]
        nlinarith
      have hg : Real.sqrt 2 ≤ gRho ρ := le_max_left _ _
      nlinarith [Real.sqrt_nonneg Svar]
    · -- `ρ ∈ [t, 1]`: `|u| + |v| = max(|u+v|, |u-v|)` implies `F_ρ / (1 + ρ) ≤ F_t / (1 + t)`.
      have hpt : ∀ x y : ℝ,
          (|x + ρ * y| + |ρ * x + y|) / (1 + ρ) ≤
            (|x + rhoStar * y| + |rhoStar * x + y|) / (1 + rhoStar) := by
        intro x y
        have hid' : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
            (|x + r * y| + |r * x + y|) / (1 + r) =
              max |x + y| (((1 - r) / (1 + r)) * |x - y|) := by
          intro r hr hr1
          have h1r : 0 < 1 + r := by linarith
          have hmax : ∀ u v : ℝ, |u| + |v| = max |u + v| |u - v| := fun u v => by
            refine le_antisymm ?_ (max_le (abs_add_le u v) (abs_sub u v))
            rcases le_total 0 (u * v) with h | h
            · refine le_trans ?_ (le_max_left _ _)
              rcases mul_nonneg_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg (by linarith)]
              · rw [abs_of_nonpos hu, abs_of_nonpos hv, abs_of_nonpos (by linarith)]; linarith
            · refine le_trans ?_ (le_max_right _ _)
              rcases mul_nonpos_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · rw [abs_of_nonneg hu, abs_of_nonpos hv, abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_nonpos hu, abs_of_nonneg hv, abs_of_nonpos (by linarith)]; linarith
          have hid : |x + r * y| + |r * x + y| = max |(1 + r) * (x + y)| |(1 - r) * (x - y)| := by
            have h := hmax (x + r * y) (r * x + y)
            rw [show (x + r * y) + (r * x + y) = (1 + r) * (x + y) by ring,
                show (x + r * y) - (r * x + y) = (1 - r) * (x - y) by ring] at h
            exact h
          rw [hid, abs_mul, abs_of_pos h1r, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
          rcases le_total ((1 + r) * |x + y|) ((1 - r) * |x - y|) with h | h
          · rw [max_eq_right h, ← div_mul_eq_mul_div, max_eq_right]
            rw [div_mul_eq_mul_div, le_div_iff₀ h1r]; linarith
          · rw [max_eq_left h, mul_div_cancel_left₀ _ h1r.ne', max_eq_left]
            rw [div_mul_eq_mul_div, div_le_iff₀ h1r]; linarith
        rw [hid' ρ hρ0 hρ1, hid' rhoStar ht0.le rhoStar_lt_one.le]
        refine max_le_max le_rfl (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hdiv : F / (1 + ρ) ≤
          (∑ i : ι₁, ∑ j : ι₂, P₁.pmf i * P₂.pmf j * (|a i + rhoStar * b j| + |rhoStar * a i + b j|)) /
            (1 + rhoStar) := by
        dsimp only [F]
        rw [Finset.sum_div, Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_div, Finset.sum_div]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hpt (a i) (b j)) (mul_nonneg (P₁.nonneg i) (P₂.nonneg j))
      have h1t : 1 + rhoStar = Real.sqrt 2 := by unfold rhoStar; ring
      have h1ρ : 0 < 1 + ρ := by linarith
      have hbound : F / (1 + ρ) ≤ Real.sqrt Svar := by
        calc F / (1 + ρ)
            ≤ (Real.sqrt 2 * Real.sqrt Svar) / (1 + rhoStar) :=
              le_trans hdiv (div_le_div_of_nonneg_right hFt (by linarith))
          _ = Real.sqrt Svar := by
              rw [h1t, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne']
      have hF_le : F ≤ (1 + ρ) * Real.sqrt Svar := by linarith [(div_le_iff₀ h1ρ).mp hbound]
      have hg : 1 + ρ ≤ gRho ρ := le_max_right _ _
      exact le_trans hF_le (mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg _))
  refine ⟨hmain, ?_⟩
  calc F ^ 2 ≤ (gRho ρ * Real.sqrt Svar) ^ 2 := by
        exact pow_le_pow_left₀ hF_nn hmain 2
    _ = gRho ρ ^ 2 * Svar := by rw [mul_pow, Real.sq_sqrt hSvar_nn]
    _ = 4 * kappa ρ * Svar := by rw [gRho_sq ρ hρ0]

/-- **Theorem 4 (Sharpness)**: `κ(ρ)` is attained at every `ρ ∈ [0, 1]` by explicit two-point
    zero-mean laws (independent symmetric Rademacher for `ρ ≤ ρ_*`, one Rademacher + zero for `ρ ≥ ρ_*`). -/
theorem sharp_abs_moment_attained {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ (P₁ P₂ : ProbDist Bool) (a b : Bool → ℝ),
      (∑ i : Bool, P₁.pmf i * a i = 0) ∧
      (∑ j : Bool, P₂.pmf j * b j = 0) ∧
      0 < (∑ i : Bool, P₁.pmf i * a i ^ 2) + (∑ j : Bool, P₂.pmf j * b j ^ 2) ∧
      (∑ i : Bool, ∑ j : Bool, P₁.pmf i * P₂.pmf j * (|a i + ρ * b j| + |ρ * a i + b j|)) ^ 2 =
        4 * kappa ρ * ((∑ i : Bool, P₁.pmf i * a i ^ 2) + (∑ j : Bool, P₂.pmf j * b j ^ 2)) := by
  let U := ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)
  rcases le_total ρ rhoStar with hle | hge
  · refine ⟨U, U, boolSign, boolSign, ?_, ?_, ?_, ?_⟩
    · simp [U, ProbDist.bernoulli, boolSign]; norm_num
    · simp [U, ProbDist.bernoulli, boolSign]; norm_num
    · simp [U, ProbDist.bernoulli, boolSign]
    · have hkap : kappa ρ = 1 / 2 := by
        unfold kappa; refine max_eq_left ?_
        have h1 : (1 + ρ) ^ 2 ≤ (1 + rhoStar) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        rw [one_add_rhoStar_sq] at h1; linarith
      rw [hkap]
      simp only [U, Fintype.sum_bool, ProbDist.bernoulli, boolSign, ↓reduceIte, Bool.false_eq_true]
      have h1 : |1 + ρ * 1| = 1 + ρ := by rw [mul_one]; exact abs_of_nonneg (by linarith)
      have h2 : |ρ * 1 + 1| = 1 + ρ := by rw [mul_one, add_comm]; exact abs_of_nonneg (by linarith)
      have h3 : |1 + ρ * (-1)| = 1 - ρ := by rw [show 1 + ρ * (-1) = 1 - ρ by ring]; exact abs_of_nonneg (by linarith)
      have h4 : |ρ * 1 + (-1)| = 1 - ρ := by rw [show ρ * 1 + (-1) = -(1 - ρ) by ring, abs_neg]; exact abs_of_nonneg (by linarith)
      have h5 : |(-1) + ρ * 1| = 1 - ρ := by rw [show (-1) + ρ * 1 = -(1 - ρ) by ring, abs_neg]; exact abs_of_nonneg (by linarith)
      have h6 : |ρ * (-1) + 1| = 1 - ρ := by rw [show ρ * (-1) + 1 = 1 - ρ by ring]; exact abs_of_nonneg (by linarith)
      have h7 : |(-1) + ρ * (-1)| = 1 + ρ := by rw [show (-1) + ρ * (-1) = -(1 + ρ) by ring, abs_neg]; exact abs_of_nonneg (by linarith)
      have h8 : |ρ * (-1) + (-1)| = 1 + ρ := by rw [show ρ * (-1) + (-1) = -(1 + ρ) by ring, abs_neg]; exact abs_of_nonneg (by linarith)
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      ring
  · refine ⟨U, U, boolSign, fun _ => 0, ?_, ?_, ?_, ?_⟩
    · simp [U, ProbDist.bernoulli, boolSign]; norm_num
    · simp
    · simp [U, ProbDist.bernoulli, boolSign]
    · have hkap : kappa ρ = (1 + ρ) ^ 2 / 4 := by
        unfold kappa; refine max_eq_right ?_
        have h1 : (1 + rhoStar) ^ 2 ≤ (1 + ρ) ^ 2 :=
          pow_le_pow_left₀ (by linarith [rhoStar_pos]) (by linarith) 2
        rw [one_add_rhoStar_sq] at h1; linarith
      rw [hkap]
      simp only [U, Fintype.sum_bool, ProbDist.bernoulli, boolSign, ↓reduceIte, Bool.false_eq_true,
        mul_zero, add_zero, zero_add, abs_one, abs_neg, mul_one, mul_neg, abs_of_nonneg hρ0]
      ring

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

