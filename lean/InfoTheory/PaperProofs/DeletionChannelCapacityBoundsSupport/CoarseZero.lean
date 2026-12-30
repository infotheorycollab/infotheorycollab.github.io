import InfoTheory.Core
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Proposition 2: Coarse Convexity Near `d = 0` and Value-Expansion Barrier

Formalizes Proposition 2 (`prop:coarse-zero`) of the paper:
1. Conditional on the Kanoria--Montanari (2013, Thm. 1.1) expansion
   `|C(d) - φ(d)| ≤ κ_ε d^{3-ε}` on `(0, δ_ε]`, proves the coarse Jensen lower bound
   `Δ(d₁, d₂, t) ≥ (1/(4 M ln 2) + A₂) t(1-t)(d₁ - d₂)²` whenever
   `t(1-t)(d₁ - d₂)² ≥ 8 κ_ε (ln 2) M^{4-ε}`, together with the greatest convex minorant
   bound `0 ≤ C(d) - Ĉ(d) ≤ 2 κ_ε d^{3-ε}`.
2. Proves that `g(d) = φ(d) + d³ sin(d⁻²)` satisfies `|g(d) - φ(d)| ≤ d³` on `(0, 1)` yet
   has `g''(d_k) < 0` at `d_k = (π/2 + 2π k)^{-1/2} → 0` for every `k ≥ 1`, so `g` is not
   convex on `(0, δ)` for any `δ > 0`.
-/

open Filter Topology

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

/-- The Kanoria--Montanari reference profile `φ(d) = 1 + d log₂ d - A₁ d + A₂ d²`. -/
noncomputable def kmPhi (A₁ A₂ d : ℝ) : ℝ :=
  1 + d * log2 d - A₁ * d + A₂ * d ^ 2

/-- Jensen defect `Δ(d₁, d₂, t) = t C(d₁) + (1 - t) C(d₂) - C(t d₁ + (1 - t) d₂)`. -/
noncomputable def jensenDefect (f : ℝ → ℝ) (d₁ d₂ t : ℝ) : ℝ :=
  t * f d₁ + (1 - t) * f d₂ - f (t * d₁ + (1 - t) * d₂)

lemma hasDerivAt_kmPhi (A₁ A₂ : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (kmPhi A₁ A₂) (log2 d + 1 / Real.log 2 - A₁ + 2 * A₂ * d) d := by
  unfold kmPhi log2
  have h1 : HasDerivAt (fun x : ℝ => x * (Real.log x / Real.log 2))
      (1 * (Real.log d / Real.log 2) + d * (d⁻¹ / Real.log 2)) d :=
    (hasDerivAt_id d).mul ((Real.hasDerivAt_log hd.ne').div_const (Real.log 2))
  have h2 : HasDerivAt (fun x : ℝ => 1 + x * (Real.log x / Real.log 2) - A₁ * x + A₂ * x ^ 2)
      ((0 + (1 * (Real.log d / Real.log 2) + d * (d⁻¹ / Real.log 2)) - A₁ * 1) +
        A₂ * (2 * d ^ 1)) d :=
    (((hasDerivAt_const d (1 : ℝ)).add h1).sub ((hasDerivAt_id d).const_mul A₁)).add
      ((hasDerivAt_pow 2 d).const_mul A₂)
  convert h2 using 1
  field_simp [hd.ne', (Real.log_pos one_lt_two).ne']
  ring

lemma hasDerivAt_kmPhi_deriv (A₁ A₂ : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun x => log2 x + 1 / Real.log 2 - A₁ + 2 * A₂ * x)
      (1 / (d * Real.log 2) + 2 * A₂) d := by
  unfold log2
  have h1 : HasDerivAt (fun x : ℝ => Real.log x / Real.log 2 + 1 / Real.log 2 - A₁ + 2 * A₂ * x)
      ((d⁻¹ / Real.log 2 + 0 - 0) + 2 * A₂ * 1) d :=
    ((((Real.hasDerivAt_log hd.ne').div_const (Real.log 2)).add
      (hasDerivAt_const d _)).sub (hasDerivAt_const d _)).add ((hasDerivAt_id d).const_mul (2 * A₂))
  convert h1 using 1
  field_simp [hd.ne', (Real.log_pos one_lt_two).ne']
  ring

/-- **Proposition 2, Part 1a (`prop:coarse-zero`, Coarse Convexity Near `d = 0`):**
Conditional on the Kanoria--Montanari (2013, Thm. 1.1) expansion `|C(d) - φ(d)| ≤ κ_ε d^{3-ε}`
on `(0, δ_ε]`, the coarse Jensen lower bound holds whenever `t(1-t)(d₁ - d₂)² ≥ 8 κ_ε (ln 2) M^{4-ε}`. -/
theorem prop_coarse_zero_jensen {A₁ A₂ ε κ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hκ : 0 ≤ κ)
    (hKM : ∀ d ∈ Set.Ioc 0 δ, |binaryDeletionCapacity d - kmPhi A₁ A₂ d| ≤ κ * d ^ (3 - ε))
    {d₁ d₂ t : ℝ} (hd₁ : d₁ ∈ Set.Ioc 0 δ) (hd₂ : d₂ ∈ Set.Ioc 0 δ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hchord : 8 * κ * Real.log 2 * (max d₁ d₂) ^ (4 - ε) ≤ t * (1 - t) * (d₁ - d₂) ^ 2) :
    (1 / (4 * max d₁ d₂ * Real.log 2) + A₂) * t * (1 - t) * (d₁ - d₂) ^ 2 ≤
      jensenDefect binaryDeletionCapacity d₁ d₂ t := by
  set M := max d₁ d₂
  have hM_pos : 0 < M := lt_of_lt_of_le hd₁.1 (le_max_left d₁ d₂)
  have hM_le : M ≤ δ := max_le hd₁.2 hd₂.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c := 1 / (2 * M * Real.log 2) + A₂
  -- Step 1: q(x) = kmPhi A₁ A₂ x - c * x^2 is convex on (0, M]
  let q : ℝ → ℝ := fun x => kmPhi A₁ A₂ x - c * x ^ 2
  have hq_convex : ConvexOn ℝ (Set.Ioc 0 M) q := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc 0 M)
      (f' := fun y => (log2 y + 1 / Real.log 2 - A₁ + 2 * A₂ * y) - c * (2 * y ^ 1))
      (f'' := fun y => (1 / (y * Real.log 2) + 2 * A₂) - 2 * c) ?_ ?_ ?_ ?_
    · -- ContinuousOn q (Ioc 0 M)
      intro x hx
      have hdx : HasDerivAt q ((log2 x + 1 / Real.log 2 - A₁ + 2 * A₂ * x) - c * (2 * x ^ 1)) x :=
        (hasDerivAt_kmPhi A₁ A₂ hx.1).sub ((hasDerivAt_pow 2 x).const_mul c)
      exact hdx.continuousAt.continuousWithinAt
    · -- HasDerivWithinAt q q' on interior (Ioc 0 M) = Ioo 0 M
      intro x hx
      rw [interior_Ioc] at hx
      have hdx : HasDerivAt q ((log2 x + 1 / Real.log 2 - A₁ + 2 * A₂ * x) - c * (2 * x ^ 1)) x :=
        (hasDerivAt_kmPhi A₁ A₂ hx.1).sub ((hasDerivAt_pow 2 x).const_mul c)
      exact hdx.hasDerivWithinAt
    · -- HasDerivWithinAt q' q'' on Ioo 0 M
      intro x hx
      rw [interior_Ioc] at hx
      have hd2 : HasDerivAt (fun y => (log2 y + 1 / Real.log 2 - A₁ + 2 * A₂ * y) - c * (2 * y ^ 1))
          ((1 / (x * Real.log 2) + 2 * A₂) - 2 * c) x := by
        have hlin : HasDerivAt (fun y : ℝ => c * (2 * y ^ 1)) (2 * c) x := by
          have := (hasDerivAt_id x).const_mul (2 * c)
          convert this using 1
          · ext y; simp [id]; ring
          · ring
        exact (hasDerivAt_kmPhi_deriv A₁ A₂ hx.1).sub hlin
      exact hd2.hasDerivWithinAt
    · -- q''(x) ≥ 0 on Ioo 0 M
      intro x hx
      rw [interior_Ioc] at hx
      have h1 : 1 / (M * Real.log 2) ≤ 1 / (x * Real.log 2) :=
        one_div_le_one_div_of_le (mul_pos hx.1 hlog2) (mul_le_mul_of_nonneg_right hx.2.le hlog2.le)
      have hc2 : 2 * c = 1 / (M * Real.log 2) + 2 * A₂ := by
        dsimp [c]; field_simp [hM_pos.ne', hlog2.ne']
      linarith
  -- Step 2: Apply convexity of q to d₁, d₂ ∈ Ioc 0 M
  have hq_ineq := hq_convex.2
    ⟨hd₁.1, le_max_left d₁ d₂⟩ ⟨hd₂.1, le_max_right d₁ d₂⟩ ht0 (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul, q] at hq_ineq
  have hphi_defect : c * t * (1 - t) * (d₁ - d₂) ^ 2 ≤ jensenDefect (kmPhi A₁ A₂) d₁ d₂ t := by
    unfold jensenDefect
    have hquad : t * d₁ ^ 2 + (1 - t) * d₂ ^ 2 - (t * d₁ + (1 - t) * d₂) ^ 2 =
        t * (1 - t) * (d₁ - d₂) ^ 2 := by ring
    nlinarith
  -- Step 3: Error from E = C - φ is at most 2 * κ * M^(3 - ε)
  set dm := t * d₁ + (1 - t) * d₂
  have hdm_pos : 0 < dm := by
    by_cases ht : t = 0
    · subst ht; simpa [dm] using hd₂.1
    · have ht' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have h1 : 0 < t * d₁ := mul_pos ht' hd₁.1
      have h2 : 0 ≤ (1 - t) * d₂ := mul_nonneg (by linarith) hd₂.1.le
      linarith
  have hdm_le_M : dm ≤ M := by
    have h1 : d₁ ≤ M := le_max_left d₁ d₂
    have h2 : d₂ ≤ M := le_max_right d₁ d₂
    nlinarith
  have hE1 := hKM d₁ hd₁
  have hE2 := hKM d₂ hd₂
  have hEm := hKM dm ⟨hdm_pos, hdm_le_M.trans hM_le⟩
  have hpow_mono : ∀ x : ℝ, 0 < x → x ≤ M → x ^ (3 - ε) ≤ M ^ (3 - ε) := fun x hx hxM =>
    Real.rpow_le_rpow hx.le hxM (by linarith)
  have hE1' : |binaryDeletionCapacity d₁ - kmPhi A₁ A₂ d₁| ≤ κ * M ^ (3 - ε) :=
    hE1.trans (mul_le_mul_of_nonneg_left (hpow_mono d₁ hd₁.1 (le_max_left d₁ d₂)) hκ)
  have hE2' : |binaryDeletionCapacity d₂ - kmPhi A₁ A₂ d₂| ≤ κ * M ^ (3 - ε) :=
    hE2.trans (mul_le_mul_of_nonneg_left (hpow_mono d₂ hd₂.1 (le_max_right d₁ d₂)) hκ)
  have hEm' : |binaryDeletionCapacity dm - kmPhi A₁ A₂ dm| ≤ κ * M ^ (3 - ε) :=
    hEm.trans (mul_le_mul_of_nonneg_left (hpow_mono dm hdm_pos hdm_le_M) hκ)
  have hdiff_E :
      jensenDefect (kmPhi A₁ A₂) d₁ d₂ t - jensenDefect binaryDeletionCapacity d₁ d₂ t ≤
        2 * κ * M ^ (3 - ε) := by
    unfold jensenDefect
    have e1 := (abs_le.mp hE1').1
    have e2 := (abs_le.mp hE2').1
    have em := (abs_le.mp hEm').2
    nlinarith
  -- Step 4: Under hchord, 2 * κ * M^(3 - ε) ≤ t(1-t)(d₁-d₂)^2 / (4 M ln 2)
  have hM_split : M ^ (4 - ε) = M * M ^ (3 - ε) := by
    have h1 : (4 - ε : ℝ) = 1 + (3 - ε) := by ring
    rw [h1, Real.rpow_add hM_pos, Real.rpow_one]
  rw [hM_split] at hchord
  have hE_bound : 2 * κ * M ^ (3 - ε) ≤ t * (1 - t) * (d₁ - d₂) ^ 2 / (4 * M * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hc_split : c * t * (1 - t) * (d₁ - d₂) ^ 2 -
      t * (1 - t) * (d₁ - d₂) ^ 2 / (4 * M * Real.log 2) =
      (1 / (4 * M * Real.log 2) + A₂) * t * (1 - t) * (d₁ - d₂) ^ 2 := by
    dsimp [c]
    field_simp [hM_pos.ne', hlog2.ne']
    ring
  linarith

/-- **Proposition 2, Part 1b (`prop:coarse-zero`, Greatest Convex Minorant Bound):**
For `δ ≤ δ_ε` small enough that `χ(x) = φ(x) - κ x^{3-ε}` is convex on `(0, δ]`, any
convex minorant `Ĉ` dominating `χ` (in particular the greatest convex minorant of `C` on `(0, δ]`)
satisfies `0 ≤ C(d) - Ĉ(d) ≤ 2 κ d^{3-ε}` for all `d ∈ (0, δ]`. -/
theorem prop_coarse_zero_minorant {A₁ A₂ ε κ δ : ℝ}
    (_hε0 : 0 < ε) (_hε1 : ε < 1)
    (hKM : ∀ d ∈ Set.Ioc 0 δ, |binaryDeletionCapacity d - kmPhi A₁ A₂ d| ≤ κ * d ^ (3 - ε))
    (hcurv : ∀ x ∈ Set.Ioo 0 δ,
      0 ≤ 1 / (x * Real.log 2) + 2 * A₂ - κ * (3 - ε) * (2 - ε) * x ^ (1 - ε)) :
    let χ : ℝ → ℝ := fun x => kmPhi A₁ A₂ x - κ * x ^ (3 - ε)
    ConvexOn ℝ (Set.Ioc 0 δ) χ ∧
    (∀ d ∈ Set.Ioc 0 δ, χ d ≤ binaryDeletionCapacity d ∧
      binaryDeletionCapacity d - χ d ≤ 2 * κ * d ^ (3 - ε)) := by
  intro χ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, ?_⟩
  · refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc 0 δ)
      (f' := fun y => (log2 y + 1 / Real.log 2 - A₁ + 2 * A₂ * y) - κ * ((3 - ε) * y ^ (2 - ε)))
      (f'' := fun y => (1 / (y * Real.log 2) + 2 * A₂) - κ * (3 - ε) * (2 - ε) * y ^ (1 - ε))
      ?_ ?_ ?_ ?_
    · intro x hx
      have h1 : HasDerivAt (fun y : ℝ => κ * y ^ (3 - ε)) (κ * ((3 - ε) * x ^ (3 - ε - 1))) x :=
        (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).const_mul κ
      exact ((hasDerivAt_kmPhi A₁ A₂ hx.1).sub h1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have h1 : HasDerivAt (fun y : ℝ => κ * y ^ (3 - ε)) (κ * ((3 - ε) * x ^ (2 - ε))) x := by
        have h := (Real.hasDerivAt_rpow_const (p := 3 - ε) (Or.inl hx.1.ne')).const_mul κ
        convert h using 1; ring_nf
      exact ((hasDerivAt_kmPhi A₁ A₂ hx.1).sub h1).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have h2 : HasDerivAt (fun y : ℝ => κ * ((3 - ε) * y ^ (2 - ε)))
          (κ * (3 - ε) * (2 - ε) * x ^ (1 - ε)) x := by
        have h := (Real.hasDerivAt_rpow_const (p := 2 - ε) (Or.inl hx.1.ne')).const_mul (κ * (3 - ε))
        convert h using 1
        · ext y; ring
        · have : (2 - ε - 1 : ℝ) = 1 - ε := by ring
          rw [this]; ring
      exact ((hasDerivAt_kmPhi_deriv A₁ A₂ hx.1).sub h2).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact hcurv x hx
  · intro d hd
    have hE := abs_le.mp (hKM d hd)
    dsimp [χ]
    constructor <;> linarith

/-! ### Proposition 2, Part 2: Value-Expansion Barrier -/

/-- The perturbed function `g(d) = φ(d) + d³ sin(d⁻²)` demonstrating the value-expansion barrier. -/
noncomputable def barrierFn (A₁ A₂ d : ℝ) : ℝ :=
  kmPhi A₁ A₂ d + d ^ 3 * Real.sin (1 / d ^ 2)

/-- Sequence of negative-curvature points `d_k = (π/2 + 2π k)^{-1/2}` (`k ≥ 1`). -/
noncomputable def barrierPoint (k : ℕ) : ℝ :=
  1 / Real.sqrt (Real.pi / 2 + 2 * Real.pi * (k : ℝ))

lemma barrierPoint_pos (k : ℕ) : 0 < barrierPoint k := by
  unfold barrierPoint
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

lemma barrierPoint_sq_inv (k : ℕ) :
    1 / (barrierPoint k) ^ 2 = Real.pi / 2 + 2 * Real.pi * (k : ℝ) := by
  unfold barrierPoint
  have harg : 0 < Real.pi / 2 + 2 * Real.pi * (k : ℝ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  rw [one_div_pow, one_div_one_div, Real.sq_sqrt harg.le]

lemma barrierPoint_lt_bound {k : ℕ} (hk : 1 ≤ k) : barrierPoint k < 36 / 100 := by
  unfold barrierPoint
  have hpi : (314 : ℝ) / 100 < Real.pi := by
    have := Real.pi_gt_d2; linarith
  have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have harg : (785 : ℝ) / 100 < Real.pi / 2 + 2 * Real.pi * (k : ℝ) := by nlinarith
  have hsq : (100 / 36 : ℝ) ^ 2 < Real.pi / 2 + 2 * Real.pi * (k : ℝ) := by norm_num at harg ⊢; linarith
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith))]
  have hsqrt : (100 / 36 : ℝ) < Real.sqrt (Real.pi / 2 + 2 * Real.pi * (k : ℝ)) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 100 / 36 by norm_num)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  linarith

lemma barrierPoint_tendsto_zero : Tendsto barrierPoint atTop (𝓝 0) := by
  have harg : Tendsto (fun k : ℕ => Real.pi / 2 + 2 * Real.pi * (k : ℝ)) atTop atTop := by
    refine tendsto_atTop_add_const_left _ _ ?_
    exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (Real.pi / 2 + 2 * Real.pi * (k : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp harg
  exact tendsto_const_nhds.div_atTop hsqrt

lemma hasDerivAt_inv_sq {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun x : ℝ => 1 / x ^ 2) (-2 / d ^ 3) d := by
  have h1 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * d ^ 1) / (d ^ 2) ^ 2) d :=
    (hasDerivAt_pow 2 d).inv (pow_ne_zero 2 hd.ne')
  have hfun : (fun x : ℝ => 1 / x ^ 2) = (fun x : ℝ => (x ^ 2)⁻¹) := by
    funext x; rw [one_div]
  have hval : -(2 * d ^ 1) / (d ^ 2) ^ 2 = -2 / d ^ 3 := by
    field_simp [hd.ne']
  rw [hfun, ← hval]
  exact h1

lemma hasDerivAt_barrierFn (A₁ A₂ : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (barrierFn A₁ A₂)
      ((log2 d + 1 / Real.log 2 - A₁ + 2 * A₂ * d) +
        (3 * d ^ 2 * Real.sin (1 / d ^ 2) - 2 * Real.cos (1 / d ^ 2))) d := by
  unfold barrierFn
  have hinv := hasDerivAt_inv_sq hd
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (1 / x ^ 2))
      (Real.cos (1 / d ^ 2) * (-2 / d ^ 3)) d := hinv.sin
  have hprod : HasDerivAt (fun x : ℝ => x ^ 3 * Real.sin (1 / x ^ 2))
      ((3 * d ^ 2) * Real.sin (1 / d ^ 2) + d ^ 3 * (Real.cos (1 / d ^ 2) * (-2 / d ^ 3))) d :=
    (hasDerivAt_pow 3 d).mul hsin
  have hcomb := (hasDerivAt_kmPhi A₁ A₂ hd).add hprod
  have hval :
      (log2 d + 1 / Real.log 2 - A₁ + 2 * A₂ * d) +
        ((3 * d ^ 2) * Real.sin (1 / d ^ 2) + d ^ 3 * (Real.cos (1 / d ^ 2) * (-2 / d ^ 3))) =
      (log2 d + 1 / Real.log 2 - A₁ + 2 * A₂ * d) +
        (3 * d ^ 2 * Real.sin (1 / d ^ 2) - 2 * Real.cos (1 / d ^ 2)) := by
    field_simp [hd.ne']; ring
  rwa [hval] at hcomb

lemma hasDerivAt_barrierFn_deriv (A₁ A₂ : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun x : ℝ =>
      (log2 x + 1 / Real.log 2 - A₁ + 2 * A₂ * x) +
        (3 * x ^ 2 * Real.sin (1 / x ^ 2) - 2 * Real.cos (1 / x ^ 2)))
      ((1 / (d * Real.log 2) + 2 * A₂) +
        (6 * d * Real.sin (1 / d ^ 2) - 6 / d * Real.cos (1 / d ^ 2) -
          4 / d ^ 3 * Real.sin (1 / d ^ 2))) d := by
  have hinv := hasDerivAt_inv_sq hd
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (1 / x ^ 2))
      (Real.cos (1 / d ^ 2) * (-2 / d ^ 3)) d := hinv.sin
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (1 / x ^ 2))
      (-Real.sin (1 / d ^ 2) * (-2 / d ^ 3)) d := hinv.cos
  have hterm1 : HasDerivAt (fun x : ℝ => 3 * x ^ 2 * Real.sin (1 / x ^ 2))
      ((3 * (2 * d ^ 1)) * Real.sin (1 / d ^ 2) +
        (3 * d ^ 2) * (Real.cos (1 / d ^ 2) * (-2 / d ^ 3))) d :=
    ((hasDerivAt_pow 2 d).const_mul 3).mul hsin
  have hterm2 : HasDerivAt (fun x : ℝ => 2 * Real.cos (1 / x ^ 2))
      (2 * (-Real.sin (1 / d ^ 2) * (-2 / d ^ 3))) d :=
    hcos.const_mul 2
  have hcomb := (hasDerivAt_kmPhi_deriv A₁ A₂ hd).add (hterm1.sub hterm2)
  have hval :
      (1 / (d * Real.log 2) + 2 * A₂) +
        (((3 * (2 * d ^ 1)) * Real.sin (1 / d ^ 2) +
          (3 * d ^ 2) * (Real.cos (1 / d ^ 2) * (-2 / d ^ 3))) -
          2 * (-Real.sin (1 / d ^ 2) * (-2 / d ^ 3))) =
      (1 / (d * Real.log 2) + 2 * A₂) +
        (6 * d * Real.sin (1 / d ^ 2) - 6 / d * Real.cos (1 / d ^ 2) -
          4 / d ^ 3 * Real.sin (1 / d ^ 2)) := by
    field_simp [hd.ne']; ring
  rwa [hval] at hcomb

/-- **Proposition 2, Part 2 (`prop:coarse-zero`, Value-Expansion Barrier):**
For any `A₁ : ℝ` and `A₂ < 2`, `g(d) = φ(d) + d³ sin(d⁻²)` satisfies `|g(d) - φ(d)| ≤ d³` on
`(0, 1)`, yet `g''(d_k) < 0` at every `d_k = (π/2 + 2π k)^{-1/2}` (`k ≥ 1`), so `g` is not
convex on `(0, δ)` for any `δ > 0`. -/
theorem prop_coarse_zero_barrier {A₁ A₂ : ℝ} (hA2 : A₂ < 2) :
    (∀ d ∈ Set.Ioo 0 1, |barrierFn A₁ A₂ d - kmPhi A₁ A₂ d| ≤ d ^ 3) ∧
    (∀ k : ℕ, 1 ≤ k → deriv (deriv (barrierFn A₁ A₂)) (barrierPoint k) < 0) ∧
    (∀ δ > 0, ¬ ConvexOn ℝ (Set.Ioo 0 δ) (barrierFn A₁ A₂)) := by
  have hderiv_eq : ∀ d > 0,
      deriv (barrierFn A₁ A₂) d =
        (log2 d + 1 / Real.log 2 - A₁ + 2 * A₂ * d) +
          (3 * d ^ 2 * Real.sin (1 / d ^ 2) - 2 * Real.cos (1 / d ^ 2)) :=
    fun d hd => (hasDerivAt_barrierFn A₁ A₂ hd).deriv
  have hderiv2_eq : ∀ d > 0,
      deriv (deriv (barrierFn A₁ A₂)) d =
        (1 / (d * Real.log 2) + 2 * A₂) +
          (6 * d * Real.sin (1 / d ^ 2) - 6 / d * Real.cos (1 / d ^ 2) -
            4 / d ^ 3 * Real.sin (1 / d ^ 2)) := by
    intro d hd
    have hev : deriv (barrierFn A₁ A₂) =ᶠ[𝓝 d]
        fun x => (log2 x + 1 / Real.log 2 - A₁ + 2 * A₂ * x) +
          (3 * x ^ 2 * Real.sin (1 / x ^ 2) - 2 * Real.cos (1 / x ^ 2)) := by
      filter_upwards [eventually_gt_nhds hd] with x hx
      exact hderiv_eq x hx
    rw [hev.deriv_eq]
    exact (hasDerivAt_barrierFn_deriv A₁ A₂ hd).deriv
  have hneg : ∀ k : ℕ, 1 ≤ k → deriv (deriv (barrierFn A₁ A₂)) (barrierPoint k) < 0 := by
    intro k hk
    set dk := barrierPoint k
    have hdk_pos : 0 < dk := barrierPoint_pos k
    have hdk_lt : dk < 36 / 100 := barrierPoint_lt_bound hk
    rw [hderiv2_eq dk hdk_pos, barrierPoint_sq_inv k]
    have hsin : Real.sin (Real.pi / 2 + 2 * Real.pi * (k : ℝ)) = 1 := by
      rw [show Real.pi / 2 + 2 * Real.pi * (k : ℝ) = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hcos : Real.cos (Real.pi / 2 + 2 * Real.pi * (k : ℝ)) = 0 := by
      rw [show Real.pi / 2 + 2 * Real.pi * (k : ℝ) = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    rw [hsin, hcos]
    -- Show 1/(dk * log 2) + 2 A₂ + 6 dk < 4 / dk^3, i.e., dk^2 / log 2 + 2 A₂ dk^3 + 6 dk^4 < 4
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this ⊢; linarith
    have hdk2 : dk ^ 2 < (36 / 100 : ℝ) ^ 2 := by nlinarith
    have hdk3 : dk ^ 3 < (36 / 100 : ℝ) ^ 3 := by nlinarith
    have hdk4 : dk ^ 4 < (36 / 100 : ℝ) ^ 4 := by nlinarith
    have h1 : dk ^ 2 / Real.log 2 ≤ 2 * dk ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hdk_pos.le 2]
    have hnum : dk ^ 2 / Real.log 2 + 2 * A₂ * dk ^ 3 + 6 * dk ^ 4 < 4 := by
      have hA2_term : 2 * A₂ * dk ^ 3 < 4 * dk ^ 3 := by nlinarith [pow_pos hdk_pos 3]
      nlinarith
    have hmul : dk ^ 3 * (1 / (dk * Real.log 2) + 2 * A₂ + (6 * dk * 1 - 6 / dk * 0 - 4 / dk ^ 3 * 1)) =
        dk ^ 2 / Real.log 2 + 2 * A₂ * dk ^ 3 + 6 * dk ^ 4 - 4 := by
      field_simp [hdk_pos.ne', (Real.log_pos one_lt_two).ne']
      ring
    nlinarith [pow_pos hdk_pos 3]
  refine ⟨?_, hneg, ?_⟩
  · intro d hd
    unfold barrierFn
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hd.1 3)]
    calc d ^ 3 * |Real.sin (1 / d ^ 2)| ≤ d ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg hd.1.le 3)
      _ = d ^ 3 := mul_one _
  · intro δ hδ hconv
    -- Pick k ≥ 1 with barrierPoint k < δ
    have hev := barrierPoint_tendsto_zero.eventually (gt_mem_nhds hδ)
    rcases eventually_atTop.mp hev with ⟨K, hK⟩
    set k := max K 1
    have hk1 : 1 ≤ k := le_max_right K 1
    have hdk_lt_δ : barrierPoint k < δ := hK k (le_max_left K 1)
    have hdk_pos : 0 < barrierPoint k := barrierPoint_pos k
    have hneg_k : deriv (deriv (barrierFn A₁ A₂)) (barrierPoint k) < 0 := hneg k hk1
    -- For a convex function on an open interval (0, δ), its derivative is monotone, hence second deriv ≥ 0
    have hmono : MonotoneOn (deriv (barrierFn A₁ A₂)) (Set.Ioo 0 δ) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · -- g'(x) ≤ (g(y) - g(x)) / (y - x) ≤ g'(y)
        have hdx := hasDerivAt_barrierFn A₁ A₂ hx.1
        have hdy := hasDerivAt_barrierFn A₁ A₂ hy.1
        have h1 : deriv (barrierFn A₁ A₂) x ≤
            (barrierFn A₁ A₂ y - barrierFn A₁ A₂ x) / (y - x) := by
          rw [hdx.deriv]
          have htend : Tendsto (fun t => (barrierFn A₁ A₂ (x + t) - barrierFn A₁ A₂ x) / t)
              (𝓝[>] 0) (𝓝 ((log2 x + 1 / Real.log 2 - A₁ + 2 * A₂ * x) +
                (3 * x ^ 2 * Real.sin (1 / x ^ 2) - 2 * Real.cos (1 / x ^ 2)))) := by
            simpa [smul_eq_mul, inv_mul_eq_div] using hdx.tendsto_slope_zero_right
          refine le_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with t ht
          have hsec := hconv.secant_mono (a := x) (x := x + t) (y := y)
            hx ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hy.2]⟩ hy
            (ne_of_gt (by linarith [ht.1])) (ne_of_gt hlt) (by linarith [ht.2])
          simpa [slope_def_field, add_sub_cancel_left] using hsec
        have h2 : (barrierFn A₁ A₂ y - barrierFn A₁ A₂ x) / (y - x) ≤
            deriv (barrierFn A₁ A₂) y := by
          rw [hdy.deriv]
          have htend : Tendsto (fun t => (barrierFn A₁ A₂ (y + t) - barrierFn A₁ A₂ y) / t)
              (𝓝[<] 0) (𝓝 ((log2 y + 1 / Real.log 2 - A₁ + 2 * A₂ * y) +
                (3 * y ^ 2 * Real.sin (1 / y ^ 2) - 2 * Real.cos (1 / y ^ 2)))) := by
            simpa [smul_eq_mul, inv_mul_eq_div] using hdy.tendsto_slope_zero_left
          refine ge_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr (sub_pos.mpr hlt))] with t ht
          have hsec := hconv.secant_mono (a := y) (x := x) (y := y + t)
            hy hx ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hy.2]⟩
            (ne_of_lt hlt) (ne_of_lt (by linarith [ht.2])) (by linarith [ht.1])
          have heq1 : (barrierFn A₁ A₂ x - barrierFn A₁ A₂ y) / (x - y) =
              (barrierFn A₁ A₂ y - barrierFn A₁ A₂ x) / (y - x) := by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]
          have heq2 : (barrierFn A₁ A₂ (y + t) - barrierFn A₁ A₂ y) / (y + t - y) =
              (barrierFn A₁ A₂ (y + t) - barrierFn A₁ A₂ y) / t := by
            rw [add_sub_cancel_left]
          simpa [slope_def_field, heq1, heq2] using hsec
        linarith
    have hhd : HasDerivAt (deriv (barrierFn A₁ A₂)) (deriv (deriv (barrierFn A₁ A₂)) (barrierPoint k))
        (barrierPoint k) := by
      have hev' : deriv (barrierFn A₁ A₂) =ᶠ[𝓝 (barrierPoint k)]
          fun x => (log2 x + 1 / Real.log 2 - A₁ + 2 * A₂ * x) +
            (3 * x ^ 2 * Real.sin (1 / x ^ 2) - 2 * Real.cos (1 / x ^ 2)) := by
        filter_upwards [eventually_gt_nhds hdk_pos] with x hx
        exact hderiv_eq x hx
      rw [hderiv2_eq (barrierPoint k) hdk_pos]
      exact (hasDerivAt_barrierFn_deriv A₁ A₂ hdk_pos).congr_of_eventuallyEq hev'
    have hge0 : 0 ≤ deriv (deriv (barrierFn A₁ A₂)) (barrierPoint k) := by
      have htend' : Tendsto (fun t => (deriv (barrierFn A₁ A₂) (barrierPoint k + t) -
          deriv (barrierFn A₁ A₂) (barrierPoint k)) / t) (𝓝[>] 0)
          (𝓝 (deriv (deriv (barrierFn A₁ A₂)) (barrierPoint k))) := by
        simpa [smul_eq_mul, inv_mul_eq_div] using hhd.tendsto_slope_zero_right
      refine ge_of_tendsto htend' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hdk_lt_δ)] with t ht
      exact div_nonneg (sub_nonneg.mpr (hmono ⟨hdk_pos, hdk_lt_δ⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.1]))) ht.1.le
    linarith

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
