import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.DiscreteGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 4: Entropic Chang Lemma on Proper GAPs and Sharpness of Dissociation

Formalizes Theorem 4 (`thm:chang`) of `discrete-epi-subgroups-orders`:
- Part (a) (`entropic_chang_proper_gap`): For a proper affine GAP `A ⊂ ℤ` with a side of
  length `L ≥ 2` along a nonzero step `v`, and a finitely supported coupling `(U, Z)` on `A × ℤ`
  with `D(Law(U, Z) ‖ u_A ⊗ Law(Z)) ≤ D₀`, every `(1/Δ)`-dissociated subset of the projected
  large spectrum `Γ_a` has cardinality at most `K₀ = ⌊2 (D₀ + ln 8) / a²⌋` whenever
  `L ≥ (1/4) 2^{(K₀+1)/2} Δ`. Consequently, for `J ≥ 2`, `R = max 1 ((K₀ J)^{K₀})`, `Δ = J R`,
  whenever `L ≥ (1/4) 2^{(K₀+1)/2} J R`, there exists `r₀ = u v` (`1 ≤ u ≤ R`) with
  `‖exp(2π i r₀ ξ) - 1‖ < 4π / J` for all `ξ` with `‖q̂(ξ)‖ ≥ a`.
- Part (b) (`entropic_chang_sharpness`): For every `B ≥ 1` and `a ∈ (0, 1/4]`, with
  `m = ⌊exp((B - ln 2)/a)⌋ ≥ 3` and `L = m ⌈2/a⌉`, constructs an explicit coupling `(U, Z)`
  with `U ~ Unif {0, ..., L-1}`, `Z = Z(U)`, `D(Law(U, Z) ‖ u_L ⊗ Law(Z)) = H(Z) ≤ B`, and
  `‖q̂(j / m)‖ ≥ a / 2` for all `0 ≤ j < m`.
-/

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open scoped BigOperators Real
open GroupPMF

section TorusAndFourier

private lemma map_pmf_eq {α β : Type*} [DecidableEq β] (f : α → β) (P : GroupPMF α) (y : β) :
    (P.map f).pmf y = ∑' x : α, if f x = y then P.pmf x else 0 := by
  classical
  unfold GroupPMF.map
  dsimp only
  refine tsum_congr fun x => by split_ifs <;> rfl

/-- Torus distance `‖x‖_𝕋 = |x - round x| = inf_{m ∈ ℤ} |x - m|`. -/
noncomputable def torusNorm (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma torusNorm_nonneg (x : ℝ) : 0 ≤ torusNorm x := abs_nonneg _

lemma torusNorm_le_abs_sub_int (x : ℝ) (m : ℤ) : torusNorm x ≤ |x - (m : ℝ)| := by
  unfold torusNorm
  by_cases hm : m = round x
  · rw [hm]
  · have h1 : (1 : ℝ) ≤ |(m : ℝ) - (round x : ℝ)| := by
      have hne : m - round x ≠ 0 := sub_ne_zero.mpr hm
      have hge : (1 : ℤ) ≤ |m - round x| := Int.one_le_abs hne
      have hcast : (1 : ℝ) ≤ (|m - round x| : ℤ) := by exact_mod_cast hge
      simpa [Int.cast_abs, Int.cast_sub] using hcast
    have htri : |(m : ℝ) - (round x : ℝ)| ≤ |x - (m : ℝ)| + |x - (round x : ℝ)| := by
      have heq : (m : ℝ) - (round x : ℝ) = -(x - (m : ℝ)) + (x - (round x : ℝ)) := by ring
      rw [heq]
      calc |-(x - (m : ℝ)) + (x - (round x : ℝ))|
          ≤ |-(x - (m : ℝ))| + |x - (round x : ℝ)| := abs_add_le _ _
        _ = |x - (m : ℝ)| + |x - (round x : ℝ)| := by rw [abs_neg]
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    linarith

lemma torusNorm_le_half (x : ℝ) : torusNorm x ≤ 1 / 2 := by
  unfold torusNorm
  exact abs_sub_round x

lemma torusNorm_add_int (x : ℝ) (m : ℤ) : torusNorm (x + (m : ℝ)) = torusNorm x := by
  apply le_antisymm
  · calc torusNorm (x + m) ≤ |(x + m) - ((round x + m : ℤ) : ℝ)| :=
          torusNorm_le_abs_sub_int _ (round x + m)
      _ = |x - (round x : ℝ)| := by push_cast; ring_nf
  · calc torusNorm x ≤ |x - ((round (x + m) - m : ℤ) : ℝ)| :=
          torusNorm_le_abs_sub_int _ (round (x + m) - m)
      _ = |(x + m) - (round (x + m) : ℝ)| := by push_cast; ring_nf

lemma torusNorm_sub_int (x : ℝ) (m : ℤ) : torusNorm (x - (m : ℝ)) = torusNorm x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, torusNorm_add_int]

lemma torusNorm_neg (x : ℝ) : torusNorm (-x) = torusNorm x := by
  apply le_antisymm
  · calc torusNorm (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := torusNorm_le_abs_sub_int _ (-round x)
      _ = |x - (round x : ℝ)| := by push_cast; rw [← abs_neg]; ring_nf
  · calc torusNorm x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := torusNorm_le_abs_sub_int _ (-round (-x))
      _ = |-x - (round (-x) : ℝ)| := by push_cast; rw [← abs_neg]; ring_nf

lemma torusNorm_add_le (x y : ℝ) : torusNorm (x + y) ≤ torusNorm x + torusNorm y := by
  calc torusNorm (x + y)
      ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| := torusNorm_le_abs_sub_int _ (round x + round y)
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _

lemma torusNorm_nat_mul_le (n : ℕ) (x : ℝ) : torusNorm ((n : ℝ) * x) ≤ (n : ℝ) * torusNorm x := by
  induction n with
  | zero => simp [torusNorm]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul]
    calc torusNorm ((n : ℝ) * x + x) ≤ torusNorm ((n : ℝ) * x) + torusNorm x := torusNorm_add_le _ _
      _ ≤ (n : ℝ) * torusNorm x + torusNorm x := by linarith
      _ = ((n : ℝ) + 1) * torusNorm x := by ring

lemma torusNorm_zero : torusNorm 0 = 0 := by simp [torusNorm]

/-- Jordan's inequality on `𝕋`: `2 ‖x‖_𝕋 ≤ |sin(π x)|`. -/
lemma two_mul_torusNorm_le_abs_sin (x : ℝ) :
    2 * torusNorm x ≤ |Real.sin (Real.pi * x)| := by
  let t : ℝ := x - (round x : ℝ)
  have ht : |t| ≤ 1 / 2 := abs_sub_round x
  have hsin_eq : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |t|) := by
    have hx : Real.pi * x = Real.pi * t + ((round x : ℤ) : ℝ) * Real.pi := by dsimp only [t]; ring
    rw [hx, Real.sin_add_int_mul_pi]
    simp only [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
        rw [abs_of_nonneg ht0] at ht; nlinarith [Real.pi_pos])
    · rw [abs_of_nonpos ht0, mul_neg, Real.sin_neg]
      rw [abs_of_nonpos ht0] at ht
      have hnn : 0 ≤ Real.sin (Real.pi * (-t)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have h2 : Real.sin (Real.pi * t) = -Real.sin (Real.pi * (-t)) := by
        rw [show Real.pi * t = -(Real.pi * (-t)) by ring, Real.sin_neg]
      rw [h2, abs_neg, abs_of_nonneg hnn]
      ring
  rw [hsin_eq]
  change 2 * |t| ≤ Real.sin (Real.pi * |t|)
  have hu0 : 0 ≤ Real.pi * |t| := by positivity
  have hu1 : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hJ := Real.mul_le_sin hu0 hu1
  have hEq : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_ne_zero]
  linarith

/-- Chord bound on the unit circle: `‖exp(2π i x) - 1‖ ≤ 2π ‖x‖_𝕋`. -/
lemma norm_cexp_two_pi_I_sub_one_le (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ ≤ 2 * Real.pi * torusNorm x := by
  let t : ℝ := x - (round x : ℝ)
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
    have h1 : 2 * Real.pi * Complex.I * (x : ℂ) =
        2 * Real.pi * Complex.I * (t : ℂ) + (round x : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [t]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]
  have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * t)| := by
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
        Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
          (Complex.exp (Real.pi * Complex.I * (t : ℂ)) - Complex.exp (-(Real.pi * Complex.I * (t : ℂ)))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      congr 2; ring
    rw [h1, norm_mul]
    have hunit : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
      rw [show Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsin : Complex.exp (Real.pi * Complex.I * (t : ℂ)) -
        Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) =
        2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
      have harg : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      have hneg : Complex.exp (-(((Real.pi * t : ℝ) : ℂ) * Complex.I)) =
          Complex.cos (Real.pi * t) - Complex.sin (Real.pi * t) * Complex.I := by
        rw [show -(((Real.pi * t : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        rw [Complex.exp_mul_I]
        simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]
      rw [hneg, Complex.exp_mul_I]
      push_cast
      ring
    rw [hunit, one_mul, hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hsin_le : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin_le
  change 2 * |Real.sin (Real.pi * t)| ≤ 2 * Real.pi * |t|
  linarith

/-- Characteristic function `q̂(ξ) = ∑' x, q(x) e^{2π i ξ x}` of a `GroupPMF ℤ`. -/
noncomputable def charFn (q : GroupPMF ℤ) (ξ : ℝ) : ℂ :=
  ∑' x : ℤ, (q.pmf x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))

lemma charFn_eq_finset_sum (q : GroupPMF ℤ) {s : Finset ℤ} (hs : ∀ x, x ∉ s → q.pmf x = 0) (ξ : ℝ) :
    charFn q ξ = ∑ x ∈ s, (q.pmf x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) := by
  unfold charFn
  exact tsum_eq_sum fun x hx => by rw [hs x hx]; simp

/-- `(1 / Δ)`-dissociation on `𝕋`: `‖∑_j ε_j θ_j‖_𝕋 ≥ 1 / Δ` for every nonzero `ε ∈ {-1, 0, 1}^k`. -/
def IsDissociated {k : ℕ} (Δ : ℝ) (θ : Fin k → ℝ) : Prop :=
  ∀ ε : Fin k → ℤ, (∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) → (∃ j, ε j ≠ 0) →
    1 / Δ ≤ torusNorm (∑ j : Fin k, (ε j : ℝ) * θ j)

end TorusAndFourier

section KeyInequalities

/-- **Secant bound**: `exp(t cos φ) ≤ cosh t * (1 + tanh t * cos φ)` for all `t, φ : ℝ`. -/
lemma exp_mul_cos_le_cosh (t φ : ℝ) :
    Real.exp (t * Real.cos φ) ≤ Real.cosh t * (1 + Real.tanh t * Real.cos φ) := by
  let x := Real.cos φ
  have hx1 : -1 ≤ x := Real.neg_one_le_cos φ
  have hx2 : x ≤ 1 := Real.cos_le_one φ
  let a : ℝ := (1 + x) / 2
  let b : ℝ := (1 - x) / 2
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hb : 0 ≤ b := by dsimp only [b]; linarith
  have hab : a + b = 1 := by dsimp only [a, b]; ring
  have hconv := (convexOn_exp).2 (Set.mem_univ t) (Set.mem_univ (-t)) ha hb hab
  have h1 : a • t + b • (-t) = t * x := by simp only [smul_eq_mul, a, b]; ring
  rw [h1] at hconv
  have h2 : a • Real.exp t + b • Real.exp (-t) = Real.cosh t * (1 + Real.tanh t * x) := by
    simp only [smul_eq_mul, a, b, Real.tanh_eq_sinh_div_cosh]
    have hcp : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    rw [Real.cosh_eq, Real.sinh_eq]
    have hpos : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
    field_simp [hpos]
    ring
  linarith

/-- `cosh t ≤ exp (t² / 2)` for all `t : ℝ`. -/
lemma cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  suffices hnonneg : ∀ u : ℝ, 0 ≤ u → Real.cosh u ≤ Real.exp (u ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact hnonneg t ht
    · have h := hnonneg (-t) (by linarith)
      simpa [Real.cosh_neg] using h
  intro u hu
  -- First show `sinh v ≤ v * cosh v` for `v ≥ 0` via derivative `(v cosh v - sinh v)' = v sinh v ≥ 0`
  have hsinh_le : ∀ v : ℝ, 0 ≤ v → Real.sinh v ≤ v * Real.cosh v := by
    intro v hv
    have hd : ∀ x : ℝ, HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (x * Real.sinh x) x := fun x => by
      have h1 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)
      have h2 := h1.sub (Real.hasDerivAt_sinh x)
      convert h2 using 1; ring
    have hmono : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hd x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          have hsh : 0 ≤ Real.sinh x := by
            rw [Real.sinh_eq]
            have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx0
            linarith
          exact mul_nonneg hx0 hsh)
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hv hv
    simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith
  -- Next show `log (cosh u) ≤ u² / 2` via derivative `(u² / 2 - log (cosh u))' = u - sinh u / cosh u ≥ 0`
  have hlog_le : Real.log (Real.cosh u) ≤ u ^ 2 / 2 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun y => y ^ 2 / 2 - Real.log (Real.cosh y))
        (x - Real.sinh x / Real.cosh x) x := fun x => by
      have h1 : HasDerivAt (fun y => y ^ 2 / 2) x x := by
        have := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2
        have heq : (fun y : ℝ => y ^ 2 / 2) = (fun y : ℝ => y * y / 2) := by
          funext y; ring
        rw [heq]
        convert this using 1; ring
      have h2 : HasDerivAt (fun y => Real.log (Real.cosh y)) (Real.sinh x / Real.cosh x) x :=
        (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
      exact h1.sub h2
    have hmono : MonotoneOn (fun y => y ^ 2 / 2 - Real.log (Real.cosh y)) (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hd x).deriv]
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          have hdiv : Real.sinh x / Real.cosh x ≤ x := by
            rw [div_le_iff₀ (Real.cosh_pos x)]
            exact hsinh_le x hx0
          linarith)
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.cosh_zero, Real.log_one, sub_self] at h0
    linarith
  calc Real.cosh u = Real.exp (Real.log (Real.cosh u)) := (Real.exp_log (Real.cosh_pos u)).symm
    _ ≤ Real.exp (u ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le

/-- **Fejér kernel Fourier bound**: For `L ≥ 1` and `φ : ℝ`,
    `0 ≤ (1 / (4 L²)) * ‖∑_{m < 2L} e^{2π i m φ}‖²`, and if `torusNorm φ > 0`,
    `(1 / (4 L²)) * ‖∑_{m < 2L} e^{2π i m φ}‖² ≤ 1 / (16 L² (torusNorm φ)²)`. -/
lemma fejer_fourier_bound {L : ℕ} (hL : 1 ≤ L) (φ : ℝ) :
    let W := (1 / (4 * (L : ℝ) ^ 2)) *
      ‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (m : ℂ))‖ ^ 2
    0 ≤ W ∧ (0 < torusNorm φ → W ≤ 1 / (16 * (L : ℝ) ^ 2 * torusNorm φ ^ 2)) := by
  intro W
  refine ⟨by positivity, ?_⟩
  intro hpos
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ))
  have hz_ne : z ≠ 1 := by
    intro heq
    have hnorm := norm_cexp_two_pi_I_sub_one_le φ
    have hsin : 2 * torusNorm φ ≤ |Real.sin (Real.pi * φ)| := two_mul_torusNorm_le_abs_sin φ
    -- Actually directly from `z = 1`: `2π i φ ∈ 2π i ℤ`, so `φ ∈ ℤ`, so `torusNorm φ = 0`
    rw [Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨m, hm⟩
    have hre : (φ : ℂ) = (m : ℂ) := by
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      apply mul_left_cancel₀ h2pi
      have hcomm : 2 * Real.pi * Complex.I * (φ : ℂ) = 2 * Real.pi * Complex.I * (m : ℂ) := by
        linear_combination hm
      exact hcomm
    have hφ : φ = (m : ℝ) := Complex.ofReal_injective (by simpa using hre)
    have h0 : torusNorm φ = 0 := by
      rw [hφ]; simpa [torusNorm_zero] using torusNorm_add_int 0 m
    linarith
  -- Geometric series: `∑_{m < 2L} z^m = (z^(2L) - 1) / (z - 1)`
  have hgeom : (∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (m : ℂ))) =
      (z ^ (2 * L) - 1) / (z - 1) := by
    have hpow : ∀ m : ℕ, Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (m : ℂ)) = z ^ m := by
      intro m; dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]
    exact geom_sum_eq hz_ne (2 * L)
  dsimp only [W]
  rw [hgeom, norm_div]
  have hnum : ‖z ^ (2 * L) - 1‖ ≤ 2 := by
    calc ‖z ^ (2 * L) - 1‖ ≤ ‖z ^ (2 * L)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ (2 * L) + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by
        have hz1 : ‖z‖ = 1 := by
          dsimp only [z]
          rw [show 2 * Real.pi * Complex.I * (φ : ℂ) = ((2 * Real.pi * φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hz1, one_pow]; norm_num
  -- Lower bound `‖z - 1‖ = 2 |sin(π φ)| ≥ 4 torusNorm φ`
  have hden : 4 * torusNorm φ ≤ ‖z - 1‖ := by
    have hnorm : ‖z - 1‖ = 2 * |Real.sin (Real.pi * φ)| := by
      dsimp only [z]
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ)) - 1 =
          Complex.exp (Real.pi * Complex.I * (φ : ℂ)) *
            (Complex.exp (Real.pi * Complex.I * (φ : ℂ)) - Complex.exp (-(Real.pi * Complex.I * (φ : ℂ)))) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        congr 2; ring
      rw [h1, norm_mul]
      have hunit : ‖Complex.exp (Real.pi * Complex.I * (φ : ℂ))‖ = 1 := by
        rw [show Real.pi * Complex.I * (φ : ℂ) = ((Real.pi * φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hsin : Complex.exp (Real.pi * Complex.I * (φ : ℂ)) -
          Complex.exp (-(Real.pi * Complex.I * (φ : ℂ))) =
          2 * Complex.I * (Real.sin (Real.pi * φ) : ℂ) := by
        rw [show Real.pi * Complex.I * (φ : ℂ) = ((Real.pi * φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        have hneg : Complex.exp (-(((Real.pi * φ : ℝ) : ℂ) * Complex.I)) =
            Complex.cos (Real.pi * φ) - Complex.sin (Real.pi * φ) * Complex.I := by
          rw [show -(((Real.pi * φ : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          rw [Complex.exp_mul_I]
          simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]
        rw [hneg, Complex.exp_mul_I]
        push_cast
        ring
      rw [hunit, one_mul, hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    linarith [two_mul_torusNorm_le_abs_sin φ]
  have hdiv : ‖z ^ (2 * L) - 1‖ / ‖z - 1‖ ≤ 2 / (4 * torusNorm φ) := by
    calc ‖z ^ (2 * L) - 1‖ / ‖z - 1‖
        ≤ 2 / ‖z - 1‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ ≤ 2 / (4 * torusNorm φ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have hsq : (‖z ^ (2 * L) - 1‖ / ‖z - 1‖) ^ 2 ≤ (2 / (4 * torusNorm φ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv 2
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
  calc (1 / (4 * (L : ℝ) ^ 2)) * (‖z ^ (2 * L) - 1‖ / ‖z - 1‖) ^ 2
      ≤ (1 / (4 * (L : ℝ) ^ 2)) * (2 / (4 * torusNorm φ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (16 * (L : ℝ) ^ 2 * torusNorm φ ^ 2) := by
        field_simp [hLpos.ne', hpos.ne']; ring

/-- **Gibbs variational inequality** on a finite support `S`:
    if `P` is a PMF on `S`, `ν` is a PMF on `S` with `P(x) > 0 → ν(x) > 0`, and
    `D(P ‖ ν) := ∑_{x ∈ S} P(x) log (P(x) / ν(x)) ≤ D₀`, then for any `g : α → ℝ` and `t : ℝ`,
    `t * (∑_{x ∈ S} P(x) g(x)) ≤ D₀ + log (∑_{x ∈ S} ν(x) exp(t g(x)))`. -/
lemma gibbs_variational_finset {α : Type*} [DecidableEq α] (S : Finset α)
    (P ν : α → ℝ) (hP0 : ∀ x ∈ S, 0 ≤ P x) (hP1 : ∑ x ∈ S, P x = 1)
    (hν0 : ∀ x ∈ S, 0 ≤ ν x) (_hν1 : ∑ x ∈ S, ν x = 1)
    (habs : ∀ x ∈ S, 0 < P x → 0 < ν x)
    (D₀ : ℝ) (hD : ∑ x ∈ S, (if P x ≤ 0 then 0 else P x * Real.log (P x / ν x)) ≤ D₀)
    (g : α → ℝ) (t : ℝ) :
    t * (∑ x ∈ S, P x * g x) ≤ D₀ + Real.log (∑ x ∈ S, ν x * Real.exp (t * g x)) := by
  let Z : ℝ := ∑ x ∈ S, ν x * Real.exp (t * g x)
  have hZpos : 0 < Z := by
    have hne : ∃ x ∈ S, 0 < P x := by
      by_contra h
      push Not at h
      have h0 : ∑ x ∈ S, P x = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (h x hx) (hP0 x hx)
      linarith
    rcases hne with ⟨x₀, hx₀, hPx₀⟩
    have hνx₀ : 0 < ν x₀ := habs x₀ hx₀ hPx₀
    have hle : ν x₀ * Real.exp (t * g x₀) ≤ Z :=
      Finset.single_le_sum (fun x hx => mul_nonneg (hν0 x hx) (Real.exp_pos _).le) hx₀
    exact lt_of_lt_of_le (mul_pos hνx₀ (Real.exp_pos _)) hle
  -- `∑_{x ∈ S} P(x) * log(ν(x) exp(t g(x)) / (Z P(x))) ≤ ∑_{x ∈ S} (ν(x) exp(t g(x)) / Z - P(x)) = 0`
  have hpt : ∀ x ∈ S,
      (if P x ≤ 0 then 0 else P x * (t * g x - Real.log Z - Real.log (P x / ν x))) ≤
        ν x * Real.exp (t * g x) / Z - P x := by
    intro x hx
    split_ifs with hPx
    · have hPx0 : P x = 0 := le_antisymm hPx (hP0 x hx)
      rw [hPx0, sub_zero]
      exact div_nonneg (mul_nonneg (hν0 x hx) (Real.exp_pos _).le) hZpos.le
    · have hPxp : 0 < P x := lt_of_not_ge hPx
      have hνxp : 0 < ν x := habs x hx hPxp
      have hratio : 0 < ν x * Real.exp (t * g x) / (Z * P x) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hνxp.ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_mul hZpos.ne' hPxp.ne'] at hlog
      have hlog_eq : Real.log (ν x) + t * g x - (Real.log Z + Real.log (P x)) =
          t * g x - Real.log Z - Real.log (P x / ν x) := by
        rw [Real.log_div hPxp.ne' hνxp.ne']; ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hPxp.le
      have hR : P x * (ν x * Real.exp (t * g x) / (Z * P x) - 1) =
          ν x * Real.exp (t * g x) / Z - P x := by
        field_simp [hZpos.ne', hPxp.ne']
      linarith
  have hsum := Finset.sum_le_sum hpt
  have hR0 : ∑ x ∈ S, (ν x * Real.exp (t * g x) / Z - P x) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self hZpos.ne', hP1, sub_self]
  rw [hR0] at hsum
  have hL : ∑ x ∈ S, (if P x ≤ 0 then 0 else P x * (t * g x - Real.log Z - Real.log (P x / ν x))) =
      t * (∑ x ∈ S, P x * g x) - Real.log Z -
        ∑ x ∈ S, (if P x ≤ 0 then 0 else P x * Real.log (P x / ν x)) := by
    have h1 : ∑ x ∈ S, (if P x ≤ 0 then 0 else P x * (t * g x - Real.log Z - Real.log (P x / ν x))) =
        ∑ x ∈ S, (t * (P x * g x) - P x * Real.log Z -
          (if P x ≤ 0 then 0 else P x * Real.log (P x / ν x))) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      split_ifs with hPx
      · have hPx0 : P x = 0 := le_antisymm hPx (hP0 x hx)
        simp [hPx0]
      · ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hP1, one_mul]
  linarith

end KeyInequalities

section ProperGAPAndChang

/-- A proper decomposition of a finite set `A ⊂ ℤ` along a side of length `L` and step `v`:
    `A = {u' + s * v : u' ∈ A', 0 ≤ s < L}` with the map `(u', s) ↦ u' + s * v` injective.
    Every proper affine GAP of rank `d` with longest side length `L` along step `v` admits
    such a decomposition. -/
structure ProperSideDecomp (A : Finset ℤ) (L : ℕ) (v : ℤ) where
  base : Finset ℤ
  base_nonempty : base.Nonempty
  mem_iff : ∀ u : ℤ, u ∈ A ↔ ∃ u' ∈ base, ∃ s : Fin L, u = u' + (s : ℤ) * v
  inj : ∀ u₁ ∈ base, ∀ s₁ : Fin L, ∀ u₂ ∈ base, ∀ s₂ : Fin L,
    u₁ + (s₁ : ℤ) * v = u₂ + (s₂ : ℤ) * v → u₁ = u₂ ∧ s₁ = s₂

lemma ProperSideDecomp.card_eq {A : Finset ℤ} {L : ℕ} {v : ℤ} (hA : ProperSideDecomp A L v) :
    A.card = hA.base.card * L := by
  let f : ℤ × Fin L → ℤ := fun p => p.1 + (p.2 : ℤ) * v
  have himg : (hA.base ×ˢ (Finset.univ : Finset (Fin L))).image f = A := by
    ext u
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists,
      hA.mem_iff]
    constructor
    · rintro ⟨u', s, hu', rfl⟩; exact ⟨u', hu', s, rfl⟩
    · rintro ⟨u', hu', s, rfl⟩; exact ⟨u', s, hu', rfl⟩
  have hinj : Set.InjOn f ((hA.base ×ˢ (Finset.univ : Finset (Fin L)) : Finset (ℤ × Fin L)) : Set (ℤ × Fin L)) := by
    rintro ⟨u₁, s₁⟩ h₁ ⟨u₂, s₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h₁ h₂
    have ⟨hu, hs⟩ := hA.inj u₁ h₁ s₁ u₂ h₂ s₂ heq
    exact Prod.ext hu hs
  conv_lhs => rw [← himg]
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Helper: expanding `∏_{j < k} (1 + tanh t * cos(2π s θ_j + α_j))` as a trig polynomial
    over `ε ∈ {-1, 0, 1}^k` and bounding its uniform average over `s ∈ {0, ..., L-1}` via
    Fejér kernel majorization. -/
private lemma avg_exp_cos_sum_le {k L : ℕ} (hL : 1 ≤ L) {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 < t)
    (θ α : Fin k → ℝ) (hdiss : IsDissociated Δ θ)
    (hL_ge : (1 / 4 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) * Δ ≤ (L : ℝ)) :
    (1 / (L : ℝ)) * ∑ s ∈ Finset.range L,
      Real.exp (t * ∑ j : Fin k, Real.cos (2 * Real.pi * (s : ℝ) * θ j + α j)) ≤
      8 * Real.exp ((k : ℝ) * t ^ 2 / 2) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
  -- Step 1: Secant bound `exp(t ∑ cos) ≤ (cosh t)^k ∏ (1 + tanh t cos)`
  have hsec : ∀ s : ℕ,
      Real.exp (t * ∑ j : Fin k, Real.cos (2 * Real.pi * (s : ℝ) * θ j + α j)) ≤
        (Real.cosh t) ^ k * ∏ j : Fin k, (1 + Real.tanh t * Real.cos (2 * Real.pi * (s : ℝ) * θ j + α j)) := by
    intro s
    rw [Finset.mul_sum, Real.exp_sum]
    have hconst : (Real.cosh t) ^ k = ∏ _j : Fin k, Real.cosh t := by simp
    rw [hconst, ← Finset.prod_mul_distrib]
    have hprod_le : ∀ (S : Finset (Fin k)) (f g : Fin k → ℝ),
        (∀ j ∈ S, 0 ≤ f j) → (∀ j ∈ S, f j ≤ g j) → ∏ j ∈ S, f j ≤ ∏ j ∈ S, g j := by
      intro S f g hf hfg
      induction S using Finset.induction with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
          (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
          (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (le_trans (hf a (Finset.mem_insert_self a S)) (hfg a (Finset.mem_insert_self a S)))
    exact hprod_le Finset.univ _ _ (fun _ _ => (Real.exp_pos _).le)
      (fun j _ => exp_mul_cos_le_cosh t _)
  -- Step 2: Majorize uniform average on `0..L-1` by `4 * Fejér average` on `s ∈ (-2L, 2L)`
  -- Specifically, `w(s) = (1 / (4 L²)) * #{(a, b) ∈ [0, 2L)² : a - b = s}` satisfies `4 w(s) ≥ 1 / L` for `0 ≤ s < L`
  -- Wait: for any nonnegative `F : ℤ → ℝ`,
  -- `(1/L) ∑_{s=0}^{L-1} F(s) ≤ 4 * (1/(4 L²)) ∑_{a=0}^{2L-1} ∑_{b=0}^{2L-1} F(a - b)`!
  -- Check: for `0 ≤ s < L`, the number of `(a, b) ∈ [0, 2L)²` with `a - b = s` is `2L - s ≥ L`,
  -- so `4 * (2L - s) / (4 L²) = (2L - s) / L² ≥ L / L² = 1 / L`!
  let G : ℤ → ℝ := fun s =>
    ∏ j : Fin k, (1 + Real.tanh t * Real.cos (2 * Real.pi * (s : ℝ) * θ j + α j))
  have hG_nonneg : ∀ s : ℤ, 0 ≤ G s := by
    intro s
    refine Finset.prod_nonneg fun j _ => ?_
    have ht1 : Real.tanh t < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos t), Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-t)]
    have ht0 : 0 ≤ Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsh : 0 ≤ Real.sinh t := by
        rw [Real.sinh_eq]
        have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2 : 1 ≤ Real.exp t := Real.one_le_exp ht.le
        linarith
      exact div_nonneg hsh (Real.cosh_pos t).le
    have hcos : -1 ≤ Real.cos (2 * Real.pi * (s : ℝ) * θ j + α j) := Real.neg_one_le_cos _
    nlinarith
  have hfejer_maj : (1 / (L : ℝ)) * ∑ s ∈ Finset.range L, G (s : ℤ) ≤
      (1 / (L : ℝ) ^ 2) * ∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L), G ((a : ℤ) - (b : ℤ)) := by
    -- Rewrite LHS as `∑_{s < L} (L / L²) * G s` and lower-bound RHS by restricting to `a - b ∈ [0, L)`
    have hstep1 : ∑ s ∈ Finset.range L, (L : ℝ) * G (s : ℤ) ≤
        ∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L), G ((a : ℤ) - (b : ℤ)) := by
      -- For each `s < L` and `b < L`, `(b + s, b)` lies in `[0, 2L) × [0, 2L)` and has difference `s`!
      let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.2 + p.1, p.2)
      have hsub : (Finset.range L ×ˢ Finset.range L).image φ ⊆ Finset.range (2 * L) ×ˢ Finset.range (2 * L) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨⟨s, b⟩, hsb, rfl⟩
        simp only [φ, Finset.mem_product, Finset.mem_range] at hsb ⊢
        omega
      have hinj : Set.InjOn φ ((Finset.range L ×ˢ Finset.range L : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        rintro ⟨s₁, b₁⟩ _ ⟨s₂, b₂⟩ _ heq
        simp only [φ, Prod.mk.injEq] at heq
        exact Prod.ext (by omega) heq.2
      calc ∑ s ∈ Finset.range L, (L : ℝ) * G (s : ℤ)
          = ∑ s ∈ Finset.range L, ∑ _b ∈ Finset.range L, G (s : ℤ) := by
            refine Finset.sum_congr rfl fun s _ => by simp
        _ = ∑ p ∈ Finset.range L ×ˢ Finset.range L, G ((φ p).1 - (φ p).2 : ℤ) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
            simp only [φ, Nat.cast_add, add_sub_cancel_left]
        _ = ∑ q ∈ (Finset.range L ×ˢ Finset.range L).image φ, G ((q.1 : ℤ) - (q.2 : ℤ)) := by
            rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
        _ ≤ ∑ q ∈ Finset.range (2 * L) ×ˢ Finset.range (2 * L), G ((q.1 : ℤ) - (q.2 : ℤ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hG_nonneg _)
        _ = ∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L), G ((a : ℤ) - (b : ℤ)) :=
            Finset.sum_product _ _ _
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2)
    rw [← Finset.mul_sum] at hstep1
    have hL_eq : (1 / (L : ℝ) ^ 2) * ((L : ℝ) * ∑ s ∈ Finset.range L, G (s : ℤ)) =
        (1 / (L : ℝ)) * ∑ s ∈ Finset.range L, G (s : ℤ) := by
      field_simp [hLpos.ne']
    linarith [mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2)]
  -- Step 3: Expand `G(s)` as a complex trig sum over `ε : Fin k → Fin 3` (`-1, 0, 1`)
  let signVal : Fin 3 → ℤ := ![(-1 : ℤ), 0, 1]
  let coeff : Fin k → Fin 3 → ℂ := fun j c =>
    match c with
    | ⟨0, _⟩ => ((Real.tanh t / 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (α j : ℂ)))
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => ((Real.tanh t / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α j : ℂ))
  have hG_expand : ∀ s : ℤ, (G s : ℂ) =
      ∑ ε : Fin k → Fin 3,
        (∏ j : Fin k, coeff j (ε j)) *
          Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (s : ℂ)) := by
    intro s
    unfold G
    rw [Complex.ofReal_prod]
    have hfac : ∀ j : Fin k,
        ((1 + Real.tanh t * Real.cos (2 * Real.pi * (s : ℝ) * θ j + α j) : ℝ) : ℂ) =
          ∑ c : Fin 3, coeff j c *
            Complex.exp (2 * Real.pi * Complex.I * (((signVal c : ℝ) * θ j : ℝ) : ℂ) * (s : ℂ)) := by
      intro j
      rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
      rw [Fin.sum_univ_three]
      simp only [coeff, signVal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Int.cast_neg, Int.cast_one, Int.cast_zero,
        zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_mul]
      have harg1 : (((2 * Real.pi * (s : ℝ) * θ j + α j : ℝ) : ℂ) * Complex.I) =
          Complex.I * (α j : ℂ) + 2 * Real.pi * Complex.I * (θ j : ℂ) * (s : ℂ) := by
        push_cast; ring
      have harg2 : (-((2 * Real.pi * (s : ℝ) * θ j + α j : ℝ) : ℂ)) * Complex.I =
          -(Complex.I * (α j : ℂ)) + 2 * Real.pi * Complex.I * (-(θ j : ℂ)) * (s : ℂ) := by
        push_cast; ring
      have harg3 : (((-1 : ℝ) * θ j : ℝ) : ℂ) = -(θ j : ℂ) := by push_cast; ring
      rw [harg3, harg1, harg2, Complex.exp_add, Complex.exp_add]
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    simp_rw [hfac]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    push_cast
    rfl
  -- Step 4: Evaluate the double sum `∑_{a, b < 2L} G(a - b)` using `hG_expand`
  -- For each `ε`, `∑_{a, b < 2L} e^{2π i φ (a - b)} = ‖∑_{m < 2L} e^{2π i φ m}‖²`!
  have hdouble_eq : (∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L), (G ((a : ℤ) - (b : ℤ)) : ℂ)) =
      ∑ ε : Fin k → Fin 3, (∏ j : Fin k, coeff j (ε j)) *
        ((‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I *
          ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (m : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hG_expand]
    simp_rw [Finset.sum_comm (s := Finset.range (2 * L)) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun ε _ => ?_
    let φ : ℝ := ∑ j : Fin k, (signVal (ε j) : ℝ) * θ j
    have hsplit : ∀ a b : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (a : ℂ)) *
            starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (b : ℂ))) := by
      intro a b
      rw [← Complex.exp_conj]
      have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (φ : ℂ) * (b : ℂ)) =
          -(2 * Real.pi * Complex.I * (φ : ℂ) * (b : ℂ)) := by
        simp only [map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hconj, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [← Finset.mul_sum]
    congr 1
    calc ∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L),
            Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ))
        = ∑ a ∈ Finset.range (2 * L),
            Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (a : ℂ)) *
              ∑ b ∈ Finset.range (2 * L),
                starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (b : ℂ))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => hsplit a b
      _ = (∑ a ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (a : ℂ))) *
            starRingEnd ℂ (∑ b ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (b : ℂ))) := by
          rw [← Finset.sum_mul, ← map_sum]
      _ = ((‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I * (φ : ℂ) * (m : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- Step 5: Take norms and bound `ε = 0` (`ε j = 1` for all `j`) and `ε ≠ 0` separately
  let ε₀ : Fin k → Fin 3 := fun _ => ⟨1, by omega⟩
  have hε₀_coeff : ∏ j : Fin k, coeff j (ε₀ j) = 1 := by
    simp [ε₀, coeff]
  have hsum_norm_coeff : ∑ ε : Fin k → Fin 3, ‖∏ j : Fin k, coeff j (ε j)‖ = (1 + Real.tanh t) ^ k := by
    have ht0 : 0 ≤ Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsh : 0 ≤ Real.sinh t := by
        rw [Real.sinh_eq]
        have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2 : 1 ≤ Real.exp t := Real.one_le_exp ht.le
        linarith
      exact div_nonneg hsh (Real.cosh_pos t).le
    have hprod : ∀ ε : Fin k → Fin 3, ‖∏ j : Fin k, coeff j (ε j)‖ = ∏ j : Fin k, ‖coeff j (ε j)‖ :=
      fun ε => norm_prod _ _
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun j c => ‖coeff j c‖)]
    have hcard : ∀ j : Fin k, ∑ c : Fin 3, ‖coeff j c‖ = 1 + Real.tanh t := by
      intro j
      rw [Fin.sum_univ_three]
      simp only [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one]
      have hu1 : ‖Complex.exp (Complex.I * (α j : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
      have hu2 : ‖Complex.exp (-(Complex.I * (α j : ℂ)))‖ = 1 := by
        rw [show -(Complex.I * (α j : ℂ)) = ((-α j : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hu1, hu2, abs_of_nonneg (by linarith)]
      ring
    simp_rw [hcard]
    simp
  have hdouble_real : (1 / (L : ℝ) ^ 2) * ∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L),
      G ((a : ℤ) - (b : ℤ)) ≤ 8 := by
    have hcast : ((∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L), G ((a : ℤ) - (b : ℤ)) : ℝ) : ℂ) =
        ∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L), (G ((a : ℤ) - (b : ℤ)) : ℂ) := by
      push_cast; rfl
    have hnn : 0 ≤ ∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L), G ((a : ℤ) - (b : ℤ)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hG_nonneg _
    have hnorm_eq : ∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L), G ((a : ℤ) - (b : ℤ)) =
        ‖∑ a ∈ Finset.range (2 * L), ∑ b ∈ Finset.range (2 * L), (G ((a : ℤ) - (b : ℤ)) : ℂ)‖ := by
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnorm_eq, hdouble_eq]
    have htri : ‖∑ ε : Fin k → Fin 3, (∏ j : Fin k, coeff j (ε j)) *
        ((‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I *
          ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (m : ℂ))‖ ^ 2 : ℝ) : ℂ)‖ ≤
        ∑ ε : Fin k → Fin 3, ‖∏ j : Fin k, coeff j (ε j)‖ *
          ‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (m : ℂ))‖ ^ 2 := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ε _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    -- Split off `ε₀` from the sum
    have hsplit_sum : ∑ ε : Fin k → Fin 3, ‖∏ j : Fin k, coeff j (ε j)‖ *
          ‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (m : ℂ))‖ ^ 2 =
        4 * (L : ℝ) ^ 2 + ∑ ε ∈ Finset.univ.erase ε₀, ‖∏ j : Fin k, coeff j (ε j)‖ *
          ‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (m : ℂ))‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ε₀)]
      congr 1
      rw [hε₀_coeff, norm_one, one_mul]
      have h0 : ∑ j : Fin k, (signVal (ε₀ j) : ℝ) * θ j = 0 := by simp [ε₀, signVal]
      rw [h0]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
      push_cast; ring
    -- Bound each `ε ≠ ε₀` term using `fejer_fourier_bound` and `hdiss`
    have htail : ∑ ε ∈ Finset.univ.erase ε₀, ‖∏ j : Fin k, coeff j (ε j)‖ *
          ‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (m : ℂ))‖ ^ 2 ≤
        (2 : ℝ) ^ k * (Δ ^ 2 / 4) := by
      have hterm : ∀ ε ∈ Finset.univ.erase ε₀,
          ‖∏ j : Fin k, coeff j (ε j)‖ *
            ‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (m : ℂ))‖ ^ 2 ≤
          ‖∏ j : Fin k, coeff j (ε j)‖ * (Δ ^ 2 / 4) := by
        intro ε hε
        have hne : ε ≠ ε₀ := (Finset.mem_erase.mp hε).1
        have hex : ∃ j : Fin k, signVal (ε j) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          funext j
          have hj := hall j
          have hlt3 := (ε j).isLt
          have hcases : (ε j).1 = 0 ∨ (ε j).1 = 1 ∨ (ε j).1 = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · have : ε j = ⟨0, by omega⟩ := Fin.ext h0
            rw [this] at hj; simp [signVal] at hj
          · exact Fin.ext h1
          · have : ε j = ⟨2, by omega⟩ := Fin.ext h2
            rw [this] at hj; simp [signVal] at hj
        have hsign : ∀ j : Fin k, signVal (ε j) = -1 ∨ signVal (ε j) = 0 ∨ signVal (ε j) = 1 := by
          intro j
          have hlt3 := (ε j).isLt
          have hcases : (ε j).1 = 0 ∨ (ε j).1 = 1 ∨ (ε j).1 = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · left; rw [show ε j = ⟨0, by omega⟩ from Fin.ext h0]; rfl
          · right; left; rw [show ε j = ⟨1, by omega⟩ from Fin.ext h1]; rfl
          · right; right; rw [show ε j = ⟨2, by omega⟩ from Fin.ext h2]; rfl
        have hd : 1 / Δ ≤ torusNorm (∑ j : Fin k, (signVal (ε j) : ℝ) * θ j) :=
          hdiss (fun j => signVal (ε j)) hsign hex
        have hdpos : 0 < torusNorm (∑ j : Fin k, (signVal (ε j) : ℝ) * θ j) :=
          lt_of_lt_of_le (by positivity) hd
        have hf := (fejer_fourier_bound hL (∑ j : Fin k, (signVal (ε j) : ℝ) * θ j)).2 hdpos
        -- Multiply `hf` by `4 L²`
        have hf' : ‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (m : ℂ))‖ ^ 2 ≤
            1 / (4 * torusNorm (∑ j : Fin k, (signVal (ε j) : ℝ) * θ j) ^ 2) := by
          have hm := mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ 4 * (L : ℝ) ^ 2)
          have hL1 : 4 * (L : ℝ) ^ 2 * (1 / (4 * (L : ℝ) ^ 2) *
              ‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I *
                ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (m : ℂ))‖ ^ 2) =
              ‖∑ m ∈ Finset.range (2 * L), Complex.exp (2 * Real.pi * Complex.I *
                ((∑ j : Fin k, (signVal (ε j) : ℝ) * θ j : ℝ) : ℂ) * (m : ℂ))‖ ^ 2 := by
            field_simp [hLpos.ne']
          have hR1 : 4 * (L : ℝ) ^ 2 * (1 / (16 * (L : ℝ) ^ 2 *
              torusNorm (∑ j : Fin k, (signVal (ε j) : ℝ) * θ j) ^ 2)) =
              1 / (4 * torusNorm (∑ j : Fin k, (signVal (ε j) : ℝ) * θ j) ^ 2) := by
            field_simp [hLpos.ne', hdpos.ne']; ring
          linarith
        have hΔle : 1 / (4 * torusNorm (∑ j : Fin k, (signVal (ε j) : ℝ) * θ j) ^ 2) ≤ Δ ^ 2 / 4 := by
          have hsq : (1 / Δ) ^ 2 ≤ torusNorm (∑ j : Fin k, (signVal (ε j) : ℝ) * θ j) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hd 2
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h1 : 4 * (1 / Δ) ^ 2 * Δ ^ 2 = 4 := by field_simp [hΔ.ne']
          nlinarith
        exact mul_le_mul_of_nonneg_left (le_trans hf' hΔle) (norm_nonneg _)
      calc ∑ ε ∈ Finset.univ.erase ε₀, ‖∏ j : Fin k, coeff j (ε j)‖ * _
          ≤ ∑ ε ∈ Finset.univ.erase ε₀, ‖∏ j : Fin k, coeff j (ε j)‖ * (Δ ^ 2 / 4) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ ε : Fin k → Fin 3, ‖∏ j : Fin k, coeff j (ε j)‖ * (Δ ^ 2 / 4) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
        _ = (1 + Real.tanh t) ^ k * (Δ ^ 2 / 4) := by rw [← Finset.sum_mul, hsum_norm_coeff]
        _ ≤ (2 : ℝ) ^ k * (Δ ^ 2 / 4) := by
            have ht1 : Real.tanh t ≤ 1 := by
              rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos t), Real.sinh_eq, Real.cosh_eq]
              linarith [Real.exp_pos (-t)]
            have ht0 : 0 ≤ Real.tanh t := by
              rw [Real.tanh_eq_sinh_div_cosh]
              have hsh : 0 ≤ Real.sinh t := by
                rw [Real.sinh_eq]
                have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
                have h2 : 1 ≤ Real.exp t := Real.one_le_exp ht.le
                linarith
              exact div_nonneg hsh (Real.cosh_pos t).le
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) k) (by positivity)
    -- Combine: `(1/L²) * (4 L² + 2^k Δ² / 4) = 4 + 2^k Δ² / (4 L²) ≤ 4 + 4 = 8`
    have hLsq : (2 : ℝ) ^ k * Δ ^ 2 ≤ 16 * (L : ℝ) ^ 2 := by
      have hsq : ((1 / 4 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) * Δ) ^ 2 ≤ (L : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hL_ge 2
      have hpow2 : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        have : (k : ℝ) / 2 * (2 : ℕ) = (k : ℝ) := by push_cast; ring
        rw [this, Real.rpow_natCast]
      have hLHS : ((1 / 4 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) * Δ) ^ 2 = (2 : ℝ) ^ k * Δ ^ 2 / 16 := by
        calc ((1 / 4 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) * Δ) ^ 2
            = (1 / 16 : ℝ) * ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 * Δ ^ 2 := by ring
          _ = (2 : ℝ) ^ k * Δ ^ 2 / 16 := by rw [hpow2]; ring
      linarith
    have hcomb : 4 * (L : ℝ) ^ 2 + (2 : ℝ) ^ k * (Δ ^ 2 / 4) ≤ 8 * (L : ℝ) ^ 2 := by linarith
    calc (1 / (L : ℝ) ^ 2) * ‖∑ ε : Fin k → Fin 3, _‖
        ≤ (1 / (L : ℝ) ^ 2) * (4 * (L : ℝ) ^ 2 + (2 : ℝ) ^ k * (Δ ^ 2 / 4)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [htri, hsplit_sum, htail]
      _ ≤ (1 / (L : ℝ) ^ 2) * (8 * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = 8 := by field_simp [hLpos.ne']
  -- Combine Steps 1, 2, 5 with `cosh t ≤ exp(t²/2)`
  calc (1 / (L : ℝ)) * ∑ s ∈ Finset.range L,
        Real.exp (t * ∑ j : Fin k, Real.cos (2 * Real.pi * (s : ℝ) * θ j + α j))
      ≤ (1 / (L : ℝ)) * ∑ s ∈ Finset.range L, (Real.cosh t) ^ k * G (s : ℤ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun s _ => hsec s
    _ = (Real.cosh t) ^ k * ((1 / (L : ℝ)) * ∑ s ∈ Finset.range L, G (s : ℤ)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (Real.cosh t) ^ k * 8 :=
        mul_le_mul_of_nonneg_left (le_trans hfejer_maj hdouble_real) (pow_nonneg (Real.cosh_pos t).le k)
    _ ≤ (Real.exp (t ^ 2 / 2)) ^ k * 8 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.cosh_pos t).le (cosh_le_exp_half_sq t) k) (by norm_num)
    _ = 8 * Real.exp ((k : ℝ) * t ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]; ring_nf

/-- **Theorem 4(a), Part 1 (Entropic Chang Dimension Bound on Proper GAPs)**:
    Let `A ⊂ ℤ` have a proper side decomposition of length `L ≥ 1` along step `v`.
    Let `P` be a joint PMF on `A × S_Z` with `D(P ‖ u_A ⊗ P_Z) ≤ D₀`, and `q = Law(U + Z)`.
    For `a ∈ (0, 1)`, `K₀ = ⌊2 (D₀ + ln 8) / a²⌋₊`, and `Δ > 0`, if
    `L ≥ (1/4) 2^{(K₀ + 1)/2} Δ`, then every `(1/Δ)`-dissociated subset `θ : Fin k → ℝ`
    of the projected large spectrum `Γ_a` has `k ≤ K₀`. -/
theorem entropic_chang_dim_le {A S_Z : Finset ℤ} {L : ℕ} {v : ℤ}
    (hL : 1 ≤ L) (hA : ProperSideDecomp A L v) (hSZ : S_Z.Nonempty)
    (P : GroupPMF (ℤ × ℤ)) (hPsupp : P.support ⊆ ((A ×ˢ S_Z : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))
    {D₀ a Δ : ℝ} (hD₀ : 0 ≤ D₀) (ha0 : 0 < a) (hΔ : 0 < Δ)
    (hKL : ∑ p ∈ A ×ˢ S_Z,
      (if P.pmf p ≤ 0 then 0
       else P.pmf p * Real.log (P.pmf p / ((1 / (A.card : ℝ)) * (P.map Prod.snd).pmf p.2))) ≤ D₀)
    {k : ℕ} (θ : Fin k → ℝ) (hdiss : IsDissociated Δ θ)
    (hspec : ∀ j : Fin k, ∃ ξ : ℝ, a ≤ ‖charFn (P.map fun p => p.1 + p.2) ξ‖ ∧
      torusNorm ((v : ℝ) * ξ - θ j) = 0)
    (hL_ge : (1 / 4 : ℝ) * (2 : ℝ) ^ (((Nat.floor (2 * (D₀ + Real.log 8) / a ^ 2) + 1 : ℕ) : ℝ) / 2) * Δ ≤ (L : ℝ)) :
    k ≤ Nat.floor (2 * (D₀ + Real.log 8) / a ^ 2) := by
  let K₀ := Nat.floor (2 * (D₀ + Real.log 8) / a ^ 2)
  by_contra hgt
  push Not at hgt
  -- Pass to the first `m := K₀ + 1 ≤ k` elements of `θ`
  let m : ℕ := K₀ + 1
  have hm_le : m ≤ k := hgt
  have hm_pos : (0 : ℝ) < m := by positivity
  let θ' : Fin m → ℝ := fun j => θ ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩
  have hdiss' : IsDissociated Δ θ' := by
    intro ε hsign ⟨j₀, hj₀⟩
    let ε_ext : Fin k → ℤ := fun j => if h : j.1 < m then ε ⟨j.1, h⟩ else 0
    have hsign_ext : ∀ j : Fin k, ε_ext j = -1 ∨ ε_ext j = 0 ∨ ε_ext j = 1 := by
      intro j; dsimp only [ε_ext]; split_ifs with h
      · exact hsign ⟨j.1, h⟩
      · exact Or.inr (Or.inl rfl)
    have hex_ext : ∃ j : Fin k, ε_ext j ≠ 0 :=
      ⟨⟨j₀.1, lt_of_lt_of_le j₀.2 hm_le⟩, by simp [ε_ext, j₀.2, hj₀]⟩
    have hsum_eq : ∑ j : Fin k, (ε_ext j : ℝ) * θ j = ∑ j : Fin m, (ε j : ℝ) * θ' j := by
      have h1 : ∀ j : Fin k, (ε_ext j : ℝ) * θ j =
          if h : j.1 < m then (ε ⟨j.1, h⟩ : ℝ) * θ' ⟨j.1, h⟩ else 0 := by
        intro j; dsimp only [ε_ext, θ']; split_ifs <;> simp
      simp_rw [h1]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hm_le)))]
      · rw [Finset.sum_image (fun x _ y _ h => Fin.castLE_injective hm_le h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Fin.castLE, j.2]
      · intro j _ hj
        have hnot : ¬ j.1 < m := by
          intro hlt
          exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot]
    rw [← hsum_eq]
    exact hdiss ε_ext hsign_ext hex_ext
  -- Choose `ξ_j` and unit phases `ω_j` for each `j : Fin m`
  let q := P.map (fun p => p.1 + p.2)
  have hspec' : ∀ j : Fin m, ∃ ξ : ℝ, a ≤ ‖charFn q ξ‖ ∧ torusNorm ((v : ℝ) * ξ - θ' j) = 0 :=
    fun j => hspec ⟨j.1, lt_of_lt_of_le j.2 hm_le⟩
  choose ξ hξ_norm hξ_mod using hspec'
  let ω : Fin m → ℂ := fun j => starRingEnd ℂ (charFn q (ξ j)) / (‖charFn q (ξ j)‖ : ℂ)
  have hω_norm : ∀ j : Fin m, ‖ω j‖ = 1 := by
    intro j
    have hpos : 0 < ‖charFn q (ξ j)‖ := lt_of_lt_of_le ha0 (hξ_norm j)
    dsimp only [ω]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
  have hω_mul : ∀ j : Fin m, (ω j * charFn q (ξ j)).re = ‖charFn q (ξ j)‖ := by
    intro j
    have hpos : 0 < ‖charFn q (ξ j)‖ := lt_of_lt_of_le ha0 (hξ_norm j)
    dsimp only [ω]
    rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
        Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne'),
        Complex.ofReal_re]
  -- Define `g(u, z) = ∑_j Re(ω_j exp(2π i ξ_j (u + z)))`
  let g : ℤ × ℤ → ℝ := fun p =>
    ∑ j : Fin m, (ω j * Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * ((p.1 + p.2 : ℤ) : ℂ))).re
  -- Product measure `ν(u, z) = (1 / |A|) * P_Z(z)` on `A × S_Z`
  have hAcard_pos : (0 : ℝ) < A.card := by
    rw [hA.card_eq]
    have h1 : 0 < hA.base.card := Finset.card_pos.mpr hA.base_nonempty
    positivity
  let P_Z := P.map Prod.snd
  let ν : ℤ × ℤ → ℝ := fun p => (1 / (A.card : ℝ)) * P_Z.pmf p.2
  have hP_sum : ∑ p ∈ A ×ˢ S_Z, P.pmf p = 1 := by
    rw [← P.tsum_one]
    exact (tsum_eq_sum fun p hp => P.pmf_eq_zero_of_not_mem_support fun h => hp (hPsupp h)).symm
  have hPZ_sum : ∑ z ∈ S_Z, P_Z.pmf z = 1 := by
    rw [← P_Z.tsum_one]
    refine (tsum_eq_sum fun z hz => ?_).symm
    dsimp only [P_Z]
    rw [map_pmf_eq]
    have hall : ∀ p : ℤ × ℤ, (if p.2 = z then P.pmf p else 0) = 0 := by
      intro p; split_ifs with hp2
      · apply P.pmf_eq_zero_of_not_mem_support
        intro hmem
        have := hPsupp hmem
        simp only [Finset.mem_coe, Finset.mem_product] at this
        exact hz (hp2 ▸ this.2)
      · rfl
    simp_rw [hall]; exact tsum_zero
  have hν_sum : ∑ p ∈ A ×ˢ S_Z, ν p = 1 := by
    rw [Finset.sum_product]
    simp only [ν, ← Finset.mul_sum, hPZ_sum, mul_one, Finset.sum_const, nsmul_eq_mul]
    field_simp [hAcard_pos.ne']
  have habs : ∀ p ∈ A ×ˢ S_Z, 0 < P.pmf p → 0 < ν p := by
    intro p _ hPp
    dsimp only [ν]
    refine mul_pos (by positivity) ?_
    have hle : P.pmf p ≤ P_Z.pmf p.2 := by
      dsimp only [P_Z]
      rw [map_pmf_eq]
      have hs : Summable (fun q : ℤ × ℤ => if q.2 = p.2 then P.pmf q else 0) :=
        Summable.of_nonneg_of_le (fun q => by split_ifs <;> [exact P.nonneg q; exact le_rfl])
          (fun q => by split_ifs <;> [exact le_rfl; exact P.nonneg q]) P.summable
      have h := hs.le_tsum p (fun q _ => by split_ifs <;> [exact P.nonneg q; exact le_rfl])
      simpa using h
    exact lt_of_lt_of_le hPp hle
  -- Expectation of `g` under `P` is `≥ m * a`
  have hEg : (m : ℝ) * a ≤ ∑ p ∈ A ×ˢ S_Z, P.pmf p * g p := by
    have hswap : ∑ p ∈ A ×ˢ S_Z, P.pmf p * g p =
        ∑ j : Fin m, ∑ p ∈ A ×ˢ S_Z,
          P.pmf p * (ω j * Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * ((p.1 + p.2 : ℤ) : ℂ))).re := by
      simp only [g, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hswap]
    have hterm : ∀ j : Fin m,
        ∑ p ∈ A ×ˢ S_Z, P.pmf p * (ω j * Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * ((p.1 + p.2 : ℤ) : ℂ))).re =
          ‖charFn q (ξ j)‖ := by
      intro j
      rw [← hω_mul j]
      have hchar : charFn q (ξ j) =
          ∑ p ∈ A ×ˢ S_Z, (P.pmf p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * ((p.1 + p.2 : ℤ) : ℂ)) := by
        unfold charFn q
        -- Express `∑' x, q(x) e(ξ x)` via `P` on `A × S_Z`
        let S_sum := (A ×ˢ S_Z).image (fun p : ℤ × ℤ => p.1 + p.2)
        have hqzero : ∀ x : ℤ, x ∉ S_sum → (P.map (fun p => p.1 + p.2)).pmf x = 0 := by
          intro x hx
          rw [map_pmf_eq]
          have hall : ∀ p : ℤ × ℤ, (if p.1 + p.2 = x then P.pmf p else 0) = 0 := by
            intro p; split_ifs with hp
            · apply P.pmf_eq_zero_of_not_mem_support
              intro hmem
              exact hx (Finset.mem_image.mpr ⟨p, Finset.mem_coe.mp (hPsupp hmem), hp⟩)
            · rfl
          simp_rw [hall]; exact tsum_zero
        rw [tsum_eq_sum (s := S_sum) (fun x hx => by rw [hqzero x hx]; simp)]
        have hq_eq : ∀ x : ℤ, (P.map (fun p => p.1 + p.2)).pmf x =
            ∑ p ∈ A ×ˢ S_Z, if p.1 + p.2 = x then P.pmf p else 0 := by
          intro x
          rw [map_pmf_eq]
          exact tsum_eq_sum fun p hp => by
            split_ifs
            · exact P.pmf_eq_zero_of_not_mem_support fun h => hp (hPsupp h)
            · rfl
        simp_rw [hq_eq]
        push_cast
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hmem : p.1 + p.2 ∈ S_sum := Finset.mem_image.mpr ⟨p, hp, rfl⟩
        rw [Finset.sum_eq_single (p.1 + p.2)]
        · simp
        · intro x _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hmem hnot
      rw [hchar, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show ω j * ((P.pmf p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * ((p.1 + p.2 : ℤ) : ℂ))) =
          (P.pmf p : ℂ) * (ω j * Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * ((p.1 + p.2 : ℤ) : ℂ))) by ring,
          Complex.re_ofReal_mul]
    simp_rw [hterm]
    calc (m : ℝ) * a = ∑ _j : Fin m, a := by simp
      _ ≤ ∑ j : Fin m, ‖charFn q (ξ j)‖ := Finset.sum_le_sum fun j _ => hξ_norm j
  -- Step: Bound `E_ν[exp(t g)] ≤ 8 exp(m t² / 2)` for `t > 0`
  let t : ℝ := Real.sqrt (2 * (D₀ + Real.log 8) / (m : ℝ))
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hmgf : ∑ p ∈ A ×ˢ S_Z, ν p * Real.exp (t * g p) ≤ 8 * Real.exp ((m : ℝ) * t ^ 2 / 2) := by
    rw [Finset.sum_product]
    -- Reindex `u ∈ A` as `(u', s) ∈ hA.base × Fin L`
    let fA : ℤ × Fin L → ℤ := fun p => p.1 + (p.2 : ℤ) * v
    have himg : (hA.base ×ˢ (Finset.univ : Finset (Fin L))).image fA = A := by
      ext u
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists,
        hA.mem_iff]
      exact ⟨fun ⟨u', s, hu', h⟩ => ⟨u', hu', s, h.symm⟩, fun ⟨u', hu', s, h⟩ => ⟨u', s, hu', h.symm⟩⟩
    have hinj : Set.InjOn fA ((hA.base ×ˢ (Finset.univ : Finset (Fin L)) : Finset (ℤ × Fin L)) : Set (ℤ × Fin L)) := by
      rintro ⟨u₁, s₁⟩ h₁ ⟨u₂, s₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h₁ h₂
      have ⟨hu, hs⟩ := hA.inj u₁ h₁ s₁ u₂ h₂ s₂ heq
      exact Prod.ext hu hs
    rw [← himg, Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product]
    -- Swap sums so `s : Fin L` is innermost
    have hinner : ∀ u' ∈ hA.base, ∀ z ∈ S_Z,
        (1 / (L : ℝ)) * ∑ s : Fin L, Real.exp (t * g (u' + (s : ℤ) * v, z)) ≤
          8 * Real.exp ((m : ℝ) * t ^ 2 / 2) := by
      intro u' _ z _
      -- Express `g(u' + s v, z) = ∑_j cos(2π s θ'_j + α_j)`
      let α : Fin m → ℝ := fun j =>
        Complex.arg (ω j * Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * ((u' + z : ℤ) : ℂ)))
      have hg_cos : ∀ s : ℕ, g (u' + (s : ℤ) * v, z) =
          ∑ j : Fin m, Real.cos (2 * Real.pi * (s : ℝ) * θ' j + α j) := by
        intro s
        dsimp only [g]
        refine Finset.sum_congr rfl fun j _ => ?_
        let c : ℂ := ω j * Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * ((u' + z : ℤ) : ℂ))
        have hc_norm : ‖c‖ = 1 := by
          dsimp only [c]; rw [norm_mul, hω_norm j, one_mul]
          rw [show 2 * Real.pi * Complex.I * (ξ j : ℂ) * ((u' + z : ℤ) : ℂ) =
              ((2 * Real.pi * ξ j * ((u' + z : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        have hc_eq : c = Complex.exp ((α j : ℂ) * Complex.I) := by
          have := Complex.norm_mul_exp_arg_mul_I c
          rw [hc_norm, Complex.ofReal_one, one_mul] at this
          exact this.symm
        -- Also `exp(2π i ξ_j s v) = exp(2π i s θ'_j)` since `v ξ_j - θ'_j ∈ ℤ`
        have hmod_int : ∃ n : ℤ, (v : ℝ) * ξ j - θ' j = (n : ℝ) := by
          have h0 := hξ_mod j
          unfold torusNorm at h0
          exact ⟨round ((v : ℝ) * ξ j - θ' j), sub_eq_zero.mp (abs_eq_zero.mp h0)⟩
        rcases hmod_int with ⟨n, hn⟩
        have hstep_exp : Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * (((s : ℤ) * v : ℤ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ((s : ℝ) * θ' j : ℝ)) := by
          have h1 : 2 * Real.pi * Complex.I * (ξ j : ℂ) * (((s : ℤ) * v : ℤ) : ℂ) =
              2 * Real.pi * Complex.I * ((s : ℝ) * θ' j : ℝ) + ((s : ℤ) * n : ℤ) * (2 * Real.pi * Complex.I) := by
            have h2 : (v : ℝ) * ξ j = θ' j + (n : ℝ) := by linarith
            have h2c : ((v : ℤ) : ℂ) * (ξ j : ℂ) = (θ' j : ℂ) + (n : ℂ) := by exact_mod_cast h2
            push_cast
            linear_combination (2 * Real.pi * Complex.I * (s : ℂ)) * h2c
          rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have hsplit : ω j * Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * ((u' + (s : ℤ) * v + z : ℤ) : ℂ)) =
            c * Complex.exp (2 * Real.pi * Complex.I * (ξ j : ℂ) * (((s : ℤ) * v : ℤ) : ℂ)) := by
          symm; dsimp only [c]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hsplit, hc_eq, hstep_exp, ← Complex.exp_add]
        rw [show (α j : ℂ) * Complex.I + 2 * Real.pi * Complex.I * ((s : ℝ) * θ' j : ℝ) =
            ((2 * Real.pi * (s : ℝ) * θ' j + α j : ℝ) : ℂ) * Complex.I by push_cast; ring]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero]
      have hsum_fin : ∑ s : Fin L, Real.exp (t * g (u' + (s : ℤ) * v, z)) =
          ∑ s ∈ Finset.range L, Real.exp (t * ∑ j : Fin m, Real.cos (2 * Real.pi * (s : ℝ) * θ' j + α j)) := by
        rw [Fin.sum_univ_eq_sum_range (fun s : ℕ => Real.exp (t * g (u' + (s : ℤ) * v, z))) L]
        refine Finset.sum_congr rfl fun s _ => by rw [hg_cos s]
      rw [hsum_fin]
      exact avg_exp_cos_sum_le hL hΔ ht θ' α hdiss' hL_ge
    -- Average `hinner` over `u' ∈ hA.base` and `z ∈ S_Z`
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
    have hbase_pos : (0 : ℝ) < hA.base.card := by exact_mod_cast Finset.card_pos.mpr hA.base_nonempty
    have hrew : ∑ u' ∈ hA.base, ∑ s : Fin L, ∑ z ∈ S_Z, ν (fA (u', s), z) * Real.exp (t * g (fA (u', s), z)) =
        (1 / (hA.base.card : ℝ)) * ∑ u' ∈ hA.base, ∑ z ∈ S_Z, P_Z.pmf z *
          ((1 / (L : ℝ)) * ∑ s : Fin L, Real.exp (t * g (u' + (s : ℤ) * v, z))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [ν, fA, hA.card_eq, Nat.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      field_simp [hbase_pos.ne', hLpos.ne']
    rw [hrew]
    calc (1 / (hA.base.card : ℝ)) * ∑ u' ∈ hA.base, ∑ z ∈ S_Z, P_Z.pmf z *
            ((1 / (L : ℝ)) * ∑ s : Fin L, Real.exp (t * g (u' + (s : ℤ) * v, z)))
        ≤ (1 / (hA.base.card : ℝ)) * ∑ u' ∈ hA.base, ∑ z ∈ S_Z, P_Z.pmf z *
            (8 * Real.exp ((m : ℝ) * t ^ 2 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun u' hu' => Finset.sum_le_sum fun z hz => ?_
          exact mul_le_mul_of_nonneg_left (hinner u' hu' z hz) (P_Z.nonneg z)
      _ = 8 * Real.exp ((m : ℝ) * t ^ 2 / 2) := by
          simp_rw [← Finset.sum_mul]
          simp only [hPZ_sum, Finset.sum_const, nsmul_eq_mul]
          field_simp [hbase_pos.ne']
  -- Combine Gibbs variational inequality with `hEg` and `hmgf`
  have hgibbs := gibbs_variational_finset (A ×ˢ S_Z) P.pmf ν
    (fun p _ => P.nonneg p) hP_sum (fun p _ => mul_nonneg (by positivity) (P_Z.nonneg p.2))
    hν_sum habs D₀ hKL g t
  have hlog_mgf : Real.log (∑ p ∈ A ×ˢ S_Z, ν p * Real.exp (t * g p)) ≤
      Real.log 8 + (m : ℝ) * t ^ 2 / 2 := by
    have hpos_sum : 0 < ∑ p ∈ A ×ˢ S_Z, ν p * Real.exp (t * g p) := by
      -- Since `∑ P = 1`, some `p` has `P(p) > 0`, hence `ν(p) > 0`
      have hne : ∃ p ∈ A ×ˢ S_Z, 0 < P.pmf p := by
        by_contra h; push Not at h
        have h0 : ∑ p ∈ A ×ˢ S_Z, P.pmf p = 0 :=
          Finset.sum_eq_zero fun p hp => le_antisymm (h p hp) (P.nonneg p)
        linarith
      rcases hne with ⟨p₀, hp₀, hPp₀⟩
      have hle := Finset.single_le_sum (f := fun p => ν p * Real.exp (t * g p))
        (fun p _ => mul_nonneg (mul_nonneg (by positivity) (P_Z.nonneg p.2)) (Real.exp_pos _).le) hp₀
      exact lt_of_lt_of_le (mul_pos (habs p₀ hp₀ hPp₀) (Real.exp_pos _)) hle
    calc Real.log (∑ p ∈ A ×ˢ S_Z, ν p * Real.exp (t * g p))
        ≤ Real.log (8 * Real.exp ((m : ℝ) * t ^ 2 / 2)) := Real.log_le_log hpos_sum hmgf
      _ = Real.log 8 + (m : ℝ) * t ^ 2 / 2 := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hfinal : t * ((m : ℝ) * a) ≤ D₀ + Real.log 8 + (m : ℝ) * t ^ 2 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hEg ht.le
    linarith
  -- Substitute `t = sqrt(2(D₀ + ln 8)/m)` to get `m * a² ≤ 2(D₀ + ln 8)`, contradicting `m = K₀ + 1`
  have htsq : t ^ 2 = 2 * (D₀ + Real.log 8) / (m : ℝ) := Real.sq_sqrt (by positivity)
  have hRHS : D₀ + Real.log 8 + (m : ℝ) * t ^ 2 / 2 = 2 * (D₀ + Real.log 8) := by
    rw [htsq]; field_simp [hm_pos.ne']; ring
  rw [hRHS] at hfinal
  have hsq : (t * ((m : ℝ) * a)) ^ 2 ≤ (2 * (D₀ + Real.log 8)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfinal 2
  have hLHS : (t * ((m : ℝ) * a)) ^ 2 = 2 * (D₀ + Real.log 8) * ((m : ℝ) * a ^ 2) := by
    rw [mul_pow, htsq]; field_simp [hm_pos.ne']
  rw [hLHS] at hsq
  have hma : (m : ℝ) * a ^ 2 ≤ 2 * (D₀ + Real.log 8) := by nlinarith [hD₀, hlog8]
  have hm_le_div : (m : ℝ) ≤ 2 * (D₀ + Real.log 8) / a ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ha0)]; exact hma
  have hlt : 2 * (D₀ + Real.log 8) / a ^ 2 < (m : ℝ) := by
    dsimp only [m, K₀]
    push_cast
    exact Nat.lt_floor_add_one _
  linarith

/-- **Dirichlet pigeonhole step on `𝕋^k`**: For `k ≥ 1`, `J ≥ 2`, and `θ : Fin k → ℝ`,
    there exists `1 ≤ u ≤ (k * J)^k` such that `torusNorm (u * θ j) < 1 / (k * J)` for all `j`. -/
lemma dirichlet_pigeonhole {k J : ℕ} (hk : 1 ≤ k) (hJ : 2 ≤ J) (θ : Fin k → ℝ) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k * J) ^ k ∧
      ∀ j : Fin k, torusNorm ((u : ℝ) * θ j) < 1 / ((k : ℝ) * (J : ℝ)) := by
  let M : ℕ := k * J
  have hMpos : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hMposR : (0 : ℝ) < M := by exact_mod_cast hMpos
  -- Map `n ∈ Fin (M^k + 1)` to box `Fin k → Fin M` via `⌊M * fract(n * θ j)⌋`
  let box : Fin (M ^ k + 1) → (Fin k → Fin M) := fun n j =>
    let x := Int.fract ((n.1 : ℝ) * θ j)
    have hx0 : 0 ≤ x := Int.fract_nonneg _
    have hx1 : x < 1 := Int.fract_lt_one _
    have hlt : Nat.floor ((M : ℝ) * x) < M := by
      rw [Nat.floor_lt (by positivity)]
      nlinarith
    ⟨Nat.floor ((M : ℝ) * x), hlt⟩
  have hcard : Fintype.card (Fin k → Fin M) < Fintype.card (Fin (M ^ k + 1)) := by
    simp [Fintype.card_pi, Fintype.card_fin]
  obtain ⟨n₁, n₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  wlog hlt : n₁.1 < n₂.1 generalizing n₁ n₂
  · exact this n₂ n₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h.symm)))
  have hn2_le : n₂.1 ≤ M ^ k := Nat.lt_succ_iff.mp n₂.isLt
  refine ⟨n₂.1 - n₁.1, by omega, by change n₂.1 - n₁.1 ≤ M ^ k; omega, fun j => ?_⟩
  have hbox := congrFun heq j
  have hfl : Nat.floor ((M : ℝ) * Int.fract ((n₁.1 : ℝ) * θ j)) =
      Nat.floor ((M : ℝ) * Int.fract ((n₂.1 : ℝ) * θ j)) := congrArg Fin.val hbox
  set q := Nat.floor ((M : ℝ) * Int.fract ((n₁.1 : ℝ) * θ j))
  have h1a : (q : ℝ) ≤ (M : ℝ) * Int.fract ((n₁.1 : ℝ) * θ j) :=
    Nat.floor_le (by positivity)
  have h1b : (M : ℝ) * Int.fract ((n₁.1 : ℝ) * θ j) < (q : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2a : (q : ℝ) ≤ (M : ℝ) * Int.fract ((n₂.1 : ℝ) * θ j) := by
    rw [hfl]; exact Nat.floor_le (by positivity)
  have h2b : (M : ℝ) * Int.fract ((n₂.1 : ℝ) * θ j) < (q : ℝ) + 1 := by
    rw [hfl]; exact Nat.lt_floor_add_one _
  have hdiff_abs : |Int.fract ((n₂.1 : ℝ) * θ j) - Int.fract ((n₁.1 : ℝ) * θ j)| < 1 / (M : ℝ) := by
    rw [abs_lt, lt_div_iff₀ hMposR]
    constructor
    · rw [show -(1 / (M : ℝ)) = (-1) / (M : ℝ) by ring, div_lt_iff₀ hMposR]; linarith
    · linarith
  have hcast : ((n₂.1 - n₁.1 : ℕ) : ℝ) * θ j =
      (Int.fract ((n₂.1 : ℝ) * θ j) - Int.fract ((n₁.1 : ℝ) * θ j)) +
        ((⌊(n₂.1 : ℝ) * θ j⌋ - ⌊(n₁.1 : ℝ) * θ j⌋ : ℤ) : ℝ) := by
    rw [Nat.cast_sub hlt.le]
    simp only [Int.fract, Int.cast_sub]
    ring
  rw [hcast, torusNorm_add_int]
  have hle : torusNorm (Int.fract ((n₂.1 : ℝ) * θ j) - Int.fract ((n₁.1 : ℝ) * θ j)) ≤
      |Int.fract ((n₂.1 : ℝ) * θ j) - Int.fract ((n₁.1 : ℝ) * θ j)| := by
    simpa using torusNorm_le_abs_sub_int (Int.fract ((n₂.1 : ℝ) * θ j) - Int.fract ((n₁.1 : ℝ) * θ j)) 0
  have hMR : (M : ℝ) = (k : ℝ) * (J : ℝ) := by simp [M]
  rw [← hMR]
  exact lt_of_le_of_lt hle hdiff_abs

/-- **Theorem 4(a), Part 2 (Approximate Period from Entropic Chang)**:
    Under the hypotheses of `entropic_chang_dim_le`, for any integer `J ≥ 2`, setting
    `K₀ := ⌊2(D₀ + ln 8)/a²⌋₊`, `R := max 1 ((K₀ * J) ^ K₀)`, `Δ := J * R`, whenever
    `L ≥ (1/4) 2^{(K₀ + 1)/2} J R`, there exists `1 ≤ u ≤ R` such that `r₀ = u * v` satisfies
    `‖exp(2π i r₀ ξ) - 1‖ < 4π / J` for every `ξ : ℝ` with `‖q̂(ξ)‖ ≥ a`. -/
theorem entropic_chang_approx_period {A S_Z : Finset ℤ} {L : ℕ} {v : ℤ}
    (hL : 1 ≤ L) (hA : ProperSideDecomp A L v) (hSZ : S_Z.Nonempty)
    (P : GroupPMF (ℤ × ℤ)) (hPsupp : P.support ⊆ ((A ×ˢ S_Z : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))
    {D₀ a : ℝ} (hD₀ : 0 ≤ D₀) (ha0 : 0 < a)
    (hKL : ∑ p ∈ A ×ˢ S_Z,
      (if P.pmf p ≤ 0 then 0
       else P.pmf p * Real.log (P.pmf p / ((1 / (A.card : ℝ)) * (P.map Prod.snd).pmf p.2))) ≤ D₀)
    {J : ℕ} (hJ : 2 ≤ J)
    (hL_ge :
      let K₀ := Nat.floor (2 * (D₀ + Real.log 8) / a ^ 2)
      let R := max 1 ((K₀ * J) ^ K₀)
      (1 / 4 : ℝ) * (2 : ℝ) ^ (((K₀ + 1 : ℕ) : ℝ) / 2) * ((J : ℝ) * (R : ℝ)) ≤ (L : ℝ)) :
    let K₀ := Nat.floor (2 * (D₀ + Real.log 8) / a ^ 2)
    let R := max 1 ((K₀ * J) ^ K₀)
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ R ∧
      ∀ ξ : ℝ, a ≤ ‖charFn (P.map fun p => p.1 + p.2) ξ‖ →
        ‖Complex.exp (2 * Real.pi * Complex.I * (((u : ℤ) * v : ℤ) : ℂ) * (ξ : ℂ)) - 1‖ <
          4 * Real.pi / (J : ℝ) := by
  intro K₀ R
  let Δ : ℝ := (J : ℝ) * (R : ℝ)
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hJpos : (0 : ℝ) < J := by positivity
  have hΔ : 0 < Δ := by positivity
  let q := P.map (fun p => p.1 + p.2)
  -- Define predicate: `k`-tuples in `Γ_a` that are `(1/Δ)`-dissociated
  let Good (k : ℕ) : Prop := ∃ θ : Fin k → ℝ, IsDissociated Δ θ ∧
    ∀ j : Fin k, ∃ ξ : ℝ, a ≤ ‖charFn q ξ‖ ∧ torusNorm ((v : ℝ) * ξ - θ j) = 0
  have hGood0 : Good 0 := ⟨Fin.elim0, fun _ _ ⟨j, _⟩ => Fin.elim0 j, fun j => Fin.elim0 j⟩
  have hGood_le : ∀ k, Good k → k ≤ K₀ := by
    rintro k ⟨θ, hdiss, hspec⟩
    exact entropic_chang_dim_le hL hA hSZ P hPsupp hD₀ ha0 hΔ hKL θ hdiss hspec hL_ge
  -- Pick maximum `k ≤ K₀` such that `Good k` holds
  classical
  let S_k : Finset ℕ := (Finset.range (K₀ + 1)).filter (fun k => Good k)
  have hSk_ne : S_k.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), hGood0⟩⟩
  let k := S_k.max' hSk_ne
  have hk_mem : k ∈ S_k := Finset.max'_mem S_k hSk_ne
  have hk_le : k ≤ K₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hk_good : Good k := (Finset.mem_filter.mp hk_mem).2
  have hk_max : ¬ Good (k + 1) := by
    intro hgood1
    have hle1 : k + 1 ≤ K₀ := hGood_le (k + 1) hgood1
    have hmem1 : k + 1 ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgood1⟩
    have := Finset.le_max' S_k (k + 1) hmem1
    omega
  rcases hk_good with ⟨θ, hdiss, hspec⟩
  -- For every `ξ` with `‖q̂(ξ)‖ ≥ a`, `v * ξ` is within `1 / Δ` of a `{-1, 0, 1}`-combination of `θ`
  have happrox_span : ∀ ξ : ℝ, a ≤ ‖charFn q ξ‖ →
      ∃ ε : Fin k → ℤ, (∀ j, ε j = -1 ∨ ε j = 0 ∨ ε j = 1) ∧
        torusNorm ((v : ℝ) * ξ - ∑ j : Fin k, (ε j : ℝ) * θ j) < 1 / Δ := by
    intro ξ hξ
    by_contra hnot
    push Not at hnot
    -- Then `Fin.snoc θ ((v : ℝ) * ξ)` is `(1/Δ)`-dissociated, contradicting `hk_max`!
    apply hk_max
    let θ_ext : Fin (k + 1) → ℝ := Fin.snoc θ ((v : ℝ) * ξ)
    refine ⟨θ_ext, ?_, ?_⟩
    · intro ε hsign hex
      let ε_init : Fin k → ℤ := fun j => ε j.castSucc
      have hsign_init : ∀ j : Fin k, ε_init j = -1 ∨ ε_init j = 0 ∨ ε_init j = 1 :=
        fun j => hsign j.castSucc
      have hsum_split : ∑ j : Fin (k + 1), (ε j : ℝ) * θ_ext j =
          (∑ j : Fin k, (ε_init j : ℝ) * θ j) + (ε (Fin.last k) : ℝ) * ((v : ℝ) * ξ) := by
        rw [Fin.sum_univ_castSucc]
        simp [θ_ext, ε_init]
      rw [hsum_split]
      rcases hsign (Fin.last k) with hlast | hlast | hlast
      · rw [hlast, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg,
            ← torusNorm_neg, neg_sub]
        exact hnot ε_init hsign_init
      · rw [hlast, Int.cast_zero, zero_mul, add_zero]
        have hex_init : ∃ j : Fin k, ε_init j ≠ 0 := by
          rcases hex with ⟨j, hj⟩
          revert hj
          refine Fin.lastCases ?_ (fun j' hj => ⟨j', hj⟩) j
          intro hj
          exact absurd hlast hj
        exact hdiss ε_init hsign_init hex_init
      · rw [hlast, Int.cast_one, one_mul]
        have hneg_sign : ∀ j : Fin k, (-ε_init j) = -1 ∨ (-ε_init j) = 0 ∨ (-ε_init j) = 1 := by
          intro j; rcases hsign_init j with h | h | h <;> simp [h]
        have hrew : (∑ j : Fin k, (ε_init j : ℝ) * θ j) + (v : ℝ) * ξ =
            (v : ℝ) * ξ - ∑ j : Fin k, ((-ε_init j : ℤ) : ℝ) * θ j := by
          simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, add_comm]
        rw [hrew]
        exact hnot (fun j => -ε_init j) hneg_sign
    · intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · exact ⟨ξ, hξ, by simp [θ_ext, torusNorm_zero]⟩
      · simpa [θ_ext] using hspec j'
  -- Now split on `k = 0` vs `k ≥ 1`
  by_cases hk0 : k = 0
  · refine ⟨1, le_rfl, hR1, fun ξ hξ => ?_⟩
    obtain ⟨ε, _, hε⟩ := happrox_span ξ hξ
    have hsum0 : ∑ j : Fin k, (ε j : ℝ) * θ j = 0 := by
      have : IsEmpty (Fin k) := hk0 ▸ Fin.isEmpty
      exact Finset.sum_of_isEmpty _
    rw [hsum0, sub_zero] at hε
    have hRge1 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    have hlt : torusNorm ((v : ℝ) * ξ) < 2 / (J : ℝ) := by
      calc torusNorm ((v : ℝ) * ξ) < 1 / ((J : ℝ) * (R : ℝ)) := hε
        _ ≤ 1 / (J : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hJpos]; nlinarith
        _ < 2 / (J : ℝ) := by rw [div_lt_div_iff_of_pos_right hJpos]; norm_num
    have hchord := norm_cexp_two_pi_I_sub_one_le ((v : ℝ) * ξ)
    have hEq : 2 * Real.pi * Complex.I * (((1 : ℤ) * v : ℤ) : ℂ) * (ξ : ℂ) =
        2 * Real.pi * Complex.I * (((v : ℝ) * ξ : ℝ) : ℂ) := by push_cast; ring
    rw [Nat.cast_one, hEq]
    calc ‖Complex.exp (2 * Real.pi * Complex.I * (((v : ℝ) * ξ : ℝ) : ℂ)) - 1‖
        ≤ 2 * Real.pi * torusNorm ((v : ℝ) * ξ) := hchord
      _ < 2 * Real.pi * (2 / (J : ℝ)) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 4 * Real.pi / (J : ℝ) := by ring
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨u, hu1, hu_le, hu_dir⟩ := dirichlet_pigeonhole hk1 hJ θ
    have hu_le_R : u ≤ R := by
      have hpow : (k * J) ^ k ≤ (K₀ * J) ^ K₀ := by
        calc (k * J) ^ k ≤ (K₀ * J) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_right J hk_le) k
          _ ≤ (K₀ * J) ^ K₀ := Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) hk_le
      exact le_trans hu_le (le_trans hpow (le_max_right 1 _))
    refine ⟨u, hu1, hu_le_R, fun ξ hξ => ?_⟩
    obtain ⟨ε, hsign, hε⟩ := happrox_span ξ hξ
    have htorus_lt : torusNorm (((u : ℝ) * (v : ℝ)) * ξ) < 2 / (J : ℝ) := by
      have hdecomp : ((u : ℝ) * (v : ℝ)) * ξ =
          (u : ℝ) * ((v : ℝ) * ξ - ∑ j : Fin k, (ε j : ℝ) * θ j) +
            ∑ j : Fin k, (ε j : ℝ) * ((u : ℝ) * θ j) := by
        rw [mul_sub, Finset.mul_sum]
        have : ∑ j : Fin k, (u : ℝ) * ((ε j : ℝ) * θ j) = ∑ j : Fin k, (ε j : ℝ) * ((u : ℝ) * θ j) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [this]; ring
      rw [hdecomp]
      have htri1 := torusNorm_add_le ((u : ℝ) * ((v : ℝ) * ξ - ∑ j : Fin k, (ε j : ℝ) * θ j))
        (∑ j : Fin k, (ε j : ℝ) * ((u : ℝ) * θ j))
      have h1 : torusNorm ((u : ℝ) * ((v : ℝ) * ξ - ∑ j : Fin k, (ε j : ℝ) * θ j)) < 1 / (J : ℝ) := by
        calc torusNorm ((u : ℝ) * ((v : ℝ) * ξ - ∑ j : Fin k, (ε j : ℝ) * θ j))
            ≤ (u : ℝ) * torusNorm ((v : ℝ) * ξ - ∑ j : Fin k, (ε j : ℝ) * θ j) :=
              torusNorm_nat_mul_le u _
          _ < (u : ℝ) * (1 / Δ) := mul_lt_mul_of_pos_left hε (by exact_mod_cast (by omega : 0 < u))
          _ ≤ (R : ℝ) * (1 / ((J : ℝ) * (R : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hu_le_R) (by positivity)
          _ = 1 / (J : ℝ) := by
              have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
              field_simp [hJpos.ne', hRpos.ne']
      have h2 : torusNorm (∑ j : Fin k, (ε j : ℝ) * ((u : ℝ) * θ j)) < 1 / (J : ℝ) := by
        -- Induction on Finset for triangle inequality of `torusNorm`
        have hsum_le : ∀ s : Finset (Fin k),
            torusNorm (∑ j ∈ s, (ε j : ℝ) * ((u : ℝ) * θ j)) ≤
              ∑ j ∈ s, torusNorm ((u : ℝ) * θ j) := by
          intro s
          induction s using Finset.induction with
          | empty => simp [torusNorm_zero]
          | insert j s hj ih =>
            rw [Finset.sum_insert hj, Finset.sum_insert hj]
            have hterm : torusNorm ((ε j : ℝ) * ((u : ℝ) * θ j)) ≤ torusNorm ((u : ℝ) * θ j) := by
              rcases hsign j with h | h | h
              · rw [h, Int.cast_neg, Int.cast_one, neg_one_mul, torusNorm_neg]
              · rw [h, Int.cast_zero, zero_mul, torusNorm_zero]; exact torusNorm_nonneg _
              · rw [h, Int.cast_one, one_mul]
            exact le_trans (torusNorm_add_le _ _) (add_le_add hterm ih)
        have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hlt_sum : ∑ j : Fin k, torusNorm ((u : ℝ) * θ j) <
            ∑ _j : Fin k, (1 / ((k : ℝ) * (J : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty hne_fin fun j _ => hu_dir j
        have hEq_k : ∑ _j : Fin k, (1 / ((k : ℝ) * (J : ℝ))) = 1 / (J : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          field_simp [hkpos.ne', hJpos.ne']
        linarith [hsum_le Finset.univ]
      have h2J : 1 / (J : ℝ) + 1 / (J : ℝ) = 2 / (J : ℝ) := by ring
      linarith
    have hchord := norm_cexp_two_pi_I_sub_one_le (((u : ℝ) * (v : ℝ)) * ξ)
    have hEq : 2 * Real.pi * Complex.I * (((u : ℤ) * v : ℤ) : ℂ) * (ξ : ℂ) =
        2 * Real.pi * Complex.I * ((((u : ℝ) * (v : ℝ)) * ξ : ℝ) : ℂ) := by push_cast; ring
    rw [hEq]
    calc ‖Complex.exp (2 * Real.pi * Complex.I * ((((u : ℝ) * (v : ℝ)) * ξ : ℝ) : ℂ)) - 1‖
        ≤ 2 * Real.pi * torusNorm (((u : ℝ) * (v : ℝ)) * ξ) := hchord
      _ < 2 * Real.pi * (2 / (J : ℝ)) := mul_lt_mul_of_pos_left htorus_lt (by positivity)
      _ = 4 * Real.pi / (J : ℝ) := by ring

/-- Uniform PMF on `{0, 1, ..., L - 1} ⊂ ℤ` for `L > 0`. -/
noncomputable def unifRangePMF (L : ℕ) (hL : 0 < L) : GroupPMF ℤ where
  pmf u := if 0 ≤ u ∧ u < (L : ℤ) then 1 / (L : ℝ) else 0
  nonneg u := by split_ifs <;> positivity
  summable := summable_of_ne_finset_zero (s := (Finset.range L).image (fun n : ℕ => (n : ℤ))) fun u hu => by
    have hnot : ¬ (0 ≤ u ∧ u < (L : ℤ)) := by
      rintro ⟨h0, hlt⟩
      refine hu (Finset.mem_image.mpr ⟨u.toNat, Finset.mem_range.mpr (by omega), ?_⟩)
      exact Int.toNat_of_nonneg h0
    simp [hnot]
  tsum_one := by
    rw [tsum_eq_sum (s := (Finset.range L).image (fun n : ℕ => (n : ℤ))) fun u hu => by
      have hnot : ¬ (0 ≤ u ∧ u < (L : ℤ)) := by
        rintro ⟨h0, hlt⟩
        refine hu (Finset.mem_image.mpr ⟨u.toNat, Finset.mem_range.mpr (by omega), ?_⟩)
        exact Int.toNat_of_nonneg h0
      simp [hnot]]
    rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)]
    have h1 : ∀ x ∈ Finset.range L,
        (if 0 ≤ (x : ℤ) ∧ (x : ℤ) < (L : ℤ) then 1 / (L : ℝ) else 0) = 1 / (L : ℝ) := by
      intro x hx
      have hlt : x < L := Finset.mem_range.mp hx
      simp [hlt]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hLposR : (0 : ℝ) < L := by exact_mod_cast hL
    field_simp [hLposR.ne']

/-- **Theorem 4(b) (Necessity of Dissociation)**:
    For every `B ≥ 1` and `a ∈ (0, 1/4]`, with `m = ⌊exp((B - ln 2)/a)⌋₊ ≥ 3` and
    `L = m * ⌈2/a⌉₊`, there exists a deterministic coupling `Z = Z(U)` with
    `U ~ Unif {0, ..., L-1}` such that `H(Z) ≤ B` and `q := Law(U + Z)` satisfies
    `‖q̂(j / m)‖ ≥ a / 2` for all `0 ≤ j < m`. -/
theorem entropic_chang_sharpness {B a : ℝ} (hB : 1 ≤ B) (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) :
    let m : ℕ := Nat.floor (Real.exp ((B - Real.log 2) / a))
    let L : ℕ := m * Nat.ceil (2 / a)
    ∃ (hm3 : 3 ≤ m) (hL : 0 < L) (Z : ℤ → ℤ),
      ((unifRangePMF L hL).map Z).entropy ≤ B ∧
      ∀ j : ℕ, j < m → a / 2 ≤ ‖charFn ((unifRangePMF L hL).map fun u => u + Z u) ((j : ℝ) / (m : ℝ))‖ := by
  intro m L
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hexp3 : (3 : ℝ) ≤ Real.exp ((B - Real.log 2) / a) := by
    have h1 : (1.2 : ℝ) ≤ (B - Real.log 2) / a := by rw [le_div_iff₀ ha0]; linarith
    calc (3 : ℝ) ≤ 1 + 1.2 + (1.2) ^ 2 / 2 + (1.2) ^ 3 / 6 := by norm_num
      _ ≤ Real.exp 1.2 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.2) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
      _ ≤ Real.exp ((B - Real.log 2) / a) := Real.exp_le_exp.mpr h1
  have hm3 : 3 ≤ m := Nat.le_floor hexp3
  have hmpos : 0 < m := by omega
  have hmposR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hc_ge : 2 / a ≤ (Nat.ceil (2 / a) : ℝ) := Nat.le_ceil (2 / a)
  have hc_pos : 1 ≤ Nat.ceil (2 / a) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hLpos : 0 < L := Nat.mul_pos hmpos hc_pos
  have hLposR : (0 : ℝ) < L := by exact_mod_cast hLpos
  let s : ℕ := Nat.floor (a * (L : ℝ) / (m : ℝ))
  have hs_ge1 : 1 ≤ s := by
    apply Nat.le_floor
    have h1 : a * (L : ℝ) / (m : ℝ) = a * (Nat.ceil (2 / a) : ℝ) := by
      simp only [L, Nat.cast_mul]; field_simp [hmposR.ne']
    rw [h1]
    have h2 : 2 ≤ a * (Nat.ceil (2 / a) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hc_ge ha0.le
      have hEq : a * (2 / a) = 2 := by field_simp [ha0.ne']
      linarith
    linarith
  have hsm_le : ((s * m : ℕ) : ℝ) ≤ a * (L : ℝ) := by
    have h1 : (s : ℝ) ≤ a * (L : ℝ) / (m : ℝ) := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hmposR] at h1
    simpa [Nat.cast_mul] using h1
  have hsm_gt : a * (L : ℝ) - (m : ℝ) < ((s * m : ℕ) : ℝ) := by
    have h1 : a * (L : ℝ) / (m : ℝ) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hmposR] at h1
    simp only [Nat.cast_mul]; linarith
  have hsm_lt_L : s * m < L := by
    have hcast : ((s * m : ℕ) : ℝ) < (L : ℝ) := by nlinarith
    exact_mod_cast hcast
  -- Define `Z(u) := -(u % m)` if `0 ≤ u < s * m`, else `0`
  let Z : ℤ → ℤ := fun u => if 0 ≤ u ∧ u < ((s * m : ℕ) : ℤ) then -(u % (m : ℤ)) else 0
  let P_U := unifRangePMF L hLpos
  refine ⟨hm3, hLpos, Z, ?_, ?_⟩
  · -- Bound `H(Z) ≤ B`
    change (P_U.map Z).entropy ≤ B
    -- Support of `P_U.map Z` is `{-((m-1):ℤ), ..., -1, 0}`
    let S_nz : Finset ℤ := (Finset.Ico 1 m).image (fun r : ℕ => -(r : ℤ))
    let S_Z : Finset ℤ := insert 0 S_nz
    have hpmf_nz : ∀ r ∈ Finset.Ico 1 m, (P_U.map Z).pmf (-(r : ℤ)) = (s : ℝ) / (L : ℝ) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrm : r < m := (Finset.mem_Ico.mp hr).2
      rw [map_pmf_eq]
      let T : Finset ℤ := (Finset.range s).image (fun q : ℕ => ((q * m + r : ℕ) : ℤ))
      rw [tsum_eq_sum (s := T) fun u hu => ?_]
      · rw [Finset.sum_image (fun x _ y _ h => by
            have h1 : x * m + r = y * m + r := Int.ofNat.inj h
            have h2 : x * m = y * m := by omega
            exact Nat.eq_of_mul_eq_mul_right hmpos h2)]
        have hterm : ∀ q ∈ Finset.range s,
            (if Z ((q * m + r : ℕ) : ℤ) = -(r : ℤ) then P_U.pmf ((q * m + r : ℕ) : ℤ) else 0) =
              1 / (L : ℝ) := by
          intro q hq
          have hqs : q < s := Finset.mem_range.mp hq
          have hlt_sm : q * m + r < s * m := by nlinarith
          have hlt_L : q * m + r < L := lt_trans hlt_sm hsm_lt_L
          have hZ : Z ((q * m + r : ℕ) : ℤ) = -(r : ℤ) := by
            dsimp only [Z]
            have hc1 : (0 : ℤ) ≤ ((q * m + r : ℕ) : ℤ) ∧ ((q * m + r : ℕ) : ℤ) < ((s * m : ℕ) : ℤ) :=
              ⟨by omega, by exact_mod_cast hlt_sm⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h)]
            congr 1
            have hmod : (q * m + r) % m = r := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrm]
            exact_mod_cast hmod
          rw [hZ, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          change (if (0 : ℤ) ≤ ((q * m + r : ℕ) : ℤ) ∧ ((q * m + r : ℕ) : ℤ) < (L : ℤ) then 1 / (L : ℝ) else 0) = _
          have hc2 : (0 : ℤ) ≤ ((q * m + r : ℕ) : ℤ) ∧ ((q * m + r : ℕ) : ℤ) < (L : ℤ) :=
            ⟨by omega, by exact_mod_cast hlt_L⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hc2 h)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      · split_ifs with hZ
        · exfalso
          apply hu
          -- Since `Z u = -r ≠ 0`, `0 ≤ u < s * m` and `u % m = r`
          dsimp only [Z] at hZ
          split_ifs at hZ with hcond
          · have hmod : u % (m : ℤ) = (r : ℤ) := by omega
            have hu_nat : u.toNat < s * m := by omega
            have hq_lt : u.toNat / m < s := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            refine Finset.mem_image.mpr ⟨u.toNat / m, Finset.mem_range.mpr hq_lt, ?_⟩
            have hu0 : 0 ≤ u := hcond.1
            have hmod_nat : ((u.toNat % m : ℕ) : ℤ) = u % (m : ℤ) := by
              rw [Int.natCast_emod, Int.toNat_of_nonneg hu0]
            have hrmod : u.toNat % m = r := by omega
            have hdiv := Nat.div_add_mod u.toNat m
            have hnat : u.toNat / m * m + r = u.toNat := by linarith
            rw [hnat]
            exact Int.toNat_of_nonneg hu0
          · omega
        · rfl
    have hzero_out : ∀ z : ℤ, z ∉ S_Z → (P_U.map Z).pmf z = 0 := by
      intro z hz
      rw [map_pmf_eq]
      have hall : ∀ u : ℤ, (if Z u = z then P_U.pmf u else 0) = 0 := by
        intro u; split_ifs with hZu
        · exfalso; apply hz
          dsimp only [Z] at hZu
          split_ifs at hZu with hcond
          · by_cases hmod0 : u % (m : ℤ) = 0
            · rw [← hZu, hmod0, neg_zero]; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              have hm_posZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hmpos
              have hmod_nn : 0 ≤ u % (m : ℤ) := Int.emod_nonneg u hm_posZ.ne'
              have hmod_lt : u % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos u hm_posZ
              refine Finset.mem_image.mpr ⟨(u % (m : ℤ)).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · rw [← hZu]; exact Finset.mem_insert_self _ _
        · rfl
      simp_rw [hall]; exact tsum_zero
    -- Compute `H(Z)` on `S_Z = insert 0 S_nz`
    let α : ℝ := ((s : ℝ) * ((m : ℝ) - 1)) / (L : ℝ)
    have hα_pos : 0 < α := by
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
        linarith
      have hsposR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      positivity
    have hα_lt_a : α < a := by
      dsimp only [α]
      rw [div_lt_iff₀ hLposR]
      have hsposR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      have h1 : (s : ℝ) * ((m : ℝ) - 1) < (s : ℝ) * (m : ℝ) := by linarith
      have h2 : (s : ℝ) * (m : ℝ) ≤ a * (L : ℝ) := by simpa [Nat.cast_mul] using hsm_le
      linarith
    have hα_lt_1 : α < 1 := lt_trans hα_lt_a (by linarith)
    have h0_not_mem : (0 : ℤ) ∉ S_nz := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨r, hr, heq⟩
      have := (Finset.mem_Ico.mp hr).1
      omega
    have hsum_nz : ∑ z ∈ S_nz, (P_U.map Z).pmf z = α := by
      rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast neg_inj.mp h)]
      rw [Finset.sum_congr rfl hpmf_nz, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      dsimp only [α]; ring
    have hpmf_0 : (P_U.map Z).pmf 0 = 1 - α := by
      have htot := (P_U.map Z).tsum_one
      rw [tsum_eq_sum (s := S_Z) hzero_out, Finset.sum_insert h0_not_mem, hsum_nz] at htot
      linarith
    -- Now `H(Z) = entTerm (1 - α) + (m - 1) * entTerm (s / L) = h₂(α) + α * log (m - 1)`
    rw [entropy_eq_finset_sum _ hzero_out, Finset.sum_insert h0_not_mem, hpmf_0]
    have hsum_ent_nz : ∑ z ∈ S_nz, entTerm ((P_U.map Z).pmf z) =
        entTerm α + α * Real.log ((m : ℝ) - 1) := by
      rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast neg_inj.mp h)]
      have hcongr : ∀ r ∈ Finset.Ico 1 m, entTerm ((P_U.map Z).pmf (-(r : ℤ))) = entTerm ((s : ℝ) / (L : ℝ)) :=
        fun r hr => by rw [hpmf_nz r hr]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hsLpos : 0 < (s : ℝ) / (L : ℝ) := by
        have hsposR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
        positivity
      have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
        linarith
      unfold entTerm
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hsLpos)),
          ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hα_pos))]
      have hdiv_eq : (s : ℝ) / (L : ℝ) = α / ((m : ℝ) - 1) := by
        dsimp only [α]; field_simp [hLposR.ne', hm1pos.ne']
      rw [hdiv_eq, Real.log_div hα_pos.ne' hm1pos.ne']
      field_simp [hm1pos.ne']
      ring
    rw [hsum_ent_nz]
    have hbin_le : entTerm (1 - α) + entTerm α ≤ Real.log 2 := by
      by_cases hhalf : α = 1 / 2
      · rw [hhalf]; have := binEnt_half; unfold binEnt at this; linarith
      · have := binEnt_lt_log_two hα_pos hα_lt_1 hhalf; unfold binEnt at this; linarith
    have hlogm : Real.log ((m : ℝ) - 1) ≤ (B - Real.log 2) / a := by
      have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        linarith
      have hm_le_exp : (m : ℝ) ≤ Real.exp ((B - Real.log 2) / a) := Nat.floor_le (Real.exp_pos _).le
      calc Real.log ((m : ℝ) - 1) ≤ Real.log (m : ℝ) := Real.log_le_log hm1pos (by linarith)
        _ ≤ Real.log (Real.exp ((B - Real.log 2) / a)) := Real.log_le_log hmposR hm_le_exp
        _ = (B - Real.log 2) / a := Real.log_exp _
    have hlogm_nn : 0 ≤ Real.log ((m : ℝ) - 1) := by
      apply Real.log_nonneg
      have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    have hα_term : α * Real.log ((m : ℝ) - 1) ≤ B - Real.log 2 := by
      calc α * Real.log ((m : ℝ) - 1) ≤ a * Real.log ((m : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hα_lt_a.le hlogm_nn
        _ ≤ a * ((B - Real.log 2) / a) := mul_le_mul_of_nonneg_left hlogm ha0.le
        _ = B - Real.log 2 := by field_simp [ha0.ne']
    linarith
  · -- Lower bound `‖q̂(j / m)‖ ≥ a / 2` for all `0 ≤ j < m`
    intro j hj
    change a / 2 ≤ ‖charFn (P_U.map fun u => u + Z u) ((j : ℝ) / (m : ℝ))‖
    -- Express `charFn (P_U.map (fun u => u + Z u)) (j/m) = (1/L) ∑_{u < L} e^{2π i (j/m) (u + Z u)}`
    have hchar_eq : charFn (P_U.map fun u => u + Z u) ((j : ℝ) / (m : ℝ)) =
        (1 / (L : ℂ)) * ∑ u ∈ Finset.range L,
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (m : ℝ) : ℝ) : ℂ) * (((u : ℤ) + Z (u : ℤ) : ℤ) : ℂ)) := by
      let S_img := (Finset.range L).image (fun u : ℕ => (u : ℤ) + Z (u : ℤ))
      have hqzero : ∀ x : ℤ, x ∉ S_img → (P_U.map fun u => u + Z u).pmf x = 0 := by
        intro x hx
        rw [map_pmf_eq]
        have hall : ∀ u : ℤ, (if u + Z u = x then P_U.pmf u else 0) = 0 := by
          intro u; split_ifs with hux
          · change (if (0 : ℤ) ≤ u ∧ u < (L : ℤ) then 1 / (L : ℝ) else 0) = 0
            split_ifs with hcond
            · exfalso
              exact hx (Finset.mem_image.mpr ⟨u.toNat, Finset.mem_range.mpr (by omega), by
                have hu : (u.toNat : ℤ) = u := by omega
                rwa [hu]⟩)
            · rfl
          · rfl
        simp_rw [hall]; exact tsum_zero
      rw [charFn_eq_finset_sum _ hqzero]
      have hq_pmf : ∀ x : ℤ, (P_U.map fun u => u + Z u).pmf x =
          ∑ u ∈ Finset.range L, if (u : ℤ) + Z (u : ℤ) = x then 1 / (L : ℝ) else 0 := by
        intro x
        rw [map_pmf_eq]
        rw [tsum_eq_sum (s := (Finset.range L).image (fun n : ℕ => (n : ℤ))) fun u hu => by
          split_ifs
          · change (if (0 : ℤ) ≤ u ∧ u < (L : ℤ) then 1 / (L : ℝ) else 0) = 0
            split_ifs with hcond
            · exfalso
              exact hu (Finset.mem_image.mpr ⟨u.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hcond.1⟩)
            · rfl
          · rfl]
        rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hlt : u < L := Finset.mem_range.mp hu
        have hcond : (0 : ℤ) ≤ (u : ℤ) ∧ (u : ℤ) < (L : ℤ) := ⟨by omega, by exact_mod_cast hlt⟩
        split_ifs
        · change (if (0 : ℤ) ≤ (u : ℤ) ∧ (u : ℤ) < (L : ℤ) then 1 / (L : ℝ) else 0) = 1 / (L : ℝ)
          rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
        · rfl
      simp_rw [hq_pmf]
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hmem : (u : ℤ) + Z (u : ℤ) ∈ S_img := Finset.mem_image.mpr ⟨u, hu, rfl⟩
      rw [Finset.sum_eq_single ((u : ℤ) + Z (u : ℤ))]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
    rw [hchar_eq]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.cast_zero, zero_div, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hLpos.ne'), norm_one]
      linarith
    · -- For `1 ≤ j < m`: split `0..L-1` into `0..sm-1` (where `u + Z u ∈ mℤ`, exp = 1)
      -- and `sm..L-1` (where `u + Z u = u` and `m ∣ (L - sm)`, so geometric sum vanishes)
      have hsplit : ∑ u ∈ Finset.range L,
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (m : ℝ) : ℝ) : ℂ) * (((u : ℤ) + Z (u : ℤ) : ℤ) : ℂ)) =
          ((s * m : ℕ) : ℂ) := by
        rw [Finset.range_eq_Ico]
        rw [← Finset.sum_Ico_consecutive (f := fun u : ℕ =>
          Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (m : ℝ) : ℝ) : ℂ) * (((u : ℤ) + Z (u : ℤ) : ℤ) : ℂ)))
          (Nat.zero_le (s * m)) hsm_lt_L.le]
        have hpart1 : ∑ u ∈ Finset.Ico 0 (s * m),
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (m : ℝ) : ℝ) : ℂ) * (((u : ℤ) + Z (u : ℤ) : ℤ) : ℂ)) =
            ((s * m : ℕ) : ℂ) := by
          have h1 : ∀ u ∈ Finset.Ico 0 (s * m),
              Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (m : ℝ) : ℝ) : ℂ) * (((u : ℤ) + Z (u : ℤ) : ℤ) : ℂ)) = 1 := by
            intro u hu
            have hlt : u < s * m := (Finset.mem_Ico.mp hu).2
            have hcond : (0 : ℤ) ≤ (u : ℤ) ∧ (u : ℤ) < ((s * m : ℕ) : ℤ) :=
              ⟨by omega, by exact_mod_cast hlt⟩
            have hZ : Z (u : ℤ) = -((u : ℤ) % (m : ℤ)) := by
              dsimp only [Z]; rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
            rw [hZ]
            have hdiv : ((u : ℤ) + -((u : ℤ) % (m : ℤ))) = (m : ℤ) * ((u : ℤ) / (m : ℤ)) := by
              linarith [Int.mul_ediv_add_emod (u : ℤ) (m : ℤ)]
            rw [hdiv]
            have hmposC : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
            have hexp : 2 * Real.pi * Complex.I * (((j : ℝ) / (m : ℝ) : ℝ) : ℂ) * (((m : ℤ) * ((u : ℤ) / (m : ℤ)) : ℤ) : ℂ) =
                ((j : ℤ) * ((u : ℤ) / (m : ℤ)) : ℤ) * (2 * Real.pi * Complex.I) := by
              push_cast; field_simp [hmposC]
            rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, mul_one]
        have hpart2 : ∑ u ∈ Finset.Ico (s * m) L,
            Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (m : ℝ) : ℝ) : ℂ) * (((u : ℤ) + Z (u : ℤ) : ℤ) : ℂ)) = 0 := by
          let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (m : ℝ) : ℝ) : ℂ))
          have hζ_ne : ζ ≠ 1 := by
            intro heq
            rw [Complex.exp_eq_one_iff] at heq
            rcases heq with ⟨n, hn⟩
            have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
            have heqc : (((j : ℝ) / (m : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
              apply mul_left_cancel₀ h2pi
              simpa [mul_comm, mul_left_comm, mul_assoc] using hn
            have heqr : (j : ℝ) / (m : ℝ) = (n : ℝ) := Complex.ofReal_injective (by simpa using heqc)
            have hjpos : (0 : ℝ) < j := by exact_mod_cast (Nat.pos_of_ne_zero hj0)
            have hlt1 : (j : ℝ) / (m : ℝ) < 1 := (div_lt_one hmposR).mpr (by exact_mod_cast hj)
            have hgt0 : (0 : ℝ) < (j : ℝ) / (m : ℝ) := by positivity
            have hn_gt0 : (0 : ℤ) < n := by exact_mod_cast (heqr ▸ hgt0)
            have hn_lt1 : n < (1 : ℤ) := by exact_mod_cast (heqr ▸ hlt1)
            omega
          have hterm : ∀ u ∈ Finset.Ico (s * m) L,
              Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) / (m : ℝ) : ℝ) : ℂ) * (((u : ℤ) + Z (u : ℤ) : ℤ) : ℂ)) =
                ζ ^ u := by
            intro u hu
            have hge : s * m ≤ u := (Finset.mem_Ico.mp hu).1
            have hnot : ¬ ((0 : ℤ) ≤ (u : ℤ) ∧ (u : ℤ) < ((s * m : ℕ) : ℤ)) := by omega
            have hZ : Z (u : ℤ) = 0 := by
              dsimp only [Z]; rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)]
            rw [hZ, add_zero]
            dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
          rw [Finset.sum_congr rfl hterm]
          -- Shift `u = s * m + t` for `t < L - s * m`, where `m ∣ (L - s * m)`
          rw [Finset.sum_Ico_eq_sum_range]
          have hshift : ∀ t : ℕ, ζ ^ (s * m + t) = ζ ^ (s * m) * ζ ^ t := fun t => pow_add ζ _ _
          simp_rw [hshift, ← Finset.mul_sum, geom_sum_eq hζ_ne]
          have hpow1 : ζ ^ (L - s * m) = 1 := by
            dsimp only [ζ]
            rw [← Complex.exp_nat_mul]
            have hdvd : L - s * m = (Nat.ceil (2 / a) - s) * m := by
              dsimp only [L]
              rw [Nat.sub_mul, mul_comm]
            rw [hdvd]
            have hmposC : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
            have hexp : (((Nat.ceil (2 / a) - s) * m : ℕ) : ℂ) *
                (2 * Real.pi * Complex.I * (((j : ℝ) / (m : ℝ) : ℝ) : ℂ)) =
                ((((Nat.ceil (2 / a) - s) * j : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast; field_simp [hmposC]
            rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
          rw [hpow1, sub_self, zero_div, mul_zero]
        rw [hpart1, hpart2, add_zero]
      rw [hsplit, norm_mul, norm_div, norm_one, Complex.norm_natCast, Complex.norm_natCast,
          one_div_mul_eq_div]
      -- `s * m / L > a - m / L ≥ a / 2`
      have hm_div_L : (m : ℝ) / (L : ℝ) ≤ a / 2 := by
        have hEq : (m : ℝ) / (L : ℝ) = 1 / (Nat.ceil (2 / a) : ℝ) := by
          simp only [L, Nat.cast_mul]; field_simp [hmposR.ne']
        rw [hEq, div_le_div_iff₀ (by positivity) (by norm_num)]
        have := mul_le_mul_of_nonneg_left hc_ge ha0.le
        have h2 : a * (2 / a) = 2 := by field_simp [ha0.ne']
        linarith
      have hdiv_gt : a - (m : ℝ) / (L : ℝ) < ((s * m : ℕ) : ℝ) / (L : ℝ) := by
        rw [show a - (m : ℝ) / (L : ℝ) = (a * (L : ℝ) - (m : ℝ)) / (L : ℝ) by field_simp [hLposR.ne']]
        rw [div_lt_div_iff_of_pos_right hLposR]
        linarith
      linarith

end ProperGAPAndChang

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
