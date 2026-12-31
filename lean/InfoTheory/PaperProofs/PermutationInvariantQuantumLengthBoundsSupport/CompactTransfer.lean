module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.RacahAndCdC
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.CertDualAndCeiling
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.LegendreLaplace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Compact-Window Discrete-to-Continuous Transfer (Steps 2–3 of Theorem 2)

Formally proves Steps 2–3 of Theorem 2 (`thm:asymptotic`) of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*,
discharging the compact-window bulk/tail transfer bounds (`eq:inner_ptwise` and
`eq:unif_compact`) for the concrete continuous Hankel pair `(HCont, hCont)` of Lemma 1:
- **Part A:** Concrete continuous profiles `G0Cont`, `G1Cont`, `HCont`, `hCont`, Bessel
  derivative identities (`J₀' = -J₁`, `(w J₁)' = w J₀`), two-fold integration-by-parts
  `O((1 + v^2)^{-1})` decay, global Lipschitzness of `HCont`, and `O(V^{-2})` continuous
  Hankel tail bound.
- **Part B:** Pointwise Racah bound `|P_a(x_{L'})| ≤ 1` (from Krein positivity),
  discrete `D_a` / `D_a^2` summation-by-parts bounds, and Step 2 `O(d^{-2/5})` discrete
  tail bound (`eq:tail_bnd`).
- **Part C:** Step 3 bulk convergence (`eq:G0_conv`, `eq:G1_conv`, `eq:inner_ptwise`,
  `eq:unif_compact`) via `lem_elem_racah_part1`/`part2` and Riemann-sum bounds.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset MeasureTheory

/-! ### Part A: Concrete Continuous Hankel Pair `(HCont, hCont)` and Decay/Lipschitz Bounds -/

/-- Continuous radial transforms `G₀(v)` and `G₁(v)` (`lem:cert_dual`). -/
def G0Cont (v : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, 2 * r * alphaProfile r * besselJ0 (2 * r * v)

def G1Cont (v : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, 2 * r ^ 2 * betaProfile r * besselJ1 (2 * r * v)

/-- Continuous dual test function `H(v) = G₀(v)^2 + G₁(v)^2`. -/
def HCont (v : ℝ) : ℝ :=
  G0Cont v ^ 2 + G1Cont v ^ 2

/-- Continuous two-dimensional Hankel transform `h(u) = ∫_0^∞ 2 v H(v) J₀(2 u v) dv`. -/
def hCont (u : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), 2 * v * HCont v * besselJ0 (2 * u * v)

lemma abs_besselJ0_le_one (x : ℝ) : |besselJ0 x| ≤ 1 := by
  unfold besselJ0
  rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hle : |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ)| ≤ 1 * |Real.pi - 0| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi) (C := 1)
        (f := fun θ => Real.cos (x * Real.cos θ)) (fun θ _ => by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [one_mul, sub_zero, abs_of_pos Real.pi_pos] at hle
  calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ)|
      ≤ (1 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := one_div_mul_cancel Real.pi_pos.ne'

lemma abs_besselJ1_le_one (x : ℝ) : |besselJ1 x| ≤ 1 := by
  unfold besselJ1
  rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hle : |∫ θ in (0 : ℝ)..Real.pi, Real.sin (x * Real.cos θ) * Real.cos θ| ≤ 1 * |Real.pi - 0| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi) (C := 1)
        (f := fun θ => Real.sin (x * Real.cos θ) * Real.cos θ) (fun θ _ => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |Real.sin (x * Real.cos θ)| * |Real.cos θ|
              ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
            _ = 1 := one_mul 1)
  rw [one_mul, sub_zero, abs_of_pos Real.pi_pos] at hle
  calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, Real.sin (x * Real.cos θ) * Real.cos θ|
      ≤ (1 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 := one_div_mul_cancel Real.pi_pos.ne'

lemma besselJ0_lipschitz (x y : ℝ) : |besselJ0 x - besselJ0 y| ≤ |x - y| := by
  unfold besselJ0
  rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hint_x : IntervalIntegrable (fun θ => Real.cos (x * Real.cos θ)) volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint_y : IntervalIntegrable (fun θ => Real.cos (y * Real.cos θ)) volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← intervalIntegral.integral_sub hint_x hint_y]
  have hle : |∫ θ in (0 : ℝ)..Real.pi, (Real.cos (x * Real.cos θ) - Real.cos (y * Real.cos θ))| ≤
      |x - y| * |Real.pi - 0| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi) (C := |x - y|)
        (f := fun θ => Real.cos (x * Real.cos θ) - Real.cos (y * Real.cos θ)) (fun θ _ => by
          rw [Real.norm_eq_abs]
          calc |Real.cos (x * Real.cos θ) - Real.cos (y * Real.cos θ)|
              ≤ |x * Real.cos θ - y * Real.cos θ| := Real.abs_cos_sub_cos_le _ _
            _ = |x - y| * |Real.cos θ| := by rw [← sub_mul, abs_mul]
            _ ≤ |x - y| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |x - y| := mul_one _)
  rw [sub_zero, abs_of_pos Real.pi_pos] at hle
  calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, (Real.cos (x * Real.cos θ) - Real.cos (y * Real.cos θ))|
      ≤ (1 / Real.pi) * (|x - y| * Real.pi) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = |x - y| := by field_simp

lemma besselJ1_lipschitz (x y : ℝ) : |besselJ1 x - besselJ1 y| ≤ |x - y| := by
  unfold besselJ1
  rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hint_x : IntervalIntegrable (fun θ => Real.sin (x * Real.cos θ) * Real.cos θ) volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint_y : IntervalIntegrable (fun θ => Real.sin (y * Real.cos θ) * Real.cos θ) volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← intervalIntegral.integral_sub hint_x hint_y]
  have hle : |∫ θ in (0 : ℝ)..Real.pi,
      (Real.sin (x * Real.cos θ) * Real.cos θ - Real.sin (y * Real.cos θ) * Real.cos θ)| ≤
      |x - y| * |Real.pi - 0| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi) (C := |x - y|)
        (f := fun θ => Real.sin (x * Real.cos θ) * Real.cos θ - Real.sin (y * Real.cos θ) * Real.cos θ)
        (fun θ _ => by
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
          calc |Real.sin (x * Real.cos θ) - Real.sin (y * Real.cos θ)| * |Real.cos θ|
              ≤ |x * Real.cos θ - y * Real.cos θ| * 1 :=
                mul_le_mul (Real.abs_sin_sub_sin_le _ _) (Real.abs_cos_le_one _) (abs_nonneg _) (abs_nonneg _)
            _ = |x - y| * |Real.cos θ| := by rw [mul_one, ← sub_mul, abs_mul]
            _ ≤ |x - y| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |x - y| := mul_one _)
  rw [sub_zero, abs_of_pos Real.pi_pos] at hle
  calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin (x * Real.cos θ) * Real.cos θ - Real.sin (y * Real.cos θ) * Real.cos θ)|
      ≤ (1 / Real.pi) * (|x - y| * Real.pi) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = |x - y| := by field_simp

@[fun_prop]
lemma continuous_besselJ0 : Continuous besselJ0 :=
  Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε, hε, fun y hy => (besselJ0_lipschitz y x).trans_lt hy⟩

@[fun_prop]
lemma continuous_besselJ1 : Continuous besselJ1 :=
  Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε, hε, fun y hy => (besselJ1_lipschitz y x).trans_lt hy⟩

@[fun_prop]
lemma continuous_alphaProfile : Continuous alphaProfile := by
  unfold alphaProfile; fun_prop

@[fun_prop]
lemma continuous_betaProfile : Continuous betaProfile := by
  unfold betaProfile; fun_prop

/-- Derivative identity `J₀'(w) = -J₁(w)`. -/
lemma hasDerivAt_besselJ0 (w : ℝ) : HasDerivAt besselJ0 (-besselJ1 w) w := by
  have h1 : HasDerivAt (fun t => ∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ))
      (∫ θ in (0 : ℝ)..Real.pi, -(Real.sin (w * Real.cos θ) * Real.cos θ)) w := by
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t θ => Real.cos (t * Real.cos θ))
      (F' := fun t θ => -(Real.sin (t * Real.cos θ) * Real.cos θ))
      (bound := fun _ => (1 : ℝ))
      (s := Set.Ioo (w - 1) (w + 1)) (a := (0 : ℝ)) (b := Real.pi)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun t => (Continuous.aestronglyMeasurable (by fun_prop)))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun θ _ t _ => by
        rw [Real.norm_eq_abs, abs_neg, abs_mul]
        calc |Real.sin (t * Real.cos θ)| * |Real.cos θ|
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun θ _ t _ => by
        have hd : HasDerivAt (fun s => Real.cos (s * Real.cos θ))
            (-Real.sin (t * Real.cos θ) * (1 * Real.cos θ)) t :=
          (Real.hasDerivAt_cos _).comp t ((hasDerivAt_id t).mul_const (Real.cos θ))
        simpa [mul_assoc, neg_mul] using hd)
    exact h.2
  have h2 := h1.const_mul (1 / Real.pi)
  have heq : (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, -(Real.sin (w * Real.cos θ) * Real.cos θ)) =
      -besselJ1 w := by
    rw [intervalIntegral.integral_neg]; unfold besselJ1; ring
  rw [heq] at h2
  exact h2

/-- Derivative identity `(w J₁(w))' = w J₀(w)`. -/
lemma hasDerivAt_mul_besselJ1 (w : ℝ) :
    HasDerivAt (fun t => t * besselJ1 t) (w * besselJ0 w) w := by
  have h1 : HasDerivAt (fun t => ∫ θ in (0 : ℝ)..Real.pi, Real.sin (t * Real.cos θ) * Real.cos θ)
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ) * Real.cos θ ^ 2) w := by
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t θ => Real.sin (t * Real.cos θ) * Real.cos θ)
      (F' := fun t θ => Real.cos (t * Real.cos θ) * Real.cos θ ^ 2)
      (bound := fun _ => (1 : ℝ))
      (s := Set.Ioo (w - 1) (w + 1)) (a := (0 : ℝ)) (b := Real.pi)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun t => (Continuous.aestronglyMeasurable (by fun_prop)))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun θ _ t _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hsq : |Real.cos θ| ^ 2 ≤ 1 := by
          have := Real.abs_cos_le_one θ; nlinarith [abs_nonneg (Real.cos θ)]
        calc |Real.cos (t * Real.cos θ)| * |Real.cos θ| ^ 2
            ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) hsq (by positivity) (by norm_num)
          _ = 1 := one_mul 1)
      (intervalIntegrable_const (μ := volume))
      (Filter.Eventually.of_forall fun θ _ t _ => by
        have hd : HasDerivAt (fun s => Real.sin (s * Real.cos θ) * Real.cos θ)
            ((Real.cos (t * Real.cos θ) * (1 * Real.cos θ)) * Real.cos θ) t :=
          ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).mul_const (Real.cos θ))).mul_const _
        convert hd using 1; ring)
    exact h.2
  have hJ1 : HasDerivAt besselJ1
      ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ) * Real.cos θ ^ 2) w :=
    h1.const_mul (1 / Real.pi)
  have hprod : HasDerivAt (fun t => t * besselJ1 t)
      (1 * besselJ1 w + w * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ) * Real.cos θ ^ 2)) w :=
    (hasDerivAt_id w).fun_mul hJ1
  -- Integration by parts in `θ`: `∫_0^π (sin(w cos θ) cos θ - w cos(w cos θ) sin² θ) dθ = 0`.
  have hibp : (∫ θ in (0 : ℝ)..Real.pi,
      (Real.sin (w * Real.cos θ) * Real.cos θ - w * Real.cos (w * Real.cos θ) * Real.sin θ ^ 2)) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ => Real.sin (w * Real.cos θ) * Real.sin θ)
      (f' := fun θ => Real.sin (w * Real.cos θ) * Real.cos θ -
        w * Real.cos (w * Real.cos θ) * Real.sin θ ^ 2)
      (a := 0) (b := Real.pi)
      (fun θ _ => by
        have hd1 : HasDerivAt (fun s => Real.sin (w * Real.cos s))
            (Real.cos (w * Real.cos θ) * (w * (-Real.sin θ))) θ :=
          (Real.hasDerivAt_sin _).comp θ ((Real.hasDerivAt_cos θ).const_mul w)
        have hd := hd1.mul (Real.hasDerivAt_sin θ)
        convert hd using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [Real.sin_pi, Real.sin_zero, mul_zero, sub_zero] at hftc
    exact hftc
  have heq : 1 * besselJ1 w +
      w * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ) * Real.cos θ ^ 2) =
      w * besselJ0 w := by
    unfold besselJ1 besselJ0
    have hint1 : IntervalIntegrable (fun θ => Real.sin (w * Real.cos θ) * Real.cos θ) volume 0 Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint2 : IntervalIntegrable (fun θ => w * (Real.cos (w * Real.cos θ) * Real.cos θ ^ 2)) volume 0 Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint3 : IntervalIntegrable (fun θ => Real.sin (w * Real.cos θ) * Real.cos θ -
        w * Real.cos (w * Real.cos θ) * Real.sin θ ^ 2) volume 0 Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint4 : IntervalIntegrable (fun θ => w * Real.cos (w * Real.cos θ)) volume 0 Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hcomb :
        (∫ θ in (0 : ℝ)..Real.pi, Real.sin (w * Real.cos θ) * Real.cos θ) +
        w * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ) * Real.cos θ ^ 2) =
        w * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hint1 hint2]
      have hsub :
          (∫ θ in (0 : ℝ)..Real.pi, (Real.sin (w * Real.cos θ) * Real.cos θ +
            w * (Real.cos (w * Real.cos θ) * Real.cos θ ^ 2))) -
          (∫ θ in (0 : ℝ)..Real.pi, w * Real.cos (w * Real.cos θ)) = 0 := by
        rw [← intervalIntegral.integral_sub (hint1.add hint2) hint4]
        have hpt : ∀ θ, (Real.sin (w * Real.cos θ) * Real.cos θ +
            w * (Real.cos (w * Real.cos θ) * Real.cos θ ^ 2)) - w * Real.cos (w * Real.cos θ) =
            Real.sin (w * Real.cos θ) * Real.cos θ - w * Real.cos (w * Real.cos θ) * Real.sin θ ^ 2 := by
          intro θ
          have hsc : Real.cos θ ^ 2 - 1 = -Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
          calc Real.sin (w * Real.cos θ) * Real.cos θ +
                w * (Real.cos (w * Real.cos θ) * Real.cos θ ^ 2) - w * Real.cos (w * Real.cos θ)
              = Real.sin (w * Real.cos θ) * Real.cos θ + w * Real.cos (w * Real.cos θ) * (Real.cos θ ^ 2 - 1) := by ring
            _ = Real.sin (w * Real.cos θ) * Real.cos θ + w * Real.cos (w * Real.cos θ) * (-Real.sin θ ^ 2) := by rw [hsc]
            _ = Real.sin (w * Real.cos θ) * Real.cos θ - w * Real.cos (w * Real.cos θ) * Real.sin θ ^ 2 := by ring
        simp_rw [hpt]
        exact hibp
      linarith
    calc 1 * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin (w * Real.cos θ) * Real.cos θ) +
          w * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ) * Real.cos θ ^ 2)
        = (1 / Real.pi) * ((∫ θ in (0 : ℝ)..Real.pi, Real.sin (w * Real.cos θ) * Real.cos θ) +
          w * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ) * Real.cos θ ^ 2)) := by ring
      _ = (1 / Real.pi) * (w * (∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ))) := by rw [hcomb]
      _ = w * ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (w * Real.cos θ)) := by ring
  rw [heq] at hprod
  exact hprod

/-! ### Decay and Lipschitz Bounds for `G0Cont`, `G1Cont`, `HCont`, `hCont` -/

lemma abs_alphaProfile_le (r : ℝ) : |alphaProfile r| ≤ 25 := by
  unfold alphaProfile a2Param a3Param
  set s := max 0 (1 - (r / rho0) ^ 2)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg (r / rho0)])
  rw [abs_of_nonneg (by nlinarith [sq_nonneg s])]
  nlinarith [sq_nonneg s]

lemma abs_betaProfile_le (r : ℝ) : |betaProfile r| ≤ 10 := by
  unfold betaProfile b2Param
  set s := max 0 (1 - r ^ 2)
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : s ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg r])
  rw [abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg s]

lemma abs_G0Cont_le_const (v : ℝ) : |G0Cont v| ≤ 50 := by
  unfold G0Cont
  have hle : |∫ r in (0 : ℝ)..1, 2 * r * alphaProfile r * besselJ0 (2 * r * v)| ≤ 50 * |(1 : ℝ) - 0| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 50)
        (f := fun r => 2 * r * alphaProfile r * besselJ0 (2 * r * v)) (fun r hr => by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg hr.1.le]
          have h1 : 2 * r * |alphaProfile r| ≤ 50 := by
            have := abs_alphaProfile_le r; nlinarith [hr.1, hr.2]
          calc 2 * r * |alphaProfile r| * |besselJ0 (2 * r * v)|
              ≤ 50 * 1 := mul_le_mul h1 (abs_besselJ0_le_one _) (abs_nonneg _) (by norm_num)
            _ = 50 := mul_one 50)
  simpa using hle

lemma abs_G1Cont_le_const (v : ℝ) : |G1Cont v| ≤ 20 := by
  unfold G1Cont
  have hle : ‖∫ r in (0 : ℝ)..1, 2 * r ^ 2 * betaProfile r * besselJ1 (2 * r * v)‖ ≤ 20 * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 20)
      (f := fun r => 2 * r ^ 2 * betaProfile r * besselJ1 (2 * r * v)) (fun r hr => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sq_nonneg r)]
        have h1 : 2 * r ^ 2 * |betaProfile r| ≤ 20 := by
          have := abs_betaProfile_le r; nlinarith [hr.1, hr.2]
        calc 2 * r ^ 2 * |betaProfile r| * |besselJ1 (2 * r * v)|
            ≤ 20 * 1 := mul_le_mul h1 (abs_besselJ1_le_one _) (abs_nonneg _) (by norm_num)
          _ = 20 := mul_one 20)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  exact hle

/-- Two-fold IBP decay `|G0Cont v| ≤ 1000 / v^2` for `v > 0`. -/
lemma abs_G0Cont_decay {v : ℝ} (hv : 0 < v) : |G0Cont v| ≤ 1000 / v ^ 2 := by
  have hrho_pos : 0 < rho0 := by unfold rho0; norm_num
  have hrho_lt1 : rho0 < 1 := by unfold rho0; norm_num
  -- Split `G0Cont v` at `rho0` since `alphaProfile r = 0` for `r ≥ rho0`.
  have hcont_alpha : Continuous alphaProfile := by unfold alphaProfile; fun_prop
  have hG0_split : G0Cont v = ∫ r in (0 : ℝ)..rho0,
      2 * r * ((1 - (r / rho0) ^ 2) ^ 2 * (a2Param + a3Param * (1 - (r / rho0) ^ 2))) *
        besselJ0 (2 * r * v) := by
    unfold G0Cont
    have hint1 : IntervalIntegrable (fun r => 2 * r * alphaProfile r * besselJ0 (2 * r * v)) volume 0 rho0 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint2 : IntervalIntegrable (fun r => 2 * r * alphaProfile r * besselJ0 (2 * r * v)) volume rho0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hzero : ∫ r in rho0..1, 2 * r * alphaProfile r * besselJ0 (2 * r * v) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun r hr => by
        rw [Set.uIcc_of_le hrho_lt1.le] at hr
        have hge1 : 1 ≤ (r / rho0) ^ 2 := by
          have h1 : 1 ≤ r / rho0 := (one_le_div hrho_pos).mpr hr.1
          nlinarith
        have hmax : max 0 (1 - (r / rho0) ^ 2) = 0 := max_eq_left (by linarith)
        simp [alphaProfile, hmax])]
      exact intervalIntegral.integral_zero
    rw [hzero, add_zero]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hrho_pos.le] at hr
    have hle1 : (r / rho0) ^ 2 ≤ 1 := by
      have h1 : r / rho0 ≤ 1 := (div_le_one hrho_pos).mpr hr.2
      have h0 : 0 ≤ r / rho0 := div_nonneg hr.1 hrho_pos.le
      nlinarith
    have hmax : max 0 (1 - (r / rho0) ^ 2) = 1 - (r / rho0) ^ 2 := max_eq_right (by linarith)
    simp [alphaProfile, hmax]
  -- Define smooth polynomial `p(r) = (1 - (r/ρ₀)²)² (a₂ + a₃ (1 - (r/ρ₀)²))` and its derivatives.
  let p : ℝ → ℝ := fun r => (1 - (r / rho0) ^ 2) ^ 2 * (a2Param + a3Param * (1 - (r / rho0) ^ 2))
  let p' : ℝ → ℝ := fun r =>
    -(2 * r / rho0 ^ 2) * (1 - (r / rho0) ^ 2) * (2 * a2Param + 3 * a3Param * (1 - (r / rho0) ^ 2))
  let q : ℝ → ℝ := fun r => r * p' r
  let q' : ℝ → ℝ := fun r =>
    -(2 / rho0 ^ 2) * (
      2 * r * (1 - (r / rho0) ^ 2) * (2 * a2Param + 3 * a3Param * (1 - (r / rho0) ^ 2)) -
      (2 * r ^ 3 / rho0 ^ 2) * (2 * a2Param + 6 * a3Param * (1 - (r / rho0) ^ 2)))
  have hp_deriv : ∀ r, HasDerivAt p (p' r) r := by
    intro r
    have hs : HasDerivAt (fun t => 1 - (t / rho0) ^ 2) (-(2 * r / rho0 ^ 2)) r := by
      have h1 : HasDerivAt (fun t => (t / rho0) ^ 2) (2 * (r / rho0) ^ 1 * (1 / rho0)) r :=
        ((hasDerivAt_id' r).div_const rho0).fun_pow 2
      have h2 := (hasDerivAt_const r (1 : ℝ)).fun_sub h1
      convert h2 using 1; field_simp; ring
    have h := (hs.fun_pow 2).fun_mul ((hasDerivAt_const r a2Param).fun_add (hs.const_mul a3Param))
    convert h using 1; dsimp [p']; ring
  have hq_deriv : ∀ r, HasDerivAt q (q' r) r := by
    intro r
    have hs : HasDerivAt (fun t => 1 - (t / rho0) ^ 2) (-(2 * r / rho0 ^ 2)) r := by
      have h1 : HasDerivAt (fun t => (t / rho0) ^ 2) (2 * (r / rho0) ^ 1 * (1 / rho0)) r :=
        ((hasDerivAt_id' r).div_const rho0).fun_pow 2
      have h2 := (hasDerivAt_const r (1 : ℝ)).fun_sub h1
      convert h2 using 1; field_simp; ring
    have hq_eq : q = fun t => -(2 / rho0 ^ 2) * (t ^ 2 * (1 - (t / rho0) ^ 2) *
        (2 * a2Param + 3 * a3Param * (1 - (t / rho0) ^ 2))) := by
      funext t; dsimp [q, p']; ring
    rw [hq_eq]
    have h1 := (((hasDerivAt_id' r).fun_pow 2).fun_mul hs).fun_mul
      ((hasDerivAt_const r (2 * a2Param)).fun_add (hs.const_mul (3 * a3Param)))
    have h2 := h1.const_mul (-(2 / rho0 ^ 2))
    convert h2 using 1; dsimp [q']; field_simp; ring
  -- First IBP: `∫_0^{ρ₀} 2 r p(r) J₀(2 r v) dr = -(1 / v) ∫_0^{ρ₀} q(r) J₁(2 r v) dr`.
  have hJ1_deriv : ∀ r, HasDerivAt (fun t => (t / v) * besselJ1 (2 * t * v)) (2 * r * besselJ0 (2 * r * v)) r := by
    intro r
    have hlin : HasDerivAt (fun t => 2 * t * v) (2 * v) r := by
      have := ((hasDerivAt_id' r).const_mul 2).mul_const v
      convert this using 1; ring
    have h1 := ((hasDerivAt_mul_besselJ1 (2 * r * v)).comp r hlin).const_mul (1 / (2 * v ^ 2))
    convert h1 using 1
    · funext t; dsimp [Function.comp]; field_simp
    · field_simp
  have hibp1 : G0Cont v = -(1 / v) * ∫ r in (0 : ℝ)..rho0, q r * besselJ1 (2 * r * v) := by
    rw [hG0_split]
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := p) (u' := p') (v := fun t => (t / v) * besselJ1 (2 * t * v))
      (v' := fun t => 2 * t * besselJ0 (2 * t * v)) (a := 0) (b := rho0)
      (fun r _ => hp_deriv r) (fun r _ => hJ1_deriv r)
      (Continuous.intervalIntegrable (by dsimp [p']; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hp_rho : p rho0 = 0 := by dsimp [p]; rw [div_self hrho_pos.ne']; norm_num
    have hcomm : (∫ r in (0 : ℝ)..rho0, 2 * r * p r * besselJ0 (2 * r * v)) =
        ∫ r in (0 : ℝ)..rho0, p r * (2 * r * besselJ0 (2 * r * v)) :=
      intervalIntegral.integral_congr fun r _ => by ring
    rw [hcomm, h, hp_rho]
    simp only [zero_mul, zero_div, zero_sub]
    have hpull : (∫ r in (0 : ℝ)..rho0, p' r * (r / v * besselJ1 (2 * r * v))) =
        (1 / v) * ∫ r in (0 : ℝ)..rho0, q r * besselJ1 (2 * r * v) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp [q]; ring
    rw [hpull]; ring
  -- Second IBP: `∫_0^{ρ₀} q(r) J₁(2 r v) dr = (1 / (2 v)) ∫_0^{ρ₀} q'(r) J₀(2 r v) dr`.
  have hJ0_deriv : ∀ r, HasDerivAt (fun t => -(1 / (2 * v)) * besselJ0 (2 * t * v)) (besselJ1 (2 * r * v)) r := by
    intro r
    have hlin : HasDerivAt (fun t => 2 * t * v) (2 * v) r := by
      have := ((hasDerivAt_id' r).const_mul 2).mul_const v
      convert this using 1; ring
    have h1 := ((hasDerivAt_besselJ0 (2 * r * v)).comp r hlin).const_mul (-(1 / (2 * v)))
    convert h1 using 1
    · funext t; dsimp [Function.comp]
    · field_simp
  have hibp2 : G0Cont v = -(1 / (2 * v ^ 2)) * ∫ r in (0 : ℝ)..rho0, q' r * besselJ0 (2 * r * v) := by
    rw [hibp1]
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := q) (u' := q') (v := fun t => -(1 / (2 * v)) * besselJ0 (2 * t * v))
      (v' := fun t => besselJ1 (2 * t * v)) (a := 0) (b := rho0)
      (fun r _ => hq_deriv r) (fun r _ => hJ0_deriv r)
      (Continuous.intervalIntegrable (by dsimp [q']; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hq0 : q 0 = 0 := by dsimp [q]; ring
    have hq_rho : q rho0 = 0 := by dsimp [q, p']; rw [div_self hrho_pos.ne']; norm_num
    rw [h, hq0, hq_rho]
    simp only [zero_mul, sub_zero, zero_sub]
    have hpull : (∫ r in (0 : ℝ)..rho0, q' r * (-(1 / (2 * v)) * besselJ0 (2 * r * v))) =
        -(1 / (2 * v)) * ∫ r in (0 : ℝ)..rho0, q' r * besselJ0 (2 * r * v) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [hpull]; ring
  -- Bound `|q'(r)| ≤ 2000` on `[0, rho0]`, giving `|G0Cont v| ≤ (1 / (2 v²)) * 2000 * rho0 ≤ 1000 / v²`.
  rw [hibp2, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * v ^ 2))]
  have hle : |∫ r in (0 : ℝ)..rho0, q' r * besselJ0 (2 * r * v)| ≤ 2000 * |rho0 - 0| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := rho0) (C := 2000)
        (f := fun r => q' r * besselJ0 (2 * r * v)) (fun r hr => by
          rw [Set.uIoc_of_le hrho_pos.le] at hr
          rw [Real.norm_eq_abs, abs_mul]
          have hq'_le : |q' r| ≤ 2000 := by
            dsimp [q', rho0, a2Param, a3Param]
            have hr0 : 0 ≤ r := hr.1.le
            have hr1 : r ≤ 70 / 99 := hr.2
            have hr2 : r ^ 2 ≤ (70 / 99 : ℝ) ^ 2 := by nlinarith
            set s := 1 - (r / (70 / 99)) ^ 2
            have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
            have hs1 : s ≤ 1 := by dsimp [s]; nlinarith
            have hr3 : r ^ 3 ≤ (70 / 99 : ℝ) ^ 3 := by nlinarith
            have hr3_nn : 0 ≤ r ^ 3 := by positivity
            have h2rs : 0 ≤ 2 * r * s := by positivity
            have h2rs_le : 2 * r * s ≤ 2 := by nlinarith
            have ht1' : |2 * r * s * (2 * 25 + 3 * (-18) * s)| ≤ 110 := by
              rw [abs_le]; constructor <;> nlinarith
            have hcoef : 0 ≤ 2 * r ^ 3 / (70 / 99 : ℝ) ^ 2 := by positivity
            have hcoef_le' : 2 * r ^ 3 / (70 / 99 : ℝ) ^ 2 ≤ 2 := by
              rw [div_le_iff₀ (by norm_num)]; linarith
            have ht2' : |(2 * r ^ 3 / (70 / 99) ^ 2) * (2 * 25 + 6 * (-18) * s)| ≤ 120 := by
              rw [abs_le]; constructor <;> nlinarith
            have hdiff' : |2 * r * s * (2 * 25 + 3 * (-18) * s) -
                (2 * r ^ 3 / (70 / 99) ^ 2) * (2 * 25 + 6 * (-18) * s)| ≤ 450 :=
              (abs_sub _ _).trans ((add_le_add ht1' ht2').trans (by norm_num))
            rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / (70 / 99) ^ 2)]
            have hfac : (2 / (70 / 99 : ℝ) ^ 2) ≤ 4.1 := by norm_num
            nlinarith
          calc |q' r| * |besselJ0 (2 * r * v)|
              ≤ 2000 * 1 := mul_le_mul hq'_le (abs_besselJ0_le_one _) (abs_nonneg _) (by norm_num)
            _ = 2000 := mul_one 2000)
  rw [sub_zero, abs_of_pos hrho_pos] at hle
  calc (1 / (2 * v ^ 2)) * |∫ r in (0 : ℝ)..rho0, q' r * besselJ0 (2 * r * v)|
      ≤ (1 / (2 * v ^ 2)) * (2000 * rho0) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ (1 / (2 * v ^ 2)) * 2000 := by nlinarith [hrho_lt1, show (0 : ℝ) < 1 / (2 * v ^ 2) by positivity]
    _ = 1000 / v ^ 2 := by ring

/-- Two-fold IBP decay `|G1Cont v| ≤ 1000 / v^2` for `v > 0`. -/
lemma abs_G1Cont_decay {v : ℝ} (hv : 0 < v) : |G1Cont v| ≤ 1000 / v ^ 2 := by
  have hG1_eq : G1Cont v = ∫ r in (0 : ℝ)..1,
      2 * r ^ 2 * (b2Param * (1 - r ^ 2) ^ 2) * besselJ1 (2 * r * v) := by
    unfold G1Cont
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
    have hmax : max 0 (1 - r ^ 2) = 1 - r ^ 2 := max_eq_right (by nlinarith [hr.1, hr.2])
    simp [betaProfile, hmax]
  let p : ℝ → ℝ := fun r => 2 * b2Param * r ^ 2 * (1 - r ^ 2) ^ 2
  let ψ : ℝ → ℝ := fun r => 2 * b2Param * (1 - r ^ 2) * (2 - 6 * r ^ 2)
  let ψ' : ℝ → ℝ := fun r => 2 * b2Param * (24 * r ^ 3 - 16 * r)
  have hp_deriv : ∀ r, HasDerivAt p (r * ψ r) r := by
    intro r
    have ha : HasDerivAt (fun t => t ^ 2) (2 * r ^ 1 * 1) r := (hasDerivAt_id r).fun_pow 2
    have hb : HasDerivAt (fun t => (1 - t ^ 2) ^ 2)
        (2 * (1 - r ^ 2) ^ 1 * (0 - 2 * r ^ 1 * 1)) r :=
      ((hasDerivAt_const r (1 : ℝ)).fun_sub ha).fun_pow 2
    have h2 := (ha.fun_mul hb).const_mul (2 * b2Param)
    convert h2 using 1
    · funext t; dsimp [p]; ring
    · dsimp [ψ]; ring
  have hψ_deriv : ∀ r, HasDerivAt ψ (ψ' r) r := by
    intro r
    have hsq : HasDerivAt (fun t => t ^ 2) (2 * r ^ 1 * 1) r := (hasDerivAt_id r).fun_pow 2
    have ha := (hasDerivAt_const r (1 : ℝ)).fun_sub hsq
    have hb := (hasDerivAt_const r (2 : ℝ)).fun_sub (hsq.const_mul 6)
    have h2 := (ha.fun_mul hb).const_mul (2 * b2Param)
    convert h2 using 1
    · funext t; dsimp [ψ]; ring
    · dsimp [ψ']; ring
  have hJ0_deriv : ∀ r, HasDerivAt (fun t => -(1 / (2 * v)) * besselJ0 (2 * t * v)) (besselJ1 (2 * r * v)) r := by
    intro r
    have hlin : HasDerivAt (fun t => 2 * t * v) (2 * v) r := by
      have := ((hasDerivAt_id' r).const_mul 2).mul_const v
      convert this using 1; ring
    have h1 := ((hasDerivAt_besselJ0 (2 * r * v)).comp r hlin).const_mul (-(1 / (2 * v)))
    convert h1 using 1
    · funext t; dsimp [Function.comp]
    · field_simp
  have hJ1_deriv : ∀ r, HasDerivAt (fun t => (t / (2 * v)) * besselJ1 (2 * t * v)) (r * besselJ0 (2 * r * v)) r := by
    intro r
    have hlin : HasDerivAt (fun t => 2 * t * v) (2 * v) r := by
      have := ((hasDerivAt_id' r).const_mul 2).mul_const v
      convert this using 1; ring
    have h1 := ((hasDerivAt_mul_besselJ1 (2 * r * v)).comp r hlin).const_mul (1 / (4 * v ^ 2))
    convert h1 using 1
    · funext t; dsimp [Function.comp]; field_simp; ring
    · field_simp; ring
  have hibp1 : G1Cont v = (1 / (2 * v)) * ∫ r in (0 : ℝ)..1, ψ r * (r * besselJ0 (2 * r * v)) := by
    rw [hG1_eq]
    have hcomm : (∫ r in (0 : ℝ)..1, 2 * r ^ 2 * (b2Param * (1 - r ^ 2) ^ 2) * besselJ1 (2 * r * v)) =
        ∫ r in (0 : ℝ)..1, p r * besselJ1 (2 * r * v) :=
      intervalIntegral.integral_congr fun r _ => by dsimp [p]; ring
    rw [hcomm]
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := p) (u' := fun r => r * ψ r) (v := fun t => -(1 / (2 * v)) * besselJ0 (2 * t * v))
      (v' := fun t => besselJ1 (2 * t * v)) (a := 0) (b := 1)
      (fun r _ => hp_deriv r) (fun r _ => hJ0_deriv r)
      (Continuous.intervalIntegrable (by dsimp [ψ]; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hp0 : p 0 = 0 := by dsimp [p]; norm_num
    have hp1 : p 1 = 0 := by dsimp [p]; norm_num
    rw [h, hp0, hp1]
    simp only [zero_mul, sub_zero, zero_sub]
    have hpull : (∫ r in (0 : ℝ)..1, (r * ψ r) * (-(1 / (2 * v)) * besselJ0 (2 * r * v))) =
        -(1 / (2 * v)) * ∫ r in (0 : ℝ)..1, ψ r * (r * besselJ0 (2 * r * v)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [hpull]; ring
  have hibp2 : G1Cont v = -(1 / (4 * v ^ 2)) * ∫ r in (0 : ℝ)..1, ψ' r * (r * besselJ1 (2 * r * v)) := by
    rw [hibp1]
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := ψ) (u' := ψ') (v := fun t => (t / (2 * v)) * besselJ1 (2 * t * v))
      (v' := fun t => t * besselJ0 (2 * t * v)) (a := 0) (b := 1)
      (fun r _ => hψ_deriv r) (fun r _ => hJ1_deriv r)
      (Continuous.intervalIntegrable (by dsimp [ψ']; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hψ1 : ψ 1 = 0 := by dsimp [ψ]; norm_num
    rw [h, hψ1]
    simp only [zero_mul, zero_div, zero_sub]
    have hpull : (∫ r in (0 : ℝ)..1, ψ' r * (r / (2 * v) * besselJ1 (2 * r * v))) =
        (1 / (2 * v)) * ∫ r in (0 : ℝ)..1, ψ' r * (r * besselJ1 (2 * r * v)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [hpull]; ring
  rw [hibp2, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (4 * v ^ 2))]
  have hle : ‖∫ r in (0 : ℝ)..1, ψ' r * (r * besselJ1 (2 * r * v))‖ ≤ 500 * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 500)
      (f := fun r => ψ' r * (r * besselJ1 (2 * r * v))) (fun r hr => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
        rw [Real.norm_eq_abs, abs_mul]
        have hψ'_le : |ψ' r| ≤ 500 := by
          dsimp [ψ', b2Param]; rw [abs_le]; constructor <;> nlinarith [hr.1, hr.2, sq_nonneg r]
        have hr1 : |r * besselJ1 (2 * r * v)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hr.1.le]
          calc r * |besselJ1 (2 * r * v)| ≤ 1 * 1 :=
                mul_le_mul hr.2 (abs_besselJ1_le_one _) (abs_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
        calc |ψ' r| * |r * besselJ1 (2 * r * v)| ≤ 500 * 1 :=
              mul_le_mul hψ'_le hr1 (abs_nonneg _) (by norm_num)
          _ = 500 := mul_one 500)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  calc (1 / (4 * v ^ 2)) * |∫ r in (0 : ℝ)..1, ψ' r * (r * besselJ1 (2 * r * v))|
      ≤ (1 / (4 * v ^ 2)) * 500 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 125 / v ^ 2 := by ring
    _ ≤ 1000 / v ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg v)

lemma abs_G0Cont_le (v : ℝ) : |G0Cont v| ≤ 1050 / (1 + v ^ 2) := by
  by_cases hv : v = 0
  · subst hv; simpa using (abs_G0Cont_le_const 0).trans (by norm_num)
  · have hv_abs : 0 < |v| := abs_pos.mpr hv
    have hconst := abs_G0Cont_le_const v
    have hdec : |G0Cont v| ≤ 1000 / v ^ 2 := by
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · have heven : G0Cont v = G0Cont (-v) := by
          unfold G0Cont
          refine intervalIntegral.integral_congr fun r _ => ?_
          have hj : besselJ0 (2 * r * v) = besselJ0 (2 * r * (-v)) := by
            unfold besselJ0
            refine congrArg _ (intervalIntegral.integral_congr fun θ _ => ?_)
            rw [show 2 * r * (-v) * Real.cos θ = -(2 * r * v * Real.cos θ) by ring, Real.cos_neg]
          rw [hj]
        rw [heven]
        have h := abs_G0Cont_decay (neg_pos.mpr hlt)
        simpa [neg_sq] using h
      · exact abs_G0Cont_decay hgt
    rw [le_div_iff₀ (by positivity)]
    have h1 : |G0Cont v| * v ^ 2 ≤ 1000 := (le_div_iff₀ (by positivity)).mp hdec
    nlinarith

lemma abs_G1Cont_le (v : ℝ) : |G1Cont v| ≤ 1020 / (1 + v ^ 2) := by
  by_cases hv : v = 0
  · subst hv; simpa using (abs_G1Cont_le_const 0).trans (by norm_num)
  · have hconst := abs_G1Cont_le_const v
    have hdec : |G1Cont v| ≤ 1000 / v ^ 2 := by
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · have hodd : G1Cont v = -G1Cont (-v) := by
          unfold G1Cont
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun r _ => ?_
          have hj : besselJ1 (2 * r * v) = -besselJ1 (2 * r * (-v)) := by
            unfold besselJ1
            rw [← mul_neg, ← intervalIntegral.integral_neg]
            refine congrArg _ (intervalIntegral.integral_congr fun θ _ => ?_)
            rw [show 2 * r * (-v) * Real.cos θ = -(2 * r * v * Real.cos θ) by ring, Real.sin_neg]; ring
          rw [hj]; ring
        rw [hodd, abs_neg]
        have h := abs_G1Cont_decay (neg_pos.mpr hlt)
        simpa [neg_sq] using h
      · exact abs_G1Cont_decay hgt
    rw [le_div_iff₀ (by positivity)]
    have h1 : |G1Cont v| * v ^ 2 ≤ 1000 := (le_div_iff₀ (by positivity)).mp hdec
    nlinarith

lemma G0Cont_lipschitz (v₁ v₂ : ℝ) : |G0Cont v₁ - G0Cont v₂| ≤ 100 * |v₁ - v₂| := by
  unfold G0Cont
  have hint1 : IntervalIntegrable (fun r => 2 * r * alphaProfile r * besselJ0 (2 * r * v₁)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun r => 2 * r * alphaProfile r * besselJ0 (2 * r * v₂)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hle : ‖∫ r in (0 : ℝ)..1, (2 * r * alphaProfile r * besselJ0 (2 * r * v₁) -
      2 * r * alphaProfile r * besselJ0 (2 * r * v₂))‖ ≤ (100 * |v₁ - v₂|) * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 100 * |v₁ - v₂|)
      (f := fun r => 2 * r * alphaProfile r * besselJ0 (2 * r * v₁) -
        2 * r * alphaProfile r * besselJ0 (2 * r * v₂)) (fun r hr => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hr.1.le]
        have h1 : 2 * r * |alphaProfile r| ≤ 50 := by have := abs_alphaProfile_le r; nlinarith [hr.1, hr.2]
        have h2 : |besselJ0 (2 * r * v₁) - besselJ0 (2 * r * v₂)| ≤ 2 * |v₁ - v₂| := by
          calc |besselJ0 (2 * r * v₁) - besselJ0 (2 * r * v₂)|
              ≤ |2 * r * v₁ - 2 * r * v₂| := besselJ0_lipschitz _ _
            _ = 2 * r * |v₁ - v₂| := by rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hr.1])]
            _ ≤ 2 * 1 * |v₁ - v₂| := by nlinarith [hr.2, abs_nonneg (v₁ - v₂)]
            _ = 2 * |v₁ - v₂| := by ring
        calc 2 * r * |alphaProfile r| * |besselJ0 (2 * r * v₁) - besselJ0 (2 * r * v₂)|
            ≤ 50 * (2 * |v₁ - v₂|) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
          _ = 100 * |v₁ - v₂| := by ring)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  exact hle

lemma G1Cont_lipschitz (v₁ v₂ : ℝ) : |G1Cont v₁ - G1Cont v₂| ≤ 40 * |v₁ - v₂| := by
  unfold G1Cont
  have hint1 : IntervalIntegrable (fun r => 2 * r ^ 2 * betaProfile r * besselJ1 (2 * r * v₁)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun r => 2 * r ^ 2 * betaProfile r * besselJ1 (2 * r * v₂)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hle : ‖∫ r in (0 : ℝ)..1, (2 * r ^ 2 * betaProfile r * besselJ1 (2 * r * v₁) -
      2 * r ^ 2 * betaProfile r * besselJ1 (2 * r * v₂))‖ ≤ (40 * |v₁ - v₂|) * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 40 * |v₁ - v₂|)
      (f := fun r => 2 * r ^ 2 * betaProfile r * besselJ1 (2 * r * v₁) -
        2 * r ^ 2 * betaProfile r * besselJ1 (2 * r * v₂)) (fun r hr => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg r)]
        have h1 : 2 * r ^ 2 * |betaProfile r| ≤ 20 := by have := abs_betaProfile_le r; nlinarith [hr.1, hr.2]
        have h2 : |besselJ1 (2 * r * v₁) - besselJ1 (2 * r * v₂)| ≤ 2 * |v₁ - v₂| := by
          calc |besselJ1 (2 * r * v₁) - besselJ1 (2 * r * v₂)|
              ≤ |2 * r * v₁ - 2 * r * v₂| := besselJ1_lipschitz _ _
            _ = 2 * r * |v₁ - v₂| := by rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hr.1])]
            _ ≤ 2 * 1 * |v₁ - v₂| := by nlinarith [hr.2, abs_nonneg (v₁ - v₂)]
            _ = 2 * |v₁ - v₂| := by ring
        calc 2 * r ^ 2 * |betaProfile r| * |besselJ1 (2 * r * v₁) - besselJ1 (2 * r * v₂)|
            ≤ 20 * (2 * |v₁ - v₂|) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
          _ = 40 * |v₁ - v₂| := by ring)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  exact hle

lemma HCont_lipschitz (v₁ v₂ : ℝ) : |HCont v₁ - HCont v₂| ≤ 11600 * |v₁ - v₂| := by
  unfold HCont
  have h1 : |G0Cont v₁ ^ 2 - G0Cont v₂ ^ 2| ≤ 10000 * |v₁ - v₂| := by
    rw [show G0Cont v₁ ^ 2 - G0Cont v₂ ^ 2 = (G0Cont v₁ + G0Cont v₂) * (G0Cont v₁ - G0Cont v₂) by ring, abs_mul]
    have hsum : |G0Cont v₁ + G0Cont v₂| ≤ 100 :=
      (abs_add_le _ _).trans (by linarith [abs_G0Cont_le_const v₁, abs_G0Cont_le_const v₂])
    calc |G0Cont v₁ + G0Cont v₂| * |G0Cont v₁ - G0Cont v₂|
        ≤ 100 * (100 * |v₁ - v₂|) := mul_le_mul hsum (G0Cont_lipschitz v₁ v₂) (abs_nonneg _) (by norm_num)
      _ = 10000 * |v₁ - v₂| := by ring
  have h2 : |G1Cont v₁ ^ 2 - G1Cont v₂ ^ 2| ≤ 1600 * |v₁ - v₂| := by
    rw [show G1Cont v₁ ^ 2 - G1Cont v₂ ^ 2 = (G1Cont v₁ + G1Cont v₂) * (G1Cont v₁ - G1Cont v₂) by ring, abs_mul]
    have hsum : |G1Cont v₁ + G1Cont v₂| ≤ 40 :=
      (abs_add_le _ _).trans (by linarith [abs_G1Cont_le_const v₁, abs_G1Cont_le_const v₂])
    calc |G1Cont v₁ + G1Cont v₂| * |G1Cont v₁ - G1Cont v₂|
        ≤ 40 * (40 * |v₁ - v₂|) := mul_le_mul hsum (G1Cont_lipschitz v₁ v₂) (abs_nonneg _) (by norm_num)
      _ = 1600 * |v₁ - v₂| := by ring
  calc |G0Cont v₁ ^ 2 + G1Cont v₁ ^ 2 - (G0Cont v₂ ^ 2 + G1Cont v₂ ^ 2)|
      = |(G0Cont v₁ ^ 2 - G0Cont v₂ ^ 2) + (G1Cont v₁ ^ 2 - G1Cont v₂ ^ 2)| := by ring_nf
    _ ≤ |G0Cont v₁ ^ 2 - G0Cont v₂ ^ 2| + |G1Cont v₁ ^ 2 - G1Cont v₂ ^ 2| := abs_add_le _ _
    _ ≤ 11600 * |v₁ - v₂| := by linarith

lemma continuous_HCont : Continuous HCont :=
  Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε / 11600, by positivity, fun y hy => by
      calc |HCont y - HCont x| ≤ 11600 * |y - x| := HCont_lipschitz y x
        _ < 11600 * (ε / 11600) := mul_lt_mul_of_pos_left hy (by norm_num)
        _ = ε := by ring⟩

lemma HCont_nonneg (v : ℝ) : 0 ≤ HCont v := by unfold HCont; positivity

lemma HCont_decay (v : ℝ) : HCont v ≤ 2200000 / (1 + v ^ 2) ^ 2 := by
  unfold HCont
  have h0 : G0Cont v ^ 2 ≤ (1050 / (1 + v ^ 2)) ^ 2 := by
    rw [← sq_abs (G0Cont v)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_G0Cont_le v) 2
  have h1 : G1Cont v ^ 2 ≤ (1020 / (1 + v ^ 2)) ^ 2 := by
    rw [← sq_abs (G1Cont v)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_G1Cont_le v) 2
  rw [div_pow] at h0 h1
  have hden : 0 < (1 + v ^ 2) ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have h0' := (le_div_iff₀ hden).mp h0
  have h1' := (le_div_iff₀ hden).mp h1
  nlinarith

/-- Continuous Hankel tail bound: for every `u ∈ ℝ` and `V ≥ 0`,
`|hCont u - ∫_0^V 2 v HCont v J₀(2 u v) dv| ≤ 2200000 / (1 + V^2)`. -/
lemma hCont_tail_bound (u V : ℝ) (hV : 0 ≤ V) :
    |hCont u - ∫ v in (0 : ℝ)..V, 2 * v * HCont v * besselJ0 (2 * u * v)| ≤
      2200000 / (1 + V ^ 2) := by
  let g : ℝ → ℝ := fun v => 2 * v * HCont v * besselJ0 (2 * u * v)
  let dom : ℝ → ℝ := fun v => 2200000 * (2 * v / (1 + v ^ 2) ^ 2)
  let Fdom : ℝ → ℝ := fun v => -(2200000 * (1 + v ^ 2)⁻¹)
  have hFdom_deriv : ∀ v : ℝ, HasDerivAt Fdom (dom v) v := by
    intro v
    have hden : HasDerivAt (fun t => 1 + t ^ 2) (2 * v) v := by
      have h := (hasDerivAt_const v (1 : ℝ)).fun_add ((hasDerivAt_id' v).fun_pow 2)
      convert h using 1; ring
    have hinv := (hden.inv (by positivity : (1 + v ^ 2) ≠ 0)).const_mul (2200000 : ℝ)
    convert hinv.neg using 1
    dsimp [dom]; ring
  have hFdom_tendsto : Filter.Tendsto Fdom Filter.atTop (nhds 0) := by
    have h1sq : Filter.Tendsto (fun v : ℝ => 1 + v ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun x => by dsimp [id]; nlinarith [sq_nonneg (x - 1 / 2)]) Filter.tendsto_id
    have hlim : Filter.Tendsto (fun v : ℝ => (1 + v ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      Filter.Tendsto.inv_tendsto_atTop h1sq
    have h2 := (hlim.const_mul (2200000 : ℝ)).neg
    simpa [Fdom] using h2
  have hFdom_cont : Continuous Fdom := by
    dsimp [Fdom]
    exact Continuous.neg (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun x => by positivity)))
  have hdom_int : IntegrableOn dom (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg
      hFdom_cont.continuousWithinAt
      (fun v _ => hFdom_deriv v)
      (fun v hv => by dsimp [dom]; have hv0 : 0 < v := hv; positivity)
      hFdom_tendsto
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    refine hdom_int.mono' (Continuous.aestronglyMeasurable (by
      dsimp [g]; exact (((continuous_const.mul continuous_id).mul continuous_HCont).mul
        (continuous_besselJ0.comp (continuous_const.mul continuous_id))))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    rw [Real.norm_eq_abs]
    dsimp [g, dom]
    rw [abs_mul, abs_of_nonneg (by have := HCont_nonneg v; positivity)]
    calc 2 * v * HCont v * |besselJ0 (2 * u * v)|
        ≤ 2 * v * HCont v * 1 := mul_le_mul_of_nonneg_left (abs_besselJ0_le_one _) (by have := HCont_nonneg v; positivity)
      _ = 2 * v * HCont v := mul_one _
      _ ≤ 2 * v * (2200000 / (1 + v ^ 2) ^ 2) := mul_le_mul_of_nonneg_left (HCont_decay v) (by positivity)
      _ = 2200000 * (2 * v / (1 + v ^ 2) ^ 2) := by ring
  -- Split `Set.Ioi 0 = Set.Ioc 0 V ∪ Set.Ioi V`.
  have hsplit : (∫ v in Set.Ioi (0 : ℝ), g v) - (∫ v in (0 : ℝ)..V, g v) =
      ∫ v in Set.Ioi V, g v := by
    rw [intervalIntegral.integral_of_le hV]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 V ∪ Set.Ioi V := (Set.Ioc_union_Ioi_eq_Ioi hV).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) V) (Set.Ioi V) := Set.Ioc_disjoint_Ioi_same
    have h1 := setIntegral_union hdisj measurableSet_Ioi
      (hg_int.mono_set Set.Ioc_subset_Ioi_self) (hg_int.mono_set (Set.Ioi_subset_Ioi hV))
    rw [← hunion] at h1
    linarith
  unfold hCont
  change |(∫ v in Set.Ioi (0 : ℝ), g v) - ∫ v in (0 : ℝ)..V, g v| ≤ 2200000 / (1 + V ^ 2)
  rw [hsplit]
  have htail_dom : ∫ v in Set.Ioi V, dom v = 2200000 / (1 + V ^ 2) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := V) (f := Fdom) (f' := dom) (m := 0)
      (fun v _ => hFdom_deriv v)
      (hdom_int.mono_set (Set.Ioi_subset_Ioi hV))
      hFdom_tendsto
    dsimp [Fdom] at h
    rw [div_eq_mul_inv]; linarith
  have hnorm_le : |∫ v in Set.Ioi V, g v| ≤ ∫ v in Set.Ioi V, |g v| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi V)) g
  calc |∫ v in Set.Ioi V, g v|
      ≤ ∫ v in Set.Ioi V, |g v| := hnorm_le
    _ ≤ ∫ v in Set.Ioi V, dom v := by
        refine setIntegral_mono_on (hg_int.mono_set (Set.Ioi_subset_Ioi hV)).norm
          (hdom_int.mono_set (Set.Ioi_subset_Ioi hV)) measurableSet_Ioi fun v hv => ?_
        have hv0 : 0 < v := lt_of_le_of_lt hV hv
        dsimp [g, dom]
        rw [abs_mul, abs_of_nonneg (by have := HCont_nonneg v; positivity)]
        calc 2 * v * HCont v * |besselJ0 (2 * u * v)|
            ≤ 2 * v * HCont v * 1 := mul_le_mul_of_nonneg_left (abs_besselJ0_le_one _) (by have := HCont_nonneg v; positivity)
          _ = 2 * v * HCont v := mul_one _
          _ ≤ 2 * v * (2200000 / (1 + v ^ 2) ^ 2) := mul_le_mul_of_nonneg_left (HCont_decay v) (by positivity)
          _ = 2200000 * (2 * v / (1 + v ^ 2) ^ 2) := by ring
    _ = 2200000 / (1 + V ^ 2) := htail_dom

/-! ### Reusable Discrete Racah & Riemann-Sum Primitives -/

lemma racahP_at_zero (n : ℕ) : ∀ k : ℕ, racahP n k 0 = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => simp [racahP]
    | j + 2 =>
      simp only [racahP, ih (j + 1) (by omega), ih j (by omega)]
      ring

/-- Pointwise bound `|racahP n a (racahX n L')| ≤ 1` for all `a, L' : Fin (n + 1)`,
proved directly from Krein nonnegativity (`thm_cdc_part3_krein_nonneg`) and
`racah_linearization`. -/
lemma abs_racahP_le_one {n : ℕ} (S : SphericalTensorSystem n) (a L' : Fin (n + 1)) :
    |racahP n a.val (racahX n L'.val)| ≤ 1 := by
  have hne : (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨⟨a₀, L'₀⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1)))
      (fun p => |racahP n p.1.val (racahX n p.2.val)|) hne
  set M := |racahP n a₀.val (racahX n L'₀.val)|
  have hlin := racah_linearization S a₀ a₀ L'₀
  have hlin0 := racah_linearization S a₀ a₀ 0
  have hx0 : racahX n 0 = 0 := by unfold racahX; simp
  have hsum1 : ∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * racahKrein n a₀ a₀ L = 1 := by
    simp only [Fin.val_zero, hx0, racahP_at_zero, mul_one] at hlin0
    exact hlin0.symm
  have hMsq : M ^ 2 ≤ M := by
    have hsq : M ^ 2 = |racahP n a₀.val (racahX n L'₀.val) * racahP n a₀.val (racahX n L'₀.val)| := by
      rw [abs_mul, sq]
    rw [hsq, hlin]
    calc |∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * racahKrein n a₀ a₀ L *
            racahP n L.val (racahX n L'₀.val)|
        ≤ ∑ L : Fin (n + 1), |(2 * (L.val : ℝ) + 1) * racahKrein n a₀ a₀ L *
            racahP n L.val (racahX n L'₀.val)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * racahKrein n a₀ a₀ L * M := by
          refine Finset.sum_le_sum fun L _ => ?_
          have hK_nn : 0 ≤ racahKrein n a₀ a₀ L := thm_cdc_part3_krein_nonneg S a₀ a₀ L
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hmax (L, L'₀) (Finset.mem_univ _)) (by positivity)
      _ = (∑ L : Fin (n + 1), (2 * (L.val : ℝ) + 1) * racahKrein n a₀ a₀ L) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hsum1, one_mul]
  have hM_le1 : M ≤ 1 := by nlinarith [abs_nonneg (racahP n a₀.val (racahX n L'₀.val))]
  exact (hmax (a, L') (Finset.mem_univ _)).trans hM_le1

/-- Discrete `D_a` summation-by-parts identity (`Step 2` of Theorem 2):
`x_{L'} * ∑_a (2a+1) f(a) P_a(x_{L'}) = ∑_a (2a+1) (D f)(a) P_a(x_{L'})`. -/
lemma racah_D_sum_identity {n : ℕ} (S : SphericalTensorSystem n) (f : Row n) (L' : Fin (n + 1)) :
    racahX n L'.val * (∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * f a * racahP n a.val (racahX n L'.val)) =
      ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n f a * racahP n a.val (racahX n L'.val) := by
  have hsa := racahD_selfAdjoint n f (fun a => racahP n a.val (racahX n L'.val))
  have heig : racahD n (fun a => racahP n a.val (racahX n L'.val)) =
      fun a => racahX n L'.val * racahP n a.val (racahX n L'.val) := by
    funext a
    have h1 := racahD_eigen S.hn S.selfDual S.bdry L' a
    have hfun : (fun j : Fin (n + 1) => racahP n j.val (racahX n L'.val)) =
        (fun j : Fin (n + 1) => racahP n L'.val (racahX n j.val)) := by
      funext j; exact S.selfDual j L'
    rw [hfun, h1, S.selfDual a L']
  rw [heig] at hsa
  unfold racahInner racahW at hsa
  have hden : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  have hL : racahX n L'.val * (∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * f a * racahP n a.val (racahX n L'.val)) =
      ((n : ℝ) + 1) ^ 2 * ∑ a : Fin (n + 1),
        (2 * (a.val : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 * f a * (racahX n L'.val * racahP n a.val (racahX n L'.val)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by field_simp
  have hR : ∑ a : Fin (n + 1), (2 * (a.val : ℝ) + 1) * racahD n f a * racahP n a.val (racahX n L'.val) =
      ((n : ℝ) + 1) ^ 2 * ∑ a : Fin (n + 1),
        (2 * (a.val : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 * racahD n f a * racahP n a.val (racahX n L'.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by field_simp
  rw [hL, hR, hsa]

/-- Elementary left-endpoint Riemann-sum error bound on `[0, N * h]` for a continuous
`L`-Lipschitz function `g`:
`|h * ∑_{k=0}^{N-1} g(k * h) - ∫_0^{N * h} g(t) dt| ≤ L * (N * h) * h`. -/
lemma riemann_sum_error_left {g : ℝ → ℝ} {L h : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (N : ℕ) (hcont : ContinuousOn g (Set.Icc 0 (N * h)))
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) (N * h), ∀ y ∈ Set.Icc (0 : ℝ) (N * h),
      |g x - g y| ≤ L * |x - y|) :
    |h * (∑ k ∈ Finset.range N, g ((k : ℝ) * h)) - ∫ t in (0 : ℝ)..(N : ℝ) * h, g t| ≤
      L * ((N : ℝ) * h) * h := by
  have hsplit : ∀ m : ℕ, m ≤ N →
      ∫ t in (0 : ℝ)..(m : ℝ) * h, g t =
        ∑ k ∈ Finset.range m, ∫ t in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), g t := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hint1 : IntervalIntegrable g volume 0 ((r : ℝ) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by positivity)]
          exact Set.Icc_subset_Icc_right (by
            have : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : r ≤ N)
            nlinarith))).intervalIntegrable
      have hint2 : IntervalIntegrable g volume ((r : ℝ) * h) (((r : ℝ) + 1) * h) :=
        (hcont.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          refine Set.Icc_subset_Icc (by positivity) ?_
          have : (r : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hm
          nlinarith)).intervalIntegrable
      have hcast : (((r + 1 : ℕ) : ℝ) * h) = ((r : ℝ) + 1) * h := by push_cast; ring
      rw [hcast, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  rw [hsplit N le_rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range N, (h * g ((k : ℝ) * h) - ∫ t in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), g t)|
      ≤ ∑ k ∈ Finset.range N, |h * g ((k : ℝ) * h) - ∫ t in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), g t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, L * h ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hklt : k < N := Finset.mem_range.mp hk
        have hconst : h * g ((k : ℝ) * h) = ∫ _ in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), g ((k : ℝ) * h) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        have hint_g : IntervalIntegrable g volume ((k : ℝ) * h) (((k : ℝ) + 1) * h) :=
          (hcont.mono (by
            rw [Set.uIcc_of_le (by linarith)]
            refine Set.Icc_subset_Icc (by positivity) ?_
            have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hklt
            nlinarith)).intervalIntegrable
        rw [hconst, ← intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume)) hint_g]
        have hle : ‖∫ t in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), (g ((k : ℝ) * h) - g t)‖ ≤
            (L * h) * |(((k : ℝ) + 1) * h) - ((k : ℝ) * h)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
            rw [Set.uIoc_of_le (by linarith)] at ht
            rw [Real.norm_eq_abs]
            have hmem1 : (k : ℝ) * h ∈ Set.Icc (0 : ℝ) ((N : ℝ) * h) :=
              ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hklt.le) hh.le⟩
            have hmem2 : t ∈ Set.Icc (0 : ℝ) ((N : ℝ) * h) :=
              ⟨by linarith [ht.1, show (0 : ℝ) ≤ (k : ℝ) * h by positivity],
               ht.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hklt : (k : ℝ) + 1 ≤ (N : ℝ)) hh.le)⟩
            calc |g ((k : ℝ) * h) - g t| ≤ L * |(k : ℝ) * h - t| := hlip _ hmem1 _ hmem2
              _ ≤ L * h := mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) hL)
        rw [Real.norm_eq_abs, show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring, abs_of_pos hh] at hle
        linarith [show L * h * h = L * h ^ 2 by ring]
    _ = (N : ℝ) * (L * h ^ 2) := by simp
    _ = L * ((N : ℝ) * h) * h := by ring

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
