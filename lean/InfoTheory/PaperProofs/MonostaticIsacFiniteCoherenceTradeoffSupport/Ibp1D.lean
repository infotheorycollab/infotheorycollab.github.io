module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 2 (`lem:1d_ibp`): 1D Shifted Noncentral Gamma IBP Bound

Scalar analytic ingredients for Lemma 2 (`lem:1d_ibp`):
- Exact Laplace transform of `‖m + z‖₂²` for standard complex Gaussian `z ~ CN(0, I_d)`
  (modeled via `2d` i.i.d. real `N(0, 1/2)` coordinates);
- Exact integral representation `φ_{d,δ}(ρ) = ∫₀¹ u^{d-2} exp(-δ(1/u - 1) - ρ(1 - u)) du`;
- Strict upper bound `φ_{d,δ}(ρ) < 1 / (ρ + d - 2 + δ)` for all `d ≥ 1`, `δ > 0`,
  `a := d - 2 + δ ≥ 0`, and `ρ > 0`.
-/

public section

noncomputable section
namespace InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff

open MeasureTheory Filter Topology Real Set
open scoped NNReal

/-- 1D real Gaussian `N(0, 1/2)` Laplace transform of `(m + Z)^2`:
`∫ x, (1 / √π) * exp(-(x - m)^2) * exp(-t * x^2) dx = (1 + t)^(-1/2) * exp(-m^2 * t / (1 + t))`. -/
lemma real_gaussian_half_sq_laplace (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : ℝ, (1 / Real.sqrt Real.pi) * Real.exp (-(x - m) ^ 2) * Real.exp (-t * x ^ 2) =
      (1 + t) ^ (-(1 / 2 : ℝ)) * Real.exp (-m ^ 2 * (t / (1 + t))) := by
  have h1t : 0 < 1 + t := by linarith
  have hsimp : ∀ x : ℝ,
      (1 / Real.sqrt Real.pi) * Real.exp (-(x - m) ^ 2) * Real.exp (-t * x ^ 2) =
        ((1 / Real.sqrt Real.pi) * Real.exp (-m ^ 2 * (t / (1 + t)))) *
          Real.exp (-(1 + t) * (x - m / (1 + t)) ^ 2) := by
    intro x
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp_rw [hsimp, integral_const_mul, integral_sub_right_eq_self (fun y => Real.exp (-(1 + t) * y ^ 2))]
  rw [integral_gaussian (1 + t)]
  rw [Real.sqrt_div (Real.pi_pos.le)]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrpow : (1 + t) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + t))⁻¹ := by
    rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  field_simp

/-- Shifted complex Gaussian integral `φ_{d,δ}(ρ)` in the transformed `u ∈ (0, 1]` variable. -/
def phi1D (d : ℕ) (δ ρ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    (if u ≤ 0 then 0 else u ^ ((d : ℝ) - 2) * Real.exp (-δ * (1 / u - 1)) * Real.exp (-ρ * (1 - u)))

/-- Auxiliary integrand `F(u) = u^{d-2} exp(-δ(1/u - 1) - ρ(1 - u))` for `u > 0`, `0` for `u ≤ 0`. -/
def phiIntegrand (d : ℕ) (δ ρ u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else u ^ ((d : ℝ) - 2) * Real.exp (-δ * (1 / u - 1)) * Real.exp (-ρ * (1 - u))

lemma phiIntegrand_pos {d : ℕ} {δ ρ u : ℝ} (hu : 0 < u) :
    0 < phiIntegrand d δ ρ u := by
  unfold phiIntegrand
  rw [if_neg (not_le.mpr hu)]
  positivity

lemma phiIntegrand_nonneg {d : ℕ} {δ ρ u : ℝ} :
    0 ≤ phiIntegrand d δ ρ u := by
  unfold phiIntegrand
  split_ifs with h
  · exact le_rfl
  · have hu : 0 < u := lt_of_not_ge h
    positivity

lemma phiIntegrand_one {d : ℕ} {δ ρ : ℝ} :
    phiIntegrand d δ ρ 1 = 1 := by
  unfold phiIntegrand
  simp

/-- As `u → 0⁺`, `phiIntegrand d δ ρ u → 0` whenever `δ > 0`. -/
lemma tendsto_phiIntegrand_zero {d : ℕ} {δ ρ : ℝ} (hδ : 0 < δ) :
    Tendsto (phiIntegrand d δ ρ) (𝓝[>] 0) (𝓝 0) := by
  have hEq : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      phiIntegrand d δ ρ u =
        Real.exp (δ - ρ) * (u ^ ((d : ℝ) - 2) * Real.exp (-δ / u)) * Real.exp (ρ * u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    unfold phiIntegrand
    rw [if_neg (not_le.mpr hu')]
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    have hexp : Real.exp (δ - ρ) * (u ^ ((d : ℝ) - 2) * Real.exp (-δ / u) * Real.exp (ρ * u)) =
        u ^ ((d : ℝ) - 2) * Real.exp (δ - ρ + -δ / u + ρ * u) := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [hexp]
    congr 2
    ring
  rw [tendsto_congr' hEq]
  have hmain : Tendsto (fun u : ℝ => u ^ ((d : ℝ) - 2) * Real.exp (-δ / u)) (𝓝[>] 0) (𝓝 0) := by
    have hcomp : Tendsto (fun u : ℝ => δ / u) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero
    have hbound : Tendsto (fun s : ℝ => δ ^ ((d : ℝ) - 2) * (s ^ (2 - (d : ℝ)) * Real.exp (-s)))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ => s ^ (2 - (d : ℝ)) * Real.exp (-s)) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
          positivity
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          calc s ^ (2 - (d : ℝ)) ≤ s ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hs (by linarith [Nat.cast_nonneg (α := ℝ) d])
            _ = s ^ (2 : ℕ) := by norm_cast
      simpa using h0.const_mul (δ ^ ((d : ℝ) - 2))
    have hcomp2 := hbound.comp hcomp
    refine hcomp2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    dsimp only [Function.comp_apply]
    rw [Real.div_rpow hδ.le hu'.le]
    have hrpow : δ ^ ((d : ℝ) - 2) * (δ ^ (2 - (d : ℝ)) / u ^ (2 - (d : ℝ))) =
        u ^ ((d : ℝ) - 2) := by
      rw [mul_div_assoc', ← Real.rpow_add hδ]
      have hsum : ((d : ℝ) - 2) + (2 - (d : ℝ)) = 0 := by ring
      rw [hsum, Real.rpow_zero, one_div, ← Real.rpow_neg hu'.le]
      congr 1; ring
    rw [← mul_assoc, hrpow, neg_div]
  have hexp0 : Tendsto (fun u : ℝ => Real.exp (ρ * u)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun u : ℝ => Real.exp (ρ * u)) := by continuity
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa using (hmain.const_mul (Real.exp (δ - ρ))).mul hexp0

/-- Derivative of `phiIntegrand d δ ρ` at `u > 0`:
`F'(u) = (ρ + a + (1 - u)/u^2 * (δ + a * u)) * F(u)` where `a = d - 2 + δ`. -/
lemma hasDerivAt_phiIntegrand {d : ℕ} {δ ρ u : ℝ} (hu : 0 < u) :
    HasDerivAt (phiIntegrand d δ ρ)
      ((ρ + ((d : ℝ) - 2 + δ) + (1 - u) / u ^ 2 * (δ + ((d : ℝ) - 2 + δ) * u)) *
        phiIntegrand d δ ρ u) u := by
  have hloc : phiIntegrand d δ ρ =ᶠ[𝓝 u]
      (fun x => x ^ ((d : ℝ) - 2) * Real.exp (-δ * (1 / x - 1)) * Real.exp (-ρ * (1 - x))) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    unfold phiIntegrand
    rw [if_neg (not_le.mpr hx)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  unfold phiIntegrand
  rw [if_neg (not_le.mpr hu)]
  have hd1 : HasDerivAt (fun x : ℝ => x ^ ((d : ℝ) - 2)) (((d : ℝ) - 2) * u ^ ((d : ℝ) - 2 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-δ * (1 / x - 1)))
      (Real.exp (-δ * (1 / u - 1)) * (δ / u ^ 2)) u := by
    have hinv : HasDerivAt (fun x : ℝ => 1 / x - 1) (-(1 / u ^ 2)) u := by
      simpa using (hasDerivAt_inv hu.ne').sub_const (1 : ℝ)
    have hmul : HasDerivAt (fun x : ℝ => -δ * (1 / x - 1)) (-δ * -(1 / u ^ 2)) u :=
      hinv.const_mul (-δ)
    convert hmul.exp using 1
    ring
  have hd3 : HasDerivAt (fun x : ℝ => Real.exp (-ρ * (1 - x)))
      (Real.exp (-ρ * (1 - u)) * ρ) u := by
    have hlin : HasDerivAt (fun x : ℝ => -ρ * (1 - x)) ρ u := by
      have : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      convert this.const_mul (-ρ) using 1
      ring
    exact hlin.exp
  have hd12 := hd1.mul hd2
  have hd123 := hd12.mul hd3
  refine hd123.congr_deriv ?_
  have hu_rpow : u ^ ((d : ℝ) - 2 - 1) = u ^ ((d : ℝ) - 2) / u := by
    rw [Real.rpow_sub hu, Real.rpow_one]
  simp only [Pi.mul_apply]
  rw [hu_rpow]
  have hu_ne : u ≠ 0 := hu.ne'
  field_simp
  ring

/-- `phiIntegrand d δ ρ` is continuous on `[0, 1]` when `δ > 0`. -/
lemma continuousOn_phiIntegrand {d : ℕ} {δ ρ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (phiIntegrand d δ ρ) (Set.Icc 0 1) := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hpos
  · -- At u = 0, limit from right is 0 = phiIntegrand d δ ρ 0
    have h0 : phiIntegrand d δ ρ 0 = 0 := by unfold phiIntegrand; simp
    rw [ContinuousWithinAt, h0]
    have hsub : 𝓝[Set.Icc (0 : ℝ) 1] 0 ≤ 𝓝[≥] (0 : ℝ) :=
      nhdsWithin_mono 0 (fun x hx => hx.1)
    refine (?_ : Tendsto (phiIntegrand d δ ρ) (𝓝[≥] (0 : ℝ)) (𝓝 0)).mono_left hsub
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hgt := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_phiIntegrand_zero (d := d) (ρ := ρ) hδ) ε hε
    obtain ⟨r, hr, hball⟩ := hgt
    refine ⟨r, hr, fun x hx hdist => ?_⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxpos
    · simpa [h0] using hε
    · exact hball hxpos hdist
  · exact (hasDerivAt_phiIntegrand hpos).continuousAt.continuousWithinAt

/-- **Lemma 2 (`lem:1d_ibp`):** 1D Shifted Noncentral Gamma IBP Bound (integral form).
For `d ≥ 1`, `δ > 0`, `a := d - 2 + δ ≥ 0`, and `ρ > 0`,
`phi1D d δ ρ < 1 / (ρ + d - 2 + δ)`. -/
theorem lem_1d_ibp_integral {d : ℕ} {δ ρ : ℝ} (hδ : 0 < δ)
    (ha : 0 ≤ (d : ℝ) - 2 + δ) (hρ : 0 < ρ) :
    phi1D d δ ρ < 1 / (ρ + ((d : ℝ) - 2 + δ)) := by
  let a : ℝ := (d : ℝ) - 2 + δ
  have hρa : 0 < ρ + a := by linarith
  rw [lt_div_iff₀ hρa]
  -- Define excess integrand E(u) = (1 - u)/u^2 * (δ + a * u) * F(u)
  let E : ℝ → ℝ := fun u => (1 - u) / u ^ 2 * (δ + a * u) * phiIntegrand d δ ρ u
  -- On [1/2, 3/4], E(u) is continuous and strictly positive, so ∫_{1/2}^{3/4} E > 0
  have hE_cont_sub : ContinuousOn E (Set.Icc (1 / 2 : ℝ) (3 / 4)) := by
    have hF := (continuousOn_phiIntegrand (d := d) (ρ := ρ) hδ).mono
      (Set.Icc_subset_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (3 / 4 : ℝ) ≤ 1))
    refine ContinuousOn.mul ?_ hF
    refine ContinuousOn.mul ?_ (Continuous.continuousOn (by continuity))
    refine ContinuousOn.div (Continuous.continuousOn (by continuity))
      (Continuous.continuousOn (by continuity)) (fun u hu => by
        have : (1 / 2 : ℝ) ≤ u := hu.1
        exact (sq_pos_of_pos (by linarith : (0 : ℝ) < u)).ne')
  have hE_pos_sub : ∀ u ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), 0 < E u := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hδa : 0 < δ + a * u := by nlinarith
    have hF : 0 < phiIntegrand d δ ρ u := phiIntegrand_pos hu0
    dsimp only [E]
    positivity
  have hE_int_pos : 0 < ∫ u in (1 / 2 : ℝ)..(3 / 4), E u := by
    apply intervalIntegral.integral_pos (by norm_num) hE_cont_sub
    · intro u hu; exact (hE_pos_sub u ⟨hu.1.le, hu.2⟩).le
    · exact ⟨5 / 8, ⟨by norm_num, by norm_num⟩, hE_pos_sub (5 / 8) ⟨by norm_num, by norm_num⟩⟩
  -- For every ε ∈ (0, 1/2), FTC on [ε, 1] gives:
  -- 1 - F(ε) = (ρ + a) * ∫_ε^1 F + ∫_ε^1 E ≥ (ρ + a) * ∫_ε^1 F + ∫_{1/2}^{3/4} E
  have hftc : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (ρ + a) * (∫ u in ε..1, phiIntegrand d δ ρ u) + (∫ u in (1 / 2 : ℝ)..(3 / 4), E u) ≤
        1 - phiIntegrand d δ ρ ε := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε ≤ 1 := by linarith [hε.2]
    have hF_cont : ContinuousOn (phiIntegrand d δ ρ) (Set.Icc ε 1) :=
      (continuousOn_phiIntegrand (d := d) (ρ := ρ) hδ).mono
        (Set.Icc_subset_Icc hε0.le le_rfl)
    have hE_cont : ContinuousOn E (Set.Icc ε 1) := by
      refine ContinuousOn.mul ?_ hF_cont
      refine ContinuousOn.mul ?_ (Continuous.continuousOn (by continuity))
      refine ContinuousOn.div (Continuous.continuousOn (by continuity))
        (Continuous.continuousOn (by continuity)) (fun u hu => by
          have : 0 < u := lt_of_lt_of_le hε0 hu.1
          exact (sq_pos_of_pos this).ne')
    have hderiv : ∀ u ∈ Set.uIcc ε 1,
        HasDerivAt (phiIntegrand d δ ρ) ((ρ + a) * phiIntegrand d δ ρ u + E u) u := by
      intro u hu
      rw [Set.uIcc_of_le hε1] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
      convert hasDerivAt_phiIntegrand (d := d) (δ := δ) (ρ := ρ) hu0 using 1
      dsimp only [a, E]
      ring
    have hint_F : IntervalIntegrable (fun u => (ρ + a) * phiIntegrand d δ ρ u) volume ε 1 :=
      (hF_cont.const_mul (ρ + a)).intervalIntegrable_of_Icc hε1
    have hint_E : IntervalIntegrable E volume ε 1 :=
      hE_cont.intervalIntegrable_of_Icc hε1
    have hfund : ∫ u in ε..1, ((ρ + a) * phiIntegrand d δ ρ u + E u) =
        phiIntegrand d δ ρ 1 - phiIntegrand d δ ρ ε :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_F.add hint_E)
    rw [phiIntegrand_one, intervalIntegral.integral_add hint_F hint_E,
      intervalIntegral.integral_const_mul] at hfund
    -- Compare ∫_{1/2}^{3/4} E ≤ ∫_ε^1 E since E ≥ 0 on [ε, 1]
    have hE_nonneg : ∀ u ∈ Set.Icc ε 1, 0 ≤ E u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
      have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      have hδa : 0 ≤ δ + a * u := by nlinarith
      dsimp only [E]
      exact mul_nonneg (mul_nonneg (div_nonneg hu1 (sq_nonneg u)) hδa) phiIntegrand_nonneg
    have hmono1 : ∫ u in (1 / 2 : ℝ)..(3 / 4), E u ≤ ∫ u in (1 / 2 : ℝ)..1, E u := by
      have hi1 : IntervalIntegrable E volume (1 / 2 : ℝ) (3 / 4) :=
        (hE_cont.mono (Set.Icc_subset_Icc hε.2.le (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
      have hi2 : IntervalIntegrable E volume (3 / 4 : ℝ) 1 :=
        (hE_cont.mono (Set.Icc_subset_Icc (by linarith [hε.2]) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hnn : 0 ≤ ∫ u in (3 / 4 : ℝ)..1, E u :=
        intervalIntegral.integral_nonneg (by norm_num) (fun u hu => hE_nonneg u ⟨by linarith [hε.2, hu.1], hu.2⟩)
      linarith
    have hmono2 : ∫ u in (1 / 2 : ℝ)..1, E u ≤ ∫ u in ε..1, E u := by
      have hi1 : IntervalIntegrable E volume ε (1 / 2 : ℝ) :=
        (hE_cont.mono (Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc hε.2.le
      have hi2 : IntervalIntegrable E volume (1 / 2 : ℝ) 1 :=
        (hE_cont.mono (Set.Icc_subset_Icc hε.2.le le_rfl)).intervalIntegrable_of_Icc (by norm_num)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hnn : 0 ≤ ∫ u in ε..(1 / 2 : ℝ), E u :=
        intervalIntegral.integral_nonneg hε.2.le (fun u hu => hE_nonneg u ⟨hu.1, by linarith [hu.2]⟩)
      linarith
    linarith
  -- Send ε → 0⁺
  have hF_int : IntervalIntegrable (phiIntegrand d δ ρ) volume 0 1 :=
    (continuousOn_phiIntegrand (d := d) (ρ := ρ) hδ).intervalIntegrable_of_Icc zero_le_one
  have hlim_int : Tendsto (fun ε : ℝ => ∫ u in ε..1, phiIntegrand d δ ρ u)
      (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, phiIntegrand d δ ρ u)) := by
    have hcont_indef : ContinuousOn (fun ε : ℝ => ∫ u in ε..1, phiIntegrand d δ ρ u) (Set.Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hF_int (by norm_num : (1 : ℝ) ∈ Set.uIcc 0 1)
      have hneg : (fun ε : ℝ => ∫ u in ε..1, phiIntegrand d δ ρ u) =
          (fun ε : ℝ => -(∫ u in (1 : ℝ)..ε, phiIntegrand d δ ρ u)) := by
        ext ε; exact intervalIntegral.integral_symm 1 ε
      rw [hneg]
      exact h.neg.mono (by rw [Set.uIcc_of_le zero_le_one])
    exact (hcont_indef 0 ⟨le_rfl, zero_le_one⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
        (fun x hx => ⟨hx.1.le, hx.2.le⟩)))
  have hlim_lhs : Tendsto (fun ε : ℝ =>
      (ρ + a) * (∫ u in ε..1, phiIntegrand d δ ρ u) + (∫ u in (1 / 2 : ℝ)..(3 / 4), E u))
      (𝓝[>] 0) (𝓝 ((ρ + a) * phi1D d δ ρ + (∫ u in (1 / 2 : ℝ)..(3 / 4), E u))) :=
    (hlim_int.const_mul (ρ + a)).add_const _
  have hlim_rhs : Tendsto (fun ε : ℝ => 1 - phiIntegrand d δ ρ ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_phiIntegrand_zero (d := d) (ρ := ρ) hδ)
  have hle : (ρ + a) * phi1D d δ ρ + (∫ u in (1 / 2 : ℝ)..(3 / 4), E u) ≤ 1 :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε; exact hftc ε hε)
  linarith

/-- Change-of-variables identity connecting the Laplace integral `∫₀^∞ e^{-δt} (1+t)^{-d} e^{-ρ t/(1+t)} dt`
to `phi1D d δ ρ`. -/
theorem laplace_eq_phi1D {d : ℕ} {δ ρ : ℝ} (hδ : 0 < δ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-δ * t) * (1 + t) ^ (-(d : ℝ)) * Real.exp (-ρ * (t / (1 + t))) =
      phi1D d δ ρ := by
  -- Use substitution t(u) = 1/u - 1 on (0, 1) with t'(u) = -1/u^2
  have hsub :
      ∫ t in (fun u : ℝ => 1 / u - 1) '' Set.Ioo (0 : ℝ) 1,
        Real.exp (-δ * t) * (1 + t) ^ (-(d : ℝ)) * Real.exp (-ρ * (t / (1 + t))) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        |(fun u : ℝ => -(1 / u ^ 2)) u| •
          (Real.exp (-δ * (1 / u - 1)) * (1 + (1 / u - 1)) ^ (-(d : ℝ)) *
            Real.exp (-ρ * ((1 / u - 1) / (1 + (1 / u - 1))))) := by
    apply integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    · intro u hu
      have hu0 : u ≠ 0 := hu.1.ne'
      have h1 : HasDerivAt (fun x : ℝ => 1 / x - 1) (-(1 / u ^ 2)) u := by
        simpa using (hasDerivAt_inv hu0).sub_const (1 : ℝ)
      exact h1.hasDerivWithinAt
    · intro u1 hu1 u2 hu2 heq
      have h1 : 1 / u1 = 1 / u2 := by linarith
      have hu1' : u1 ≠ 0 := hu1.1.ne'
      have hu2' : u2 ≠ 0 := hu2.1.ne'
      field_simp at h1
      linarith
  have himg : (fun u : ℝ => 1 / u - 1) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have : 1 < 1 / u := (one_lt_div hu0).mpr hu1
      linarith
    · intro ht
      refine ⟨1 / (1 + t), ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      field_simp
      ring
  rw [himg] at hsub
  rw [hsub]
  unfold phi1D
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
  have hu0 : 0 < u := hu.1
  rw [if_neg (not_le.mpr hu0)]
  rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / u ^ 2)]
  have h1 : 1 + (1 / u - 1) = 1 / u := by ring
  have h2 : (1 / u - 1) / (1 / u) = 1 - u := by field_simp
  rw [h1, h2]
  have hpow : (1 / u ^ 2) * (1 / u) ^ (-(d : ℝ)) = u ^ ((d : ℝ) - 2) := by
    rw [one_div u, Real.inv_rpow hu0.le, Real.rpow_neg hu0.le, inv_inv]
    rw [Real.rpow_sub hu0, Real.rpow_two]
    ring
  calc (1 / u ^ 2) * (Real.exp (-δ * (1 / u - 1)) * (1 / u) ^ (-(d : ℝ)) * Real.exp (-ρ * (1 - u)))
      = ((1 / u ^ 2) * (1 / u) ^ (-(d : ℝ))) * Real.exp (-δ * (1 / u - 1)) * Real.exp (-ρ * (1 - u)) := by
        ring
    _ = u ^ ((d : ℝ) - 2) * Real.exp (-δ * (1 / u - 1)) * Real.exp (-ρ * (1 - u)) := by
        rw [hpow]

/-- Combined **Lemma 2 (`lem:1d_ibp`)** in Laplace-integral form:
`∫₀^∞ e^{-δ t} (1 + t)^{-d} e^{-ρ t / (1 + t)} dt < 1 / (ρ + d - 2 + δ)`. -/
theorem lem_1d_ibp {d : ℕ} {δ ρ : ℝ} (hδ : 0 < δ)
    (ha : 0 ≤ (d : ℝ) - 2 + δ) (hρ : 0 < ρ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-δ * t) * (1 + t) ^ (-(d : ℝ)) * Real.exp (-ρ * (t / (1 + t))) <
      1 / (ρ + ((d : ℝ) - 2 + δ)) := by
  rw [laplace_eq_phi1D hδ]
  exact lem_1d_ibp_integral hδ ha hρ

end InfoTheory.PaperProofs.MonostaticIsacFiniteCoherenceTradeoff
