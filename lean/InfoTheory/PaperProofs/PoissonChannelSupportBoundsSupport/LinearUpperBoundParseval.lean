/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.LinearUpperBound
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GapDepthStep3
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Theorem 5 (Parseval Circle Averages & Displaced-Disk Poisson–Jensen)

Completes the complex-analytic engine of Theorem 5 (`thm:0692-upper`) of
`paper/poisson-channel-support-bounds/main.tex`:
1. Exact power series identities on `ball (0 : ℂ) 1` via ODE uniqueness:
   - `(∑' k, halfBinom k * z^k)^2 = 1 + z` with `(halfBinom k)^2 = halfBinomSq k`,
   - `(∑' k, invSqrtBinom k * z^k)^2 = (1 + z)⁻¹` with `(invSqrtBinom k)^2 = kappaCoeff k`.
2. Exact Parseval circle averages on `[0, 2π]`:
   - `(2π)⁻¹ ∫_0^{2π} ‖1 - r e^{iθ}‖ dθ - 1 = upperDiskJ r` (`0 ≤ r < 1`),
   - `(2π)⁻¹ ∫_0^{2π} ‖1 + ρ e^{iθ}‖⁻¹ dθ = kappaSeries (ρ^2)` (`0 ≤ ρ < 1`).
3. Upper-disk circle average bound for `u(θ) = B + √B - r B e^{iθ}`:
   `circleAverage (fun x => ‖(B : ℂ) - x * √B‖ - ((B : ℂ) - x * √B).re) (-1) (r √B) ≤ B * upperDiskJ r + √B`.
4. Inverse Möbius map `ψ(w) = (s^2 - c^2) w / (s - c w)` from `D(0, 1)` to `D(c, s)`,
   exact harmonic-measure change of variables on `∂D(0, 1) ↔ ∂D(c, s)`,
   `circleAverage (fun w => ‖ψ w‖ - (ψ w).re) 0 1 = ((s^2 - c^2) / s) * kappaSeries ((c/s)^2)`.
5. Complete Theorem 5 upper-segment and lower-segment Jensen bounds (`displacedDisk_zero_count_bound`
   and `upperDisk_atom_count_bound`).
-/

open scoped BigOperators Topology Real
open Filter Real Set Metric MeasureTheory MeromorphicOn

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Orthogonality of `e^{i n θ}` on `[0, 2π]` and Parseval for Absolutely Convergent Series -/

lemma intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have hfn : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by ext x; simp
      rw [hfn]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Exact orthogonality integral `∫_0^{2π} exp(i * (k - m) * θ) dθ = 2π` if `k = m` else `0`. -/
lemma integral_exp_I_mul_sub_eq (k m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((k : ℂ) - (m : ℂ)) * (θ : ℂ)) =
      if k = m then (2 * Real.pi : ℂ) else 0 := by
  by_cases hkm : k = m
  · subst hkm
    simp [intervalIntegral.integral_const, smul_eq_mul]
  · rw [if_neg hkm]
    set c : ℂ := Complex.I * ((k : ℂ) - (m : ℂ))
    have hc : c ≠ 0 := by
      dsimp [c]
      refine mul_ne_zero Complex.I_ne_zero ?_
      intro h
      have : (k : ℂ) = (m : ℂ) := sub_eq_zero.mp h
      exact hkm (Nat.cast_injective this)
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have h2 := (h1.cexp).div_const c
      convert h2 using 1
      field_simp
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      dsimp [c]
      have hmul : Complex.I * ((k : ℂ) - (m : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
          (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I ((k : ℤ) - (m : ℤ))
    rw [h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- Parseval identity for an absolutely convergent real-coefficient power series on the circle
    `z(θ) = r * exp(i θ)`:
    `(2π)⁻¹ ∫_0^{2π} ‖∑' k, (c k : ℂ) * (r * exp(i θ))^k‖^2 dθ = ∑' k, (c k)^2 * r^(2k)`. -/
lemma parseval_power_series_circle {c : ℕ → ℝ} {r : ℝ}
    (hsum : Summable (fun k : ℕ => |c k| * |r| ^ k)) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑' k : ℕ, (c k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2 =
      ∑' k : ℕ, (c k) ^ 2 * (r ^ 2) ^ k := by
  let a : ℕ → ℝ := fun k => c k * r ^ k
  have ha_abs : Summable (fun k => |a k|) := by
    refine hsum.congr fun k => ?_
    dsimp [a]; rw [abs_mul, abs_pow]
  have ha_sq : Summable (fun k => (a k) ^ 2) := by
    have hle : ∀ k, (a k) ^ 2 ≤ (∑' j, |a j|) * |a k| := by
      intro k
      have hk : |a k| ≤ ∑' j, |a j| := ha_abs.le_tsum k fun j _ => abs_nonneg _
      have h1 : (a k) ^ 2 = |a k| * |a k| := by rw [← sq, sq_abs]
      rw [h1]
      exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    exact Summable.of_nonneg_of_le (fun k => sq_nonneg _) hle (ha_abs.mul_left _)
  let S : ℕ → ℝ → ℂ := fun N θ => ∑ k ∈ Finset.range N, (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  let F : ℝ → ℂ := fun θ => ∑' k : ℕ, (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
  have hF_eq : ∀ θ : ℝ,
      ∑' k : ℕ, (c k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k = F θ := by
    intro θ
    congr 1; ext k
    rw [mul_pow, ← Complex.exp_nat_mul]
    dsimp [a]; push_cast; ring_nf
  simp_rw [hF_eq]
  have hint_SN : ∀ N : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2 = (2 * Real.pi) * ∑ k ∈ Finset.range N, (a k) ^ 2 := by
    intro N
    have hnorm_sq : ∀ θ : ℝ,
        ((‖S N θ‖ ^ 2 : ℝ) : ℂ) =
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N,
            ((a k * a m : ℝ) : ℂ) * Complex.exp (Complex.I * ((k : ℂ) - (m : ℂ)) * (θ : ℂ)) := by
      intro θ
      have hmc : ((‖S N θ‖ ^ 2 : ℝ) : ℂ) = S N θ * starRingEnd ℂ (S N θ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hmc]
      dsimp [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (Complex.I * (m : ℂ) * (θ : ℂ)) = -(Complex.I * (m : ℂ) * (θ : ℂ)) := by
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj]
      push_cast
      rw [show (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
          ((a m : ℂ) * Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)))) =
          ((a k : ℂ) * (a m : ℂ)) * (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
            Complex.exp (-(Complex.I * (m : ℂ) * (θ : ℂ)))) by ring]
      rw [← Complex.exp_add]
      congr 2; ring
    have hC : ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ k ∈ Finset.range N, (a k) ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hnorm_sq]
      rw [intervalIntegral_finset_sum]
      · have hinner : ∀ k ∈ Finset.range N,
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑ m ∈ Finset.range N, ((a k * a m : ℝ) : ℂ) * Complex.exp (Complex.I * ((k : ℂ) - (m : ℂ)) * (θ : ℂ)) =
            ∑ m ∈ Finset.range N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((a k * a m : ℝ) : ℂ) * Complex.exp (Complex.I * ((k : ℂ) - (m : ℂ)) * (θ : ℂ)) :=
          fun k _ => intervalIntegral_finset_sum fun m _ => (by fun_prop : Continuous _).intervalIntegrable _ _
        rw [Finset.sum_congr rfl hinner]
        simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_sub_eq]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (Finset.mem_range.mp hk)]
        ring
      · intro k _
        exact (by fun_prop : Continuous _).intervalIntegrable _ _
    exact Complex.ofReal_injective hC
  have hterm_norm : ∀ (k : ℕ) (θ : ℝ), ‖(a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ = |a k| := by
    intro k θ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hre : (Complex.I * (k : ℂ) * (θ : ℂ)).re = 0 := by
      let r_k : ℝ := (k : ℝ) * θ
      have : Complex.I * (k : ℂ) * (θ : ℂ) = (r_k : ℂ) * Complex.I := by
        dsimp [r_k]; rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hSN_bound : ∀ N θ, ‖S N θ‖ ≤ ∑' k, |a k| := by
    intro N θ
    calc ‖S N θ‖ ≤ ∑ k ∈ Finset.range N, ‖(a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range N, |a k| := Finset.sum_congr rfl fun k _ => hterm_norm k θ
      _ ≤ ∑' k, |a k| := ha_abs.sum_le_tsum (Finset.range N) (fun k _ => abs_nonneg _)
  have htend_pt : ∀ θ : ℝ, Tendsto (fun N => ‖S N θ‖ ^ 2) atTop (nhds (‖F θ‖ ^ 2)) := by
    intro θ
    have hsum_θ : Summable (fun k => (a k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) :=
      Summable.of_norm (ha_abs.congr fun k => (hterm_norm k θ).symm)
    have h1 : Tendsto (fun N => S N θ) atTop (nhds (F θ)) := hsum_θ.hasSum.tendsto_sum_nat
    exact (h1.norm).pow 2
  have htend_int : Tendsto (fun N => ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S N θ‖ ^ 2) atTop
      (nhds (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (∑' k, |a k|) ^ 2) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun N => (by fun_prop : Continuous fun θ => ‖S N θ‖ ^ 2).aestronglyMeasurable
    · exact Eventually.of_forall fun N => Eventually.of_forall fun θ _ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hSN_bound N θ) 2
    · exact Eventually.of_forall fun θ _ => htend_pt θ
  have htend_rhs : Tendsto (fun N => (2 * Real.pi) * ∑ k ∈ Finset.range N, (a k) ^ 2) atTop
      (nhds ((2 * Real.pi) * ∑' k, (a k) ^ 2)) :=
    (ha_sq.hasSum.tendsto_sum_nat).const_mul (2 * Real.pi)
  have heq : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2 = (2 * Real.pi) * ∑' k, (a k) ^ 2 :=
    tendsto_nhds_unique htend_int (by simpa only [hint_SN] using htend_rhs)
  rw [heq, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]
  congr 1; ext k
  dsimp [a]; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]

/-! ## 2. ODE Power Series Identities for `(1 + z)^{1/2}` and `(1 + z)^{-1/2}` -/

/-- Signed half-binomial coefficients `b_k = C(1/2, k)` satisfying `(b_k)^2 = halfBinomSq k`. -/
noncomputable def halfBinom : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | k + 2 => halfBinom (k + 1) * (-((2 * (k + 1) - 1 : ℝ) / (2 * (k + 1) + 2 : ℝ)))

lemma halfBinom_sq (k : ℕ) : (halfBinom k) ^ 2 = halfBinomSq k := by
  match k with
  | 0 => simp [halfBinom, halfBinomSq]
  | 1 => norm_num [halfBinom, halfBinomSq]
  | m + 2 =>
    unfold halfBinom halfBinomSq
    rw [mul_pow, neg_sq, halfBinom_sq (m + 1)]

lemma halfBinom_rec (k : ℕ) :
    ((k + 1 : ℝ)) * halfBinom (k + 1) = ((1 / 2 : ℝ) - (k : ℝ)) * halfBinom k := by
  cases k with
  | zero => norm_num [halfBinom]
  | succ m =>
    change (((m + 1 : ℕ) : ℝ) + 1) *
        (halfBinom (m + 1) * (-((2 * ((m : ℝ) + 1) - 1) / (2 * ((m : ℝ) + 1) + 2)))) =
      (1 / 2 - ((m + 1 : ℕ) : ℝ)) * halfBinom (m + 1)
    have hpos : (2 * ((m : ℝ) + 1) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma abs_halfBinom_le_one (k : ℕ) : |halfBinom k| ≤ 1 := by
  have h1 : (halfBinom k) ^ 2 ≤ 1 := by
    rw [halfBinom_sq]
    cases k with
    | zero => simp [halfBinomSq]
    | succ m =>
      have hle := halfBinomSq_antitone_pos (j := 1) (k := m + 1) le_rfl (by omega)
      norm_num [halfBinomSq] at hle
      linarith
  nlinarith [sq_abs (halfBinom k), abs_nonneg (halfBinom k)]

/-- Signed inverse-sqrt binomial coefficients `a_k = (-1)^k C(2k, k) / 4^k` satisfying
    `(a_k)^2 = kappaCoeff k`. -/
noncomputable def invSqrtBinom : ℕ → ℝ
  | 0 => 1
  | k + 1 => invSqrtBinom k * (-((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))))

lemma invSqrtBinom_sq (k : ℕ) : (invSqrtBinom k) ^ 2 = kappaCoeff k := by
  induction k with
  | zero => simp [invSqrtBinom, kappaCoeff_zero]
  | succ m ih =>
    rw [invSqrtBinom, kappaCoeff_succ, mul_pow, neg_sq, ih]
    congr 1
    field_simp; ring

lemma invSqrtBinom_rec (k : ℕ) :
    ((k + 1 : ℝ)) * invSqrtBinom (k + 1) = (-(1 / 2 : ℝ) - (k : ℝ)) * invSqrtBinom k := by
  rw [invSqrtBinom]
  have hpos : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

lemma abs_invSqrtBinom_le_one (k : ℕ) : |invSqrtBinom k| ≤ 1 := by
  have h1 : (invSqrtBinom k) ^ 2 ≤ 1 := by
    rw [invSqrtBinom_sq]
    have hle := kappaCoeff_antitone (Nat.zero_le k)
    rwa [kappaCoeff_zero] at hle
  nlinarith [sq_abs (invSqrtBinom k), abs_nonneg (invSqrtBinom k)]

/-- Elementary summability of `k * R^k` for `0 ≤ R < 1`. -/
lemma summable_nat_mul_pow_of_lt_one {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun k : ℕ => (k : ℝ) * R ^ k) := by
  -- Use `k ≤ (1 / (1 - r)) * (r⁻¹)^k` with `r = (R + 1) / 2`? Even simpler: `k * R^k = O(((R+1)/2)^k)`!
  set q : ℝ := (R + 1) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hRq : R < q := by dsimp [q]; linarith
  have hratio : 0 ≤ R / q ∧ R / q < 1 := ⟨div_nonneg hR0 hq0.le, (div_lt_one hq0).mpr hRq⟩
  have htend : Tendsto (fun k : ℕ => (k : ℝ) * (R / q) ^ k) atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one hratio.1 hratio.2
  have hbdd : ∃ M : ℝ, ∀ k : ℕ, (k : ℝ) * (R / q) ^ k ≤ M := by
    have hev := (Metric.tendsto_atTop.mp htend 1 zero_lt_one)
    obtain ⟨N, hN⟩ := hev
    refine ⟨max 1 (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      (fun k => (k : ℝ) * (R / q) ^ k)), fun k => ?_⟩
    by_cases hk : k < N + 1
    · exact (Finset.le_sup' (s := Finset.range (N + 1)) (fun k => (k : ℝ) * (R / q) ^ k)
        (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · have h1 := hN k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1.le.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hbdd
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left M)
  have h1 := mul_le_mul_of_nonneg_right (hM k) (pow_nonneg hq0.le k)
  rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_pos hq0 k).ne'] at h1
  exact h1

/-- Difference quotient bound `‖((z + h)^k - z^k) / h‖ ≤ k * R^(k - 1)` when `‖z‖ ≤ R`, `‖z + h‖ ≤ R`, `h ≠ 0`. -/
lemma norm_pow_diff_div_le {z h : ℂ} {R : ℝ} (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) (hzh : ‖z + h‖ ≤ R)
    (hh : h ≠ 0) (k : ℕ) :
    ‖((z + h) ^ k - z ^ k) / h‖ ≤ (k : ℝ) * R ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    have hfac : (z + h) ^ (m + 1) - z ^ (m + 1) =
        h * ∑ j ∈ Finset.range (m + 1), (z + h) ^ j * z ^ (m - j) := by
      have h1 := geom_sum₂_mul (z + h) z (m + 1)
      rw [add_sub_cancel_left] at h1
      rw [← h1, mul_comm]
      rfl
    rw [hfac, mul_div_cancel_left₀ _ hh]
    calc ‖∑ j ∈ Finset.range (m + 1), (z + h) ^ j * z ^ (m - j)‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖(z + h) ^ j * z ^ (m - j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (m + 1), R ^ m := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖z + h‖ ^ j * ‖z‖ ^ (m - j)
              ≤ R ^ j * R ^ (m - j) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzh j)
                  (pow_le_pow_left₀ (norm_nonneg _) hz (m - j)) (pow_nonneg (norm_nonneg _) _)
                  (pow_nonneg hR _)
            _ = R ^ (j + (m - j)) := (pow_add R j (m - j)).symm
            _ = R ^ m := by rw [Nat.add_sub_of_le hjm]
      _ = ((m + 1 : ℕ) : ℝ) * R ^ m := by simp

/-- Termwise differentiation of a complex power series `∑' k, c_k z^k` with bounded `|c_k| ≤ 1`
    on `ball (0 : ℂ) 1` via Tannery's theorem (`tendsto_tsum_of_dominated_convergence`). -/
lemma hasDerivAt_power_series_unit_ball {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ => ∑' k : ℕ, (c k : ℂ) * w ^ k)
      (∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1) : ℂ) * z ^ k) z := by
  set R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith [norm_nonneg z]
  have hzR : ‖z‖ < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  set δ : ℝ := R - ‖z‖
  have hδ : 0 < δ := sub_pos.mpr hzR
  have hbound_sum : Summable (fun k : ℕ => (k : ℝ) * R ^ (k - 1)) := by
    have h1 := summable_nat_mul_pow_of_lt_one hR0.le hR1
    have h2 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * R ^ k) := by
      have h3 := h1.add (summable_geometric_of_lt_one hR0.le hR1)
      refine h3.congr fun k => ?_; push_cast; ring
    refine (summable_nat_add_iff 1).mp ?_
    exact h2.congr fun k => by simp [Nat.add_sub_cancel]
  -- Show `HasDerivAt` via slope limit `h → 0` (`h ≠ 0`) using `hasDerivAt_iff_tendsto_slope_zero`!
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hshift : (∑' k : ℕ, (c k : ℂ) * ((k : ℂ) * z ^ (k - 1))) =
      ∑' k : ℕ, ((k + 1 : ℝ) * c (k + 1) : ℂ) * z ^ k := by
    have hsum_z : Summable (fun k : ℕ => (c k : ℂ) * ((k : ℂ) * z ^ (k - 1))) := by
      refine Summable.of_norm_bounded hbound_sum fun k => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow]
      calc |c k| * ((k : ℝ) * ‖z‖ ^ (k - 1))
          ≤ 1 * ((k : ℝ) * R ^ (k - 1)) :=
            mul_le_mul (hc k)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzR.le _) (Nat.cast_nonneg k))
              (by positivity) zero_le_one
        _ = (k : ℝ) * R ^ (k - 1) := one_mul _
    rw [hsum_z.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    congr 1; ext k
    simp only [Nat.add_sub_cancel]
    push_cast; ring
  rw [← hshift]
  have hsum_ball : ∀ w : ℂ, ‖w‖ ≤ R → Summable (fun k : ℕ => (c k : ℂ) * w ^ k) := by
    intro w hw
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hR0.le hR1) fun k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    calc |c k| * ‖w‖ ^ k ≤ 1 * R ^ k :=
          mul_le_mul (hc k) (pow_le_pow_left₀ (norm_nonneg w) hw k) (pow_nonneg (norm_nonneg w) k) zero_le_one
      _ = R ^ k := one_mul _
  have hev_eq : (fun t : ℂ => t⁻¹ • ((∑' k : ℕ, (c k : ℂ) * (z + t) ^ k) - ∑' k : ℕ, (c k : ℂ) * z ^ k)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun t : ℂ => ∑' k : ℕ, (c k : ℂ) * (((z + t) ^ k - z ^ k) / t)) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ), self_mem_nhdsWithin] with t ht ht0
    rw [mem_ball_zero_iff] at ht
    have hzt : ‖z + t‖ ≤ R := by
      calc ‖z + t‖ ≤ ‖z‖ + ‖t‖ := norm_add_le z t
        _ ≤ R := by linarith
    rw [← (hsum_ball (z + t) hzt).tsum_sub (hsum_ball z hzR.le), smul_eq_mul, ← tsum_mul_left]
    congr 1; ext k; ring
  rw [tendsto_congr' hev_eq]
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun k => ?_) ?_
  · have hd := (hasDerivAt_pow k z).const_mul (c k : ℂ)
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [smul_eq_mul]
    ring
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ), self_mem_nhdsWithin] with t ht ht0
    intro k
    rw [mem_ball_zero_iff] at ht
    have hzt : ‖z + t‖ ≤ R := (norm_add_le z t).trans (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |c k| * ‖((z + t) ^ k - z ^ k) / t‖
        ≤ 1 * ((k : ℝ) * R ^ (k - 1)) :=
          mul_le_mul (hc k) (norm_pow_diff_div_le hR0.le hzR.le hzt ht0 k) (norm_nonneg _) zero_le_one
      _ = (k : ℝ) * R ^ (k - 1) := one_mul _

/-- Exact algebraic identity `(∑' k, halfBinom k * z^k)^2 = 1 + z` on `ball (0 : ℂ) 1`. -/
lemma halfBinom_series_sq {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, (halfBinom k : ℂ) * z ^ k) ^ 2 = 1 + z := by
  let f : ℂ → ℂ := fun w => ∑' k : ℕ, (halfBinom k : ℂ) * w ^ k
  have hderiv_f : ∀ w ∈ ball (0 : ℂ) 1,
      HasDerivAt f (∑' k : ℕ, (((k + 1 : ℝ) * halfBinom (k + 1) : ℝ) : ℂ) * w ^ k) w :=
    fun w hw => by
      simpa [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
        hasDerivAt_power_series_unit_ball abs_halfBinom_le_one (mem_ball_zero_iff.mp hw)
  have hode : ∀ w ∈ ball (0 : ℂ) 1, (1 + w) * deriv f w = (1 / 2 : ℂ) * f w := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hdf := hderiv_f w hw
    rw [hdf.deriv]
    have hsum_b : Summable (fun k : ℕ => (halfBinom k : ℂ) * w ^ k) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw1) fun k => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      calc |halfBinom k| * ‖w‖ ^ k ≤ 1 * ‖w‖ ^ k :=
            mul_le_mul_of_nonneg_right (abs_halfBinom_le_one k) (pow_nonneg (norm_nonneg w) k)
        _ = ‖w‖ ^ k := one_mul _
    have hsum_kb : Summable (fun k : ℕ => ((k : ℂ) * (halfBinom k : ℂ)) * w ^ k) := by
      have hgeom := summable_nat_mul_pow_of_lt_one (norm_nonneg w) hw1
      refine Summable.of_norm_bounded hgeom fun k => ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      calc (k : ℝ) * |halfBinom k| * ‖w‖ ^ k ≤ (k : ℝ) * 1 * ‖w‖ ^ k := by
            gcongr; exact abs_halfBinom_le_one k
        _ = (k : ℝ) * ‖w‖ ^ k := by ring
    have hrew : (∑' k : ℕ, (((k + 1 : ℝ) * halfBinom (k + 1) : ℝ) : ℂ) * w ^ k) =
        (1 / 2 : ℂ) * f w - ∑' k : ℕ, ((k : ℂ) * (halfBinom k : ℂ)) * w ^ k := by
      have hpt : ∀ k : ℕ, (((k + 1 : ℝ) * halfBinom (k + 1) : ℝ) : ℂ) * w ^ k =
          (1 / 2 : ℂ) * ((halfBinom k : ℂ) * w ^ k) - ((k : ℂ) * (halfBinom k : ℂ)) * w ^ k := by
        intro k
        rw [halfBinom_rec k]
        push_cast; ring
      simp_rw [hpt]
      rw [hsum_b.mul_left (1 / 2 : ℂ) |>.tsum_sub hsum_kb, tsum_mul_left]
    have hshift_kb : ∑' k : ℕ, ((k : ℂ) * (halfBinom k : ℂ)) * w ^ k =
        w * ∑' k : ℕ, (((k + 1 : ℝ) * halfBinom (k + 1) : ℝ) : ℂ) * w ^ k := by
      rw [hsum_kb.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rw [← tsum_mul_left]
      congr 1; ext k
      rw [pow_succ]; push_cast; ring
    set D : ℂ := ∑' k : ℕ, (((k + 1 : ℝ) * halfBinom (k + 1) : ℝ) : ℂ) * w ^ k
    set K : ℂ := ∑' k : ℕ, ((k : ℂ) * (halfBinom k : ℂ)) * w ^ k
    have h1 : D = (1 / 2 : ℂ) * f w - K := hrew
    have h2 : K = w * D := hshift_kb
    change (1 + w) * D = (1 / 2 : ℂ) * f w
    rw [h2] at h1
    linear_combination h1
  let g : ℂ → ℂ := fun w => (f w) ^ 2 / (1 + w)
  have hdg : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt g 0 w := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w : 1 + w ≠ 0 := by
      intro h
      have : w = -1 := eq_neg_of_add_eq_zero_right h
      rw [this, norm_neg, norm_one] at hw1
      exact lt_irrefl 1 hw1
    have hdf : HasDerivAt f (deriv f w) w := (hderiv_f w hw).differentiableAt.hasDerivAt
    have hd1 : HasDerivAt (fun u : ℂ => (f u) ^ 2) (2 * f w * deriv f w) w := by
      have hm := hdf.mul hdf
      have hfn : (fun u : ℂ => (f u) ^ 2) = (fun u : ℂ => f u * f u) := funext fun u => sq (f u)
      rw [hfn]
      convert hm using 1; ring
    have hd2 : HasDerivAt (fun u : ℂ => 1 + u) 1 w := by
      simpa using (hasDerivAt_id' w).const_add (1 : ℂ)
    have hq := hd1.div hd2 h1w
    convert hq using 1
    have hode_w := hode w hw
    have hnum : 2 * f w * deriv f w * (1 + w) - f w ^ 2 * 1 = 0 := by
      linear_combination 2 * f w * hode_w
    rw [hnum, zero_div]
  have hconst : g z = g 0 :=
    (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hdg w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        have h := (hdg w hw).hasFDerivAt.hasFDerivWithinAt (s := ball 0 1)
        rw [h.fderivWithin (isOpen_ball.uniqueDiffWithinAt hw)]
        simp)
      (mem_ball_zero_iff.mpr hz) (mem_ball_self zero_lt_one)
  have hg0 : g 0 = 1 := by
    have hf0 : f 0 = 1 := by
      dsimp [f]
      rw [tsum_eq_single 0]
      · simp [halfBinom]
      · intro k hk; simp [zero_pow hk]
    simp [g, hf0]
  have h1z : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg, norm_one] at hz
    exact lt_irrefl 1 hz
  rw [hg0] at hconst
  exact (div_eq_one_iff_eq h1z).mp hconst

/-- Exact algebraic identity `(∑' k, invSqrtBinom k * z^k)^2 = (1 + z)⁻¹` on `ball (0 : ℂ) 1`. -/
lemma invSqrtBinom_series_sq {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, (invSqrtBinom k : ℂ) * z ^ k) ^ 2 = (1 + z)⁻¹ := by
  let f : ℂ → ℂ := fun w => ∑' k : ℕ, (invSqrtBinom k : ℂ) * w ^ k
  have hderiv_f : ∀ w ∈ ball (0 : ℂ) 1,
      HasDerivAt f (∑' k : ℕ, (((k + 1 : ℝ) * invSqrtBinom (k + 1) : ℝ) : ℂ) * w ^ k) w :=
    fun w hw => by
      simpa [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
        hasDerivAt_power_series_unit_ball abs_invSqrtBinom_le_one (mem_ball_zero_iff.mp hw)
  have hode : ∀ w ∈ ball (0 : ℂ) 1, (1 + w) * deriv f w = -(1 / 2 : ℂ) * f w := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hdf := hderiv_f w hw
    rw [hdf.deriv]
    have hsum_a : Summable (fun k : ℕ => (invSqrtBinom k : ℂ) * w ^ k) := by
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg w) hw1) fun k => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      calc |invSqrtBinom k| * ‖w‖ ^ k ≤ 1 * ‖w‖ ^ k :=
            mul_le_mul_of_nonneg_right (abs_invSqrtBinom_le_one k) (pow_nonneg (norm_nonneg w) k)
        _ = ‖w‖ ^ k := one_mul _
    have hsum_ka : Summable (fun k : ℕ => ((k : ℂ) * (invSqrtBinom k : ℂ)) * w ^ k) := by
      have hgeom := summable_nat_mul_pow_of_lt_one (norm_nonneg w) hw1
      refine Summable.of_norm_bounded hgeom fun k => ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      calc (k : ℝ) * |invSqrtBinom k| * ‖w‖ ^ k ≤ (k : ℝ) * 1 * ‖w‖ ^ k := by
            gcongr; exact abs_invSqrtBinom_le_one k
        _ = (k : ℝ) * ‖w‖ ^ k := by ring
    have hrew : (∑' k : ℕ, (((k + 1 : ℝ) * invSqrtBinom (k + 1) : ℝ) : ℂ) * w ^ k) =
        -(1 / 2 : ℂ) * f w - ∑' k : ℕ, ((k : ℂ) * (invSqrtBinom k : ℂ)) * w ^ k := by
      have hpt : ∀ k : ℕ, (((k + 1 : ℝ) * invSqrtBinom (k + 1) : ℝ) : ℂ) * w ^ k =
          -(1 / 2 : ℂ) * ((invSqrtBinom k : ℂ) * w ^ k) - ((k : ℂ) * (invSqrtBinom k : ℂ)) * w ^ k := by
        intro k
        rw [invSqrtBinom_rec k]
        push_cast; ring
      simp_rw [hpt]
      rw [hsum_a.mul_left (-(1 / 2 : ℂ)) |>.tsum_sub hsum_ka, tsum_mul_left]
    have hshift_ka : ∑' k : ℕ, ((k : ℂ) * (invSqrtBinom k : ℂ)) * w ^ k =
        w * ∑' k : ℕ, (((k + 1 : ℝ) * invSqrtBinom (k + 1) : ℝ) : ℂ) * w ^ k := by
      rw [hsum_ka.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rw [← tsum_mul_left]
      congr 1; ext k
      rw [pow_succ]; push_cast; ring
    set D : ℂ := ∑' k : ℕ, (((k + 1 : ℝ) * invSqrtBinom (k + 1) : ℝ) : ℂ) * w ^ k
    set K : ℂ := ∑' k : ℕ, ((k : ℂ) * (invSqrtBinom k : ℂ)) * w ^ k
    have h1 : D = -(1 / 2 : ℂ) * f w - K := hrew
    have h2 : K = w * D := hshift_ka
    change (1 + w) * D = -(1 / 2 : ℂ) * f w
    rw [h2] at h1
    linear_combination h1
  let g : ℂ → ℂ := fun w => (1 + w) * (f w) ^ 2
  have hdg : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt g 0 w := by
    intro w hw
    have hdf : HasDerivAt f (deriv f w) w := (hderiv_f w hw).differentiableAt.hasDerivAt
    have hd1 : HasDerivAt (fun u : ℂ => 1 + u) 1 w := by
      simpa using (hasDerivAt_id' w).const_add (1 : ℂ)
    have hd2 : HasDerivAt (fun u : ℂ => (f u) ^ 2) (2 * f w * deriv f w) w := by
      have hm := hdf.mul hdf
      have hfn : (fun u : ℂ => (f u) ^ 2) = (fun u : ℂ => f u * f u) := funext fun u => sq (f u)
      rw [hfn]
      convert hm using 1; ring
    have hmul := hd1.mul hd2
    convert hmul using 1
    have hode_w := hode w hw
    linear_combination -(2 * f w * hode_w)
  have hconst : g z = g 0 :=
    (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hdg w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        have h := (hdg w hw).hasFDerivAt.hasFDerivWithinAt (s := ball 0 1)
        rw [h.fderivWithin (isOpen_ball.uniqueDiffWithinAt hw)]
        simp)
      (mem_ball_zero_iff.mpr hz) (mem_ball_self zero_lt_one)
  have hg0 : g 0 = 1 := by
    have hf0 : f 0 = 1 := by
      dsimp [f]
      rw [tsum_eq_single 0]
      · simp [invSqrtBinom]
      · intro k hk; simp [zero_pow hk]
    simp [g, hf0]
  rw [hg0] at hconst
  exact eq_inv_of_mul_eq_one_right hconst

/-! ## 3. Exact Parseval Circle Averages for `upperDiskJ` and `kappaSeries` -/

/-- **Theorem 5 (Upper-Disk Parseval Identity, eq. (29)):**
    For `0 ≤ r < 1`, `(2π)⁻¹ ∫_0^{2π} ‖1 - r e^{iθ}‖ dθ - 1 = upperDiskJ r`. -/
theorem upperDiskJ_eq_circle_average {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖) - 1 = upperDiskJ r := by
  have hsum : Summable (fun k : ℕ => |halfBinom k| * |-r| ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_geometric_of_lt_one hr0 hr1)
    rw [abs_neg, abs_of_nonneg hr0]
    calc |halfBinom k| * r ^ k ≤ 1 * r ^ k :=
          mul_le_mul_of_nonneg_right (abs_halfBinom_le_one k) (pow_nonneg hr0 k)
      _ = r ^ k := one_mul _
  have hpars := parseval_power_series_circle (c := halfBinom) (r := -r) hsum
  have hpt : ∀ θ : ℝ,
      ‖∑' k : ℕ, (halfBinom k : ℂ) * ((-r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2 =
        ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
    intro θ
    set z : ℂ := (-r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz : ‖z‖ < 1 := by
      dsimp [z]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      have hre : (Complex.I * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
      exact hr1
    have hsq := halfBinom_series_sq hz
    have hnorm := congrArg norm hsq
    rw [norm_pow] at hnorm
    rw [hnorm]
    congr 1; dsimp [z]; ring
  simp only [Complex.ofReal_neg] at hpars
  simp_rw [hpt, neg_sq, halfBinom_sq] at hpars
  rw [hpars]
  have hsum_sq : Summable (fun k : ℕ => halfBinomSq k * (r ^ 2) ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (halfBinomSq_nonneg k) (by positivity))
      (fun k => ?_) (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith))
    have hle : halfBinomSq k ≤ 1 := by
      rw [← halfBinom_sq]
      nlinarith [sq_abs (halfBinom k), abs_halfBinom_le_one k, abs_nonneg (halfBinom k)]
    calc halfBinomSq k * (r ^ 2) ^ k ≤ 1 * (r ^ 2) ^ k :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg (sq_nonneg r) k)
      _ = (r ^ 2) ^ k := one_mul _
  rw [hsum_sq.tsum_eq_zero_add]
  have h0 : halfBinomSq 0 * (r ^ 2) ^ 0 = 1 := by
    change (1 : ℝ) * (r ^ 2) ^ 0 = 1; ring
  rw [h0, add_sub_cancel_left]
  rfl

/-- **Theorem 5 (Displaced-Disk Parseval Identity, eq. (31)):**
    For `0 ≤ ρ < 1`, `(2π)⁻¹ ∫_0^{2π} ‖1 + ρ e^{iθ}‖⁻¹ dθ = kappaSeries (ρ^2)`. -/
theorem kappaSeries_eq_circle_average {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖(1 : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ = kappaSeries (ρ ^ 2) := by
  have hsum : Summable (fun k : ℕ => |invSqrtBinom k| * |ρ| ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_geometric_of_lt_one hρ0 hρ1)
    rw [abs_of_nonneg hρ0]
    calc |invSqrtBinom k| * ρ ^ k ≤ 1 * ρ ^ k :=
          mul_le_mul_of_nonneg_right (abs_invSqrtBinom_le_one k) (pow_nonneg hρ0 k)
      _ = ρ ^ k := one_mul _
  have hpars := parseval_power_series_circle (c := invSqrtBinom) (r := ρ) hsum
  have hpt : ∀ θ : ℝ,
      ‖∑' k : ℕ, (invSqrtBinom k : ℂ) * ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k‖ ^ 2 =
        ‖(1 : ℂ) + (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ := by
    intro θ
    set z : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz : ‖z‖ < 1 := by
      dsimp [z]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
      have hre : (Complex.I * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
      exact hρ1
    have hsq := invSqrtBinom_series_sq hz
    have hnorm := congrArg norm hsq
    rw [norm_pow, norm_inv] at hnorm
    exact hnorm
  simp_rw [hpt, invSqrtBinom_sq] at hpars
  exact hpars

/-! ## 4. Upper-Disk Circle Average Bound for `‖u‖ - Re u` -/

/-- On the upper-segment circle `x(θ) = -1 + r √B e^{iθ}` (`u(θ) = B - x(θ) √B = B + √B - r B e^{iθ}`),
    the circle average of `‖u‖ - Re u` is bounded by `B * upperDiskJ r + √B`. -/
theorem upperDisk_circleAverage_norm_sub_re {B r : ℝ} (hB : 0 < B) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    circleAverage (fun x : ℂ => ‖(B : ℂ) - x * (Real.sqrt B : ℂ)‖ - ((B : ℂ) - x * (Real.sqrt B : ℂ)).re)
      (-1 : ℂ) (r * Real.sqrt B) ≤ B * upperDiskJ r + Real.sqrt B := by
  rw [Real.circleAverage_def, smul_eq_mul]
  have hsqrtB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hrew : ∀ θ : ℝ,
      (B : ℂ) - circleMap (-1 : ℂ) (r * Real.sqrt B) θ * (Real.sqrt B : ℂ) =
        (B : ℂ) * ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) + (Real.sqrt B : ℂ) := by
    intro θ
    rw [circleMap]
    have hsq : (Real.sqrt B : ℂ) * (Real.sqrt B : ℂ) = (B : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hB.le]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
    rw [hexp, Complex.ofReal_mul]
    linear_combination -(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * hsq
  have hle_pt : ∀ θ : ℝ,
      ‖(B : ℂ) - circleMap (-1 : ℂ) (r * Real.sqrt B) θ * (Real.sqrt B : ℂ)‖ -
        ((B : ℂ) - circleMap (-1 : ℂ) (r * Real.sqrt B) θ * (Real.sqrt B : ℂ)).re ≤
      B * (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - 1) +
        (r * B * Real.cos θ + Real.sqrt B) := by
    intro θ
    rw [hrew θ]
    have hnorm : ‖(B : ℂ) * ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) + (Real.sqrt B : ℂ)‖ ≤
        B * ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ + Real.sqrt B := by
      calc ‖(B : ℂ) * ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) + (Real.sqrt B : ℂ)‖
          ≤ ‖(B : ℂ) * ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ + ‖(Real.sqrt B : ℂ)‖ :=
            norm_add_le _ _
        _ = B * ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ + Real.sqrt B := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hB.le,
              Real.norm_of_nonneg hsqrtB.le]
    have hre : ((B : ℂ) * ((1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) + (Real.sqrt B : ℂ)).re =
        B - r * B * Real.cos θ + Real.sqrt B := by
      have hce : (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
        rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_mul, sub_zero]
      rw [hce]; ring
    rw [hre]; linarith
  have hint_le := intervalIntegral.integral_mono_on (a := 0) (b := 2 * Real.pi)
    (by positivity)
    ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
    ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
    (fun θ _ => hle_pt θ)
  have hcos : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
    rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
  have hrhs_val : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (B * (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - 1) +
        (r * B * Real.cos θ + Real.sqrt B)) = B * upperDiskJ r + Real.sqrt B := by
    have hI1 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - 1) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖) - 2 * Real.pi := by
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _) intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp [smul_eq_mul]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const_mul, hI1,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hcos, mul_zero, zero_add,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hJ := upperDiskJ_eq_circle_average hr0 hr1
    rw [← hJ]
    field_simp
  calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (‖(B : ℂ) - circleMap (-1 : ℂ) (r * Real.sqrt B) θ * (Real.sqrt B : ℂ)‖ -
          ((B : ℂ) - circleMap (-1 : ℂ) (r * Real.sqrt B) θ * (Real.sqrt B : ℂ)).re)
      ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (B * (‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - 1) +
          (r * B * Real.cos θ + Real.sqrt B)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = B * upperDiskJ r + Real.sqrt B := hrhs_val

/-! ## 5. Displaced-Disk Inverse Möbius Map & Exact Harmonic Measure Average -/

/-- Inverse Möbius map `ψ(w) = (s^2 - c^2) w / (s - c w)` mapping `D(0, 1) → D(c, s)` with `0 ↦ 0`. -/
noncomputable def displacedMobiusInv (c s : ℝ) (w : ℂ) : ℂ :=
  ((s ^ 2 - c ^ 2 : ℝ) : ℂ) * w / ((s : ℂ) - (c : ℂ) * w)

lemma displacedMobiusInv_zero (c s : ℝ) : displacedMobiusInv c s 0 = 0 := by
  simp [displacedMobiusInv]

lemma displacedMobiusInv_denom_ne_zero {c s : ℝ} (hc : 0 ≤ c) (hcs : c < s)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : (s : ℂ) - (c : ℂ) * w ≠ 0 := by
  intro h
  have h1 : (s : ℂ) = (c : ℂ) * w := sub_eq_zero.mp h
  have hnorm := congrArg norm h1
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hc] at hnorm
  nlinarith

lemma displacedMobiusInv_comp {c s : ℝ} (hc : 0 ≤ c) (hcs : c < s)
    {z : ℂ} (hz : ((s ^ 2 - c ^ 2 : ℝ) : ℂ) + (c : ℂ) * z ≠ 0) :
    displacedMobiusInv c s (displacedMobius c s z) = z := by
  unfold displacedMobiusInv displacedMobius
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith)
  have hsc : (s : ℂ) ^ 2 - (c : ℂ) ^ 2 ≠ 0 := by
    have : s ^ 2 - c ^ 2 ≠ 0 := by nlinarith
    exact_mod_cast this
  have hz' : ((s ^ 2 - c ^ 2 : ℝ) : ℂ) + (c : ℂ) * z ≠ 0 := hz
  have hz'' : (s : ℂ) ^ 2 - (c : ℂ) ^ 2 + (c : ℂ) * z ≠ 0 := by
    simpa [Complex.ofReal_sub, Complex.ofReal_pow] using hz
  have hdenom : (s : ℂ) - (c : ℂ) * ((s : ℂ) * z / (((s ^ 2 - c ^ 2 : ℝ) : ℂ) + (c : ℂ) * z)) =
      (s : ℂ) * ((s : ℂ) ^ 2 - (c : ℂ) ^ 2) / (((s ^ 2 - c ^ 2 : ℝ) : ℂ) + (c : ℂ) * z) := by
    push_cast; field_simp; ring
  rw [hdenom]
  push_cast
  field_simp

lemma displacedMobiusInv_mem_closedBall {c s : ℝ} (hc : 0 ≤ c) (hcs : c < s)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : displacedMobiusInv c s w ∈ closedBall (c : ℂ) s := by
  rw [mem_closedBall, Complex.dist_eq]
  have hd := displacedMobiusInv_denom_ne_zero hc hcs hw
  have hsub : displacedMobiusInv c s w - (c : ℂ) =
      (s : ℂ) * ((s : ℂ) * w - (c : ℂ)) / ((s : ℂ) - (c : ℂ) * w) := by
    unfold displacedMobiusInv
    push_cast; field_simp; ring
  rw [hsub, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [div_le_iff₀ (norm_pos_iff.mpr hd)]
  have hle : ‖(s : ℂ) * w - (c : ℂ)‖ ≤ ‖(s : ℂ) - (c : ℂ) * w‖ := by
    suffices hsq : ‖(s : ℂ) * w - (c : ℂ)‖ ^ 2 ≤ ‖(s : ℂ) - (c : ℂ) * w‖ ^ 2 by
      nlinarith [norm_nonneg ((s : ℂ) * w - (c : ℂ)), norm_nonneg ((s : ℂ) - (c : ℂ) * w)]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hw2 : w.re * w.re + w.im * w.im ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg w) hw 2
      rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
      exact this
    have hdiff : (s - c * w.re) * (s - c * w.re) + -(c * w.im) * -(c * w.im) -
        ((s * w.re - c) * (s * w.re - c) + s * w.im * (s * w.im)) =
        (s ^ 2 - c ^ 2) * (1 - (w.re * w.re + w.im * w.im)) := by ring
    have hnn : 0 ≤ (s ^ 2 - c ^ 2) * (1 - (w.re * w.re + w.im * w.im)) :=
      mul_nonneg (by nlinarith) (by linarith)
    linarith
  nlinarith

lemma analyticOnNhd_displacedMobiusInv {c s : ℝ} (hc : 0 ≤ c) (hcs : c < s) :
    AnalyticOnNhd ℂ (displacedMobiusInv c s) (closedBall (0 : ℂ) 1) := by
  intro w hw
  rw [mem_closedBall_zero_iff] at hw
  unfold displacedMobiusInv
  have hnum : AnalyticAt ℂ (fun u : ℂ => ((s ^ 2 - c ^ 2 : ℝ) : ℂ) * u) w :=
    analyticAt_const.mul analyticAt_id
  have hden : AnalyticAt ℂ (fun u : ℂ => (s : ℂ) - (c : ℂ) * u) w :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact hnum.div hden (displacedMobiusInv_denom_ne_zero hc hcs hw)

/-- **Harmonic measure average of `Re(ψ w)` on `∂D(0, 1)` is `0` (via geometric power series).** -/
lemma displacedMobiusInv_circleAverage_re {c s : ℝ} (hc : 0 ≤ c) (hcs : c < s) :
    circleAverage (fun w : ℂ => (displacedMobiusInv c s w).re) 0 1 = 0 := by
  -- Expand `ψ(e^{iθ}) = ((s^2 - c^2) / s) * ∑' k, (c/s)^k e^{i(k+1)θ}`; each term integrates to `0`!
  rw [Real.circleAverage_def, smul_eq_mul]
  have hs_pos : 0 < s := by linarith
  set ρ : ℝ := c / s
  have hρ0 : 0 ≤ ρ := div_nonneg hc hs_pos.le
  have hρ1 : ρ < 1 := (div_lt_one hs_pos).mpr hcs
  have hseries : ∀ θ : ℝ, displacedMobiusInv c s (circleMap 0 1 θ) =
      (((s ^ 2 - c ^ 2) / s : ℝ) : ℂ) *
        ∑' k : ℕ, ((ρ : ℂ) ^ k * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))) := by
    intro θ
    set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have he_eq : circleMap 0 1 θ = e := by
      rw [circleMap_zero, Complex.ofReal_one, one_mul]; dsimp [e]; congr 1; ring
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]; rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hρe : ‖(ρ : ℂ) * e‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, he_norm, mul_one]; exact hρ1
    have hgeom : ∑' k : ℕ, ((ρ : ℂ) * e) ^ k = (1 - (ρ : ℂ) * e)⁻¹ :=
      tsum_geometric_of_norm_lt_one hρe
    have hrew : ∑' k : ℕ, ((ρ : ℂ) ^ k * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))) =
        e * ∑' k : ℕ, ((ρ : ℂ) * e) ^ k := by
      rw [← tsum_mul_left]
      congr 1; ext k
      rw [mul_pow]
      have hexp : Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ)) = e * e ^ k := by
        dsimp [e]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp]; ring
    rw [he_eq, hrew, hgeom]
    unfold displacedMobiusInv
    have hsne : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
    have hden : (s : ℂ) - (c : ℂ) * e = (s : ℂ) * (1 - (ρ : ℂ) * e) := by
      dsimp [ρ]; push_cast; field_simp
    have h1ρe : 1 - (ρ : ℂ) * e ≠ 0 := by
      intro h; have := eq_of_sub_eq_zero h; rw [← this, norm_one] at hρe; exact lt_irrefl 1 hρe
    rw [hden]; push_cast; field_simp
  -- Integrate term-by-term via dominated convergence of partial sums!
  let S : ℕ → ℝ → ℂ := fun N θ =>
    ∑ k ∈ Finset.range N, ((ρ : ℂ) ^ k * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ)))
  have hS_int : ∀ N : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), S N θ = 0 := by
    intro N
    dsimp [S]
    rw [intervalIntegral_finset_sum (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have h0 := integral_exp_I_mul_sub_eq (k + 1) 0
    simp only [Nat.cast_zero, sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h0
    rw [h0, mul_zero]
  have htend : Tendsto (fun N => ∫ θ in (0 : ℝ)..(2 * Real.pi), S N θ) atTop
      (nhds (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑' k : ℕ, ((ρ : ℂ) ^ k * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (1 - ρ)⁻¹) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun N => (by fun_prop : Continuous (S N)).aestronglyMeasurable
    · refine Eventually.of_forall fun N => Eventually.of_forall fun θ _ => ?_
      calc ‖S N θ‖ ≤ ∑ k ∈ Finset.range N, ‖(ρ : ℂ) ^ k * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ Finset.range N, ρ ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0, Complex.norm_exp]
            simp [Complex.mul_re]
        _ ≤ ∑' k : ℕ, ρ ^ k := (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ fun k _ => pow_nonneg hρ0 k
        _ = (1 - ρ)⁻¹ := tsum_geometric_of_lt_one hρ0 hρ1
    · refine Eventually.of_forall fun θ _ => ?_
      have hsum_θ : Summable (fun k : ℕ => (ρ : ℂ) ^ k * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))) := by
        refine Summable.of_norm_bounded (summable_geometric_of_lt_one hρ0 hρ1) fun k => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0, Complex.norm_exp]
        simp [Complex.mul_re]
      exact hsum_θ.hasSum.tendsto_sum_nat
  have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑' k : ℕ, ((ρ : ℂ) ^ k * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ))) = 0 :=
    tendsto_nhds_unique htend (by simpa only [hS_int] using tendsto_const_nhds)
  have hint_psi : ∫ θ in (0 : ℝ)..(2 * Real.pi), displacedMobiusInv c s (circleMap 0 1 θ) = 0 := by
    simp_rw [hseries, intervalIntegral.integral_const_mul, hint_zero, mul_zero]
  have hint_cont : IntervalIntegrable (fun θ : ℝ => displacedMobiusInv c s (circleMap 0 1 θ))
      volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact ContinuousOn.comp_continuous
      (fun w hw => (analyticOnNhd_displacedMobiusInv hc hcs w hw).continuousAt.continuousWithinAt)
      (continuous_circleMap 0 1) fun θ => by
        rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_one]
  have hre := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint_cont
  simp only [Complex.reCLM_apply] at hre
  rw [hre, hint_psi, Complex.zero_re, mul_zero]

/-- **Theorem 5 (Exact Harmonic-Measure Integral of `‖ψ w‖` on `∂D(0, 1)`):**
    For `0 ≤ c < s`,
    `circleAverage (fun w => ‖displacedMobiusInv c s w‖) 0 1 = ((s^2 - c^2) / s) * kappaSeries ((c/s)^2)`. -/
theorem displacedMobiusInv_circleAverage_norm {c s : ℝ} (hc : 0 ≤ c) (hcs : c < s) :
    circleAverage (fun w : ℂ => ‖displacedMobiusInv c s w‖) 0 1 =
      ((s ^ 2 - c ^ 2) / s) * kappaSeries ((c / s) ^ 2) := by
  rw [Real.circleAverage_def, smul_eq_mul]
  have hs_pos : 0 < s := by linarith
  have hρ0 : 0 ≤ c / s := div_nonneg hc hs_pos.le
  have hρ1 : c / s < 1 := (div_lt_one hs_pos).mpr hcs
  have hpt : ∀ θ : ℝ, ‖displacedMobiusInv c s (circleMap 0 1 θ)‖ =
      ((s ^ 2 - c ^ 2) / s) * ‖(1 : ℂ) - ((c / s : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ := by
    intro θ
    unfold displacedMobiusInv
    rw [circleMap_zero, Complex.ofReal_one, one_mul, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ s ^ 2 - c ^ 2 by nlinarith)]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
    rw [hexp]
    have hnorm_e : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      have hre : (Complex.I * (θ : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [hnorm_e, mul_one]
    have hfac : (s : ℂ) - (c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
        (s : ℂ) * ((1 : ℂ) - ((c / s : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
      have hsne : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
      push_cast; field_simp
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun θ => ‖(1 : ℂ) + ((c / s : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro θ
    dsimp [g]
    congr 3
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring]
      exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖(1 : ℂ) - ((c / s : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    have hcongr : ∀ θ : ℝ,
        ‖(1 : ℂ) - ((c / s : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹ = g (θ + Real.pi) := by
      intro θ
      dsimp [g]
      congr 2
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
      have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm]; exact Complex.exp_pi_mul_I
      rw [hpi]; ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_comp_add_right]
    simpa [zero_add, add_comm] using hg_per.intervalIntegral_add_eq Real.pi 0
  rw [hshift, show (2 * Real.pi)⁻¹ * (((s ^ 2 - c ^ 2) / s) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
      ((s ^ 2 - c ^ 2) / s) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) by ring]
  rw [kappaSeries_eq_circle_average hρ0 hρ1]

/-! ## 6. Complete Upper-Segment and Lower-Segment Jensen Bounds for Theorem 5 -/

/-- **Theorem 5 (Lower-Segment Displaced-Disk Poisson–Jensen Zero Bound):**
    For any `L₀ > 0`, `M : ℝ`, and function `G : ℂ → ℂ` analytic on `closedBall ((12/5) L₀) ((14/5) L₀)`
    with `G 0 = 1` and `log ‖G z‖ ≤ ‖z‖ - z.re + M` on `sphere ((12/5) L₀) ((14/5) L₀)`,
    any finite set `Z` of distinct real zeros of `G` in `(0, L₀]` satisfies
    `Z.card * log (8 / 5) ≤ (26 / 35) * L₀ * kappaSeries (36 / 49) + M`. -/
theorem displacedDisk_zero_count_bound {L₀ M : ℝ} (hL₀ : 0 < L₀)
    {G : ℂ → ℂ}
    (hG_ana : AnalyticOnNhd ℂ G (closedBall (((12 / 5 : ℝ) * L₀ : ℝ) : ℂ) ((14 / 5 : ℝ) * L₀)))
    (hG0 : G 0 = 1)
    (hG_bound : ∀ z : ℂ, z ∈ sphere (((12 / 5 : ℝ) * L₀ : ℝ) : ℂ) ((14 / 5 : ℝ) * L₀) →
      Real.log ‖G z‖ ≤ ‖z‖ - z.re + M)
    {Z : Finset ℝ} (hZ_sub : ∀ x ∈ Z, x ∈ Ioc 0 L₀) (hZ_zero : ∀ x ∈ Z, G (x : ℂ) = 0) :
    (Z.card : ℝ) * Real.log (8 / 5) ≤ (26 / 35 : ℝ) * L₀ * kappaSeries (36 / 49) + M := by
  set c : ℝ := (12 / 5 : ℝ) * L₀
  set s : ℝ := (14 / 5 : ℝ) * L₀
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hcs : c < s := by dsimp [c, s]; linarith
  let ψ : ℂ → ℂ := displacedMobiusInv c s
  let H : ℂ → ℂ := fun w => G (ψ w)
  have hH_ana : AnalyticOnNhd ℂ H (closedBall (0 : ℂ) 1) := by
    intro w hw
    exact (hG_ana (ψ w) (displacedMobiusInv_mem_closedBall hc0 hcs (mem_closedBall_zero_iff.mp hw))).comp
      (analyticOnNhd_displacedMobiusInv hc0 hcs w hw)
  have hH_abs : AnalyticOnNhd ℂ H (closedBall (0 : ℂ) |(1 : ℝ)|) := by rwa [abs_one]
  have hH0 : H 0 = 1 := by simp [H, ψ, displacedMobiusInv_zero, hG0]
  have hH0_ne : H 0 ≠ 0 := by rw [hH0]; exact one_ne_zero
  let φ_R : ℝ → ℝ := fun x => s * x / (s ^ 2 - c ^ 2 + c * x)
  have hφ_eq : ∀ x : ℝ, (φ_R x : ℂ) = displacedMobius c s (x : ℂ) := by
    intro x; dsimp [φ_R]; unfold displacedMobius; push_cast; rfl
  have hφ_pos : ∀ x ∈ Z, 0 < φ_R x := by
    intro x hx
    have hx1 := (hZ_sub x hx).1
    dsimp [φ_R]
    exact div_pos (by nlinarith) (by nlinarith)
  have hφ_mem : ∀ x ∈ Z, ((φ_R x : ℝ) : ℂ) ∈ closedBall (0 : ℂ) (5 / 8 : ℝ) := by
    intro x hx
    have hxI := hZ_sub x hx
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hφ_pos x hx)]
    dsimp [φ_R, c, s]
    rw [div_le_iff₀ (by nlinarith [hxI.1])]
    nlinarith [hxI.2]
  have hφ_zero : ∀ x ∈ Z, H ((φ_R x : ℝ) : ℂ) = 0 := by
    intro x hx
    have hxI := hZ_sub x hx
    dsimp [H, ψ]
    rw [hφ_eq x, displacedMobiusInv_comp hc0 hcs]
    · exact hZ_zero x hx
    · exact_mod_cast (show s ^ 2 - c ^ 2 + c * x ≠ 0 by nlinarith [hxI.1])
  have hφ_inj : Set.InjOn (fun x : ℝ => ((φ_R x : ℝ) : ℂ)) (Z : Set ℝ) := by
    intro x hx y hy hxy
    have h1 := congrArg (displacedMobiusInv c s) hxy
    dsimp only at h1
    rw [hφ_eq x, hφ_eq y, displacedMobiusInv_comp hc0 hcs, displacedMobiusInv_comp hc0 hcs] at h1
    · exact Complex.ofReal_injective h1
    · exact_mod_cast (show s ^ 2 - c ^ 2 + c * y ≠ 0 by nlinarith [(hZ_sub y hy).1])
    · exact_mod_cast (show s ^ 2 - c ^ 2 + c * x ≠ 0 by nlinarith [(hZ_sub x hx).1])
  have hjensen := hH_abs.circleAverage_log_norm hH0_ne
  rw [abs_one, hH0, norm_one, Real.log_one, add_zero] at hjensen
  have hψ_sphere : ∀ w ∈ sphere (0 : ℂ) 1, ψ w ∈ sphere (c : ℂ) s := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    rw [mem_sphere_iff_norm]
    have hd := displacedMobiusInv_denom_ne_zero hc0 hcs hw.le
    have hsub : ψ w - (c : ℂ) = (s : ℂ) * ((s : ℂ) * w - (c : ℂ)) / ((s : ℂ) - (c : ℂ) * w) := by
      dsimp [ψ]; unfold displacedMobiusInv
      push_cast; field_simp; ring
    rw [hsub, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have heq_norm : ‖(s : ℂ) * w - (c : ℂ)‖ = ‖(s : ℂ) - (c : ℂ) * w‖ := by
      suffices hsq : ‖(s : ℂ) * w - (c : ℂ)‖ ^ 2 = ‖(s : ℂ) - (c : ℂ) * w‖ ^ 2 by
        nlinarith [norm_nonneg ((s : ℂ) * w - (c : ℂ)), norm_nonneg ((s : ℂ) - (c : ℂ) * w)]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hw2 : w.re * w.re + w.im * w.im = 1 := by
        have := congrArg (· ^ 2) hw
        rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at this
        exact this
      have hdiff : (s - c * w.re) * (s - c * w.re) + -(c * w.im) * -(c * w.im) -
          ((s * w.re - c) * (s * w.re - c) + s * w.im * (s * w.im)) =
          (s ^ 2 - c ^ 2) * (1 - (w.re * w.re + w.im * w.im)) := by ring
      rw [hw2, sub_self, mul_zero] at hdiff
      linarith
    rw [heq_norm, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hd)]
  have hψ_cont : ContinuousOn ψ (sphere (0 : ℂ) 1) :=
    fun w hw => (analyticOnNhd_displacedMobiusInv hc0 hcs w (sphere_subset_closedBall hw)).continuousAt.continuousWithinAt
  have hca_le : circleAverage (fun w : ℂ => Real.log ‖H w‖) 0 1 ≤
      circleAverage (fun w : ℂ => ‖ψ w‖ - (ψ w).re + M) 0 1 := by
    refine circleAverage_mono
      ((hH_abs.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm) ?_ fun w hw => ?_
    · refine ContinuousOn.circleIntegrable (by norm_num) ?_
      exact ((hψ_cont.norm).sub (Complex.continuous_re.comp_continuousOn hψ_cont)).add continuousOn_const
    · rw [abs_one] at hw
      exact hG_bound (ψ w) (hψ_sphere w hw)
  have hca_rhs : circleAverage (fun w : ℂ => ‖ψ w‖ - (ψ w).re + M) 0 1 =
      (26 / 35 : ℝ) * L₀ * kappaSeries (36 / 49) + M := by
    have hi1 : CircleIntegrable (fun w : ℂ => ‖ψ w‖) 0 1 :=
      (hψ_cont.norm).circleIntegrable (by norm_num)
    have hi2 : CircleIntegrable (fun w : ℂ => (ψ w).re) 0 1 :=
      (Complex.continuous_re.comp_continuousOn hψ_cont).circleIntegrable (by norm_num)
    have hadd_fn : (fun w : ℂ => ‖ψ w‖ - (ψ w).re + M) =
        ((fun w : ℂ => ‖ψ w‖) - (fun w : ℂ => (ψ w).re)) + (fun _ : ℂ => M) := rfl
    rw [hadd_fn, circleAverage_add (hi1.sub hi2) (circleIntegrable_const _ _ _),
      circleAverage_sub hi1 hi2, circleAverage_const,
      displacedMobiusInv_circleAverage_norm hc0 hcs,
      displacedMobiusInv_circleAverage_re hc0 hcs, sub_zero]
    have hcoeff : (s ^ 2 - c ^ 2) / s = (26 / 35 : ℝ) * L₀ := by
      dsimp [c, s]; field_simp; ring
    have harg : (c / s) ^ 2 = (36 / 49 : ℝ) := by
      dsimp [c, s]; field_simp; ring
    rw [hcoeff, harg]
  have hdiv_nn : ∀ u : ℂ, 0 ≤ (divisor H (closedBall (0 : ℂ) 1) u : ℝ) * Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
    intro u
    by_cases hu : u ∈ closedBall (0 : ℂ) 1
    · have hdiv_ge : (0 : ℝ) ≤ (divisor H (closedBall (0 : ℂ) 1) u : ℝ) :=
        mod_cast hH_ana.divisor_nonneg u
      by_cases hu0 : u = 0
      · subst hu0
        rw [hH_ana.divisor_apply hu,
          (hH_ana 0 (mem_closedBall_self zero_le_one)).analyticOrderAt_eq_zero.mpr hH0_ne]
        simp
      · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hnorm_le : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
        have hlog_nn : 0 ≤ Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
          rw [zero_sub, norm_neg, one_mul]
          exact Real.log_nonneg ((one_le_inv₀ hnorm_pos).mpr hnorm_le)
        exact mul_nonneg hdiv_ge hlog_nn
    · rw [(divisor H (closedBall (0 : ℂ) 1)).apply_eq_zero_of_notMem hu]
      simp
  have hfin_supp : (Function.support fun u : ℂ =>
      (divisor H (closedBall (0 : ℂ) 1) u : ℝ) * Real.log (1 * ‖(0 : ℂ) - u‖⁻¹)).Finite :=
    ((divisor H (closedBall (0 : ℂ) 1)).finiteSupport (isCompact_closedBall _ _)).subset
      fun _ _ => by simp_all
  let S_img : Finset ℂ := Z.image (fun x : ℝ => ((φ_R x : ℝ) : ℂ))
  have hSimg_card : S_img.card = Z.card := Finset.card_image_of_injOn hφ_inj
  have hsum_ge : (Z.card : ℝ) * Real.log (8 / 5) ≤
      ∑ᶠ u : ℂ, (divisor H (closedBall (0 : ℂ) 1) u : ℝ) * Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
    calc (Z.card : ℝ) * Real.log (8 / 5)
        = ∑ _u ∈ S_img, Real.log (8 / 5) := by rw [Finset.sum_const, nsmul_eq_mul, hSimg_card]
      _ ≤ ∑ u ∈ S_img, (divisor H (closedBall (0 : ℂ) 1) u : ℝ) * Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
          refine Finset.sum_le_sum fun u hu => ?_
          rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
          have hmem58 := hφ_mem x hx
          have hdiv1 : (1 : ℤ) ≤ divisor H (closedBall (0 : ℂ) 1) ((φ_R x : ℝ) : ℂ) := by
            have h1 := divisor_ge_one_of_zero (ζ₀ := (0 : ℝ)) (r := 5 / 8) (R := 1)
              (by norm_num) (by norm_num)
              (by simpa using hH_ana) (by simpa using hH0_ne) (by simpa using hmem58) (hφ_zero x hx)
            simp only [Complex.ofReal_zero] at h1
            rwa [(hH_ana.mono (closedBall_subset_closedBall (by norm_num))).divisor_apply hmem58,
              ← hH_ana.divisor_apply (closedBall_subset_closedBall (by norm_num) hmem58)] at h1
          have hdiv_r : (1 : ℝ) ≤ (divisor H (closedBall (0 : ℂ) 1) ((φ_R x : ℝ) : ℂ) : ℝ) := by
            exact_mod_cast hdiv1
          have hφp := hφ_pos x hx
          have hφ_le : φ_R x ≤ 5 / 8 := by
            rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hφp.le] at hmem58
            exact hmem58
          have hlog_ge : Real.log (8 / 5) ≤ Real.log (1 * ‖(0 : ℂ) - ((φ_R x : ℝ) : ℂ)‖⁻¹) := by
            rw [zero_sub, norm_neg, one_mul, Complex.norm_real, Real.norm_of_nonneg hφp.le]
            refine Real.log_le_log (by norm_num) ?_
            rw [div_le_iff₀ (by norm_num), inv_mul_eq_div, le_div_iff₀ hφp]
            linarith
          have hlog_nn : 0 ≤ Real.log (8 / 5) := Real.log_nonneg (by norm_num)
          nlinarith
      _ ≤ ∑ᶠ u : ℂ, (divisor H (closedBall (0 : ℂ) 1) u : ℝ) * Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
          rw [finsum_eq_sum _ hfin_supp]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hdiv_nn u)
          rw [Set.Finite.mem_toFinset, Function.mem_support]
          rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
          have hmem58 := hφ_mem x hx
          have hdiv1 : (1 : ℤ) ≤ divisor H (closedBall (0 : ℂ) 1) ((φ_R x : ℝ) : ℂ) := by
            have h1 := divisor_ge_one_of_zero (ζ₀ := (0 : ℝ)) (r := 5 / 8) (R := 1)
              (by norm_num) (by norm_num)
              (by simpa using hH_ana) (by simpa using hH0_ne) (by simpa using hmem58) (hφ_zero x hx)
            simp only [Complex.ofReal_zero] at h1
            rwa [(hH_ana.mono (closedBall_subset_closedBall (by norm_num))).divisor_apply hmem58,
              ← hH_ana.divisor_apply (closedBall_subset_closedBall (by norm_num) hmem58)] at h1
          have hφp := hφ_pos x hx
          have hφ_le : φ_R x ≤ 5 / 8 := by
            rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hφp.le] at hmem58
            exact hmem58
          have hlog_pos : 0 < Real.log (1 * ‖(0 : ℂ) - ((φ_R x : ℝ) : ℂ)‖⁻¹) := by
            rw [zero_sub, norm_neg, one_mul, Complex.norm_real, Real.norm_of_nonneg hφp.le]
            exact Real.log_pos (by rw [one_lt_inv_iff₀]; exact ⟨hφp, by linarith⟩)
          exact (mul_pos (by exact_mod_cast (show (0 : ℤ) < _ by omega)) hlog_pos).ne'
  linarith [hsum_ge, hjensen, hca_le, hca_rhs]

/-- **Theorem 5 (Upper-Segment Peak-Anchored Jensen Zero Bound, eq. (29)):**
    For `B ≥ 1`, `d = 63/100`, `r = 49/50`, `C ≥ 0`, and `F_B : ℂ → ℂ` analytic on
    `closedBall (-1) (r √B)` with `‖F_B (-1)‖ ≥ 1/4`, real nonpositive on `(0, d √B)`,
    and `log ‖F_B x‖ ≤ ‖B - x √B‖ - (B - x √B).re + C * √B` on `sphere (-1) (r √B)`,
    any finite set `S_hi` of atoms `x ∈ [0, d √B]` where `F_B x = 0` satisfies
    `(2 * S_hi.card - 2) * log (r √B / (1 + d √B)) ≤ B * upperDiskJ r + (C + 1 + log 4) * √B`. -/
theorem upperDisk_atom_count_bound {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C)
    {F_B : ℂ → ℂ}
    (hF_ana : AnalyticOnNhd ℂ F_B (closedBall (-1 : ℂ) ((49 / 50 : ℝ) * Real.sqrt B)))
    (hF_anchor : (1 / 4 : ℝ) ≤ ‖F_B (-1 : ℂ)‖)
    (hF_real : ∀ t ∈ Ioo (0 : ℝ) ((63 / 100 : ℝ) * Real.sqrt B),
      (F_B (t : ℂ)).im = 0 ∧ (F_B (t : ℂ)).re ≤ 0)
    (hF_bound : ∀ x ∈ sphere (-1 : ℂ) ((49 / 50 : ℝ) * Real.sqrt B),
      Real.log ‖F_B x‖ ≤ ‖(B : ℂ) - x * (Real.sqrt B : ℂ)‖ - ((B : ℂ) - x * (Real.sqrt B : ℂ)).re +
        C * Real.sqrt B)
    {S_hi : Finset ℝ}
    (hS_sub : ∀ t ∈ S_hi, t ∈ Icc (0 : ℝ) ((63 / 100 : ℝ) * Real.sqrt B))
    (hS_zero : ∀ t ∈ S_hi, F_B (t : ℂ) = 0) :
    (2 * (S_hi.card : ℝ) - 2) * Real.log ((49 / 50 : ℝ) * Real.sqrt B / (1 + (63 / 100 : ℝ) * Real.sqrt B)) ≤
      B * upperDiskJ (49 / 50) + (C + 1 + Real.log 4) * Real.sqrt B := by
  have hB_pos : 0 < B := by linarith
  have hsqrtB : 1 ≤ Real.sqrt B := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hB
  set R : ℝ := (49 / 50 : ℝ) * Real.sqrt B
  set ρ : ℝ := 1 + (63 / 100 : ℝ) * Real.sqrt B
  by_cases hRρ : R ≤ ρ
  · have hR_pos : 0 < R := by dsimp [R]; positivity
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hJ_nn : 0 ≤ upperDiskJ (49 / 50) := by
      unfold upperDiskJ
      exact tsum_nonneg fun k => mul_nonneg (halfBinomSq_nonneg (k + 1)) (by positivity)
    have hrhs_ge : Real.log 4 * Real.sqrt B ≤ B * upperDiskJ (49 / 50) + (C + 1 + Real.log 4) * Real.sqrt B := by
      nlinarith [mul_nonneg hB_pos.le hJ_nn, mul_nonneg hC (by linarith : 0 ≤ Real.sqrt B)]
    rcases Nat.eq_zero_or_pos S_hi.card with h0 | hpos
    · rw [h0, Nat.cast_zero]
      have hratio : ρ / R ≤ 2 := by
        dsimp [R, ρ]
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hlog_le : -2 * Real.log (R / ρ) ≤ Real.log 4 := by
        rw [show -2 * Real.log (R / ρ) = 2 * Real.log (ρ / R) by
          rw [Real.log_div hR_pos.ne' hρ_pos.ne', Real.log_div hρ_pos.ne' hR_pos.ne']; ring]
        have h1 : Real.log (ρ / R) ≤ Real.log 2 := Real.log_le_log (div_pos hρ_pos hR_pos) hratio
        have h2 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
    · have hlog_le0 : Real.log (R / ρ) ≤ 0 :=
        Real.log_nonpos (div_pos hR_pos hρ_pos).le ((div_le_one hρ_pos).mpr hRρ)
      have h2n : (0 : ℝ) ≤ 2 * (S_hi.card : ℝ) - 2 := by
        have : (1 : ℝ) ≤ (S_hi.card : ℝ) := by exact_mod_cast hpos
        linarith
      have hlhs : (2 * (S_hi.card : ℝ) - 2) * Real.log (R / ρ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h2n hlog_le0
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
  · push Not at hRρ
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hR_pos : 0 < R := hρ_pos.trans hRρ
    have hF_ne : F_B (-1 : ℂ) ≠ 0 := by
      intro h; rw [h, norm_zero] at hF_anchor; norm_num at hF_anchor
    have hF_abs : AnalyticOnNhd ℂ F_B (closedBall (-1 : ℂ) |R|) := by rwa [abs_of_pos hR_pos]
    have hjensen := hF_abs.circleAverage_log_norm hF_ne
    rw [abs_of_pos hR_pos] at hjensen
    have hca_le : circleAverage (fun x : ℂ => Real.log ‖F_B x‖) (-1 : ℂ) R ≤
        B * upperDiskJ (49 / 50) + (C + 1) * Real.sqrt B := by
      have h1 : circleAverage (fun x : ℂ => Real.log ‖F_B x‖) (-1 : ℂ) R ≤
          circleAverage (fun x : ℂ => ‖(B : ℂ) - x * (Real.sqrt B : ℂ)‖ -
            ((B : ℂ) - x * (Real.sqrt B : ℂ)).re + C * Real.sqrt B) (-1 : ℂ) R := by
        refine circleAverage_mono
          ((hF_abs.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm) ?_ fun x hx => ?_
        · exact ((by fun_prop : Continuous _).continuousOn).circleIntegrable hR_pos.le
        · rw [abs_of_pos hR_pos] at hx
          exact hF_bound x hx
      have h2 : circleAverage (fun x : ℂ => ‖(B : ℂ) - x * (Real.sqrt B : ℂ)‖ -
            ((B : ℂ) - x * (Real.sqrt B : ℂ)).re + C * Real.sqrt B) (-1 : ℂ) R =
          circleAverage (fun x : ℂ => ‖(B : ℂ) - x * (Real.sqrt B : ℂ)‖ -
            ((B : ℂ) - x * (Real.sqrt B : ℂ)).re) (-1 : ℂ) R + C * Real.sqrt B := by
        have hadd_fn : (fun x : ℂ => ‖(B : ℂ) - x * (Real.sqrt B : ℂ)‖ -
            ((B : ℂ) - x * (Real.sqrt B : ℂ)).re + C * Real.sqrt B) =
            (fun x : ℂ => ‖(B : ℂ) - x * (Real.sqrt B : ℂ)‖ -
              ((B : ℂ) - x * (Real.sqrt B : ℂ)).re) + (fun _ : ℂ => C * Real.sqrt B) := rfl
        rw [hadd_fn, circleAverage_add ((by fun_prop : Continuous _).continuousOn.circleIntegrable hR_pos.le)
          (circleIntegrable_const _ _ _), circleAverage_const]
      have h3 := upperDisk_circleAverage_norm_sub_re hB_pos (by norm_num : (0 : ℝ) ≤ 49 / 50)
        (by norm_num : (49 / 50 : ℝ) < 1)
      linarith
    have hlog_anchor : -Real.log 4 ≤ Real.log ‖F_B (-1 : ℂ)‖ := by
      have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hF_anchor
      rw [one_div, Real.log_inv] at h1
      exact h1
    have hdiv_nn : ∀ u : ℂ, 0 ≤ (divisor F_B (closedBall (-1 : ℂ) R) u : ℝ) *
        Real.log (R * ‖(-1 : ℂ) - u‖⁻¹) := by
      intro u
      by_cases hu : u ∈ closedBall (-1 : ℂ) R
      · have hdiv_ge : (0 : ℝ) ≤ (divisor F_B (closedBall (-1 : ℂ) R) u : ℝ) :=
          mod_cast hF_ana.divisor_nonneg u
        by_cases hu1 : u = (-1 : ℂ)
        · subst hu1
          rw [hF_ana.divisor_apply hu,
            (hF_ana (-1 : ℂ) (mem_closedBall_self hR_pos.le)).analyticOrderAt_eq_zero.mpr hF_ne]
          simp
        · have hdist_pos : 0 < ‖(-1 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu1))
          have hdist_le : ‖(-1 : ℂ) - u‖ ≤ R := by
            rw [mem_closedBall, Complex.dist_eq, norm_sub_rev] at hu; exact hu
          have hlog_nn : 0 ≤ Real.log (R * ‖(-1 : ℂ) - u‖⁻¹) := by
            refine Real.log_nonneg ?_
            rw [← div_eq_mul_inv, one_le_div hdist_pos]
            exact hdist_le
          exact mul_nonneg hdiv_ge hlog_nn
      · rw [(divisor F_B (closedBall (-1 : ℂ) R)).apply_eq_zero_of_notMem hu]
        simp
    have hfin_supp : (Function.support fun u : ℂ =>
        (divisor F_B (closedBall (-1 : ℂ) R) u : ℝ) * Real.log (R * ‖(-1 : ℂ) - u‖⁻¹)).Finite :=
      ((divisor F_B (closedBall (-1 : ℂ) R)).finiteSupport (isCompact_closedBall _ _)).subset
        fun _ _ => by simp_all
    let S_C : Finset ℂ := S_hi.image (fun t : ℝ => (t : ℂ))
    have hlog_Rρ_pos : 0 < Real.log (R / ρ) := Real.log_pos ((one_lt_div hρ_pos).mpr hRρ)
    have hsum_div : (2 * (S_hi.card : ℝ) - 2) ≤
        ∑ u ∈ S_C, (divisor F_B (closedBall (-1 : ℂ) R) u : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ hab => Complex.ofReal_injective hab)]
      let E : Finset ℝ := {0, (63 / 100 : ℝ) * Real.sqrt B}
      have hE_card : (S_hi ∩ E).card ≤ 2 := by
        calc (S_hi ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
          _ ≤ 2 := Finset.card_le_two
      have hterm : ∀ t ∈ S_hi, (if t ∈ E then (1 : ℝ) else 2) ≤
          (divisor F_B (closedBall (-1 : ℂ) R) (t : ℂ) : ℝ) := by
        intro t ht
        have htI := hS_sub t ht
        have ht_mem : (t : ℂ) ∈ closedBall (-1 : ℂ) ρ := by
          rw [mem_closedBall, Complex.dist_eq,
            show (t : ℂ) - (-1 : ℂ) = ((t + 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith [htI.1])]
          dsimp [ρ]; linarith [htI.2]
        have hdiv_eq : divisor F_B (closedBall (-1 : ℂ) ρ) (t : ℂ) =
            divisor F_B (closedBall (-1 : ℂ) R) (t : ℂ) := by
          rw [(hF_ana.mono (closedBall_subset_closedBall hRρ.le)).divisor_apply ht_mem,
            hF_ana.divisor_apply (closedBall_subset_closedBall hRρ.le ht_mem)]
        split_ifs with hE
        · have h1 := divisor_ge_one_of_zero (ζ₀ := (-1 : ℝ)) (r := ρ) (R := R) hρ_pos hRρ
            (by simpa using hF_ana) (by simpa using hF_ne) (by simpa using ht_mem) (hS_zero t ht)
          rw [Complex.ofReal_neg, Complex.ofReal_one, hdiv_eq] at h1; exact_mod_cast h1
        · have ht0 : 0 < t := lt_of_le_of_ne htI.1 (fun h => hE (by simp [E, h.symm]))
          have ht1 : t < (63 / 100 : ℝ) * Real.sqrt B :=
            lt_of_le_of_ne htI.2 (fun h => hE (by simp [E, h]))
          set δ : ℝ := min t ((63 / 100 : ℝ) * Real.sqrt B - t)
          have hδ : 0 < δ := lt_min ht0 (sub_pos.mpr ht1)
          have h2 := divisor_ge_two_of_real_local_max (ζ₀ := (-1 : ℝ)) (r := ρ) (R := R) hρ_pos hRρ hδ
            (by simpa using hF_ana) (by simpa using hF_ne) (by simpa using ht_mem)
            (hS_zero t ht) (fun s hs => hF_real s ⟨by linarith [hs.1, min_le_left t ((63 / 100 : ℝ) * Real.sqrt B - t)],
              by linarith [hs.2, min_le_right t ((63 / 100 : ℝ) * Real.sqrt B - t)]⟩)
          rw [Complex.ofReal_neg, Complex.ofReal_one, hdiv_eq] at h2; exact_mod_cast h2
      have h1 : ∑ t ∈ S_hi, (if t ∈ E then (1 : ℝ) else 2) ≤
          ∑ t ∈ S_hi, (divisor F_B (closedBall (-1 : ℂ) R) (t : ℂ) : ℝ) :=
        Finset.sum_le_sum hterm
      have h2 : ∑ t ∈ S_hi, (if t ∈ E then (1 : ℝ) else 2) =
          2 * (S_hi.card : ℝ) - ((S_hi ∩ E).card : ℝ) := by
        have hrew : ∀ t ∈ S_hi, (if t ∈ E then (1 : ℝ) else 2) = 2 - (if t ∈ E then (1 : ℝ) else 0) := by
          intro t _; split_ifs <;> norm_num
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_comm, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hfilt : S_hi.filter (fun t => t ∈ E) = S_hi ∩ E := by
          ext t; simp [Finset.mem_inter, Finset.mem_filter]
        rw [hfilt]
      have h3 : ((S_hi ∩ E).card : ℝ) ≤ 2 := by exact_mod_cast hE_card
      linarith
    have hsum_ge : (2 * (S_hi.card : ℝ) - 2) * Real.log (R / ρ) ≤
        ∑ᶠ u : ℂ, (divisor F_B (closedBall (-1 : ℂ) R) u : ℝ) * Real.log (R * ‖(-1 : ℂ) - u‖⁻¹) := by
      calc (2 * (S_hi.card : ℝ) - 2) * Real.log (R / ρ)
          ≤ (∑ u ∈ S_C, (divisor F_B (closedBall (-1 : ℂ) R) u : ℝ)) * Real.log (R / ρ) :=
            mul_le_mul_of_nonneg_right hsum_div hlog_Rρ_pos.le
        _ = ∑ u ∈ S_C, (divisor F_B (closedBall (-1 : ℂ) R) u : ℝ) * Real.log (R / ρ) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ u ∈ S_C, (divisor F_B (closedBall (-1 : ℂ) R) u : ℝ) * Real.log (R * ‖(-1 : ℂ) - u‖⁻¹) := by
            refine Finset.sum_le_sum fun u hu => ?_
            rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
            have htI := hS_sub t ht
            have ht_mem : (t : ℂ) ∈ closedBall (-1 : ℂ) ρ := by
              rw [mem_closedBall, Complex.dist_eq,
                show (t : ℂ) - (-1 : ℂ) = ((t + 1 : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_of_nonneg (by linarith [htI.1])]
              dsimp [ρ]; linarith [htI.2]
            have hdiv_nn' : (0 : ℝ) ≤ (divisor F_B (closedBall (-1 : ℂ) R) (t : ℂ) : ℝ) :=
              mod_cast hF_ana.divisor_nonneg (t : ℂ)
            have hdist_pos : 0 < ‖(-1 : ℂ) - (t : ℂ)‖ := by
              rw [show (-1 : ℂ) - (t : ℂ) = ((-(t + 1) : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [htI.1])]
              linarith [htI.1]
            have hdist_le : ‖(-1 : ℂ) - (t : ℂ)‖ ≤ ρ := by
              rw [mem_closedBall, Complex.dist_eq, norm_sub_rev] at ht_mem; exact ht_mem
            have hlog_le : Real.log (R / ρ) ≤ Real.log (R * ‖(-1 : ℂ) - (t : ℂ)‖⁻¹) := by
              rw [← div_eq_mul_inv]
              exact Real.log_le_log (div_pos hR_pos hρ_pos)
                (div_le_div_of_nonneg_left hR_pos.le hdist_pos hdist_le)
            exact mul_le_mul_of_nonneg_left hlog_le hdiv_nn'
        _ ≤ ∑ᶠ u : ℂ, (divisor F_B (closedBall (-1 : ℂ) R) u : ℝ) * Real.log (R * ‖(-1 : ℂ) - u‖⁻¹) := by
            rw [finsum_eq_sum _ hfin_supp]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hdiv_nn u)
            rw [Set.Finite.mem_toFinset, Function.mem_support]
            rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
            have htI := hS_sub t ht
            have ht_mem : (t : ℂ) ∈ closedBall (-1 : ℂ) ρ := by
              rw [mem_closedBall, Complex.dist_eq,
                show (t : ℂ) - (-1 : ℂ) = ((t + 1 : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_of_nonneg (by linarith [htI.1])]
              dsimp [ρ]; linarith [htI.2]
            have hdiv1 : (1 : ℤ) ≤ divisor F_B (closedBall (-1 : ℂ) R) (t : ℂ) := by
              have h1 := divisor_ge_one_of_zero (ζ₀ := (-1 : ℝ)) (r := ρ) (R := R) hρ_pos hRρ
                (by simpa using hF_ana) (by simpa using hF_ne) (by simpa using ht_mem) (hS_zero t ht)
              rw [Complex.ofReal_neg, Complex.ofReal_one] at h1
              rwa [(hF_ana.mono (closedBall_subset_closedBall hRρ.le)).divisor_apply ht_mem,
                ← hF_ana.divisor_apply (closedBall_subset_closedBall hRρ.le ht_mem)] at h1
            have hdist_pos : 0 < ‖(-1 : ℂ) - (t : ℂ)‖ := by
              rw [show (-1 : ℂ) - (t : ℂ) = ((-(t + 1) : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [htI.1])]
              linarith [htI.1]
            have hdist_lt : ‖(-1 : ℂ) - (t : ℂ)‖ < R := by
              rw [mem_closedBall, Complex.dist_eq, norm_sub_rev] at ht_mem; exact lt_of_le_of_lt ht_mem hRρ
            have hlog_pos : 0 < Real.log (R * ‖(-1 : ℂ) - (t : ℂ)‖⁻¹) := by
              rw [← div_eq_mul_inv]; exact Real.log_pos ((one_lt_div hdist_pos).mpr hdist_lt)
            exact (mul_pos (by exact_mod_cast (show (0 : ℤ) < _ by omega)) hlog_pos).ne'
    have hlog4_le : Real.log 4 ≤ Real.log 4 * Real.sqrt B := by
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
    linarith [hsum_ge, hjensen, hca_le, hlog_anchor, hlog4_le]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
