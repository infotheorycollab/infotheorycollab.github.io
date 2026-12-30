/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessEnergy

/-!
# Theorem 2 (Part 5a): Probabilist's Hermite Polynomials, Real Majorant & Plancherel Identity

Elementary, complex-analysis-free proof of the two Hermite ingredients needed for the
Cauchy–Hermite perturbation bound (Appendix B.3, eq. (20) of `main.tex`):
1. `nat_factorial_le_exp_mul`: `m! ≤ e * m * (m / e)^m` for `m ≥ 1`.
2. `probHermite` & `probHermiteAbs` with exact real generating-function majorant
   `|probHermite m ω| ≤ (m! / R^m) * exp(|ω| R + R^2 / 2)` (`probHermite_cauchy_bound`).
3. `hermite_kernel_plancherel`: exact two-point Plancherel identity for `(-x)^m φ(x)`
   and `(d - x)^n φ(x - d)` by elementary induction on `m + n` using differentiation in `d`.
-/

open scoped BigOperators Topology Real Classical
open Filter Real Set Finset MeasureTheory
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. Stirling Upper Bound `m! ≤ e * m * (m / e)^m` -/

/-- For every `m ≥ 1`, `m! ≤ e * m * (m / e)^m`. -/
lemma nat_factorial_le_exp_mul {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
    rw [mul_div_cancel₀ _ (Real.exp_ne_zero 1)]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) := by
      have hpos : 0 < ((k : ℝ) + 1) / (k : ℝ) := by positivity
      rw [← Real.log_le_log_iff (Real.exp_pos 1) (pow_pos hpos _), Real.log_exp, Real.log_pow]
      have hlog : 1 / ((k : ℝ) + 1) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        rw [Real.log_inv] at h1
        have h2 : 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
          rw [inv_div]; field_simp [hk_pos.ne']; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (k + 1 : ℕ) by positivity)
      push_cast at hmul ⊢
      have hcancel : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp
      linarith
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    calc ((k : ℝ) + 1) * (k.factorial : ℝ)
        ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = Real.exp 1 * ((k : ℝ) + 1) * ((k : ℝ) / Real.exp 1) ^ (k + 1) * Real.exp 1 := by
          rw [pow_succ]; field_simp [(Real.exp_pos 1).ne']
      _ ≤ Real.exp 1 * ((k : ℝ) + 1) * ((k : ℝ) / Real.exp 1) ^ (k + 1) * (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = Real.exp 1 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
          have hEq : (k : ℝ) / Real.exp 1 * (((k : ℝ) + 1) / (k : ℝ)) = ((k : ℝ) + 1) / Real.exp 1 := by
            field_simp [hk_pos.ne']
          push_cast; rw [mul_assoc, mul_assoc, ← mul_pow, hEq]; ring

/-! ## 2. Probabilist's Hermite Polynomials & Real Generating-Function Majorant -/

/-- Probabilist's Hermite polynomials `He_m(ω)`: `He_0 = 1`, `He_1 = ω`, `He_{m+2} = ω He_{m+1} - (m+1) He_m`. -/
def probHermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, ω => ω
  | m + 2, ω => ω * probHermite (m + 1) ω - (m + 1 : ℝ) * probHermite m ω

/-- Unsigned Hermite majorant `He^+_m(x)`: `He^+_0 = 1`, `He^+_1 = x`, `He^+_{m+2} = x He^+_{m+1} + (m+1) He^+_m`. -/
def probHermiteAbs : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | m + 2, x => x * probHermiteAbs (m + 1) x + (m + 1 : ℝ) * probHermiteAbs m x

lemma probHermiteAbs_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ probHermiteAbs m x := by
  induction m using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [probHermiteAbs]
    | 1 => simpa [probHermiteAbs] using hx
    | k + 2 =>
      simp only [probHermiteAbs]
      exact add_nonneg (mul_nonneg hx (ih (k + 1) (by omega)))
        (mul_nonneg (by positivity) (ih k (by omega)))

lemma abs_probHermite_le_probHermiteAbs (m : ℕ) (ω : ℝ) :
    |probHermite m ω| ≤ probHermiteAbs m |ω| := by
  induction m using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [probHermite, probHermiteAbs]
    | 1 => simp [probHermite, probHermiteAbs]
    | k + 2 =>
      simp only [probHermite, probHermiteAbs]
      calc |ω * probHermite (k + 1) ω - (k + 1 : ℝ) * probHermite k ω|
          ≤ |ω * probHermite (k + 1) ω| + |(k + 1 : ℝ) * probHermite k ω| := abs_sub _ _
        _ = |ω| * |probHermite (k + 1) ω| + (k + 1 : ℝ) * |probHermite k ω| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
        _ ≤ |ω| * probHermiteAbs (k + 1) |ω| + (k + 1 : ℝ) * probHermiteAbs k |ω| :=
            add_le_add (mul_le_mul_of_nonneg_left (ih (k + 1) (by omega)) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (ih k (by omega)) (by positivity))

lemma continuous_probHermite (m : ℕ) : Continuous (probHermite m) := by
  induction m using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact continuous_const
    | 1 => exact continuous_id
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      exact (continuous_id.mul h1).sub (continuous_const.mul h0)

/-- Exact exponential-series majorant for `probHermiteAbs`:
    `probHermiteAbs m x ≤ (m! / R^m) * exp(x R + R^2 / 2)` for all `x ≥ 0` and `R > 0`. -/
theorem probHermiteAbs_le_exp (m : ℕ) {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) :
    probHermiteAbs m x ≤ (m.factorial : ℝ) / R ^ m * Real.exp (x * R + R ^ 2 / 2) := by
  -- Prove the explicit closed-form coefficient identity:
  -- `probHermiteAbs m x * R^m / m! = ∑_{j=0}^{⌊m/2⌋} (x R)^{m - 2j} / (m - 2j)! * (R^2 / 2)^j / j!`!
  -- Wait: even simpler! Show by induction on `m` that for EVERY `m`,
  -- `probHermiteAbs m x = ∑ j ∈ Finset.range (m / 2 + 1), (m.factorial : ℝ) / ((m - 2 * j).factorial * 2 ^ j * j.factorial) * x ^ (m - 2 * j)`
  -- OR prove directly that `probHermiteAbs m x / m! * R^m ≤ (∑_{a=0}^m (x R)^a / a!) * (∑_{b=0}^m (R^2 / 2)^b / b!)`!
  -- Let's check the Cauchy product of `exp(x R)` and `exp(R^2 / 2)`:
  -- Let `c (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n / 2 + 1), x ^ (n - 2 * j) / ((n - 2 * j).factorial : ℝ) * ((1 / 2 : ℝ) ^ j / (j.factorial : ℝ))`.
  -- Check the recurrence `(n + 2) * c (n + 2) = x * c (n + 1) + c n`!
  -- Multiply by `n!`: `c n * n! = probHermiteAbs n x`!!
  -- AND `c n * R^n = ∑_{j=0}^{⌊n/2⌋} ((x R)^{n - 2j} / (n - 2j)!) * ((R^2 / 2)^j / j!)`
  -- `≤ (∑_{a=0}^n (x R)^a / a!) * (∑_{b=0}^n (R^2 / 2)^b / b!) ≤ exp(x R) * exp(R^2 / 2) = exp(x R + R^2 / 2)`!!
  let c : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range (n / 2 + 1),
      (x ^ (n - 2 * j) / ((n - 2 * j).factorial : ℝ)) * ((1 / 2 : ℝ) ^ j / (j.factorial : ℝ))
  have hc_eq : ∀ n : ℕ, (n.factorial : ℝ) * c n = probHermiteAbs n x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [c, probHermiteAbs]
      | 1 => simp [c, probHermiteAbs]
      | k + 2 =>
        have hrec : ((k + 2 : ℕ) : ℝ) * c (k + 2) = x * c (k + 1) + c k := by
          -- Every term `j ∈ range ((k+2)/2 + 1)` has `k + 2 = (k + 2 - 2*j) + 2*j`,
          -- so `(k + 2) * (x^{k+2-2j}/(k+2-2j)!) * ((1/2)^j / j!)` splits into:
          -- (A) `x * (x^{k+1-2j}/(k+1-2j)!) * ((1/2)^j / j!)` (when `2*j ≤ k+1`, i.e., `j < (k+1)/2 + 1`)
          -- (B) `(x^{k-2(j-1)}/(k-2(j-1))!) * ((1/2)^{j-1} / (j-1)!)` (when `j ≥ 1`, i.e., `j - 1 < k/2 + 1`)!
          dsimp only [c]
          rw [Finset.mul_sum]
          have hsplit_term : ∀ j ∈ Finset.range ((k + 2) / 2 + 1),
              ((k + 2 : ℕ) : ℝ) * ((x ^ (k + 2 - 2 * j) / ((k + 2 - 2 * j).factorial : ℝ)) *
                ((1 / 2 : ℝ) ^ j / (j.factorial : ℝ))) =
              (if j < (k + 1) / 2 + 1 then
                x * ((x ^ (k + 1 - 2 * j) / ((k + 1 - 2 * j).factorial : ℝ)) *
                  ((1 / 2 : ℝ) ^ j / (j.factorial : ℝ)))
              else 0) +
              (if 1 ≤ j then
                (x ^ (k - 2 * (j - 1)) / ((k - 2 * (j - 1)).factorial : ℝ)) *
                  ((1 / 2 : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ))
              else 0) := by
            intro j hj
            have hj_le : 2 * j ≤ k + 2 := by
              have := Finset.mem_range.mp hj; omega
            have hdecomp : ((k + 2 : ℕ) : ℝ) = ((k + 2 - 2 * j : ℕ) : ℝ) + 2 * (j : ℝ) := by
              have : k + 2 = (k + 2 - 2 * j) + 2 * j := by omega
              exact_mod_cast this
            rw [hdecomp, add_mul]
            congr 1
            · split_ifs with h1
              · have hpos : 1 ≤ k + 2 - 2 * j := by omega
                have hsub : k + 2 - 2 * j = (k + 1 - 2 * j) + 1 := by omega
                rw [hsub, pow_succ, Nat.factorial_succ]
                push_cast
                have hne : ((k + 1 - 2 * j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
                field_simp
              · have h0 : k + 2 - 2 * j = 0 := by omega
                rw [h0]; simp
            · split_ifs with h1
              · rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', rfl⟩
                have hsub : k + 2 - 2 * (j' + 1) = k - 2 * j' := by omega
                rw [show j'.succ = j' + 1 from rfl, hsub, Nat.add_sub_cancel, pow_succ, Nat.factorial_succ]
                push_cast
                have hne : (j' : ℝ) + 1 ≠ 0 := by positivity
                field_simp
              · have h0 : j = 0 := by omega
                rw [h0]; simp
          rw [Finset.sum_congr rfl hsplit_term, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_filter, Finset.mul_sum]
            have hfilt : (Finset.range ((k + 2) / 2 + 1)).filter (fun j => j < (k + 1) / 2 + 1) =
                Finset.range ((k + 1) / 2 + 1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hfilt]
          · rw [← Finset.sum_filter]
            have hfilt : (Finset.range ((k + 2) / 2 + 1)).filter (fun j => 1 ≤ j) =
                (Finset.range (k / 2 + 1)).image (fun j => j + 1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
              · rintro ⟨j', h1, rfl⟩; omega
            rw [hfilt, Finset.sum_image (fun _ _ _ _ h => by omega)]
            refine Finset.sum_congr rfl fun j _ => by simp
        simp only [probHermiteAbs]
        rw [← ih (k + 1) (by omega), ← ih k (by omega)]
        have hfac2 : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        calc ((k + 2).factorial : ℝ) * c (k + 2)
            = ((k + 1).factorial : ℝ) * (((k + 2 : ℕ) : ℝ) * c (k + 2)) := by rw [hfac2]; ring
          _ = ((k + 1).factorial : ℝ) * (x * c (k + 1) + c k) := by rw [hrec]
          _ = x * (((k + 1).factorial : ℝ) * c (k + 1)) + ((k : ℝ) + 1) * ((k.factorial : ℝ) * c k) := by
              rw [hfac1]; push_cast; ring
  have hc_le : c m * R ^ m ≤ Real.exp (x * R + R ^ 2 / 2) := by
    rw [Real.exp_add]
    have hsum1 : ∑ a ∈ Finset.range (m + 1), (x * R) ^ a / (a.factorial : ℝ) ≤ Real.exp (x * R) :=
      Real.sum_le_exp_of_nonneg (mul_nonneg hx hR.le) (m + 1)
    have hsum2 : ∑ b ∈ Finset.range (m / 2 + 1), (R ^ 2 / 2) ^ b / (b.factorial : ℝ) ≤ Real.exp (R ^ 2 / 2) :=
      Real.sum_le_exp_of_nonneg (by positivity) (m / 2 + 1)
    have hcR : c m * R ^ m = ∑ j ∈ Finset.range (m / 2 + 1),
        ((x * R) ^ (m - 2 * j) / ((m - 2 * j).factorial : ℝ)) * ((R ^ 2 / 2) ^ j / (j.factorial : ℝ)) := by
      dsimp only [c]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : 2 * j ≤ m := by have := Finset.mem_range.mp hj; omega
      have hRm : R ^ m = R ^ (m - 2 * j) * (R ^ 2) ^ j := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hj_le]
      rw [hRm, mul_pow, div_pow, div_pow, one_pow]
      ring
    rw [hcR]
    calc ∑ j ∈ Finset.range (m / 2 + 1),
            ((x * R) ^ (m - 2 * j) / ((m - 2 * j).factorial : ℝ)) * ((R ^ 2 / 2) ^ j / (j.factorial : ℝ))
        ≤ ∑ j ∈ Finset.range (m / 2 + 1),
            Real.exp (x * R) * ((R ^ 2 / 2) ^ j / (j.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hmem : m - 2 * j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
          exact (Finset.single_le_sum (f := fun a : ℕ => (x * R) ^ a / (a.factorial : ℝ))
            (fun _ _ => by positivity) hmem).trans hsum1
      _ = Real.exp (x * R) * ∑ j ∈ Finset.range (m / 2 + 1), (R ^ 2 / 2) ^ j / (j.factorial : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (x * R) * Real.exp (R ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hsum2 (Real.exp_pos _).le
  rw [← hc_eq m, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hR m)]
  calc (m.factorial : ℝ) * c m * R ^ m = (m.factorial : ℝ) * (c m * R ^ m) := by ring
    _ ≤ (m.factorial : ℝ) * Real.exp (x * R + R ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg _)

/-- Cauchy–Hermite bound: `|probHermite m ω| ≤ (m! / R^m) * exp(|ω| R + R^2 / 2)` for `R > 0`. -/
theorem probHermite_cauchy_bound (m : ℕ) (ω : ℝ) {R : ℝ} (hR : 0 < R) :
    |probHermite m ω| ≤ (m.factorial : ℝ) / R ^ m * Real.exp (|ω| * R + R ^ 2 / 2) :=
  (abs_probHermite_le_probHermiteAbs m ω).trans (probHermiteAbs_le_exp m (abs_nonneg ω) hR)

/-! ## 3. Exact Two-Point Hermite–Plancherel Identity -/

/-- Phase-shifted trigonometric factor for `m + n`: `cos`, `sin`, `-cos`, `-sin` mod 4. -/
noncomputable def hermiteTrig (k : ℕ) (z : ℝ) : ℝ :=
  match k % 4 with
  | 0 => Real.cos z
  | 1 => Real.sin z
  | 2 => -Real.cos z
  | _ => -Real.sin z

lemma hasDerivAt_hermiteTrig (k : ℕ) (ω d : ℝ) :
    HasDerivAt (fun t : ℝ => hermiteTrig k (ω * t)) (-ω * hermiteTrig (k + 1) (ω * d)) d := by
  have hlin : HasDerivAt (fun t : ℝ => ω * t) ω d := by
    simpa using (hasDerivAt_id d).const_mul ω
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h1 : (k + 1) % 4 = 1 := by omega
    simp only [hermiteTrig, h, h1]
    have hc := (Real.hasDerivAt_cos (ω * d)).comp d hlin
    simpa [Function.comp_def, mul_comm, neg_mul] using hc
  · have h1 : (k + 1) % 4 = 2 := by omega
    simp only [hermiteTrig, h, h1]
    have hs := (Real.hasDerivAt_sin (ω * d)).comp d hlin
    simpa [Function.comp_def, mul_comm, neg_mul, mul_neg] using hs
  · have h1 : (k + 1) % 4 = 3 := by omega
    simp only [hermiteTrig, h, h1]
    have hc := ((Real.hasDerivAt_cos (ω * d)).neg).comp d hlin
    simpa [Function.comp_def, mul_comm, neg_mul, mul_neg] using hc
  · have h1 : (k + 1) % 4 = 0 := by omega
    simp only [hermiteTrig, h, h1]
    have hs := ((Real.hasDerivAt_sin (ω * d)).neg).comp d hlin
    simpa [Function.comp_def, mul_comm, neg_mul, mul_neg] using hs

lemma hermiteTrig_add_two (k : ℕ) (z : ℝ) :
    hermiteTrig (k + 2) z = -hermiteTrig k z := by
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h2 : (k + 2) % 4 = 2 := by omega
    simp [hermiteTrig, h, h2]
  · have h2 : (k + 2) % 4 = 3 := by omega
    simp [hermiteTrig, h, h2]
  · have h2 : (k + 2) % 4 = 0 := by omega
    simp [hermiteTrig, h, h2]
  · have h2 : (k + 2) % 4 = 1 := by omega
    simp [hermiteTrig, h, h2]

lemma hermiteTrig_neg (k : ℕ) (z : ℝ) :
    hermiteTrig k (-z) = (-1 : ℝ) ^ k * hermiteTrig k z := by
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have hev : Even k := Nat.even_iff.mpr (by omega)
    simp [hermiteTrig, h, hev.neg_one_pow]
  · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    simp [hermiteTrig, h, hodd.neg_one_pow]
  · have hev : Even k := Nat.even_iff.mpr (by omega)
    simp [hermiteTrig, h, hev.neg_one_pow]
  · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    simp [hermiteTrig, h, hodd.neg_one_pow]

lemma abs_hermiteTrig_le_one (k : ℕ) (z : ℝ) : |hermiteTrig k z| ≤ 1 := by
  unfold hermiteTrig
  split <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]

private lemma gaussPdf_pos' (x : ℝ) : 0 < gaussPdf x := by
  unfold gaussPdf; positivity

/-- Integrability of `(-x)^m φ(x) (d - x)^n φ(x - d)`. -/
lemma integrable_hermite_gauss_pair (m n : ℕ) (d : ℝ) :
    Integrable (fun x : ℝ => (-x) ^ m * gaussPdf x * ((d - x) ^ n * gaussPdf (x - d))) := by
  -- Bound `|(-x)^m * (d - x)^n| * exp(-x^2/2 - (x-d)^2/2)` by `C * exp(-x^2 / 4)`!
  have hcont : Continuous (fun x : ℝ => (-x) ^ m * gaussPdf x * ((d - x) ^ n * gaussPdf (x - d))) := by
    unfold gaussPdf; fun_prop
  -- `|(-x)^m * (d - x)^n| ≤ (1 + |x|)^m * (1 + |d| + |x|)^n ≤ (1 + |d|)^n * (1 + |x|)^{m+n}`,
  -- and `(1 + |x|)^{m+n} ≤ (m+n)! * exp(1 + |x|)`? Even simpler: `|x|^k ≤ k! * exp(|x|)`!
  have hpoly_exp : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → t ^ k ≤ (k.factorial : ℝ) * Real.exp t := fun k t ht => by
    have hs := Real.sum_le_exp_of_nonneg ht (k + 1)
    have h1 := Finset.single_le_sum (f := fun i : ℕ => t ^ i / (i.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    rw [mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp (h1.trans hs)
  set C : ℝ := ((m + n).factorial : ℝ) * Real.exp (2 + |d|) * Real.exp (1 + 2 * (1 + |d|) ^ 2)
  have hdom : Integrable (fun x : ℝ => C * Real.exp (-(x ^ 2) / 4)) := by
    have hEq : (fun x : ℝ => Real.exp (-(x ^ 2) / 4)) = (fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by
      ext x; congr 1; ring
    rw [show (fun x : ℝ => C * Real.exp (-(x ^ 2) / 4)) = fun x => C * Real.exp (-(1 / 4 : ℝ) * x ^ 2) by
      ext x; congr 2; ring]
    exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_pow,
    abs_of_nonneg (gaussPdf_pos' x).le, abs_of_nonneg (gaussPdf_pos' (x - d)).le]
  have h1 : |x| ^ m * |d - x| ^ n ≤ ((m + n).factorial : ℝ) * Real.exp (|d| + 2 * |x|) := by
    have ha : |x| ≤ |d| + 2 * |x| := by linarith [abs_nonneg d, abs_nonneg x]
    have hb : |d - x| ≤ |d| + 2 * |x| := by
      have := abs_sub d x; linarith [abs_nonneg x]
    calc |x| ^ m * |d - x| ^ n
        ≤ (|d| + 2 * |x|) ^ m * (|d| + 2 * |x|) ^ n :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha m) (pow_le_pow_left₀ (abs_nonneg _) hb n) (by positivity) (by positivity)
      _ = (|d| + 2 * |x|) ^ (m + n) := (pow_add _ m n).symm
      _ ≤ ((m + n).factorial : ℝ) * Real.exp (|d| + 2 * |x|) := hpoly_exp (m + n) _ (by positivity)
  have hgauss : gaussPdf x * gaussPdf (x - d) ≤ Real.exp (-(x ^ 2) / 2) := by
    unfold gaussPdf
    have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    have hexp2 : Real.exp (-((x - d) ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - d)])
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - d) ^ 2) / 2))
        ≤ 1 * Real.exp (-(x ^ 2) / 2) * (1 * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le)
            (mul_le_mul hpi hexp2 (Real.exp_pos _).le zero_le_one) (by positivity) (by positivity)
      _ = Real.exp (-(x ^ 2) / 2) := by ring
  have hquad : 2 * |x| - x ^ 2 / 4 ≤ 4 := by nlinarith [sq_nonneg (|x| - 4), sq_abs x]
  calc |x| ^ m * gaussPdf x * (|d - x| ^ n * gaussPdf (x - d))
      = (|x| ^ m * |d - x| ^ n) * (gaussPdf x * gaussPdf (x - d)) := by ring
    _ ≤ (((m + n).factorial : ℝ) * Real.exp (|d| + 2 * |x|)) * Real.exp (-(x ^ 2) / 2) :=
        mul_le_mul h1 hgauss (mul_nonneg (gaussPdf_pos' x).le (gaussPdf_pos' (x - d)).le) (by positivity)
    _ = ((m + n).factorial : ℝ) * Real.exp (|d| + 2 * |x| - x ^ 2 / 4) * Real.exp (-(x ^ 2) / 4) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ C * Real.exp (-(x ^ 2) / 4) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        dsimp [C]; rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg |d|, abs_nonneg d, hquad])) (Nat.cast_nonneg _)

/-- Integrability of `He_m(ω) * He_n(ω) * exp(-ω^2) * hermiteTrig k (ω * d)`. -/
lemma integrable_hermite_fourier_pair (m n k : ℕ) (d : ℝ) :
    Integrable (fun ω : ℝ => probHermite m ω * probHermite n ω * Real.exp (-(ω ^ 2)) * hermiteTrig k (ω * d)) := by
  have hcont : Continuous (fun ω : ℝ => probHermite m ω * probHermite n ω * Real.exp (-(ω ^ 2)) * hermiteTrig k (ω * d)) := by
    have htrig : Continuous (fun ω : ℝ => hermiteTrig k (ω * d)) := by
      unfold hermiteTrig; split <;> fun_prop
    exact (((continuous_probHermite m).mul (continuous_probHermite n)).mul (by fun_prop)).mul htrig
  set C : ℝ := (m.factorial : ℝ) * (n.factorial : ℝ) * Real.exp 10
  have hdom : Integrable (fun ω : ℝ => C * Real.exp (-(1 / 2 : ℝ) * ω ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have hm := probHermite_cauchy_bound m ω one_pos
  have hn := probHermite_cauchy_bound n ω one_pos
  simp only [one_pow, div_one, mul_one] at hm hn
  have hquad : 2 * |ω| + 1 - ω ^ 2 ≤ 10 - (1 / 2 : ℝ) * ω ^ 2 := by
    nlinarith [sq_nonneg (|ω| - 2), sq_abs ω]
  calc |probHermite m ω| * |probHermite n ω| * Real.exp (-(ω ^ 2)) * |hermiteTrig k (ω * d)|
      ≤ ((m.factorial : ℝ) * Real.exp (|ω| + 1 / 2)) * ((n.factorial : ℝ) * Real.exp (|ω| + 1 / 2)) *
          Real.exp (-(ω ^ 2)) * 1 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hm hn (abs_nonneg _) (by positivity))
          (Real.exp_pos _).le) (abs_hermiteTrig_le_one k (ω * d)) (abs_nonneg _) (by positivity)
    _ = (m.factorial : ℝ) * (n.factorial : ℝ) * Real.exp (2 * |ω| + 1 - ω ^ 2) := by
        rw [mul_one]
        calc (m.factorial : ℝ) * Real.exp (|ω| + 1 / 2) * ((n.factorial : ℝ) * Real.exp (|ω| + 1 / 2)) * Real.exp (-(ω ^ 2))
            = (m.factorial : ℝ) * (n.factorial : ℝ) * (Real.exp (|ω| + 1 / 2) * Real.exp (|ω| + 1 / 2) * Real.exp (-(ω ^ 2))) := by ring
          _ = (m.factorial : ℝ) * (n.factorial : ℝ) * Real.exp (2 * |ω| + 1 - ω ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ C * Real.exp (-(1 / 2 : ℝ) * ω ^ 2) := by
        dsimp [C]
        rw [show (m.factorial : ℝ) * (n.factorial : ℝ) * Real.exp 10 * Real.exp (-(1 / 2 : ℝ) * ω ^ 2) =
          ((m.factorial : ℝ) * (n.factorial : ℝ)) * (Real.exp 10 * Real.exp (-(1 / 2 : ℝ) * ω ^ 2)) by ring,
          ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- **Exact Two-Point Hermite–Plancherel Identity:**
    For all `m, n : ℕ` and `d : ℝ`,
    `∫ x, (-x)^m φ(x) * (d - x)^n φ(x - d) = (2π)⁻¹ * (-1)^m * ∫ ω, He_m(ω) He_n(ω) exp(-ω²) trig_{m+n}(ω d)`. -/
theorem hermite_kernel_plancherel (m n : ℕ) (d : ℝ) :
    ∫ x : ℝ, (-x) ^ m * gaussPdf x * ((d - x) ^ n * gaussPdf (x - d)) =
      (2 * Real.pi)⁻¹ * (-1 : ℝ) ^ m *
        ∫ ω : ℝ, probHermite m ω * probHermite n ω * Real.exp (-(ω ^ 2)) * hermiteTrig (m + n) (ω * d) := by
  suffices h : ∀ N m n : ℕ, m + n = N → ∀ d : ℝ,
      ∫ x : ℝ, (-x) ^ m * gaussPdf x * ((d - x) ^ n * gaussPdf (x - d)) =
        (2 * Real.pi)⁻¹ * (-1 : ℝ) ^ m *
          ∫ ω : ℝ, probHermite m ω * probHermite n ω * Real.exp (-(ω ^ 2)) * hermiteTrig (m + n) (ω * d) by
    exact h (m + n) m n rfl d
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m n hmn d
    -- Symmetry `(a, b, t) ↔ (b, a, t)` with sign `(-1)^(a+b)` via `x ↦ t - x`:
    have hsym_I : ∀ (a b : ℕ) (t : ℝ),
        ∫ x : ℝ, (-x) ^ a * gaussPdf x * ((t - x) ^ b * gaussPdf (x - t)) =
          (-1 : ℝ) ^ (a + b) * ∫ x : ℝ, (-x) ^ b * gaussPdf x * ((t - x) ^ a * gaussPdf (x - t)) := by
      intro a b t
      have hsub := MeasureTheory.integral_sub_left_eq_self (fun x : ℝ => (-x) ^ a * gaussPdf x * ((t - x) ^ b * gaussPdf (x - t))) volume t
      rw [← hsub, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have h1 : (-(t - x)) ^ a = (-1 : ℝ) ^ a * (t - x) ^ a := by rw [← mul_pow]; congr 1; ring
      have h2 : (t - (t - x)) ^ b = (-1 : ℝ) ^ b * (-x) ^ b := by rw [← mul_pow]; congr 1; ring
      have h3 : gaussPdf (t - x) = gaussPdf (x - t) := by unfold gaussPdf; congr 2; ring
      have h4 : gaussPdf (t - x - t) = gaussPdf x := by unfold gaussPdf; congr 2; ring
      rw [h1, h2, h3, h4, pow_add]; ring
    have hsym_J : ∀ (a b : ℕ) (t : ℝ),
        (2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a * ∫ ω : ℝ, probHermite a ω * probHermite b ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + b) (ω * t) =
          (-1 : ℝ) ^ (a + b) * ((2 * Real.pi)⁻¹ * (-1 : ℝ) ^ b * ∫ ω : ℝ, probHermite b ω * probHermite a ω * Real.exp (-(ω ^ 2)) * hermiteTrig (b + a) (ω * t)) := by
      intro a b t
      have hsign : (-1 : ℝ) ^ (a + b) * (-1 : ℝ) ^ b = (-1 : ℝ) ^ a := by
        rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      have hint_eq : ∫ ω : ℝ, probHermite a ω * probHermite b ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + b) (ω * t) =
          ∫ ω : ℝ, probHermite b ω * probHermite a ω * Real.exp (-(ω ^ 2)) * hermiteTrig (b + a) (ω * t) :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => by rw [add_comm b a]; ring)
      rw [hint_eq]
      calc (2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a * _
          = (2 * Real.pi)⁻¹ * ((-1 : ℝ) ^ (a + b) * (-1 : ℝ) ^ b) * _ := by rw [hsign]
        _ = _ := by ring
    have hstep_n : ∀ (a b : ℕ) (hab : a + (b + 1) = N) (t : ℝ),
        ∫ x : ℝ, (-x) ^ a * gaussPdf x * ((t - x) ^ (b + 1) * gaussPdf (x - t)) =
          (2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a *
            ∫ ω : ℝ, probHermite a ω * probHermite (b + 1) ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + (b + 1)) (ω * t) := by
      intro a b hab t
      have heq_fn : (fun s : ℝ => ∫ x : ℝ, (-x) ^ a * gaussPdf x * ((s - x) ^ b * gaussPdf (x - s))) =
          (fun s : ℝ => (2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a *
            ∫ ω : ℝ, probHermite a ω * probHermite b ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + b) (ω * s)) :=
        funext fun s => ih (a + b) (by omega) a b rfl s
      -- Derivative of LHS at `t` is `b * I(a, b - 1, t) - I(a, b + 1, t)`:
      have hderiv_I : HasDerivAt (fun s : ℝ => ∫ x : ℝ, (-x) ^ a * gaussPdf x * ((s - x) ^ b * gaussPdf (x - s)))
          ((if b = 0 then 0 else (b : ℝ) * ∫ x : ℝ, (-x) ^ a * gaussPdf x * ((t - x) ^ (b - 1) * gaussPdf (x - t))) -
            ∫ x : ℝ, (-x) ^ a * gaussPdf x * ((t - x) ^ (b + 1) * gaussPdf (x - t))) t := by
        -- Use `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on `Metric.ball t 1`!
        let F : ℝ → ℝ → ℝ := fun s x => (-x) ^ a * gaussPdf x * ((s - x) ^ b * gaussPdf (x - s))
        let F' : ℝ → ℝ → ℝ := fun s x =>
          (-x) ^ a * gaussPdf x *
            (((if b = 0 then 0 else (b : ℝ) * (s - x) ^ (b - 1)) - (s - x) ^ (b + 1)) * gaussPdf (x - s))
        -- Bound `‖F' s x‖` uniformly for `s ∈ ball t 1`:
        have hpoly_exp : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → r ^ k ≤ (k.factorial : ℝ) * Real.exp r := fun k r hr => by
          have hs := Real.sum_le_exp_of_nonneg hr (k + 1)
          have h1 := Finset.single_le_sum (f := fun i : ℕ => r ^ i / (i.factorial : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
          rw [mul_comm]
          exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp (h1.trans hs)
        set C_b : ℝ := (((a + b + 1).factorial : ℝ) * ((b : ℝ) + 1)) * Real.exp (|t| + 10)
        have hbound_int : Integrable (fun x : ℝ => C_b * Real.exp (-(x ^ 2) / 4)) := by
          rw [show (fun x : ℝ => C_b * Real.exp (-(x ^ 2) / 4)) = fun x => C_b * Real.exp (-(1 / 4 : ℝ) * x ^ 2) by
            ext x; congr 2; ring]
          exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul C_b
        have hhasDeriv : ∀ x s : ℝ, HasDerivAt (fun u => F u x) (F' s x) s := fun x s => by
          dsimp only [F, F']
          have hg : HasDerivAt (fun u => gaussPdf (x - u)) ((x - s) * gaussPdf (x - s)) s := by
            unfold gaussPdf
            have h1 : HasDerivAt (fun u : ℝ => -((x - u) ^ 2) / 2) (x - s) s := by
              have ha : HasDerivAt (fun u : ℝ => x - u) (-1) s := by
                have h := (hasDerivAt_const s x).sub (hasDerivAt_id s)
                simp only [zero_sub] at h; exact h
              have hb := (ha.pow 2).neg.div_const 2
              convert hb using 1; ring
            have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
            convert h2 using 1; ring
          have hp : HasDerivAt (fun u => (u - x) ^ b) (if b = 0 then 0 else (b : ℝ) * (s - x) ^ (b - 1)) s := by
            cases b with
            | zero => simp [hasDerivAt_const]
            | succ b' =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
              have h1 : HasDerivAt (fun u : ℝ => u - x) 1 s := by simpa using (hasDerivAt_id s).sub_const x
              have h2 := h1.pow (b' + 1)
              convert h2 using 1; push_cast; ring
          have hprod := hp.mul hg
          have hmul := hprod.const_mul ((-x) ^ a * gaussPdf x)
          convert hmul using 1; ring
        have hdom_bd : ∀ x : ℝ, ∀ s ∈ Metric.ball t 1, ‖F' s x‖ ≤ C_b * Real.exp (-(x ^ 2) / 4) := by
          intro x s hs
          have hs_bd : |s| ≤ |t| + 1 := by
            have h1 : |s - t| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
            have h2 := abs_sub_abs_le_abs_sub s t; linarith
          rw [Real.norm_eq_abs]
          dsimp only [F']
          have hgauss : gaussPdf x * gaussPdf (x - s) ≤ Real.exp (-(x ^ 2) / 2) := by
            unfold gaussPdf
            have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
              rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
            have hexp2 : Real.exp (-((x - s) ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - s)])
            calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
                    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - s) ^ 2) / 2))
                ≤ 1 * Real.exp (-(x ^ 2) / 2) * (1 * 1) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hpi (Real.exp_pos _).le)
                    (mul_le_mul hpi hexp2 (Real.exp_pos _).le zero_le_one) (by positivity) (by positivity)
              _ = Real.exp (-(x ^ 2) / 2) := by ring
          set r := |t| + 2 + 2 * |x|
          have hr_ge1 : 1 ≤ r := by dsimp [r]; linarith [abs_nonneg t, abs_nonneg x]
          have hx_le : |x| ≤ r := by dsimp [r]; linarith [abs_nonneg t, abs_nonneg x]
          have hsx_le : |s - x| ≤ r := by
            have := abs_sub s x; dsimp [r]; linarith [abs_nonneg x]
          have hmid_le : |(if b = 0 then 0 else (b : ℝ) * (s - x) ^ (b - 1)) - (s - x) ^ (b + 1)| ≤
              ((b : ℝ) + 1) * r ^ (b + 1) := by
            have htri := abs_sub (if b = 0 then 0 else (b : ℝ) * (s - x) ^ (b - 1)) ((s - x) ^ (b + 1))
            have h1 : |if b = 0 then 0 else (b : ℝ) * (s - x) ^ (b - 1)| ≤ (b : ℝ) * r ^ (b + 1) := by
              split_ifs with hb0
              · subst hb0; simp
              · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg b), abs_pow]
                exact mul_le_mul_of_nonneg_left
                  ((pow_le_pow_left₀ (abs_nonneg _) hsx_le (b - 1)).trans (pow_le_pow_right₀ hr_ge1 (by omega)))
                  (Nat.cast_nonneg b)
            have h2 : |(s - x) ^ (b + 1)| ≤ r ^ (b + 1) := by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hsx_le (b + 1)
            linarith
          have hpow_le : |x| ^ a * (((b : ℝ) + 1) * r ^ (b + 1)) ≤
              ((b : ℝ) + 1) * ((a + b + 1).factorial : ℝ) * Real.exp r := by
            have h1 : |x| ^ a * r ^ (b + 1) ≤ r ^ (a + b + 1) := by
              calc |x| ^ a * r ^ (b + 1)
                  ≤ r ^ a * r ^ (b + 1) :=
                    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx_le a) (pow_nonneg (by linarith) _)
                _ = r ^ (a + b + 1) := by rw [← pow_add, add_assoc]
            have h2 := hpoly_exp (a + b + 1) r (by linarith)
            nlinarith [show (0 : ℝ) ≤ (b : ℝ) + 1 by positivity]
          have hquad : |t| + 2 + 2 * |x| - x ^ 2 / 4 ≤ |t| + 10 := by
            nlinarith [sq_nonneg (|x| - 4), sq_abs x]
          have hEq : |(-x) ^ a * gaussPdf x *
              (((if b = 0 then 0 else (b : ℝ) * (s - x) ^ (b - 1)) - (s - x) ^ (b + 1)) * gaussPdf (x - s))| =
              (|x| ^ a * |(if b = 0 then 0 else (b : ℝ) * (s - x) ^ (b - 1)) - (s - x) ^ (b + 1)|) *
                (gaussPdf x * gaussPdf (x - s)) := by
            rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
              abs_of_nonneg (gaussPdf_pos' x).le, abs_of_nonneg (gaussPdf_pos' (x - s)).le]; ring
          rw [hEq]
          calc (|x| ^ a * |(if b = 0 then 0 else (b : ℝ) * (s - x) ^ (b - 1)) - (s - x) ^ (b + 1)|) *
                  (gaussPdf x * gaussPdf (x - s))
              ≤ (((b : ℝ) + 1) * ((a + b + 1).factorial : ℝ) * Real.exp r) * Real.exp (-(x ^ 2) / 2) :=
                mul_le_mul ((mul_le_mul_of_nonneg_left hmid_le (by positivity)).trans hpow_le) hgauss
                  (mul_nonneg (gaussPdf_pos' x).le (gaussPdf_pos' (x - s)).le) (by positivity)
            _ = (((a + b + 1).factorial : ℝ) * ((b : ℝ) + 1)) * Real.exp (r - x ^ 2 / 4) * Real.exp (-(x ^ 2) / 4) := by
                rw [show (((b : ℝ) + 1) * ((a + b + 1).factorial : ℝ) * Real.exp r) * Real.exp (-(x ^ 2) / 2) =
                  (((a + b + 1).factorial : ℝ) * ((b : ℝ) + 1)) * (Real.exp r * Real.exp (-(x ^ 2) / 2)) by ring,
                  ← Real.exp_add, show r + -(x ^ 2) / 2 = (r - x ^ 2 / 4) + -(x ^ 2) / 4 by ring, Real.exp_add]; ring
            _ ≤ C_b * Real.exp (-(x ^ 2) / 4) := by
                dsimp [C_b]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity))
                  (Real.exp_pos _).le
        have hd_raw := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
          (Filter.Eventually.of_forall fun s => (integrable_hermite_gauss_pair a b s).aestronglyMeasurable)
          (integrable_hermite_gauss_pair a b t)
          (by
            have hcont : Continuous (F' t) := by dsimp [F', gaussPdf]; split_ifs <;> fun_prop
            exact hcont.aestronglyMeasurable)
          (Filter.Eventually.of_forall hdom_bd) hbound_int
          (Filter.Eventually.of_forall fun x s _ => hhasDeriv x s)).2
        -- Split `∫ x, F' t x` into the two integrals!
        have hF'_eq : ∫ x : ℝ, F' t x =
            (if b = 0 then 0 else (b : ℝ) * ∫ x : ℝ, (-x) ^ a * gaussPdf x * ((t - x) ^ (b - 1) * gaussPdf (x - t))) -
            ∫ x : ℝ, (-x) ^ a * gaussPdf x * ((t - x) ^ (b + 1) * gaussPdf (x - t)) := by
          have hpt : ∀ x : ℝ, F' t x =
              (if b = 0 then 0 else (b : ℝ) * ((-x) ^ a * gaussPdf x * ((t - x) ^ (b - 1) * gaussPdf (x - t)))) -
              ((-x) ^ a * gaussPdf x * ((t - x) ^ (b + 1) * gaussPdf (x - t))) := fun x => by
            dsimp only [F']; split_ifs <;> ring
          simp_rw [hpt]
          have hint1 : Integrable (fun x : ℝ => if b = 0 then 0 else (b : ℝ) * ((-x) ^ a * gaussPdf x * ((t - x) ^ (b - 1) * gaussPdf (x - t)))) := by
            split_ifs
            · exact integrable_zero _ _ _
            · exact (integrable_hermite_gauss_pair a (b - 1) t).const_mul (b : ℝ)
          rw [integral_sub hint1 (integrable_hermite_gauss_pair a (b + 1) t)]
          congr 1; split_ifs
          · simp
          · rw [integral_const_mul]
        rwa [hF'_eq] at hd_raw
      have hderiv_J : HasDerivAt (fun s : ℝ => (2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a *
            ∫ ω : ℝ, probHermite a ω * probHermite b ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + b) (ω * s))
          ((2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a *
            ∫ ω : ℝ, -(probHermite a ω * (ω * probHermite b ω) * Real.exp (-(ω ^ 2)) * hermiteTrig (a + b + 1) (ω * t))) t := by
        let G : ℝ → ℝ → ℝ := fun s ω => probHermite a ω * probHermite b ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + b) (ω * s)
        let G' : ℝ → ℝ → ℝ := fun s ω => -(probHermite a ω * (ω * probHermite b ω) * Real.exp (-(ω ^ 2)) * hermiteTrig (a + b + 1) (ω * s))
        set C_g : ℝ := (a.factorial : ℝ) * (b.factorial : ℝ) * Real.exp 15
        have hdom_g : Integrable (fun ω : ℝ => C_g * Real.exp (-(1 / 2 : ℝ) * ω ^ 2)) :=
          (integrable_exp_neg_mul_sq (by norm_num)).const_mul C_g
        have hdom_g_bd : ∀ ω : ℝ, ∀ s ∈ Metric.ball t 1, ‖G' s ω‖ ≤ C_g * Real.exp (-(1 / 2 : ℝ) * ω ^ 2) := by
          intro ω s _
          rw [Real.norm_eq_abs]; dsimp only [G']
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
          have ha_bd := probHermite_cauchy_bound a ω one_pos
          have hb_bd := probHermite_cauchy_bound b ω one_pos
          simp only [one_pow, div_one, mul_one] at ha_bd hb_bd
          have hω_exp : |ω| ≤ Real.exp |ω| := by linarith [Real.add_one_le_exp |ω|]
          have hquad : 3 * |ω| + 1 - ω ^ 2 ≤ 15 - (1 / 2 : ℝ) * ω ^ 2 := by
            nlinarith [sq_nonneg (|ω| - 3), sq_abs ω]
          calc |probHermite a ω| * (|ω| * |probHermite b ω|) * Real.exp (-(ω ^ 2)) * |hermiteTrig (a + b + 1) (ω * s)|
              ≤ ((a.factorial : ℝ) * Real.exp (|ω| + 1 / 2)) * (Real.exp |ω| * ((b.factorial : ℝ) * Real.exp (|ω| + 1 / 2))) *
                  Real.exp (-(ω ^ 2)) * 1 := by
                exact mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul ha_bd (mul_le_mul hω_exp hb_bd (abs_nonneg _) (Real.exp_pos _).le) (by positivity) (by positivity))
                  (Real.exp_pos _).le) (abs_hermiteTrig_le_one _ _) (abs_nonneg _) (by positivity)
            _ = (a.factorial : ℝ) * (b.factorial : ℝ) * Real.exp (3 * |ω| + 1 - ω ^ 2) := by
                rw [mul_one]
                calc _ = (a.factorial : ℝ) * (b.factorial : ℝ) *
                    (Real.exp (|ω| + 1 / 2) * Real.exp |ω| * Real.exp (|ω| + 1 / 2) * Real.exp (-(ω ^ 2))) := by ring
                  _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
            _ ≤ C_g * Real.exp (-(1 / 2 : ℝ) * ω ^ 2) := by
                dsimp [C_g]
                rw [show (a.factorial : ℝ) * (b.factorial : ℝ) * Real.exp 15 * Real.exp (-(1 / 2 : ℝ) * ω ^ 2) =
                  ((a.factorial : ℝ) * (b.factorial : ℝ)) * (Real.exp 15 * Real.exp (-(1 / 2 : ℝ) * ω ^ 2)) by ring,
                  ← Real.exp_add]
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        have hhasDeriv_g : ∀ ω s : ℝ, HasDerivAt (fun u => G u ω) (G' s ω) s := fun ω s => by
          dsimp only [G, G']
          have h1 := (hasDerivAt_hermiteTrig (a + b) ω s).const_mul (probHermite a ω * probHermite b ω * Real.exp (-(ω ^ 2)))
          convert h1 using 1; ring
        have hcont_g : Continuous (G' t) := by
          dsimp [G']
          have htrig : Continuous (fun ω : ℝ => hermiteTrig (a + b + 1) (ω * t)) := by
            unfold hermiteTrig; split <;> fun_prop
          exact ((((continuous_probHermite a).mul (continuous_id.mul (continuous_probHermite b))).mul (by fun_prop)).mul htrig).neg
        exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
          (Filter.Eventually.of_forall fun s => (integrable_hermite_fourier_pair a b (a + b) s).aestronglyMeasurable)
          (integrable_hermite_fourier_pair a b (a + b) t)
          hcont_g.aestronglyMeasurable
          (Filter.Eventually.of_forall hdom_g_bd) hdom_g
          (Filter.Eventually.of_forall fun ω s _ => hhasDeriv_g ω s)).2).const_mul ((2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a)
      rw [heq_fn] at hderiv_I
      have hderiv_eq := hderiv_I.unique hderiv_J
      rw [integral_neg] at hderiv_eq
      cases b with
      | zero =>
        simp only [↓reduceIte, zero_sub, add_zero, mul_neg, neg_inj] at hderiv_eq
        rw [hderiv_eq]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only [probHermite, mul_one]
      | succ b' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, mul_neg] at hderiv_eq
        have hih_prev := ih (a + b') (by omega) a b' rfl t
        rw [hih_prev] at hderiv_eq
        have hI_eq : ∫ x : ℝ, (-x) ^ a * gaussPdf x * ((t - x) ^ (b' + 2) * gaussPdf (x - t)) =
            (2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a *
              (∫ ω : ℝ, probHermite a ω * (ω * probHermite (b' + 1) ω) * Real.exp (-(ω ^ 2)) * hermiteTrig (a + (b' + 1) + 1) (ω * t)) +
            ((b' + 1 : ℕ) : ℝ) * ((2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a *
              ∫ ω : ℝ, probHermite a ω * probHermite b' ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + b') (ω * t)) := by
          linarith
        rw [hI_eq]
        have hint1 : Integrable (fun ω : ℝ => probHermite a ω * (ω * probHermite (b' + 1) ω) * Real.exp (-(ω ^ 2)) * hermiteTrig (a + (b' + 2)) (ω * t)) := by
          have hpt : ∀ ω : ℝ, probHermite a ω * (ω * probHermite (b' + 1) ω) * Real.exp (-(ω ^ 2)) * hermiteTrig (a + (b' + 2)) (ω * t) =
              probHermite a ω * probHermite (b' + 2) ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + (b' + 2)) (ω * t) +
              ((b' + 1 : ℕ) : ℝ) * (probHermite a ω * probHermite b' ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + (b' + 2)) (ω * t)) := fun ω => by
            simp only [probHermite]; push_cast; ring
          simp_rw [hpt]
          exact (integrable_hermite_fourier_pair a (b' + 2) (a + (b' + 2)) t).add
            ((integrable_hermite_fourier_pair a b' (a + (b' + 2)) t).const_mul _)
        have h2 := integrable_hermite_fourier_pair a b' (a + b') t
        have htrig_eq : a + (b' + 1) + 1 = a + (b' + 2) := by omega
        rw [htrig_eq,
          show ((b' + 1 : ℕ) : ℝ) * ((2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a * ∫ ω, probHermite a ω * probHermite b' ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + b') (ω * t)) =
          (2 * Real.pi)⁻¹ * (-1 : ℝ) ^ a * ∫ ω, ((b' + 1 : ℕ) : ℝ) * (probHermite a ω * probHermite b' ω * Real.exp (-(ω ^ 2)) * hermiteTrig (a + b') (ω * t)) by
            rw [integral_const_mul]; ring,
          ← mul_add, ← integral_add hint1 (h2.const_mul _)]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only [probHermite]; push_cast
        have hneg : hermiteTrig (a + b') (ω * t) = -hermiteTrig (a + (b' + 2)) (ω * t) := by
          rw [show a + (b' + 2) = (a + b') + 2 by omega, hermiteTrig_add_two, neg_neg]
        rw [hneg]; ring
    cases n with
    | succ n' => exact hstep_n m n' hmn d
    | zero =>
      cases m with
      | zero =>
        simp only [pow_zero, one_mul, mul_one, add_zero, probHermite, hermiteTrig, Nat.zero_mod]
        have hlhs : ∫ x : ℝ, gaussPdf x * gaussPdf (x - d) =
            (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(d ^ 2) / 4) := by
          have hpt : ∀ x : ℝ, gaussPdf x * gaussPdf (x - d) =
              ((2 * Real.pi)⁻¹ * Real.exp (-(d ^ 2) / 4)) * Real.exp (-((x - d / 2) ^ 2)) := fun x => by
            unfold gaussPdf
            have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
            calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
                    ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - d) ^ 2) / 2))
                = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                    (Real.exp (-(x ^ 2) / 2) * Real.exp (-((x - d) ^ 2) / 2)) := by ring
              _ = (2 * Real.pi)⁻¹ * Real.exp (-(d ^ 2) / 4 + -((x - d / 2) ^ 2)) := by
                  rw [hsq, ← Real.exp_add]; congr 2; ring
              _ = _ := by rw [Real.exp_add]; ring
          simp_rw [hpt]
          rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(y ^ 2))) (d / 2)]
          have hgauss : ∫ y : ℝ, Real.exp (-(y ^ 2)) = Real.sqrt Real.pi := by
            simpa using integral_gaussian (1 : ℝ)
          rw [hgauss]
          have hrt : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
            rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by norm_num)]
          rw [hrt]
          have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
          field_simp; nlinarith [hsq]
        have hrhs : (2 * Real.pi)⁻¹ * ∫ ω : ℝ, Real.exp (-(ω ^ 2)) * Real.cos (ω * d) =
            (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(d ^ 2) / 4) := by
          have h1 := integral_cos_mul_exp_neg_sq_div one_pos d
          simp only [div_one, mul_one, mul_comm d] at h1
          have hEq : ∫ ω : ℝ, Real.exp (-(ω ^ 2)) * Real.cos (ω * d) =
              ∫ ω : ℝ, Real.cos (ω * d) * Real.exp (-(ω ^ 2)) :=
            integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
          rw [hEq, h1]
          have hrt : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
            rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by norm_num)]
          rw [hrt]
          have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
          field_simp; nlinarith [hsq]
        rw [hlhs, hrhs]
      | succ m' =>
        rw [hsym_I (m' + 1) 0 d, hsym_J (m' + 1) 0 d]
        congr 1
        exact hstep_n 0 m' (by omega) d

/-- Diagonal (`m = n`) Hermite–Plancherel kernel identity:
    `∫ x, (r - x)^m φ(x - r) * (s - x)^m φ(x - s) = (2π)⁻¹ ∫ ω, He_m(ω)² exp(-ω²) cos(ω (s - r))`. -/
theorem hermite_diag_kernel_plancherel (m : ℕ) (r s : ℝ) :
    ∫ x : ℝ, (r - x) ^ m * gaussPdf (x - r) * ((s - x) ^ m * gaussPdf (x - s)) =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * (s - r)) := by
  have hshift := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : ℝ => (r - x) ^ m * gaussPdf (x - r) * ((s - x) ^ m * gaussPdf (x - s))) r
  rw [← hshift]
  have hpt : ∀ x : ℝ, (r - (x + r)) ^ m * gaussPdf (x + r - r) * ((s - (x + r)) ^ m * gaussPdf (x + r - s)) =
      (-x) ^ m * gaussPdf x * (((s - r) - x) ^ m * gaussPdf (x - (s - r))) := fun x => by
    congr 1
    · congr 1
      · congr 1; ring
      · congr 1; ring
    · congr 1
      · congr 1; ring
      · congr 1; ring
  simp_rw [hpt]
  rw [hermite_kernel_plancherel m m (s - r), mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have htrig : (-1 : ℝ) ^ m * hermiteTrig (m + m) (ω * (s - r)) = Real.cos (ω * (s - r)) := by
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have hm4 : (m + m) % 4 = 0 := by omega
      have hev : Even m := Nat.even_iff.mpr h0
      simp [hermiteTrig, hm4, hev.neg_one_pow]
    · have hm4 : (m + m) % 4 = 2 := by omega
      have hodd : Odd m := Nat.odd_iff.mpr h1
      simp [hermiteTrig, hm4, hodd.neg_one_pow]
  calc (-1 : ℝ) ^ m * (probHermite m ω * probHermite m ω * Real.exp (-(ω ^ 2)) * hermiteTrig (m + m) (ω * (s - r)))
      = probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * ((-1 : ℝ) ^ m * hermiteTrig (m + m) (ω * (s - r))) := by ring
    _ = probHermite m ω ^ 2 * Real.exp (-(ω ^ 2)) * Real.cos (ω * (s - r)) := by rw [htrig]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
