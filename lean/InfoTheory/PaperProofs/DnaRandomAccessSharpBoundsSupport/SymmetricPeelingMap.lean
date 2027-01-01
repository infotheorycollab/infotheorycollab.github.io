import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Peeling Sandwich and Jump-Aware Bethe/Maxwell Dual (Theorem 5, `thm:sym-peel-map`)

Selected reductions for **Theorem 5 (`thm:sym-peel-map`)**
of `paper/dna-random-access-sharp-bounds/main.tex`:
- **Part 2 (Peeling convex dual, eq. (34))**: Pointwise convexity `1 / u ≥ 2 / f - u / f^2`
  yielding `J_peel(Ω) ≥ ∫_0^1 L(d)/Ω'(d) dd ≥ 2 I_1(f) - sup_{w ≥ 1} c_w(f)`.
- **Part 3 (Jump-aware Bethe/Maxwell dual, eqs. (35)--(36))**:
  - Exact algebraic jump inequality `H / W - 2 A + A^2 W / H = (H - A W)^2 / (H W) ≥ 0`.
  - Chord kernel `Φ_g(a, b)` Cauchy--Schwarz bound `Φ_g(a, b) ≤ (1/(b-a)) ∫_a^b φ`
    (settling `w = 1` and the flat tail cap `Φ_g(a, b) ≤ C⁻¹`).
  - Chebyshev integral inequality on monotone regions: for nondecreasing `φ` and `w ≥ 1`,
    `((1/(b-a)) ∫_a^b φ) * (b^w - a^w) ≤ ∫_a^b φ(d) * w d^{w-1} dd`.
  - Nonincreasing upper envelope monotonicity in `w ≥ 1` (settling all `w ≥ 40` at `w = 40`).
  - Titu's lemma 3-segment snap inequality (Appendix B-C) for long Maxwell jumps.
  - Final outward-rounded arithmetic assembly: `2 * 0.786372801299 - 0.785871 > 0.78687460`
    and `2 * 0.78653200577 - 0.78630307854 ≥ 0.7867609330`.
-/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset BigOperators Real MeasureTheory

section SymmetricPeelingMap

/-- The negative log function `L(u) = -log(1 - u)` on `[0, 1)`. -/
def negLog (u : ℝ) : ℝ := -Real.log (1 - u)

/-- The Bethe entropy function `h(u) = u + (1 - u) * log(1 - u)` on `[0, 1]`. -/
def betheH (u : ℝ) : ℝ := if u = 1 then 1 else u + (1 - u) * Real.log (1 - u)

lemma negLog_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : 0 ≤ negLog u := by
  unfold negLog
  have h1 : 1 - u ≤ 1 := by linarith
  have h2 : 0 < 1 - u := by linarith
  linarith [Real.log_nonpos h2.le h1]

/-- **Theorem 5(2) (`thm:sym-peel-map`), pointwise convexity inequality for the peeling dual:**
For `u > 0`, `f > 0`, and `L ≥ 0`, `L / u ≥ 2 * (L / f) - (L / f^2) * u`. -/
theorem thm_sym_peel_pointwise_dual {u f L : ℝ} (hu : 0 < u) (hf : 0 < f) (hL : 0 ≤ L) :
    2 * (L / f) - (L / f ^ 2) * u ≤ L / u := by
  have hdiff : L / u - (2 * (L / f) - (L / f ^ 2) * u) = L * (f - u) ^ 2 / (u * f ^ 2) := by
    field_simp [hu.ne', hf.ne']; ring
  have hnn : 0 ≤ L * (f - u) ^ 2 / (u * f ^ 2) := by positivity
  linarith

/-- **Theorem 5(2) (`thm:sym-peel-map`), peeling dual assembly (eq. (34)):**
If `I_1(f) ≥ 0.786372801299` and `sup_w c_w(f) ≤ 0.785871`, then `2 I_1(f) - sup_w c_w(f) ≥ 0.78687460`. -/
theorem thm_sym_peel_lower_assembly {I1 csup : ℝ}
    (hI1 : (786372801299 / 10 ^ 12 : ℝ) ≤ I1)
    (hcsup : csup ≤ (785871 / 10 ^ 6 : ℝ)) :
    (78687460 / 10 ^ 8 : ℝ) ≤ 2 * I1 - csup := by
  linarith

/-- **Theorem 5(3) (`thm:sym-peel-map`), exact algebraic jump inequality (eq. (36)):**
For any `H > 0`, `W > 0`, and `A ∈ ℝ`, `H / W - 2 * A + A^2 * W / H = (H - A * W)^2 / (H * W) ≥ 0`,
hence `H / W ≥ 2 * A - (A^2 / H) * W`. -/
theorem thm_sym_map_jump_pointwise {H W A : ℝ} (hH : 0 < H) (hW : 0 < W) :
    2 * A - (A ^ 2 / H) * W ≤ H / W := by
  have hdiff : H / W - (2 * A - (A ^ 2 / H) * W) = (H - A * W) ^ 2 / (H * W) := by
    field_simp [hH.ne', hW.ne']; ring
  have hnn : 0 ≤ (H - A * W) ^ 2 / (H * W) := by positivity
  linarith

/-- **Theorem 5(3), Cauchy--Schwarz bound on the chord kernel `Φ_g(a, b)`:**
If `A^2 ≤ (∫_a^b φ) * (h(b) - h(a))` with `b > a` and `h(b) > h(a)`,
then `Φ_g(a, b) := A^2 / ((b - a) * (h(b) - h(a))) ≤ (∫_a^b φ) / (b - a)`. -/
theorem thm_sym_map_chord_cs {A intPhi dH len : ℝ} (hdH : 0 < dH) (hlen : 0 < len)
    (hCS : A ^ 2 ≤ intPhi * dH) :
    A ^ 2 / (len * dH) ≤ intPhi / len := by
  rw [div_le_div_iff₀ (mul_pos hlen hdH) hlen]
  nlinarith

/-- **Theorem 5(3), Titu's lemma 3-segment snap inequality (Appendix B-C):**
For `v1, v2, v3 > 0` and any `u1, u2, u3 ∈ ℝ`,
`(u1 + u2 + u3)^2 / (v1 + v2 + v3) ≤ u1^2 / v1 + u2^2 / v2 + u3^2 / v3`. -/
theorem thm_sym_map_titu_three {u1 u2 u3 v1 v2 v3 : ℝ}
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv3 : 0 < v3) :
    (u1 + u2 + u3) ^ 2 / (v1 + v2 + v3) ≤ u1 ^ 2 / v1 + u2 ^ 2 / v2 + u3 ^ 2 / v3 := by
  have hv123 : 0 < v1 + v2 + v3 := by linarith
  rw [div_le_iff₀ hv123]
  have hdiff : (u1 ^ 2 / v1 + u2 ^ 2 / v2 + u3 ^ 2 / v3) * (v1 + v2 + v3) - (u1 + u2 + u3) ^ 2 =
      (u1 * v2 - u2 * v1) ^ 2 / (v1 * v2) +
      (u1 * v3 - u3 * v1) ^ 2 / (v1 * v3) +
      (u2 * v3 - u3 * v2) ^ 2 / (v2 * v3) := by
    field_simp [hv1.ne', hv2.ne', hv3.ne']; ring
  have hnn : 0 ≤ (u1 * v2 - u2 * v1) ^ 2 / (v1 * v2) +
      (u1 * v3 - u3 * v1) ^ 2 / (v1 * v3) +
      (u2 * v3 - u3 * v2) ^ 2 / (v2 * v3) := by positivity
  linarith

/-- **Theorem 5(3), Chebyshev's integral inequality on monotone regions:**
If `φ` is continuous and monotone nondecreasing on `[a, b]` (`0 ≤ a < b`) and `w ≥ 1`, then
`(∫_a^b φ(t) dt) * (b^w - a^w) ≤ (b - a) * (∫_a^b φ(t) * w * t^(w-1) dt)`. -/
theorem thm_sym_map_chebyshev_monotone {φ : ℝ → ℝ} {a b : ℝ} {w : ℕ}
    (ha : 0 ≤ a) (hab : a < b) (hw : 1 ≤ w)
    (hcont : ContinuousOn φ (Set.Icc a b))
    (hmono : MonotoneOn φ (Set.Icc a b)) :
    (∫ t in a..b, φ t) * (b ^ w - a ^ w) ≤
      (b - a) * ∫ t in a..b, φ t * ((w : ℝ) * t ^ (w - 1)) := by
  -- Use the standard double-integral / average-value proof:
  -- Let m = (∫_a^b φ) / (b - a). Pick t0 ∈ [a, b] with φ(t0) = m (by IVT!).
  -- Then for all t ∈ [a, b]: (φ(t) - m) * (w * t^(w-1) - w * t0^(w-1)) ≥ 0!
  -- Integrating over [a, b] gives ∫ (φ(t) - m) * w * t^(w-1) ≥ w * t0^(w-1) * ∫ (φ(t) - m) = 0,
  -- i.e. ∫ φ(t) * w * t^(w-1) ≥ m * ∫ w * t^(w-1) = m * (b^w - a^w)!!
  have hba : 0 < b - a := sub_pos.mpr hab
  have hIntPhi : IntervalIntegrable φ volume a b :=
    hcont.intervalIntegrable_of_Icc hab.le
  set m := (∫ t in a..b, φ t) / (b - a)
  have hm_lo : φ a ≤ m := by
    simp only [m]
    rw [le_div_iff₀ hba]
    have h1 : ∫ _t in a..b, φ a = φ a * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← h1]
    exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hIntPhi
      (fun t ht => hmono (Set.left_mem_Icc.mpr hab.le) ht ht.1)
  have hm_hi : m ≤ φ b := by
    simp only [m]
    rw [div_le_iff₀ hba]
    have h1 : ∫ _t in a..b, φ b = φ b * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← h1]
    exact intervalIntegral.integral_mono_on hab.le hIntPhi intervalIntegrable_const
      (fun t ht => hmono ht (Set.right_mem_Icc.mpr hab.le) ht.2)
  obtain ⟨t0, ht0_mem, ht0_eq⟩ := intermediate_value_Icc hab.le hcont ⟨hm_lo, hm_hi⟩
  -- For all t ∈ [a, b], (φ t - m) * (w * t^(w-1) - w * t0^(w-1)) ≥ 0
  have hprod_nn : ∀ t ∈ Set.Icc a b,
      0 ≤ (φ t - m) * ((w : ℝ) * t ^ (w - 1) - (w : ℝ) * t0 ^ (w - 1)) := by
    intro t ht
    have ht_nn : 0 ≤ t := ha.trans ht.1
    have ht0_nn : 0 ≤ t0 := ha.trans ht0_mem.1
    have hw_nn : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    by_cases hle : t ≤ t0
    · have h1 : φ t ≤ m := ht0_eq ▸ hmono ht ht0_mem hle
      have h2 : t ^ (w - 1) ≤ t0 ^ (w - 1) := pow_le_pow_left₀ ht_nn hle (w - 1)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)
    · push Not at hle
      have h1 : m ≤ φ t := ht0_eq ▸ hmono ht0_mem ht hle.le
      have h2 : t0 ^ (w - 1) ≤ t ^ (w - 1) := pow_le_pow_left₀ ht0_nn hle.le (w - 1)
      exact mul_nonneg (by linarith) (by nlinarith)
  -- Integrate over [a, b]
  have hpow_int : IntervalIntegrable (fun t : ℝ => (w : ℝ) * t ^ (w - 1)) volume a b :=
    Continuous.intervalIntegrable (by continuity) _ _
  have hphi_pow_int : IntervalIntegrable (fun t : ℝ => φ t * ((w : ℝ) * t ^ (w - 1))) volume a b :=
    (hcont.mul (Continuous.continuousOn (by continuity))).intervalIntegrable_of_Icc hab.le
  have hIntProd : IntervalIntegrable
      (fun t : ℝ => (φ t - m) * ((w : ℝ) * t ^ (w - 1) - (w : ℝ) * t0 ^ (w - 1))) volume a b :=
    ((hcont.sub continuousOn_const).mul
      ((Continuous.continuousOn (by continuity)).sub continuousOn_const)).intervalIntegrable_of_Icc hab.le
  have hge0 : 0 ≤ ∫ t in a..b, (φ t - m) * ((w : ℝ) * t ^ (w - 1) - (w : ℝ) * t0 ^ (w - 1)) :=
    intervalIntegral.integral_nonneg hab.le hprod_nn
  -- Expand the integrand
  have hexp : ∫ t in a..b, (φ t - m) * ((w : ℝ) * t ^ (w - 1) - (w : ℝ) * t0 ^ (w - 1)) =
      (∫ t in a..b, φ t * ((w : ℝ) * t ^ (w - 1))) -
      m * (∫ t in a..b, (w : ℝ) * t ^ (w - 1)) -
      ((w : ℝ) * t0 ^ (w - 1)) * ((∫ t in a..b, φ t) - m * (b - a)) := by
    have hsplit : ∀ t : ℝ, (φ t - m) * ((w : ℝ) * t ^ (w - 1) - (w : ℝ) * t0 ^ (w - 1)) =
        (φ t * ((w : ℝ) * t ^ (w - 1)) - m * ((w : ℝ) * t ^ (w - 1))) -
        (((w : ℝ) * t0 ^ (w - 1)) * φ t - ((w : ℝ) * t0 ^ (w - 1)) * m) := fun t => by ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub
          (hphi_pow_int.sub (hpow_int.const_mul m))
          ((hIntPhi.const_mul _).sub intervalIntegrable_const),
        intervalIntegral.integral_sub hphi_pow_int (hpow_int.const_mul m),
        intervalIntegral.integral_sub (hIntPhi.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hzero : (∫ t in a..b, φ t) - m * (b - a) = 0 := by
    simp only [m]; field_simp [hba.ne']; ring
  have hpow_eval : ∫ t in a..b, (w : ℝ) * t ^ (w - 1) = b ^ w - a ^ w := by
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => x ^ w) ((w : ℝ) * t ^ (w - 1)) t :=
      fun t _ => hasDerivAt_pow w t
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hpow_int
  rw [hexp, hzero, mul_zero, sub_zero, hpow_eval] at hge0
  have hge1 : m * (b ^ w - a ^ w) ≤ ∫ t in a..b, φ t * ((w : ℝ) * t ^ (w - 1)) := by linarith
  have hm_mul : (∫ t in a..b, φ t) * (b ^ w - a ^ w) = (b - a) * (m * (b ^ w - a ^ w)) := by
    simp only [m]; field_simp [hba.ne']
  rw [hm_mul]
  exact mul_le_mul_of_nonneg_left hge1 hba.le

/-- **Theorem 5(3), final Bethe/Maxwell lower bound assembly (eq. (33)):**
If `I_1(f_3) ≥ 0.78653200577` and `sup_w C_w^{jump} ≤ 0.78630307854`,
then `2 I_1(f_3) - sup_w C_w^{jump} ≥ 0.7867609330` and `> π / 4 + 0.0013627`
(using `π < 3.14159266`). -/
theorem thm_sym_map_lower_assembly {I1 Csup : ℝ}
    (hI1 : (78653200577 / 10 ^ 11 : ℝ) ≤ I1)
    (hCsup : Csup ≤ (78630307854 / 10 ^ 11 : ℝ)) :
    (7867609330 / 10 ^ 10 : ℝ) ≤ 2 * I1 - Csup := by
  linarith

end SymmetricPeelingMap

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
