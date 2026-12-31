module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.RacahAndCdC
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination

/-!
# Racah-Weighted Legendre Energy and Elementary Laplace Bounds (Lemma 2)

Formalizes Lemma 2 (`lem:elem_racah`) of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*:
- Standard Legendre polynomials `legP` via the three-term recurrence.
- Part 1 (`lem_elem_racah_part1`): Racah-weighted discrete energy monotonicity `H_m ≤ H_{m-1} ≤ 1`,
  yielding `|P_{m+1}(x) - P_m(x)| ≤ 4 √x`, and discrete Legendre energy tracking `E_m`, yielding
  `|e_m(x)| ≤ C_E (m/n + m^3/n^2)` and `|e_{m+1}(x) - e_m(x)| ≤ 3 C_E √x ((m+1)/n + (m+1)^3/n^2)`
  with explicit universal constant `C_E = 100`.
- Part 2 (`lem_elem_racah_part2`): Laplace's integral representation of `legP m (cos θ)` (proved
  in 5 lines via FTC on `u(φ)^{m+1} (i sin θ sin φ)`), Bessel functions `besselJ0`, `besselJ1`,
  and the elementary bounds `|P_m^Leg(1 - 2x) - J_0(2 m √x)| ≤ 6 m x` and
  `|(P_{m+1}^Leg(1 - 2x) - P_m^Leg(1 - 2x)) + 2 √x J_1(2 m √x)| ≤ 24 m x^{3/2} + 6 x`.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset

/-! ### Part 1: Racah-Weighted Energy and Forced Legendre Error Bounds -/

/-- Auxiliary weight `b_k = ((n+1)^2 - k^2) / (2 n (n+1))`, so `racahA n k = k * b_k`. -/
def racahB (n k : ℕ) : ℝ :=
  (((n : ℝ) + 1) ^ 2 - (k : ℝ) ^ 2) / (2 * (n : ℝ) * ((n : ℝ) + 1))

lemma racahA_eq_mul_racahB (n k : ℕ) : racahA n k = (k : ℝ) * racahB n k := by
  unfold racahA racahB; ring

/-- Standard Legendre polynomial `P_m^Leg(t)` via the three-term recurrence. -/
def legP : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | m + 2, t =>
      ((2 * (m : ℝ) + 3) * t * legP (m + 1) t - ((m : ℝ) + 1) * legP m t) / ((m : ℝ) + 2)

/-- Legendre recurrence at `t = 1 - 2x`:
`(m+1)(P_{m+1} - P_m) - m(P_m - P_{m-1}) + 2(2m+1) x P_m = 0`. -/
lemma legP_diff_rec (m : ℕ) (x : ℝ) :
    ((m + 1 : ℕ) : ℝ) * (legP (m + 1) (1 - 2 * x) - legP m (1 - 2 * x)) -
      (m : ℝ) * (legP m (1 - 2 * x) - legP (m - 1) (1 - 2 * x)) +
      2 * (2 * (m : ℝ) + 1) * x * legP m (1 - 2 * x) = 0 := by
  cases m with
  | zero =>
    simp [legP]
  | succ k =>
    have hden : ((k : ℝ) + 2) ≠ 0 := by positivity
    simp only [legP, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- Racah-to-Legendre difference `e_m(x) = P_m(x) - P_m^Leg(1 - 2x)`. -/
def racahLegErr (n m : ℕ) (x : ℝ) : ℝ :=
  racahP n m x - legP m (1 - 2 * x)

/-- First bound of Lemma 2, Part 1: `|P_{m+1}(x) - P_m(x)| ≤ 4 √x` for `n ≥ 4`,
`0 ≤ m ≤ n / 2`, and `0 < x ≤ 1/4`. -/
lemma racahP_step_bound {n m : ℕ} {x : ℝ}
    (hn : 4 ≤ n) (hm : m ≤ n / 2) (hx0 : 0 < x) (hx1 : x ≤ 1 / 4) :
    |racahP n (m + 1) x - racahP n m x| ≤ 4 * Real.sqrt x := by
  let H : ℕ → ℝ := fun k =>
    (racahB n (k + 1) / (2 * x)) * (racahP n (k + 1) x - racahP n k x) ^ 2 +
      racahP n k x * racahP n (k + 1) x
  -- Monotonicity `H k ≤ H (k - 1)` for `1 ≤ k ≤ n / 2`.
  have hmono : ∀ k, 1 ≤ k → k ≤ n / 2 → H k ≤ H (k - 1) := by
    intro k hk1 hkn
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hrec := racahP_rec_succ (n := n) (k := j) (by omega) (by omega) x
    set d1 := racahP n (j + 2) x - racahP n (j + 1) x
    set d0 := racahP n (j + 1) x - racahP n j x
    have hP : (2 * ((j + 1 : ℕ) : ℝ) + 1) * x * racahP n (j + 1) x =
        racahA n (j + 1) * d0 - racahA n (j + 2) * d1 := by linarith
    have hstep_id :
        2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) * (H (j + 1) - H j) =
        -(racahB n (j + 2) * d1 ^ 2 + racahB n (j + 1) * d0 ^ 2 +
          2 * (racahA n (j + 2) - racahA n (j + 1)) * d1 * d0) := by
      have hHdiff : H (j + 1) - H j =
          (racahB n (j + 2) / (2 * x)) * d1 ^ 2 - (racahB n (j + 1) / (2 * x)) * d0 ^ 2 +
            racahP n (j + 1) x * (d1 + d0) := by
        dsimp [H, d1, d0]; ring
      rw [hHdiff]
      have ha1 := racahA_eq_mul_racahB n (j + 1)
      have ha2 := racahA_eq_mul_racahB n (j + 2)
      have hmul : 2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) *
          ((racahB n (j + 2) / (2 * x)) * d1 ^ 2 - (racahB n (j + 1) / (2 * x)) * d0 ^ 2 +
            racahP n (j + 1) x * (d1 + d0)) =
          (2 * ((j + 1 : ℕ) : ℝ) + 1) * racahB n (j + 2) * d1 ^ 2 -
          (2 * ((j + 1 : ℕ) : ℝ) + 1) * racahB n (j + 1) * d0 ^ 2 +
          2 * ((2 * ((j + 1 : ℕ) : ℝ) + 1) * x * racahP n (j + 1) x) * (d1 + d0) := by
        field_simp
      rw [hmul, hP, ha1, ha2]
      push_cast
      ring
    -- Check `0 ≤ a_{j+2} - a_{j+1} ≤ b_{j+2} ≤ b_{j+1}` for `j + 1 ≤ n / 2`.
    have hden_pos : (0 : ℝ) < 2 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
    have h2j : 2 * ((j : ℝ) + 1) ≤ (n : ℝ) := by
      have : 2 * (j + 1) ≤ n := by omega
      have hr : ((2 * (j + 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
      push_cast at hr; exact hr
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ha_diff_nonneg : 0 ≤ racahA n (j + 2) - racahA n (j + 1) := by
      unfold racahA
      rw [← sub_div]
      refine div_nonneg ?_ hden_pos.le
      push_cast
      nlinarith
    have ha_diff_le_b2 : racahA n (j + 2) - racahA n (j + 1) ≤ racahB n (j + 2) := by
      unfold racahA racahB
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      push_cast
      nlinarith
    have hb2_le_b1 : racahB n (j + 2) ≤ racahB n (j + 1) := by
      unfold racahB
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      push_cast
      nlinarith
    have hquad_nonneg :
        0 ≤ racahB n (j + 2) * d1 ^ 2 + racahB n (j + 1) * d0 ^ 2 +
          2 * (racahA n (j + 2) - racahA n (j + 1)) * d1 * d0 := by
      have h1 : 0 ≤ (racahB n (j + 2) - (racahA n (j + 2) - racahA n (j + 1))) * d1 ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have h2 : 0 ≤ (racahB n (j + 1) - (racahA n (j + 2) - racahA n (j + 1))) * d0 ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have h3 : 0 ≤ (racahA n (j + 2) - racahA n (j + 1)) * (d1 + d0) ^ 2 :=
        mul_nonneg ha_diff_nonneg (sq_nonneg _)
      linarith
    have hfac_pos : 0 < 2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) := by positivity
    nlinarith
  -- By induction, `H m ≤ H 0 ≤ 1`.
  have hHm_le_H0 : H m ≤ H 0 := by
    induction m with
    | zero => exact le_rfl
    | succ k ih =>
      exact (hmono (k + 1) (by omega) hm).trans (by simpa using ih (by omega))
  have hH0_le_1 : H 0 ≤ 1 := by
    have ha1_pos : 0 < racahA n 1 := racahA_pos (by omega) le_rfl (by omega)
    have hb1 : racahB n 1 = racahA n 1 := by rw [racahA_eq_mul_racahB]; simp
    have hH0 : H 0 = 1 - x / (2 * racahA n 1) := by
      dsimp [H]
      rw [racahP_zero, racahP_one, hb1]
      field_simp
      ring
    rw [hH0]
    have : 0 < x / (2 * racahA n 1) := by positivity
    linarith
  have hHm_le_1 : H m ≤ 1 := hHm_le_H0.trans hH0_le_1
  -- Lower bound `b_{m+1} ≥ 3/8` for `n ≥ 4`, `m ≤ n/2`.
  have hb_ge : (3 / 8 : ℝ) ≤ racahB n (m + 1) := by
    unfold racahB
    have hden_pos : (0 : ℝ) < 2 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
    rw [le_div_iff₀ hden_pos]
    have h2m : (2 * (m : ℝ)) ≤ (n : ℝ) := by exact_mod_cast (show 2 * m ≤ n by omega)
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    nlinarith
  -- Deduce `(1/(16x)) d_m^2 ≤ H m ≤ 1`, hence `|d_m| ≤ 4 √x`.
  have hH_rew : H m = (racahB n (m + 1) / (2 * x) - 1 / 2) *
      (racahP n (m + 1) x - racahP n m x) ^ 2 +
      (racahP n m x ^ 2 + racahP n (m + 1) x ^ 2) / 2 := by
    dsimp [H]; ring
  have hcoeff : 1 / (16 * x) ≤ racahB n (m + 1) / (2 * x) - 1 / 2 := by
    have h1 : (3 / 8 : ℝ) / (2 * x) ≤ racahB n (m + 1) / (2 * x) :=
      div_le_div_of_nonneg_right hb_ge (by positivity)
    have h2 : 1 / 2 ≤ 2 / (16 * x) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * x)]
      linarith
    have h3 : (3 / 8 : ℝ) / (2 * x) = 3 / (16 * x) := by ring
    have h4 : 3 / (16 * x) - 2 / (16 * x) = 1 / (16 * x) := by ring
    linarith
  have hdsq_le : (racahP n (m + 1) x - racahP n m x) ^ 2 ≤ 16 * x := by
    have h1 : (1 / (16 * x)) * (racahP n (m + 1) x - racahP n m x) ^ 2 ≤ H m := by
      rw [hH_rew]
      have hsq : 0 ≤ (racahP n m x ^ 2 + racahP n (m + 1) x ^ 2) / 2 := by positivity
      have hm1 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (racahP n (m + 1) x - racahP n m x))
      linarith
    have h2 : (1 / (16 * x)) * (racahP n (m + 1) x - racahP n m x) ^ 2 ≤ 1 := h1.trans hHm_le_1
    have h16x : (0 : ℝ) < 16 * x := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 h16x.le
    field_simp at h3
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((racahP n (m + 1) x - racahP n m x) ^ 2)
      ≤ Real.sqrt (16 * x) := Real.sqrt_le_sqrt hdsq_le
    _ = 4 * Real.sqrt x := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
        have : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]

set_option maxHeartbeats 400000 in
/-- **Lemma 2, Part 1 (Racah-Weighted Legendre Energy Bounds):**
There exists a universal constant `C_E > 0` (explicitly `C_E = 100`) such that for every
`n ≥ 4`, `0 ≤ m ≤ n / 2`, and `0 < x ≤ 1/4`:
1. `|P_{m+1}(x) - P_m(x)| ≤ 4 √x`;
2. `|e_m(x)| ≤ C_E (m/n + m^3/n^2)`;
3. `|e_{m+1}(x) - e_m(x)| ≤ 3 C_E √x ((m+1)/n + (m+1)^3/n^2)`. -/
theorem lem_elem_racah_part1 :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ (n m : ℕ) (x : ℝ), 4 ≤ n → m ≤ n / 2 → 0 < x → x ≤ 1 / 4 →
        |racahP n (m + 1) x - racahP n m x| ≤ 4 * Real.sqrt x ∧
        |racahLegErr n m x| ≤ C_E * ((m : ℝ) / (n : ℝ) + (m : ℝ) ^ 3 / (n : ℝ) ^ 2) ∧
        |racahLegErr n (m + 1) x - racahLegErr n m x| ≤
          3 * C_E * Real.sqrt x * (((m : ℝ) + 1) / (n : ℝ) + ((m : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2) := by
  refine ⟨100, by norm_num, ?_⟩
  intro n m x hn hm hx0 hx1
  refine ⟨racahP_step_bound hn hm hx0 hx1, ?_⟩
  -- Discrete Legendre energy `E_k = (1/(4x) - 1/2)(e_{k+1} - e_k)^2 + (e_k^2 + e_{k+1}^2)/2`.
  let E : ℕ → ℝ := fun k =>
    (1 / (4 * x) - 1 / 2) * (racahLegErr n (k + 1) x - racahLegErr n k x) ^ 2 +
      (racahLegErr n k x ^ 2 + racahLegErr n (k + 1) x ^ 2) / 2
  have hE_alt : ∀ k, E k =
      (1 / (4 * x)) * (racahLegErr n (k + 1) x - racahLegErr n k x) ^ 2 +
        racahLegErr n k x * racahLegErr n (k + 1) x := fun k => by dsimp [E]; ring
  have hcoeff_ge : 1 / (8 * x) ≤ 1 / (4 * x) - 1 / 2 := by
    have h1 : 1 / 2 ≤ 1 / (8 * x) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * x)]; linarith
    have h2 : 1 / (4 * x) - 1 / (8 * x) = 1 / (8 * x) := by ring
    linarith
  have hE_ge_sq : ∀ k, (racahLegErr n k x ^ 2 + racahLegErr n (k + 1) x ^ 2) / 2 ≤ E k := by
    intro k
    dsimp [E]
    have h1 : 0 ≤ (1 / (4 * x) - 1 / 2) * (racahLegErr n (k + 1) x - racahLegErr n k x) ^ 2 :=
      mul_nonneg (le_trans (by positivity) hcoeff_ge) (sq_nonneg _)
    linarith
  have hE_ge_diff : ∀ k, (1 / (8 * x)) * (racahLegErr n (k + 1) x - racahLegErr n k x) ^ 2 ≤ E k := by
    intro k
    dsimp [E]
    have h1 := mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg (racahLegErr n (k + 1) x - racahLegErr n k x))
    have h2 : 0 ≤ (racahLegErr n k x ^ 2 + racahLegErr n (k + 1) x ^ 2) / 2 := by positivity
    linarith
  have hE_nonneg : ∀ k, 0 ≤ E k := fun k => le_trans (by positivity) (hE_ge_sq k)
  -- Initial energy `√(E 0) ≤ 1 / (2 n)` since `e_0 = 0`, `e_1 = 2 x / (n + 2)`.
  have he0 : racahLegErr n 0 x = 0 := by simp [racahLegErr, racahP, legP]
  have he1 : racahLegErr n 1 x = 2 * x / ((n : ℝ) + 2) := by
    unfold racahLegErr racahP legP racahA
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    push_cast
    rw [show ((n : ℝ) + 1) ^ 2 - 1 ^ 2 = (n : ℝ) * ((n : ℝ) + 2) by ring]
    field_simp
    ring
  have hsqrtE0 : Real.sqrt (E 0) ≤ 1 / (2 * (n : ℝ)) := by
    have hE0 : E 0 = x / ((n : ℝ) + 2) ^ 2 := by
      rw [hE_alt 0, he0, he1]
      field_simp; ring
    rw [hE0]
    have hle : x / ((n : ℝ) + 2) ^ 2 ≤ (1 / (2 * (n : ℝ))) ^ 2 := by
      have h1 : x ≤ 1 / 4 := hx1
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h2 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
      have h3 : x / ((n : ℝ) + 2) ^ 2 ≤ (1 / 4) / (n : ℝ) ^ 2 := by
        calc x / ((n : ℝ) + 2) ^ 2 ≤ (1 / 4) / ((n : ℝ) + 2) ^ 2 :=
              div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ (1 / 4) / (n : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
      linarith [show (1 / 4 : ℝ) / (n : ℝ) ^ 2 = (1 / (2 * (n : ℝ))) ^ 2 by ring]
    calc Real.sqrt (x / ((n : ℝ) + 2) ^ 2)
        ≤ Real.sqrt ((1 / (2 * (n : ℝ))) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 1 / (2 * (n : ℝ)) := Real.sqrt_sq (by positivity)
  -- Energy increment `√(E k) - √(E (k - 1)) ≤ 12 * (1/n + (k+1)^2 / n^2)` for `1 ≤ k ≤ n/2`.
  have hstep : ∀ k, 1 ≤ k → k ≤ n / 2 →
      Real.sqrt (E k) - Real.sqrt (E (k - 1)) ≤
        12 * (1 / (n : ℝ) + ((k : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
    intro k hk1 hkn
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    set Δ1 := racahLegErr n (j + 2) x - racahLegErr n (j + 1) x
    set Δ0 := racahLegErr n (j + 1) x - racahLegErr n j x
    set d1 := racahP n (j + 2) x - racahP n (j + 1) x
    set d0 := racahP n (j + 1) x - racahP n j x
    set ρ := ((j + 2 : ℕ) : ℝ) * (1 - 2 * racahB n (j + 2)) * d1 -
      ((j + 1 : ℕ) : ℝ) * (1 - 2 * racahB n (j + 1)) * d0
    -- Forced difference equation `(j+2) Δ1 - (j+1) Δ0 + 2(2j+3) x e_{j+1} = ρ`.
    have hforced :
        ((j + 2 : ℕ) : ℝ) * Δ1 - ((j + 1 : ℕ) : ℝ) * Δ0 +
          2 * (2 * ((j + 1 : ℕ) : ℝ) + 1) * x * racahLegErr n (j + 1) x = ρ := by
      have hr := racahP_rec_succ (n := n) (k := j) (by omega) (by omega) x
      have hl := legP_diff_rec (j + 1) x
      simp only [Nat.add_sub_cancel] at hl
      rw [racahA_eq_mul_racahB, racahA_eq_mul_racahB] at hr
      dsimp [ρ, Δ1, Δ0, d1, d0, racahLegErr]
      push_cast at hr hl ⊢
      linarith
    -- Energy difference identity `2 x (2j+3) (E (j+1) - E j) = -(1/2)(Δ1 + Δ0)^2 + ρ (Δ1 + Δ0)`.
    have hEdiff :
        2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) * (E (j + 1) - E j) ≤
          |ρ| * (|Δ1| + |Δ0|) := by
      have h1 : E (j + 1) - E j =
          (1 / (4 * x)) * (Δ1 ^ 2 - Δ0 ^ 2) + racahLegErr n (j + 1) x * (Δ1 + Δ0) := by
        rw [hE_alt (j + 1), hE_alt j]
        dsimp [Δ1, Δ0]; ring
      have h2 : 2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) * (E (j + 1) - E j) =
          -(1 / 2) * (Δ1 + Δ0) ^ 2 + ρ * (Δ1 + Δ0) := by
        rw [h1]
        have h3 : 2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) *
            ((1 / (4 * x)) * (Δ1 ^ 2 - Δ0 ^ 2) + racahLegErr n (j + 1) x * (Δ1 + Δ0)) =
            (2 * ((j + 1 : ℕ) : ℝ) + 1) / 2 * (Δ1 ^ 2 - Δ0 ^ 2) +
            (2 * (2 * ((j + 1 : ℕ) : ℝ) + 1) * x * racahLegErr n (j + 1) x) * (Δ1 + Δ0) := by
          field_simp; ring
        rw [h3]
        have h4 : 2 * (2 * ((j + 1 : ℕ) : ℝ) + 1) * x * racahLegErr n (j + 1) x =
            ρ - ((j + 2 : ℕ) : ℝ) * Δ1 + ((j + 1 : ℕ) : ℝ) * Δ0 := by linarith
        rw [h4]
        push_cast
        ring
      rw [h2]
      have hsq : 0 ≤ (1 / 2 : ℝ) * (Δ1 + Δ0) ^ 2 := by positivity
      have habs : ρ * (Δ1 + Δ0) ≤ |ρ| * (|Δ1| + |Δ0|) := by
        calc ρ * (Δ1 + Δ0) ≤ |ρ * (Δ1 + Δ0)| := le_abs_self _
          _ = |ρ| * |Δ1 + Δ0| := abs_mul _ _
          _ ≤ |ρ| * (|Δ1| + |Δ0|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      linarith
    -- Bound `|Δ1| ≤ √(8x) √(E (j+1))` and `|Δ0| ≤ √(8x) √(E j)`.
    have hΔ1_le : |Δ1| ≤ Real.sqrt (8 * x) * Real.sqrt (E (j + 1)) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h := hE_ge_diff (j + 1)
      have h8x : (0 : ℝ) < 8 * x := by positivity
      have hmul := mul_le_mul_of_nonneg_left h h8x.le
      field_simp at hmul
      linarith
    have hΔ0_le : |Δ0| ≤ Real.sqrt (8 * x) * Real.sqrt (E j) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h := hE_ge_diff j
      have h8x : (0 : ℝ) < 8 * x := by positivity
      have hmul := mul_le_mul_of_nonneg_left h h8x.le
      field_simp at hmul
      linarith
    -- Bound `|1 - 2 b_r| ≤ 1/n + r^2 / n^2` for any `r`.
    have hb_err : ∀ r : ℕ, |1 - 2 * racahB n r| ≤ 1 / (n : ℝ) + (r : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
      intro r
      have hrew : 1 - 2 * racahB n r = ((r : ℝ) ^ 2 - ((n : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) := by
        unfold racahB
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp; ring
      rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1))]
      have habs : |(r : ℝ) ^ 2 - ((n : ℝ) + 1)| ≤ (r : ℝ) ^ 2 + ((n : ℝ) + 1) := by
        calc |(r : ℝ) ^ 2 - ((n : ℝ) + 1)|
            ≤ |(r : ℝ) ^ 2| + |((n : ℝ) + 1)| := abs_sub _ _
          _ = (r : ℝ) ^ 2 + ((n : ℝ) + 1) := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      calc |(r : ℝ) ^ 2 - ((n : ℝ) + 1)| / ((n : ℝ) * ((n : ℝ) + 1))
          ≤ ((r : ℝ) ^ 2 + ((n : ℝ) + 1)) / ((n : ℝ) * ((n : ℝ) + 1)) :=
            div_le_div_of_nonneg_right habs (by positivity)
        _ = 1 / (n : ℝ) + (r : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1)) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            field_simp; ring
        _ ≤ 1 / (n : ℝ) + (r : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
            gcongr
            nlinarith
    -- Bound `|ρ| ≤ 8 √x * (2j + 3) * (1/n + (j+2)^2 / n^2)`.
    have hρ_le : |ρ| ≤ 8 * Real.sqrt x * (2 * ((j + 1 : ℕ) : ℝ) + 1) *
        (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
      have hd1 : |d1| ≤ 4 * Real.sqrt x := racahP_step_bound hn hkn hx0 hx1
      have hd0 : |d0| ≤ 4 * Real.sqrt x := racahP_step_bound hn (by omega) hx0 hx1
      have hb2 := hb_err (j + 2)
      have hb1 := hb_err (j + 1)
      have h1 : |((j + 2 : ℕ) : ℝ) * (1 - 2 * racahB n (j + 2)) * d1| ≤
          ((j + 2 : ℕ) : ℝ) * (1 / (n : ℝ) + ((j + 2 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2) * (4 * Real.sqrt x) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by positivity)) hd1 (abs_nonneg _) (by positivity)
      have h2 : |((j + 1 : ℕ) : ℝ) * (1 - 2 * racahB n (j + 1)) * d0| ≤
          ((j + 1 : ℕ) : ℝ) * (1 / (n : ℝ) + ((j + 2 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2) * (4 * Real.sqrt x) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        have hb1' : |1 - 2 * racahB n (j + 1)| ≤ 1 / (n : ℝ) + ((j + 2 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
          refine hb1.trans ?_
          gcongr
          omega
        exact mul_le_mul (mul_le_mul_of_nonneg_left hb1' (by positivity)) hd0 (abs_nonneg _) (by positivity)
      have htri : |ρ| ≤ |((j + 2 : ℕ) : ℝ) * (1 - 2 * racahB n (j + 2)) * d1| +
          |((j + 1 : ℕ) : ℝ) * (1 - 2 * racahB n (j + 1)) * d0| := abs_sub _ _
      have hsum_coeff : ((j + 2 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) + 1 := by
        push_cast; ring
      have hj2 : ((j + 2 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hj2] at h1 h2 htri
      have hbound : |ρ| ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) *
          (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * (4 * Real.sqrt x) := by
        linarith
      have h4_le_8 : 4 * Real.sqrt x ≤ 8 * Real.sqrt x := by
        have : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
        linarith
      nlinarith [show 0 ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) *
          (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) by positivity]
    -- Divide `E (j+1) - E j` by `√(E (j+1)) + √(E j)`.
    by_cases hsum0 : Real.sqrt (E (j + 1)) + Real.sqrt (E j) = 0
    · have h1 : Real.sqrt (E (j + 1)) = 0 := by nlinarith [Real.sqrt_nonneg (E (j + 1)), Real.sqrt_nonneg (E j)]
      have h2 : Real.sqrt (E j) = 0 := by nlinarith [Real.sqrt_nonneg (E (j + 1)), Real.sqrt_nonneg (E j)]
      rw [h1, h2, sub_self]
      positivity
    · have hsum_pos : 0 < Real.sqrt (E (j + 1)) + Real.sqrt (E j) :=
        lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hsum0)
      have hdiff_sq : E (j + 1) - E j =
          (Real.sqrt (E (j + 1)) - Real.sqrt (E j)) * (Real.sqrt (E (j + 1)) + Real.sqrt (E j)) := by
        have h1 : Real.sqrt (E (j + 1)) ^ 2 = E (j + 1) := Real.sq_sqrt (hE_nonneg _)
        have h2 : Real.sqrt (E j) ^ 2 = E j := Real.sq_sqrt (hE_nonneg _)
        nlinarith
      have hcomb : 2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) * (E (j + 1) - E j) ≤
          |ρ| * (Real.sqrt (8 * x) * (Real.sqrt (E (j + 1)) + Real.sqrt (E j))) := by
        have hadd : |Δ1| + |Δ0| ≤ Real.sqrt (8 * x) * (Real.sqrt (E (j + 1)) + Real.sqrt (E j)) := by
          linarith
        exact hEdiff.trans (mul_le_mul_of_nonneg_left hadd (abs_nonneg _))
      rw [hdiff_sq] at hcomb
      have hcancel : 2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) * (Real.sqrt (E (j + 1)) - Real.sqrt (E j)) ≤
          |ρ| * Real.sqrt (8 * x) := by
        have hmul_le : (2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) * (Real.sqrt (E (j + 1)) - Real.sqrt (E j))) *
            (Real.sqrt (E (j + 1)) + Real.sqrt (E j)) ≤
            (|ρ| * Real.sqrt (8 * x)) * (Real.sqrt (E (j + 1)) + Real.sqrt (E j)) := by
          linarith
        exact le_of_mul_le_mul_right hmul_le hsum_pos
      have hsqrt8 : Real.sqrt (8 * x) ≤ 3 * Real.sqrt x := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
        have : Real.sqrt 8 ≤ 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
          exact Real.sqrt_le_sqrt (by norm_num)
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      have hrhs : |ρ| * Real.sqrt (8 * x) ≤
          24 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) *
            (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
        have hnn_rhs : 0 ≤ 8 * Real.sqrt x * (2 * ((j + 1 : ℕ) : ℝ) + 1) *
            (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) :=
          mul_nonneg
            (mul_nonneg
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
              (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)]))
            (add_nonneg
              (div_nonneg (by norm_num) (Nat.cast_nonneg n))
              (div_nonneg (sq_nonneg _) (sq_nonneg _)))
        have h1 := mul_le_mul hρ_le hsqrt8 (Real.sqrt_nonneg _) hnn_rhs
        have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
        calc |ρ| * Real.sqrt (8 * x)
            ≤ 8 * Real.sqrt x * (2 * ((j + 1 : ℕ) : ℝ) + 1) *
                (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * (3 * Real.sqrt x) := h1
          _ = 24 * (Real.sqrt x * Real.sqrt x) * (2 * ((j + 1 : ℕ) : ℝ) + 1) *
                (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by ring
          _ = _ := by rw [hsqx]
      have hfac_pos : 0 < 2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) := by positivity
      have hdiv : 2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) * (Real.sqrt (E (j + 1)) - Real.sqrt (E j)) ≤
          2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) *
            (12 * (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) := by
        calc 2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) * (Real.sqrt (E (j + 1)) - Real.sqrt (E j))
            ≤ |ρ| * Real.sqrt (8 * x) := hcancel
          _ ≤ 24 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) *
                (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := hrhs
          _ = 2 * x * (2 * ((j + 1 : ℕ) : ℝ) + 1) *
                (12 * (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) := by ring
      exact le_of_mul_le_mul_left hdiv hfac_pos
  -- Telescoping sum: `√(E m) ≤ 1/(2n) + 12 * (m/n + 4 m^3/n^2)`.
  have hsqrtEm : Real.sqrt (E m) ≤
      1 / (2 * (n : ℝ)) + 12 * ((m : ℝ) / (n : ℝ) + 4 * (m : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
    have hsum_step : ∀ k, k ≤ n / 2 →
        Real.sqrt (E k) ≤ 1 / (2 * (n : ℝ)) +
          ∑ j ∈ Finset.range k, 12 * (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
      intro k hk
      induction k with
      | zero => simpa using hsqrtE0
      | succ r ih =>
        rw [Finset.sum_range_succ]
        have hs := hstep (r + 1) (by omega) hk
        simp only [Nat.add_sub_cancel] at hs
        have ihr := ih (by omega)
        linarith
    have hbound_sum :
        (∑ j ∈ Finset.range m, 12 * (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) ≤
        12 * ((m : ℝ) / (n : ℝ) + 4 * (m : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
      have hterm : ∀ j ∈ Finset.range m,
          12 * (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) ≤
          12 * (1 / (n : ℝ) + (2 * (m : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hle : ((j + 1 : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) := by
          have : j + 2 ≤ 2 * m := by omega
          have : ((j + 2 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_le.mpr this
          push_cast at this ⊢; linarith
        gcongr
      calc ∑ j ∈ Finset.range m, 12 * (1 / (n : ℝ) + (((j + 1 : ℕ) : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)
          ≤ ∑ _j ∈ Finset.range m, 12 * (1 / (n : ℝ) + (2 * (m : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = (m : ℝ) * (12 * (1 / (n : ℝ) + (2 * (m : ℝ)) ^ 2 / (n : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = 12 * ((m : ℝ) / (n : ℝ) + 4 * (m : ℝ) ^ 3 / (n : ℝ) ^ 2) := by ring
    exact (hsum_step m hm).trans (by linarith)
  -- Conclude both bounds with `C_E = 100`.
  constructor
  · cases m with
    | zero =>
      rw [he0, abs_zero]
      positivity
    | succ k =>
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
      have hEm_le : Real.sqrt (E (k + 1)) ≤
          50 * (((k + 1 : ℕ) : ℝ) / (n : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
        have h1 : 1 / (2 * (n : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
          have : (0 : ℝ) < (n : ℝ) := by positivity
          rw [div_le_div_iff₀ (by positivity) this]
          nlinarith
        have hnn1 : 0 ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
        have hnn2 : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 2 := by positivity
        rw [mul_div_assoc] at hsqrtEm
        linarith
      have habs : |racahLegErr n (k + 1) x| ≤ Real.sqrt 2 * Real.sqrt (E (k + 1)) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.sqrt_le_sqrt ?_
        have h := hE_ge_sq (k + 1)
        nlinarith [sq_nonneg (racahLegErr n (k + 2) x)]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hmul := mul_le_mul hsqrt2 hEm_le (Real.sqrt_nonneg _) (by norm_num)
      linarith
  · have hEm_le : Real.sqrt (E m) ≤
        50 * (((m : ℝ) + 1) / (n : ℝ) + ((m : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2) := by
      have h1 : 1 / (2 * (n : ℝ)) ≤ ((m : ℝ) + 1) / (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith
      have h2 : (m : ℝ) / (n : ℝ) ≤ ((m : ℝ) + 1) / (n : ℝ) := by gcongr; linarith
      have h3 : (m : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2 := by
        gcongr; linarith
      have hnn1 : 0 ≤ ((m : ℝ) + 1) / (n : ℝ) := by positivity
      have hnn2 : 0 ≤ ((m : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2 := by positivity
      rw [mul_div_assoc] at hsqrtEm
      linarith
    have hdiff_le : |racahLegErr n (m + 1) x - racahLegErr n m x| ≤
        Real.sqrt (8 * x) * Real.sqrt (E m) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h := hE_ge_diff m
      have h8x : (0 : ℝ) < 8 * x := by positivity
      have hmul := mul_le_mul_of_nonneg_left h h8x.le
      field_simp at hmul
      linarith
    have hsqrt8 : Real.sqrt (8 * x) ≤ 3 * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
      have : Real.sqrt 8 ≤ 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have hmul := mul_le_mul hsqrt8 hEm_le (Real.sqrt_nonneg _) (by positivity)
    calc |racahLegErr n (m + 1) x - racahLegErr n m x|
        ≤ 3 * Real.sqrt x * (50 * (((m : ℝ) + 1) / (n : ℝ) + ((m : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2)) :=
          hdiff_le.trans hmul
      _ ≤ 3 * 100 * Real.sqrt x * (((m : ℝ) + 1) / (n : ℝ) + ((m : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2) := by
          have : 0 ≤ Real.sqrt x * (((m : ℝ) + 1) / (n : ℝ) + ((m : ℝ) + 1) ^ 3 / (n : ℝ) ^ 2) := by positivity
          linarith

/-! ### Part 2: Laplace Integral Representation and Bessel Bounds -/

/-- Bessel function `J₀(z) = (1/π) ∫_0^π cos(z cos φ) dφ`. -/
def besselJ0 (z : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, Real.cos (z * Real.cos φ)

/-- Bessel function `J₁(z) = (1/π) ∫_0^π sin(z cos φ) cos φ dφ`. -/
def besselJ1 (z : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, Real.sin (z * Real.cos φ) * Real.cos φ

/-- Complex Laplace kernel `u(θ, φ) = cos θ + i sin θ cos φ`. -/
def laplaceU (θ φ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + Complex.I * (Real.sin θ * Real.cos φ : ℂ)

lemma laplaceU_norm_le_one (θ φ : ℝ) : ‖laplaceU θ φ‖ ≤ 1 := by
  have hsq : ‖laplaceU θ φ‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm]
    simp only [laplaceU, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im, zero_mul, sub_zero, add_zero, one_mul, zero_add]
    have h1 : Real.cos φ ^ 2 ≤ 1 := Real.cos_sq_le_one φ
    have h2 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (Real.sin θ)]
  nlinarith [norm_nonneg (laplaceU θ φ)]

/-- Laplace's integral representation of the Legendre polynomial:
`(legP m (cos θ) : ℂ) = (1 / π) ∫_0^π (cos θ + i sin θ cos φ)^m dφ`. -/
theorem legP_eq_laplace_integral (m : ℕ) (θ : ℝ) :
    (legP m (Real.cos θ) : ℂ) =
      ((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 =>
      simp only [legP, pow_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    | 1 =>
      simp only [legP, pow_one, laplaceU]
      have hint1 : IntervalIntegrable (fun _ : ℝ => (Real.cos θ : ℂ)) MeasureTheory.volume 0 Real.pi :=
        intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun φ : ℝ => Complex.I * ((Real.sin θ : ℂ) * (Real.cos φ : ℂ)))
          MeasureTheory.volume 0 Real.pi := by
        refine IntervalIntegrable.const_mul ?_ _
        refine IntervalIntegrable.const_mul ?_ _
        exact (Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hint1 hint2]
      have hcos_int : (∫ φ in (0 : ℝ)..Real.pi, (Real.cos φ : ℂ)) = 0 := by
        have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
            HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos φ : ℂ) φ := fun φ _ => by
          simpa using (Real.hasDerivAt_sin φ).ofReal_comp
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable _ _)
        rw [hftc]
        simp
      have h2 : (∫ φ in (0 : ℝ)..Real.pi, Complex.I * ((Real.sin θ : ℂ) * (Real.cos φ : ℂ))) = 0 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos_int]
        simp
      rw [h2, add_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    | k + 2 =>
      -- Fundamental theorem of calculus on `F(φ) = u(φ)^{k+1} * (i sin θ sin φ)`.
      let F : ℝ → ℂ := fun φ => laplaceU θ φ ^ (k + 1) * (Complex.I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ))
      let f : ℝ → ℂ := fun φ =>
        ((k + 2 : ℕ) : ℂ) * laplaceU θ φ ^ (k + 2) -
          ((2 * k + 3 : ℕ) : ℂ) * (Real.cos θ : ℂ) * laplaceU θ φ ^ (k + 1) +
          ((k + 1 : ℕ) : ℂ) * laplaceU θ φ ^ k
      have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (f φ) φ := by
        intro φ _
        have hu : HasDerivAt (laplaceU θ) (-(Complex.I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ))) φ := by
          unfold laplaceU
          have h1 : HasDerivAt (fun _ : ℝ => (Real.cos θ : ℂ)) 0 φ := hasDerivAt_const φ _
          have h2 : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin φ : ℂ)) φ := by
            simpa using (Real.hasDerivAt_cos φ).ofReal_comp
          have h3 := h2.const_mul (Complex.I * (Real.sin θ : ℂ))
          have h4 := h1.add h3
          convert h4 using 1
          · ext t; simp [mul_assoc]
          · ring
        have hupow : HasDerivAt (fun t => laplaceU θ t ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * laplaceU θ φ ^ k *
              (-(Complex.I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ)))) φ :=
          hu.fun_pow (k + 1)
        have hsin : HasDerivAt (fun t => Complex.I * (Real.sin θ : ℂ) * (Real.sin t : ℂ))
            (Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)) φ := by
          have h1 : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos φ : ℂ) φ := by
            simpa using (Real.hasDerivAt_sin φ).ofReal_comp
          simpa [mul_assoc] using h1.const_mul (Complex.I * (Real.sin θ : ℂ))
        have hprod := hupow.mul hsin
        convert hprod using 1
        -- Algebraic identity `u^2 - 2 cos θ u + 1 = sin^2 θ sin^2 φ`
        have hu_quad : laplaceU θ φ ^ 2 - 2 * (Real.cos θ : ℂ) * laplaceU θ φ + 1 =
            ((Real.sin θ : ℂ) * (Real.sin φ : ℂ)) ^ 2 := by
          unfold laplaceU
          have hcs1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
            exact_mod_cast Real.cos_sq_add_sin_sq θ
          have hcs2 : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
            exact_mod_cast Real.cos_sq_add_sin_sq φ
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          have hexp : ((Real.cos θ : ℂ) + Complex.I * ((Real.sin θ : ℂ) * (Real.cos φ : ℂ))) ^ 2 -
              2 * (Real.cos θ : ℂ) * ((Real.cos θ : ℂ) + Complex.I * ((Real.sin θ : ℂ) * (Real.cos φ : ℂ))) + 1 =
              (1 - (Real.cos θ : ℂ) ^ 2) + Complex.I ^ 2 * (Real.sin θ : ℂ) ^ 2 * (Real.cos φ : ℂ) ^ 2 := by
            ring
          rw [hexp, hI2]
          have h1 : 1 - (Real.cos θ : ℂ) ^ 2 = (Real.sin θ : ℂ) ^ 2 := by
            rw [← hcs1]; ring
          have h2 : 1 - (Real.cos φ : ℂ) ^ 2 = (Real.sin φ : ℂ) ^ 2 := by
            rw [← hcs2]; ring
          calc (1 - (Real.cos θ : ℂ) ^ 2) + (-1) * (Real.sin θ : ℂ) ^ 2 * (Real.cos φ : ℂ) ^ 2
              = (Real.sin θ : ℂ) ^ 2 * (1 - (Real.cos φ : ℂ) ^ 2) := by rw [h1]; ring
            _ = ((Real.sin θ : ℂ) * (Real.sin φ : ℂ)) ^ 2 := by rw [h2]; ring
        have hu_cos : Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ) =
            laplaceU θ φ - (Real.cos θ : ℂ) := by
          unfold laplaceU; ring
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hnegI : (-(Complex.I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ))) *
            (Complex.I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ)) =
            ((Real.sin θ : ℂ) * (Real.sin φ : ℂ)) ^ 2 := by
          calc (-(Complex.I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ))) *
                (Complex.I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ))
              = -(Complex.I ^ 2) * ((Real.sin θ : ℂ) * (Real.sin φ : ℂ)) ^ 2 := by ring
            _ = ((Real.sin θ : ℂ) * (Real.sin φ : ℂ)) ^ 2 := by rw [hI2]; ring
        dsimp [f]
        calc ((k + 2 : ℕ) : ℂ) * laplaceU θ φ ^ (k + 2) -
              ((2 * k + 3 : ℕ) : ℂ) * (Real.cos θ : ℂ) * laplaceU θ φ ^ (k + 1) +
              ((k + 1 : ℕ) : ℂ) * laplaceU θ φ ^ k
            = ((k + 1 : ℕ) : ℂ) * laplaceU θ φ ^ k *
                (laplaceU θ φ ^ 2 - 2 * (Real.cos θ : ℂ) * laplaceU θ φ + 1) +
              laplaceU θ φ ^ (k + 1) * (laplaceU θ φ - (Real.cos θ : ℂ)) := by
                push_cast; ring
          _ = ((k + 1 : ℕ) : ℂ) * laplaceU θ φ ^ k *
                ((Real.sin θ : ℂ) * (Real.sin φ : ℂ)) ^ 2 +
              laplaceU θ φ ^ (k + 1) * (Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)) := by
                rw [hu_quad, hu_cos]
          _ = ((k + 1 : ℕ) : ℂ) * laplaceU θ φ ^ k *
                (-(Complex.I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ))) *
                (Complex.I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ)) +
              laplaceU θ φ ^ (k + 1) * (Complex.I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ)) := by
                rw [← hnegI]; ring
      have hcont_u : Continuous (laplaceU θ) := by
        unfold laplaceU
        exact continuous_const.add (continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)))
      have hint_pow : ∀ r : ℕ, IntervalIntegrable (fun φ => laplaceU θ φ ^ r) MeasureTheory.volume 0 Real.pi :=
        fun r => (hcont_u.pow r).intervalIntegrable _ _
      have hint_f : IntervalIntegrable f MeasureTheory.volume 0 Real.pi := by
        dsimp [f]
        exact (((hint_pow (k + 2)).const_mul _).sub ((hint_pow (k + 1)).const_mul _)).add
          ((hint_pow k).const_mul _)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f
      have hF0 : F 0 = 0 := by simp [F]
      have hFpi : F Real.pi = 0 := by simp [F]
      rw [hFpi, hF0, sub_self] at hftc
      have hsplit : (∫ φ in (0 : ℝ)..Real.pi, f φ) =
          ((k + 2 : ℕ) : ℂ) * (∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ (k + 2)) -
          ((2 * k + 3 : ℕ) : ℂ) * (Real.cos θ : ℂ) * (∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ (k + 1)) +
          ((k + 1 : ℕ) : ℂ) * (∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ k) := by
        dsimp [f]
        rw [intervalIntegral.integral_add
          (((hint_pow (k + 2)).const_mul _).sub ((hint_pow (k + 1)).const_mul _))
          ((hint_pow k).const_mul _)]
        rw [intervalIntegral.integral_sub
          ((hint_pow (k + 2)).const_mul _) ((hint_pow (k + 1)).const_mul _)]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      rw [hsplit] at hftc
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      -- Multiply `hftc` by `1/π` and solve for `(1/π) ∫ u^{k+2}`.
      have hmul := congrArg (fun z => ((1 / Real.pi : ℝ) : ℂ) * z) hftc
      simp only [mul_zero] at hmul
      have hrel :
          ((k + 2 : ℕ) : ℂ) * (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ (k + 2)) -
          ((2 * k + 3 : ℕ) : ℂ) * (Real.cos θ : ℂ) * (legP (k + 1) (Real.cos θ) : ℂ) +
          ((k + 1 : ℕ) : ℂ) * (legP k (Real.cos θ) : ℂ) = 0 := by
        rw [ih1, ih0]
        calc _ = ((1 / Real.pi : ℝ) : ℂ) *
              (((k + 2 : ℕ) : ℂ) * (∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ (k + 2)) -
               ((2 * k + 3 : ℕ) : ℂ) * (Real.cos θ : ℂ) * (∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ (k + 1)) +
               ((k + 1 : ℕ) : ℂ) * (∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ k)) := by ring
          _ = 0 := hmul
      simp only [legP]
      push_cast at hrel ⊢
      have hk2' : ((k : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (k : ℝ) + 2 ≠ 0 by positivity)
      rw [div_eq_iff hk2']
      linear_combination -hrel

/-- Helper: `‖u^m - w^m‖ ≤ m * ‖u - w‖` for `‖u‖ ≤ 1, ‖w‖ ≤ 1`. -/
lemma norm_pow_sub_pow_le {u w : ℂ} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∀ m : ℕ, ‖u ^ m - w ^ m‖ ≤ (m : ℝ) * ‖u - w‖
  | 0 => by simp
  | k + 1 => by
    have hsplit : u ^ (k + 1) - w ^ (k + 1) = u * (u ^ k - w ^ k) + (u - w) * w ^ k := by ring
    rw [hsplit]
    calc ‖u * (u ^ k - w ^ k) + (u - w) * w ^ k‖
        ≤ ‖u * (u ^ k - w ^ k)‖ + ‖(u - w) * w ^ k‖ := norm_add_le _ _
      _ = ‖u‖ * ‖u ^ k - w ^ k‖ + ‖u - w‖ * ‖w‖ ^ k := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 * ((k : ℝ) * ‖u - w‖) + ‖u - w‖ * 1 ^ k := by
            have h1 := mul_le_mul hu (norm_pow_sub_pow_le hu hw k) (norm_nonneg _) (by norm_num)
            have h2 := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := k) (norm_nonneg w) hw) (norm_nonneg (u - w))
            rw [one_pow]
            linarith
      _ = ((k + 1 : ℕ) : ℝ) * ‖u - w‖ := by push_cast; ring

/-- **Lemma 2, Part 2 (Elementary Laplace Integral Bounds):**
For every `m : ℕ` and `0 ≤ x ≤ 1/4`:
1. `|P_m^Leg(1 - 2x) - J_0(2 m √x)| ≤ 6 m x`;
2. `|(P_{m+1}^Leg(1 - 2x) - P_m^Leg(1 - 2x)) + 2 √x J_1(2 m √x)| ≤ 24 m x^{3/2} + 6 x`. -/
theorem lem_elem_racah_part2 (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    |legP m (1 - 2 * x) - besselJ0 (2 * (m : ℝ) * Real.sqrt x)| ≤ 6 * (m : ℝ) * x ∧
    |(legP (m + 1) (1 - 2 * x) - legP m (1 - 2 * x)) +
        2 * Real.sqrt x * besselJ1 (2 * (m : ℝ) * Real.sqrt x)| ≤
      24 * (m : ℝ) * (x * Real.sqrt x) + 6 * x := by
  let θ : ℝ := 2 * Real.arcsin (Real.sqrt x)
  have hsqx_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsqx_le : Real.sqrt x ≤ 1 / 2 := by
    calc Real.sqrt x ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hx1
      _ = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcosθ : Real.cos θ = 1 - 2 * x := by
    dsimp [θ]
    rw [Real.cos_two_mul', Real.sin_arcsin (by linarith) (by linarith), Real.sq_sqrt hx0]
    have hcs := Real.cos_sq_add_sin_sq (Real.arcsin (Real.sqrt x))
    rw [Real.sin_arcsin (by linarith) (by linarith), Real.sq_sqrt hx0] at hcs
    linarith
  have hθ_ge : 2 * Real.sqrt x ≤ θ := by
    dsimp [θ]
    have h1 : Real.sqrt x ≤ Real.arcsin (Real.sqrt x) := by
      have hsin : Real.sin (Real.arcsin (Real.sqrt x)) ≤ Real.arcsin (Real.sqrt x) :=
        Real.sin_le (Real.arcsin_nonneg.mpr hsqx_nn)
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at hsin
    linarith
  -- Upper bound `θ - 2 √x ≤ (1/2) x √x`, i.e., `arcsin t - t ≤ t^3 / 4` for `0 ≤ t ≤ 1/2`.
  have hθ_sub : θ - 2 * Real.sqrt x ≤ (1 / 2) * (x * Real.sqrt x) := by
    have harcsin_le : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Real.arcsin t - t ≤ (1 / 4) * t ^ 3 := by
      intro t ht0 ht1
      -- Proof via `sin(t + t^3/4) ≥ t`? Even simpler: FTC on `arcsin t - t`!
      -- `d/ds (arcsin s - s) = (1 - s^2)^{-1/2} - 1 ≤ (3/4) s^2` for `s ∈ [0, 1/2]`.
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun r => Real.arcsin r - r - (1 / 4) * r ^ 3)
            ((Real.sqrt (1 - s ^ 2))⁻¹ - 1 - (3 / 4) * s ^ 2) s := by
        intro s hs
        rw [Set.uIcc_of_le ht0] at hs
        have h1 := Real.hasDerivAt_arcsin (x := s) (by linarith [hs.1]) (by linarith [hs.2])
        have h2 := hasDerivAt_id s
        have h3 : HasDerivAt (fun r : ℝ => (1 / 4) * r ^ 3) ((3 / 4) * s ^ 2) s := by
          convert (hasDerivAt_pow 3 s).const_mul (1 / 4 : ℝ) using 1; ring
        convert (h1.sub h2).sub h3 using 1
        · rfl
        · rw [one_div]
      have hnonpos : ∀ s ∈ Set.Icc (0 : ℝ) t,
          (Real.sqrt (1 - s ^ 2))⁻¹ - 1 - (3 / 4) * s ^ 2 ≤ 0 := by
        intro s hs
        have hs0 : 0 ≤ s := hs.1
        have hs1 : s ≤ 1 / 2 := hs.2.trans ht1
        have hrad_pos : 0 < 1 - s ^ 2 := by nlinarith
        have hsq_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hrad_pos
        rw [sub_nonpos, sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hsq_pos]
        have hprod_sq : 1 ≤ ((1 + (3 / 4) * s ^ 2) * Real.sqrt (1 - s ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_pos.le]
          have hpoly : ((1 + (3 / 4) * s ^ 2) ^ 2 * (1 - s ^ 2)) - 1 =
              s ^ 2 * (1 / 2 - (15 / 16) * s ^ 2 - (9 / 16) * s ^ 4) := by ring
          have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
          have hinner : 0 ≤ 1 / 2 - (15 / 16) * s ^ 2 - (9 / 16) * s ^ 4 := by nlinarith
          nlinarith [sq_nonneg s]
        nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + (3 / 4) * s ^ 2) hsq_pos.le]
      have hcont_d : ContinuousOn (fun s : ℝ => (Real.sqrt (1 - s ^ 2))⁻¹ - 1 - (3 / 4) * s ^ 2) (Set.uIcc 0 t) := by
        refine (((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn.inv₀ ?_).sub
          continuousOn_const).sub (continuousOn_const.mul (continuous_pow 2).continuousOn)
        intro s hs
        rw [Set.uIcc_of_le ht0] at hs
        have : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        exact (Real.sqrt_pos.mpr this).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_d.intervalIntegrable)
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, -((Real.sqrt (1 - s ^ 2))⁻¹ - 1 - (3 / 4) * s ^ 2) :=
        intervalIntegral.integral_nonneg ht0 fun s hs => neg_nonneg.mpr (hnonpos s hs)
      rw [intervalIntegral.integral_neg, hftc] at hint_nn
      simp only [Real.arcsin_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero] at hint_nn
      linarith
    have h := harcsin_le (Real.sqrt x) hsqx_nn hsqx_le
    have hcube : Real.sqrt x ^ 3 = x * Real.sqrt x := by
      rw [pow_succ, sq, Real.mul_self_sqrt hx0]
    dsimp [θ]
    linarith
  have hθ_nn : 0 ≤ θ := by linarith
  have hθ_le : θ ≤ (17 / 8) * Real.sqrt x := by
    have : x * Real.sqrt x ≤ (1 / 4) * Real.sqrt x := mul_le_mul_of_nonneg_right hx1 hsqx_nn
    linarith
  have hθ_sq : θ ^ 2 ≤ 5 * x := by
    have h1 : θ ^ 2 ≤ ((17 / 8) * Real.sqrt x) ^ 2 := by nlinarith
    have h2 : ((17 / 8) * Real.sqrt x) ^ 2 = (17 / 8) ^ 2 * x := by
      rw [mul_pow, Real.sq_sqrt hx0]
    linarith
  have hθ_le_pi3 : θ ≤ 1.1 := by nlinarith
  -- Key pointwise bound `‖laplaceU θ φ - exp(i * 2√x cos φ)‖`:
  -- First `‖laplaceU θ φ - exp(i θ cos φ)‖ ≤ θ^2 ≤ 5 x`, and
  -- `‖exp(i θ cos φ) - exp(i 2√x cos φ)‖ ≤ θ - 2√x ≤ (1/2) x √x ≤ (1/4) x`.
  let w0 : ℝ → ℂ := fun φ => Complex.exp (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))
  have hw0_norm : ∀ φ, ‖w0 φ‖ = 1 := fun φ => by
    dsimp [w0]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hdiff_uw : ∀ φ, ‖laplaceU θ φ - w0 φ‖ ≤ 6 * x := by
    intro φ
    let wθ : ℂ := Complex.exp (Complex.I * ((θ * Real.cos φ : ℝ) : ℂ))
    have hwθ_eq : wθ = (Real.cos (θ * Real.cos φ) : ℂ) + Complex.I * (Real.sin (θ * Real.cos φ) : ℂ) := by
      dsimp [wθ]
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [mul_comm]
    have hpart1 : ‖laplaceU θ φ - wθ‖ ≤ θ ^ 2 := by
      -- `‖(cos θ - cos(θ cos φ)) + i (sin θ cos φ - sin(θ cos φ))‖ ≤ |cos θ - cos(θ cos φ)| + |sin θ cos φ - sin(θ cos φ)|`
      have hre : |Real.cos θ - Real.cos (θ * Real.cos φ)| ≤ θ ^ 2 / 2 := by
        have h1 : 1 - θ ^ 2 / 2 ≤ Real.cos θ := by
          have := Real.one_sub_sq_div_two_le_cos (x := θ); linarith
        have h2 : 1 - (θ * Real.cos φ) ^ 2 / 2 ≤ Real.cos (θ * Real.cos φ) := by
          have := Real.one_sub_sq_div_two_le_cos (x := θ * Real.cos φ); linarith
        have h3 : Real.cos θ ≤ 1 := Real.cos_le_one _
        have h4 : Real.cos (θ * Real.cos φ) ≤ 1 := Real.cos_le_one _
        have h5 : (θ * Real.cos φ) ^ 2 ≤ θ ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one φ)
        rw [abs_le]; constructor <;> linarith
      have him : |Real.sin θ * Real.cos φ - Real.sin (θ * Real.cos φ)| ≤ θ ^ 2 / 2 := by
        -- Use `|sin t - t| ≤ |t|^3 / 6`:
        -- `|sin θ cos φ - sin(θ cos φ)| ≤ |sin θ - θ| |cos φ| + |θ cos φ - sin(θ cos φ)| ≤ θ^3/6 + θ^3/6 = θ^3/3 ≤ θ^2/2` (as `θ ≤ 1.1 < 3/2`).
        have hsin_err : ∀ t : ℝ, |Real.sin t - t| ≤ |t| ^ 3 / 6 := by
          intro t
          -- `sin t - t` for `t ≥ 0`: `0 ≤ t - sin t ≤ t^3 / 6` via `Real.sin_gt_sub_cube` / `Real.sin_le`
          have hpos : ∀ s : ℝ, 0 ≤ s → 0 ≤ s - Real.sin s ∧ s - Real.sin s ≤ s ^ 3 / 6 := by
            intro s hs
            constructor
            · linarith [Real.sin_le hs]
            · -- FTC twice from `cos r ≥ 1 - r^2 / 2`: `s - sin s = ∫_0^s (1 - cos r) dr ≤ ∫_0^s r^2/2 dr = s^3/6`.
              have hd : ∀ r ∈ Set.uIcc (0 : ℝ) s,
                  HasDerivAt (fun u => u - Real.sin u - u ^ 3 / 6) (1 - Real.cos r - r ^ 2 / 2) r := by
                intro r _
                have h1 := (hasDerivAt_id r).sub (Real.hasDerivAt_sin r)
                have h2 : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (r ^ 2 / 2) r := by
                  convert (hasDerivAt_pow 3 r).div_const 6 using 1; ring
                exact h1.sub h2
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
                (((continuous_const.sub Real.continuous_cos).sub ((continuous_pow 2).div_const 2)).intervalIntegrable _ _)
              have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..s, -(1 - Real.cos r - r ^ 2 / 2) :=
                intervalIntegral.integral_nonneg hs fun r _ => by
                  linarith [Real.one_sub_sq_div_two_le_cos (x := r)]
              rw [intervalIntegral.integral_neg, hftc] at hint_nn
              simp at hint_nn
              linarith
          rcases le_or_gt 0 t with ht | ht
          · have ⟨h1, h2⟩ := hpos t ht
            rw [abs_of_nonneg ht, abs_le]
            constructor <;> linarith
          · have ⟨h1, h2⟩ := hpos (-t) (by linarith)
            rw [Real.sin_neg] at h1 h2
            rw [abs_of_neg ht, abs_le]
            constructor <;> linarith
        have h1 := hsin_err θ
        have h2 := hsin_err (θ * Real.cos φ)
        have hc : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
        have h3 : |θ * Real.cos φ| ≤ θ := by
          rw [abs_mul, abs_of_nonneg hθ_nn]
          exact mul_le_of_le_one_right hθ_nn hc
        have h4 : |Real.sin θ * Real.cos φ - Real.sin (θ * Real.cos φ)| ≤
            |Real.sin θ - θ| * |Real.cos φ| + |Real.sin (θ * Real.cos φ) - θ * Real.cos φ| := by
          have : Real.sin θ * Real.cos φ - Real.sin (θ * Real.cos φ) =
              (Real.sin θ - θ) * Real.cos φ - (Real.sin (θ * Real.cos φ) - θ * Real.cos φ) := by ring
          rw [this]
          exact (abs_sub _ _).trans (by rw [abs_mul])
        have h5 : |Real.sin θ - θ| * |Real.cos φ| ≤ θ ^ 3 / 6 := by
          calc |Real.sin θ - θ| * |Real.cos φ| ≤ |Real.sin θ - θ| * 1 :=
                mul_le_mul_of_nonneg_left hc (abs_nonneg _)
            _ = |Real.sin θ - θ| := mul_one _
            _ ≤ |θ| ^ 3 / 6 := h1
            _ = θ ^ 3 / 6 := by rw [abs_of_nonneg hθ_nn]
        have h6 : |Real.sin (θ * Real.cos φ) - θ * Real.cos φ| ≤ θ ^ 3 / 6 := by
          calc |Real.sin (θ * Real.cos φ) - θ * Real.cos φ|
              ≤ |θ * Real.cos φ| ^ 3 / 6 := h2
            _ ≤ θ ^ 3 / 6 := by gcongr
        have h7 : θ ^ 3 / 3 ≤ θ ^ 2 / 2 := by nlinarith
        linarith
      have hdecomp : laplaceU θ φ - wθ =
          ((Real.cos θ - Real.cos (θ * Real.cos φ) : ℝ) : ℂ) +
          Complex.I * ((Real.sin θ * Real.cos φ - Real.sin (θ * Real.cos φ) : ℝ) : ℂ) := by
        rw [hwθ_eq]; unfold laplaceU; push_cast; ring
      rw [hdecomp]
      calc ‖((Real.cos θ - Real.cos (θ * Real.cos φ) : ℝ) : ℂ) +
              Complex.I * ((Real.sin θ * Real.cos φ - Real.sin (θ * Real.cos φ) : ℝ) : ℂ)‖
          ≤ ‖((Real.cos θ - Real.cos (θ * Real.cos φ) : ℝ) : ℂ)‖ +
              ‖Complex.I * ((Real.sin θ * Real.cos φ - Real.sin (θ * Real.cos φ) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |Real.cos θ - Real.cos (θ * Real.cos φ)| + |Real.sin θ * Real.cos φ - Real.sin (θ * Real.cos φ)| := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ θ ^ 2 := by linarith
    have hpart2 : ‖wθ - w0 φ‖ ≤ θ - 2 * Real.sqrt x := by
      dsimp [wθ, w0]
      -- `‖e^{i a} - e^{i b}‖ ≤ |a - b|` (since `d/dt e^{i t} = i e^{i t}` has norm 1).
      have hexp_lip : ∀ a b : ℝ,
          ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
        intro a b
        have h1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
            ∫ t in b..a, Complex.I * Complex.exp (Complex.I * (t : ℂ)) := by
          symm
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun r : ℝ => Complex.exp (Complex.I * (r : ℂ))) (fun t _ => ?_) ?_
          · have hdt : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I t := by
              simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
            simpa [mul_comm] using hdt.cexp
          · exact (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
        rw [h1]
        have hnorm : ∀ t ∈ Set.uIoc b a, ‖Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ 1 := by
          intro t _
          rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const hnorm
      calc ‖Complex.exp (Complex.I * ((θ * Real.cos φ : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))‖
          ≤ |θ * Real.cos φ - 2 * Real.sqrt x * Real.cos φ| := hexp_lip _ _
        _ = |(θ - 2 * Real.sqrt x) * Real.cos φ| := by ring_nf
        _ = |θ - 2 * Real.sqrt x| * |Real.cos φ| := abs_mul _ _
        _ ≤ (θ - 2 * Real.sqrt x) * 1 := by
              rw [abs_of_nonneg (by linarith)]
              exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (by linarith)
        _ = θ - 2 * Real.sqrt x := mul_one _
    have htri : ‖laplaceU θ φ - w0 φ‖ ≤ ‖laplaceU θ φ - wθ‖ + ‖wθ - w0 φ‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (laplaceU θ φ) wθ (w0 φ)
    have h2 : (1 / 2) * (x * Real.sqrt x) ≤ x := by nlinarith
    linarith
  -- Real parts of `(1/π) ∫ w0^m` and `(1/π) ∫ w0^m (2 i √x cos φ)` give `J_0` and `-2 √x J_1`.
  have hcont_u : Continuous (laplaceU θ) := by
    unfold laplaceU
    exact continuous_const.add (continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)))
  have hcont_w0 : Continuous w0 :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul Real.continuous_cos)))
  have hJ0_eq : besselJ0 (2 * (m : ℝ) * Real.sqrt x) =
      (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, w0 φ ^ m).re := by
    have hpow : ∀ φ, (w0 φ ^ m).re = Real.cos (2 * (m : ℝ) * Real.sqrt x * Real.cos φ) := by
      intro φ
      dsimp [w0]
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ)) =
          ((2 * (m : ℝ) * Real.sqrt x * Real.cos φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    unfold besselJ0
    congr 1
    have hre : (∫ φ in (0 : ℝ)..Real.pi, w0 φ ^ m).re =
        ∫ φ in (0 : ℝ)..Real.pi, (w0 φ ^ m).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm ((hcont_w0.pow m).intervalIntegrable 0 Real.pi)).symm
    rw [hre]
    simp_rw [hpow]
  -- Wait: `hJ0_eq` is even cleaner without `integral_ofReal`!
  constructor
  · -- Part 2(1): `|P_m^Leg(1 - 2x) - J_0(2 m √x)| ≤ 6 m x`.
    have hleg : legP m (1 - 2 * x) =
        (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ m).re := by
      rw [← hcosθ]
      have h := legP_eq_laplace_integral m θ
      have := congrArg Complex.re h
      simpa using this
    rw [hleg, hJ0_eq]
    have hsub :
        (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ m).re -
        (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, w0 φ ^ m).re =
        (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, (laplaceU θ φ ^ m - w0 φ ^ m)).re := by
      rw [intervalIntegral.integral_sub
        (f := fun φ => laplaceU θ φ ^ m) (g := fun φ => w0 φ ^ m)
        ((hcont_u.pow m).intervalIntegrable _ _) ((hcont_w0.pow m).intervalIntegrable _ _)]
      simp [mul_sub]
    rw [hsub]
    have hre_le : ∀ z : ℂ, |z.re| ≤ ‖z‖ := fun z => Complex.abs_re_le_norm z
    refine (hre_le _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have hbound : ∀ φ ∈ Set.uIoc (0 : ℝ) Real.pi, ‖laplaceU θ φ ^ m - w0 φ ^ m‖ ≤ 6 * (m : ℝ) * x := by
      intro φ _
      calc ‖laplaceU θ φ ^ m - w0 φ ^ m‖
          ≤ (m : ℝ) * ‖laplaceU θ φ - w0 φ‖ := norm_pow_sub_pow_le (laplaceU_norm_le_one θ φ) (by rw [hw0_norm]) m
        _ ≤ (m : ℝ) * (6 * x) := mul_le_mul_of_nonneg_left (hdiff_uw φ) (Nat.cast_nonneg m)
        _ = 6 * (m : ℝ) * x := by ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_pos Real.pi_pos] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc (1 / Real.pi) * ‖∫ φ in (0 : ℝ)..Real.pi, (laplaceU θ φ ^ m - w0 φ ^ m)‖
        ≤ (1 / Real.pi) * (6 * (m : ℝ) * x * Real.pi) := hmul
      _ = 6 * (m : ℝ) * x := by field_simp
  · -- Part 2(2): `|(P_{m+1}^Leg(1-2x) - P_m^Leg(1-2x)) + 2 √x J_1(2 m √x)| ≤ 24 m x √x + 6 x`.
    have hleg_diff : legP (m + 1) (1 - 2 * x) - legP m (1 - 2 * x) =
        (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ m * (laplaceU θ φ - 1)).re := by
      rw [← hcosθ]
      have h1 := congrArg Complex.re (legP_eq_laplace_integral (m + 1) θ)
      have h0 := congrArg Complex.re (legP_eq_laplace_integral m θ)
      simp only [Complex.ofReal_re] at h1 h0
      rw [h1, h0]
      have hsub :
          (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ (m + 1)).re -
          (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ m).re =
          (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, (laplaceU θ φ ^ (m + 1) - laplaceU θ φ ^ m)).re := by
        rw [intervalIntegral.integral_sub
          (f := fun φ => laplaceU θ φ ^ (m + 1)) (g := fun φ => laplaceU θ φ ^ m)
          ((hcont_u.pow (m + 1)).intervalIntegrable _ _) ((hcont_u.pow m).intervalIntegrable _ _)]
        simp [mul_sub]
      rw [hsub]
      congr 2
      refine intervalIntegral.integral_congr fun φ _ => by ring
    have hJ1_eq : -2 * Real.sqrt x * besselJ1 (2 * (m : ℝ) * Real.sqrt x) =
        (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi,
          w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))).re := by
      have hpt : ∀ φ, (w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))).re =
          -2 * Real.sqrt x * (Real.sin (2 * (m : ℝ) * Real.sqrt x * Real.cos φ) * Real.cos φ) := by
        intro φ
        dsimp [w0]
        rw [← Complex.exp_nat_mul]
        have harg : (m : ℂ) * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ)) =
            ((2 * (m : ℝ) * Real.sqrt x * Real.cos φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, zero_mul, sub_zero,
          one_mul, zero_add]
        ring
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hcont_f : Continuous (fun φ => w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))) :=
        (hcont_w0.pow m).mul (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos)))
      have hre : (∫ φ in (0 : ℝ)..Real.pi, w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))).re =
          ∫ φ in (0 : ℝ)..Real.pi, (w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))).re := by
        simpa using (Complex.reCLM.intervalIntegral_comp_comm (hcont_f.intervalIntegrable 0 Real.pi)).symm
      rw [hre]
      simp_rw [hpt]
      rw [intervalIntegral.integral_const_mul]
      unfold besselJ1
      ring
    have hrew : (legP (m + 1) (1 - 2 * x) - legP m (1 - 2 * x)) +
        2 * Real.sqrt x * besselJ1 (2 * (m : ℝ) * Real.sqrt x) =
        (legP (m + 1) (1 - 2 * x) - legP m (1 - 2 * x)) -
        (-2 * Real.sqrt x * besselJ1 (2 * (m : ℝ) * Real.sqrt x)) := by ring
    rw [hrew, hleg_diff, hJ1_eq]
    have hcont1 : Continuous (fun φ => laplaceU θ φ ^ m * (laplaceU θ φ - 1)) :=
      (hcont_u.pow m).mul (hcont_u.sub continuous_const)
    have hcont2 : Continuous (fun φ => w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))) :=
      (hcont_w0.pow m).mul (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos)))
    have hsub :
        (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, laplaceU θ φ ^ m * (laplaceU θ φ - 1)).re -
        (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi, w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))).re =
        (((1 / Real.pi : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..Real.pi,
          (laplaceU θ φ ^ m * (laplaceU θ φ - 1) -
           w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ)))).re := by
      rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
      simp [mul_sub]
    rw [hsub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    -- Pointwise bound:
    -- `‖u - 1‖ ≤ 4 √x`, `‖(u - 1) - 2 i √x cos φ‖ ≤ 6 x`.
    have hbound : ∀ φ ∈ Set.uIoc (0 : ℝ) Real.pi,
        ‖laplaceU θ φ ^ m * (laplaceU θ φ - 1) -
          w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))‖ ≤
        24 * (m : ℝ) * (x * Real.sqrt x) + 6 * x := by
      intro φ _
      have hu1_norm : ‖laplaceU θ φ - 1‖ ≤ 4 * Real.sqrt x := by
        have hdecomp : laplaceU θ φ - 1 =
            ((Real.cos θ - 1 : ℝ) : ℂ) + Complex.I * ((Real.sin θ * Real.cos φ : ℝ) : ℂ) := by
          unfold laplaceU; push_cast; ring
        rw [hdecomp]
        have h1 : |Real.cos θ - 1| ≤ 2 * x := by
          rw [hcosθ, show 1 - 2 * x - 1 = -(2 * x) by ring, abs_neg, abs_of_nonneg (by linarith)]
        have h2 : |Real.sin θ * Real.cos φ| ≤ θ := by
          calc |Real.sin θ * Real.cos φ| = |Real.sin θ| * |Real.cos φ| := abs_mul _ _
            _ ≤ |θ| * 1 := mul_le_mul (Real.abs_sin_le_abs) (Real.abs_cos_le_one _) (abs_nonneg _) (abs_nonneg _)
            _ = θ := by rw [mul_one, abs_of_nonneg hθ_nn]
        have h3 : 2 * x ≤ Real.sqrt x := by
          have : 2 * x = 2 * Real.sqrt x * Real.sqrt x := by rw [mul_assoc, Real.mul_self_sqrt hx0]
          nlinarith
        calc ‖((Real.cos θ - 1 : ℝ) : ℂ) + Complex.I * ((Real.sin θ * Real.cos φ : ℝ) : ℂ)‖
            ≤ ‖((Real.cos θ - 1 : ℝ) : ℂ)‖ + ‖Complex.I * ((Real.sin θ * Real.cos φ : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |Real.cos θ - 1| + |Real.sin θ * Real.cos φ| := by
                rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 2 * x + θ := by linarith
          _ ≤ 4 * Real.sqrt x := by linarith
      have hu_lin_err : ‖(laplaceU θ φ - 1) - Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ)‖ ≤ 6 * x := by
        have hdecomp : (laplaceU θ φ - 1) - Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ) =
            ((Real.cos θ - 1 : ℝ) : ℂ) + Complex.I * (((Real.sin θ - 2 * Real.sqrt x) * Real.cos φ : ℝ) : ℂ) := by
          unfold laplaceU; push_cast; ring
        rw [hdecomp]
        have h1 : |Real.cos θ - 1| = 2 * x := by
          rw [hcosθ, show 1 - 2 * x - 1 = -(2 * x) by ring, abs_neg, abs_of_nonneg (by linarith)]
        have hsin_eq : Real.sin θ = 2 * Real.sqrt x * Real.sqrt (1 - x) := by
          dsimp [θ]
          rw [Real.sin_two_mul, Real.sin_arcsin (by linarith) (by linarith),
            Real.cos_arcsin, Real.sq_sqrt hx0]
        have h2 : |Real.sin θ - 2 * Real.sqrt x| ≤ 2 * x := by
          rw [hsin_eq]
          have hsq1x : 1 - x ≤ Real.sqrt (1 - x) := by
            have h1x : 0 ≤ 1 - x := by linarith
            calc 1 - x = Real.sqrt ((1 - x) ^ 2) := (Real.sqrt_sq h1x).symm
              _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt (by nlinarith)
          have hsq1x_le : Real.sqrt (1 - x) ≤ 1 := by
            calc Real.sqrt (1 - x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
              _ = 1 := Real.sqrt_one
          rw [abs_le]
          constructor <;> nlinarith
        have h3 : |(Real.sin θ - 2 * Real.sqrt x) * Real.cos φ| ≤ 2 * x := by
          rw [abs_mul]
          calc |Real.sin θ - 2 * Real.sqrt x| * |Real.cos φ|
              ≤ (2 * x) * 1 := mul_le_mul h2 (Real.abs_cos_le_one φ) (abs_nonneg _) (by linarith)
            _ = 2 * x := mul_one _
        calc ‖((Real.cos θ - 1 : ℝ) : ℂ) + Complex.I * (((Real.sin θ - 2 * Real.sqrt x) * Real.cos φ : ℝ) : ℂ)‖
            ≤ ‖((Real.cos θ - 1 : ℝ) : ℂ)‖ + ‖Complex.I * (((Real.sin θ - 2 * Real.sqrt x) * Real.cos φ : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = |Real.cos θ - 1| + |(Real.sin θ - 2 * Real.sqrt x) * Real.cos φ| := by
                rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 6 * x := by linarith
      have hsplit :
          laplaceU θ φ ^ m * (laplaceU θ φ - 1) -
            w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ)) =
          (laplaceU θ φ ^ m - w0 φ ^ m) * (laplaceU θ φ - 1) +
            w0 φ ^ m * ((laplaceU θ φ - 1) - Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ)) := by
        ring
      rw [hsplit]
      calc ‖(laplaceU θ φ ^ m - w0 φ ^ m) * (laplaceU θ φ - 1) +
              w0 φ ^ m * ((laplaceU θ φ - 1) - Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))‖
          ≤ ‖(laplaceU θ φ ^ m - w0 φ ^ m) * (laplaceU θ φ - 1)‖ +
              ‖w0 φ ^ m * ((laplaceU θ φ - 1) - Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ))‖ := norm_add_le _ _
        _ = ‖laplaceU θ φ ^ m - w0 φ ^ m‖ * ‖laplaceU θ φ - 1‖ +
              ‖w0 φ‖ ^ m * ‖(laplaceU θ φ - 1) - Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ)‖ := by
                rw [norm_mul, norm_mul, norm_pow]
        _ ≤ ((m : ℝ) * (6 * x)) * (4 * Real.sqrt x) + 1 ^ m * (6 * x) := by
              have h1 : ‖laplaceU θ φ ^ m - w0 φ ^ m‖ ≤ (m : ℝ) * (6 * x) :=
                (norm_pow_sub_pow_le (laplaceU_norm_le_one θ φ) (by rw [hw0_norm]) m).trans
                  (mul_le_mul_of_nonneg_left (hdiff_uw φ) (Nat.cast_nonneg m))
              have h2 := mul_le_mul h1 hu1_norm (norm_nonneg _) (by positivity)
              rw [hw0_norm, one_pow, one_mul]
              linarith
        _ = 24 * (m : ℝ) * (x * Real.sqrt x) + 6 * x := by ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_pos Real.pi_pos] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    calc (1 / Real.pi) * ‖∫ φ in (0 : ℝ)..Real.pi,
            (laplaceU θ φ ^ m * (laplaceU θ φ - 1) -
             w0 φ ^ m * (Complex.I * ((2 * Real.sqrt x * Real.cos φ : ℝ) : ℂ)))‖
        ≤ (1 / Real.pi) * ((24 * (m : ℝ) * (x * Real.sqrt x) + 6 * x) * Real.pi) := hmul
      _ = 24 * (m : ℝ) * (x * Real.sqrt x) + 6 * x := by field_simp

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
