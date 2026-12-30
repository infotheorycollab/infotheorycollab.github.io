import Mathlib
import Lean.Util.CollectAxioms

/-! The rational Channel B generating function and its exact scalar identities. -/

noncomputable section

open Set Finset Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 1. Theorem 2, Part 1: Exact Rational PGF and Functional Equation -/

/-- Arrival PGF `A(x, y) = (1 - λ_2 + λ_2 x)(1 - λ_3 + λ_3 y)`. -/
def arrivalPGF (lam2 lam3 x y : ℝ) : ℝ :=
  (1 - lam2 + lam2 * x) * (1 - lam3 + lam3 * y)

/-- Exact rational PGF `P_tilde(x, y)` from eq. (eq:PGF-B) with `r_i = (1 - λ_i) / λ_i`. -/
def channelB_PGF (lam2 lam3 x y : ℝ) : ℝ :=
  let r2 := (1 - lam2) / lam2
  let r3 := (1 - lam3) / lam3
  ((r2 - 1) * (r3 - 1) * (r2 * r3 - 1) / ((r2 + 1) * (r3 + 1))) *
  (((x + r2) * (y + r3) * (r2 * r3 - x * y)) /
    ((r2 - x) * (r3 - y) * (r2 * r3 - x) * (r2 * r3 - y)))

/-- **Theorem 2, Part 1 (Poles, Normalization, Functional Equation, and `π_{00}, π_{11}`):**
    For all `(λ_2, λ_3) ∈ (0, 1/2)^2`:
    1. All poles satisfy `r_2 > 1, r_3 > 1, r_2 r_3 > 1` (strictly outside the closed unit bidisk);
    2. `P_tilde(1, 1) = 1`;
    3. `P_tilde(x, y)` satisfies the exact functional equation (eq:feq-B) for all `x, y` off the poles;
    4. `P_tilde(0, 0) = (1 - 2λ_2)(1 - 2λ_3)(1 - λ_2 - λ_3) / ((1 - λ_2)(1 - λ_3))` and
       `P_tilde(0, 0) - 1 + 2λ_2 + 2λ_3 = 4λ_2 λ_3 - λ_2 λ_3 (1 - 2λ_2)(1 - 2λ_3) / ((1 - λ_2)(1 - λ_3))`. -/
theorem theorem2_part1_rational_pgf {lam2 lam3 : ℝ}
    (hl2_0 : 0 < lam2) (hl2_h : lam2 < 1 / 2)
    (hl3_0 : 0 < lam3) (hl3_h : lam3 < 1 / 2) :
    let r2 := (1 - lam2) / lam2
    let r3 := (1 - lam3) / lam3
    (1 < r2 ∧ 1 < r3 ∧ 1 < r2 * r3) ∧
    channelB_PGF lam2 lam3 1 1 = 1 ∧
    (∀ x y : ℝ, x ≠ r2 → y ≠ r3 → x ≠ r2 * r3 → y ≠ r2 * r3 →
      (2 * x * y - arrivalPGF lam2 lam3 x y * (x + y)) * channelB_PGF lam2 lam3 x y =
      arrivalPGF lam2 lam3 x y *
        (x * (y - 1) * channelB_PGF lam2 lam3 x 0 +
         y * (x - 1) * channelB_PGF lam2 lam3 0 y)) ∧
    channelB_PGF lam2 lam3 0 0 =
      (1 - 2 * lam2) * (1 - 2 * lam3) * (1 - lam2 - lam3) / ((1 - lam2) * (1 - lam3)) ∧
    channelB_PGF lam2 lam3 0 0 - 1 + 2 * lam2 + 2 * lam3 =
      4 * lam2 * lam3 -
        lam2 * lam3 * (1 - 2 * lam2) * (1 - 2 * lam3) / ((1 - lam2) * (1 - lam3)) := by
  intro r2 r3
  have hr2 : 1 < r2 := by dsimp [r2]; rw [one_lt_div hl2_0]; linarith
  have hr3 : 1 < r3 := by dsimp [r3]; rw [one_lt_div hl3_0]; linarith
  have hr23 : 1 < r2 * r3 := by nlinarith
  have hl2_ne : lam2 ≠ 0 := ne_of_gt hl2_0
  have hl3_ne : lam3 ≠ 0 := ne_of_gt hl3_0
  have h1l2_ne : 1 - lam2 ≠ 0 := by linarith
  have h1l3_ne : 1 - lam3 ≠ 0 := by linarith
  have hr2_pos : 0 < r2 := by linarith
  have hr3_pos : 0 < r3 := by linarith
  have hr2_ne : r2 ≠ 0 := ne_of_gt hr2_pos
  have hr3_ne : r3 ≠ 0 := ne_of_gt hr3_pos
  have hr2p1 : r2 + 1 ≠ 0 := by linarith
  have hr3p1 : r3 + 1 ≠ 0 := by linarith
  have hr2m1 : r2 - 1 ≠ 0 := by linarith
  have hr3m1 : r3 - 1 ≠ 0 := by linarith
  have hr23m1 : r2 * r3 - 1 ≠ 0 := by linarith
  refine ⟨⟨hr2, hr3, hr23⟩, ?_, ?_, ?_, ?_⟩
  · -- P_tilde(1, 1) = 1
    unfold channelB_PGF
    change ((r2 - 1) * (r3 - 1) * (r2 * r3 - 1) / ((r2 + 1) * (r3 + 1))) *
      (((1 + r2) * (1 + r3) * (r2 * r3 - 1 * 1)) /
        ((r2 - 1) * (r3 - 1) * (r2 * r3 - 1) * (r2 * r3 - 1))) = 1
    field_simp [hr2p1, hr3p1, hr2m1, hr3m1, hr23m1]
    ring
  · -- Exact functional equation (eq:feq-B)
    intro x y hxr2 hyr3 hxr23 hyr23
    unfold channelB_PGF arrivalPGF
    have hA : (1 - lam2 + lam2 * x) * (1 - lam3 + lam3 * y) =
        lam2 * lam3 * (r2 + x) * (r3 + y) := by
      dsimp [r2, r3]
      field_simp [hl2_ne, hl3_ne]
    have hlam2 : lam2 = 1 / (r2 + 1) := by
      dsimp [r2]; field_simp [hl2_ne]; ring
    have hlam3 : lam3 = 1 / (r3 + 1) := by
      dsimp [r3]; field_simp [hl3_ne]; ring
    have hA_r : (1 - lam2 + lam2 * x) * (1 - lam3 + lam3 * y) =
        (r2 + x) * (r3 + y) / ((r2 + 1) * (r3 + 1)) := by
      rw [hA, hlam2, hlam3]; field_simp [hr2p1, hr3p1]
    rw [hA_r]
    change (2 * x * y - (r2 + x) * (r3 + y) / ((r2 + 1) * (r3 + 1)) * (x + y)) *
        (((r2 - 1) * (r3 - 1) * (r2 * r3 - 1) / ((r2 + 1) * (r3 + 1))) *
          (((x + r2) * (y + r3) * (r2 * r3 - x * y)) /
            ((r2 - x) * (r3 - y) * (r2 * r3 - x) * (r2 * r3 - y)))) =
      (r2 + x) * (r3 + y) / ((r2 + 1) * (r3 + 1)) *
        (x * (y - 1) *
          (((r2 - 1) * (r3 - 1) * (r2 * r3 - 1) / ((r2 + 1) * (r3 + 1))) *
            (((x + r2) * (0 + r3) * (r2 * r3 - x * 0)) /
              ((r2 - x) * (r3 - 0) * (r2 * r3 - x) * (r2 * r3 - 0)))) +
         y * (x - 1) *
          (((r2 - 1) * (r3 - 1) * (r2 * r3 - 1) / ((r2 + 1) * (r3 + 1))) *
            (((0 + r2) * (y + r3) * (r2 * r3 - 0 * y)) /
              ((r2 - 0) * (r3 - y) * (r2 * r3 - 0) * (r2 * r3 - y)))))
    have hdx : r2 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxr2)
    have hdy : r3 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyr3)
    have hdx2 : r2 * r3 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxr23)
    have hdy2 : r2 * r3 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyr23)
    have hr23_ne : r2 * r3 ≠ 0 := mul_ne_zero hr2_ne hr3_ne
    field_simp [hr2p1, hr3p1, hdx, hdy, hdx2, hdy2, hr2_ne, hr3_ne, hr23_ne]
    ring
  · -- π_{00}^{(B)} = P_tilde(0, 0)
    unfold channelB_PGF
    dsimp only [r2, r3]
    field_simp [hl2_ne, hl3_ne, h1l2_ne, h1l3_ne]
    ring
  · -- π_{11}^{(B)} = π_{00}^{(B)} - 1 + 2λ_2 + 2λ_3
    unfold channelB_PGF
    dsimp only [r2, r3]
    field_simp [hl2_ne, hl3_ne, h1l2_ne, h1l3_ne]
    ring

/-- **ℓ¹ Stationary Uniqueness Lemma (Theorem 2, Part 1):**
    If `P^n(x, y) → π(y)` pointwise for an ergodic Markov chain on a countable state space `ι`,
    and `ν ∈ ℓ¹(ι)` satisfies `ν(y) = ∑_x ν(x) P^n(x, y)` for all `n` and `∑_x ν(x) = 1`,
    then `ν = π`! Proved via Mathlib's `tendsto_tsum_of_dominated_convergence`. -/
theorem l1_stationary_uniqueness {ι : Type*} [Countable ι]
    (Pn : ℕ → ι → ι → ℝ) (pi nu : ι → ℝ)
    (hPn_nn : ∀ n x y, 0 ≤ Pn n x y)
    (hPn_le1 : ∀ n x y, Pn n x y ≤ 1)
    (hPn_tend : ∀ x y, Tendsto (fun n => Pn n x y) atTop (nhds (pi y)))
    (hnu_summable : Summable (fun x => |nu x|))
    (hnu_sum_one : ∑' x, nu x = 1)
    (hnu_inv : ∀ n y, nu y = ∑' x, nu x * Pn n x y) :
    ∀ y, nu y = pi y := by
  intro y
  have hdom : ∀ n x, ‖nu x * Pn n x y‖ ≤ |nu x| := by
    intro n x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hPn_nn n x y)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hPn_le1 n x y)
  have htend : Tendsto (fun n => ∑' x, nu x * Pn n x y) atTop (nhds (∑' x, nu x * pi y)) :=
    tendsto_tsum_of_dominated_convergence hnu_summable
      (fun x => tendsto_const_nhds.mul (hPn_tend x y))
      (Eventually.of_forall hdom)
  have hconst : (fun n => ∑' x, nu x * Pn n x y) = fun _ => nu y := by
    ext n; exact (hnu_inv n y).symm
  rw [hconst] at htend
  have heq := tendsto_nhds_unique tendsto_const_nhds htend
  rw [tsum_mul_right, hnu_sum_one, one_mul] at heq
  exact heq

open Lean Elab Command in
run_cmd do
  for n in [``arrivalPGF, ``channelB_PGF, ``theorem2_part1_rational_pgf, ``l1_stationary_uniqueness] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
