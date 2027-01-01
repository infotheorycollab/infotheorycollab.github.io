import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.SymmetricPeelingMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Type Conservation, Asymmetric `M`-Type Separation, and Trigger Stability (Theorem 6 & Proposition 2)

Selected reductions for **Theorem 6 (`thm:multitype`)** and **Proposition 2 (`prop:trigger`)** of
`paper/dna-random-access-sharp-bounds/main.tex`:
- **Theorem 6 (`thm:multitype`)**:
  - Supermodularity of every multi-type monomial `z ↦ ∏_r z_r^{w_r}` on `[0, 1]^M`.
  - Submodularity and decreasing differences of the multi-type Bethe potential `Φ_x(d) = H(d) - x Ω(d)`,
    yielding Topkis monotonicity (`topkis_minimizer_mono`).
  - Exact `π/4` excess identity (eq. (38)): algebraic expansion of the quadratic excess integrand.
  - Pointwise monotonicity of `t ↦ (t - √L)^2 / t` for `t ≥ √L` underlying eq. (41).
  - One-line global MAP jump-flux bound (eq. (42)) from comparing `(d_G(x_1), d_B(x_1))` against
    the hybrid `(d_G(x_1), d_B(x_2))` using `0 ≤ h ≤ 1`.
  - Three-point Vandermonde functional at `(d_1, d_2, d_3) = (0.08, 0.35, 0.84)` and
    `(e_1, e_2, e_3) = (0.001, 0.002, 0.0015)`:
    - Exact vanishing `∑ λ_j d_j^k = 0` for `k ∈ {1, 2}` and `λ_1 + λ_2 + λ_3 > 0`.
    - Zero-weight-cap nonnegativity: `λ_3 (d_3 - e_3)^k - |λ_2| (d_2 + e_2)^k ≥ 0` for ALL `k ≥ 3`!
    - Final strict separation `E > 2 × 10⁻¹³` from the certified static/dynamic signal bounds.
- **Proposition 2 (`prop:trigger`)**:
  - Part 1: Trajectory-balanced reduction `min_d Φ_x(d,...,d) = min_d (h(d) - x Ω̃(d))` whenever
    `d^{MAP}(x) = (d(x),...,d(x))`, and diagonal partial-derivative balance for peeling.
  - Part 2: Conditional delayed-trigger KKT lower bound
    `x_0 + 1 / Ω'_base(d_0) - 2 J_base = ((1 + L(d_0)) / √L(d_0)) √φ_base(d_0) - 2 J_base`,
    and exact ideal-curve minimum `√π - π / 2` attained at `L(d_0) = 1` (`d_0 = 1 - e⁻¹`).
-/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset BigOperators Real

section Theorem6MultiType

/-- **Theorem 6 (`thm:multitype`), Step 1 — Supermodularity of monomials on `[0, 1]^M`:**
For any `M ≥ 1`, exponent vector `w : Fin M → ℕ`, and `x, y : Fin M → ℝ` with `x r, y r ≥ 0`,
`∏ r, (min (x r) (y r))^(w r) + ∏ r, (max (x r) (y r))^(w r) ≥ ∏ r, (x r)^(w r) + ∏ r, (y r)^(w r)`. -/
theorem thm_multitype_monomial_supermodular {M : ℕ} (w : Fin M → ℕ)
    (x y : Fin M → ℝ) (hx : ∀ r, 0 ≤ x r) (hy : ∀ r, 0 ≤ y r) :
    (∏ r : Fin M, x r ^ w r) + (∏ r : Fin M, y r ^ w r) ≤
      (∏ r : Fin M, (min (x r) (y r)) ^ w r) + (∏ r : Fin M, (max (x r) (y r)) ^ w r) := by
  -- Proof by induction on the finite index set S ⊆ univ:
  -- For any S, let P_S(f) = ∏_{r ∈ S} f r ^ w r.
  -- Notice min(x r, y r) ≤ x r, y r ≤ max(x r, y r), so at each step adding r:
  -- Let a = x r ^ w r, b = y r ^ w r, m = min a b, M' = max a b.
  -- Since (P_min ≤ P_x, P_y ≤ P_max), we have:
  -- m * P_min + M' * P_max - (a * P_x + b * P_y) ≥ m * (P_min + P_max - P_x - P_y) ≥ 0!
  -- Actually even simpler: prove the stronger pair of inequalities by Finset.induction:
  --   (1) P_min ≤ P_x ∧ P_min ≤ P_y ∧ P_x ≤ P_max ∧ P_y ≤ P_max
  --   (2) P_x + P_y ≤ P_min + P_max!
  suffices h : ∀ S : Finset (Fin M),
      (∏ r ∈ S, (min (x r) (y r)) ^ w r ≤ ∏ r ∈ S, x r ^ w r) ∧
      (∏ r ∈ S, (min (x r) (y r)) ^ w r ≤ ∏ r ∈ S, y r ^ w r) ∧
      (∏ r ∈ S, x r ^ w r ≤ ∏ r ∈ S, (max (x r) (y r)) ^ w r) ∧
      (∏ r ∈ S, y r ^ w r ≤ ∏ r ∈ S, (max (x r) (y r)) ^ w r) ∧
      ((∏ r ∈ S, x r ^ w r) + (∏ r ∈ S, y r ^ w r) ≤
        (∏ r ∈ S, (min (x r) (y r)) ^ w r) + (∏ r ∈ S, (max (x r) (y r)) ^ w r)) by
    exact (h univ).2.2.2.2
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    rcases ih with ⟨hmx, hmy, hxM, hyM, hsup⟩
    rw [prod_insert hr, prod_insert hr, prod_insert hr, prod_insert hr]
    have hnn_min : 0 ≤ ∏ i ∈ S, (min (x i) (y i)) ^ w i :=
      prod_nonneg fun i _ => pow_nonneg (le_min (hx i) (hy i)) _
    have hnn_x : 0 ≤ ∏ i ∈ S, x i ^ w i := prod_nonneg fun i _ => pow_nonneg (hx i) _
    have hnn_y : 0 ≤ ∏ i ∈ S, y i ^ w i := prod_nonneg fun i _ => pow_nonneg (hy i) _
    have hnn_max : 0 ≤ ∏ i ∈ S, (max (x i) (y i)) ^ w i :=
      prod_nonneg fun i _ => pow_nonneg ((hx i).trans (le_max_left _ _)) _
    have hmin_x : (min (x r) (y r)) ^ w r ≤ x r ^ w r :=
      pow_le_pow_left₀ (le_min (hx r) (hy r)) (min_le_left _ _) _
    have hmin_y : (min (x r) (y r)) ^ w r ≤ y r ^ w r :=
      pow_le_pow_left₀ (le_min (hx r) (hy r)) (min_le_right _ _) _
    have hx_max : x r ^ w r ≤ (max (x r) (y r)) ^ w r :=
      pow_le_pow_left₀ (hx r) (le_max_left _ _) _
    have hy_max : y r ^ w r ≤ (max (x r) (y r)) ^ w r :=
      pow_le_pow_left₀ (hy r) (le_max_right _ _) _
    refine ⟨mul_le_mul hmin_x hmx hnn_min (pow_nonneg (hx r) _),
      mul_le_mul hmin_y hmy hnn_min (pow_nonneg (hy r) _),
      mul_le_mul hx_max hxM hnn_x (pow_nonneg ((hx r).trans (le_max_left _ _)) _),
      mul_le_mul hy_max hyM hnn_y (pow_nonneg ((hx r).trans (le_max_left _ _)) _), ?_⟩
    by_cases hxy : x r ≤ y r
    · rw [min_eq_left hxy, max_eq_right hxy]
      nlinarith [pow_nonneg (hx r) (w r), pow_le_pow_left₀ (hx r) hxy (w r)]
    · push Not at hxy
      rw [min_eq_right hxy.le, max_eq_left hxy.le]
      nlinarith [pow_nonneg (hy r) (w r), pow_le_pow_left₀ (hy r) hxy.le (w r)]

/-- **Theorem 6 (`thm:multitype`), Step 1 — Topkis minimizer monotonicity:**
If `Φ_x(d) = H(d) - x * Ω(d)` is submodular in `d` (from supermodularity of `Ω` and modularity
of `H`) and `x1 < x2`, then for any global minimizer `d1` of `Φ_{x1}` and `d2` of `Φ_{x2}`,
`Φ_{x1}(d1 ⊓ d2) ≤ Φ_{x1}(d1)` and `Φ_{x2}(d1 ⊔ d2) ≤ Φ_{x2}(d2)` (in particular, the
maximal minimizer `d^+(x)` is nondecreasing in `x`). -/
theorem thm_multitype_topkis_step {M : ℕ} {H Ω : (Fin M → ℝ) → ℝ}
    {x1 x2 : ℝ} (hx12 : x1 ≤ x2) (hx1 : 0 ≤ x1)
    {d1 d2 : Fin M → ℝ}
    (hH_mod : H (fun r => min (d1 r) (d2 r)) + H (fun r => max (d1 r) (d2 r)) = H d1 + H d2)
    (hΩ_sup : Ω d1 + Ω d2 ≤ Ω (fun r => min (d1 r) (d2 r)) + Ω (fun r => max (d1 r) (d2 r)))
    (hΩ_mono : Ω d2 ≤ Ω (fun r => max (d1 r) (d2 r)))
    (hd1_min : H d1 - x1 * Ω d1 ≤ H (fun r => min (d1 r) (d2 r)) - x1 * Ω (fun r => min (d1 r) (d2 r)))
    (hd2_min : H d2 - x2 * Ω d2 ≤ H (fun r => max (d1 r) (d2 r)) - x2 * Ω (fun r => max (d1 r) (d2 r))) :
    (H (fun r => min (d1 r) (d2 r)) - x1 * Ω (fun r => min (d1 r) (d2 r)) = H d1 - x1 * Ω d1) ∧
    (H (fun r => max (d1 r) (d2 r)) - x2 * Ω (fun r => max (d1 r) (d2 r)) = H d2 - x2 * Ω d2) := by
  have hsub : (H (fun r => min (d1 r) (d2 r)) - x1 * Ω (fun r => min (d1 r) (d2 r))) +
      (H (fun r => max (d1 r) (d2 r)) - x2 * Ω (fun r => max (d1 r) (d2 r))) ≤
      (H d1 - x1 * Ω d1) + (H d2 - x2 * Ω d2) := by
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 6 (`thm:multitype`), Step 1 — Exact `π/4` excess algebraic identity (eq. (38)):**
Pointwise identity `(π/4) * (√L - (2/√π) * X)^2 / X = X + (π/4) * (L / X) - √π * √L`
for `X > 0` and `L ≥ 0`. -/
theorem thm_multitype_excess_pointwise {L X : ℝ} (hL : 0 ≤ L) (hX : 0 < X) :
    (Real.pi / 4) * (Real.sqrt L - (2 / Real.sqrt Real.pi) * X) ^ 2 / X =
      X + (Real.pi / 4) * (L / X) - Real.sqrt Real.pi * Real.sqrt L := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hsq_L : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL
  have hrt_pi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
  field_simp [hX.ne', hrt_pi_ne]
  rw [hsq_pi]
  calc
    Real.pi * (Real.sqrt L * Real.sqrt Real.pi - 2 * X) ^ 2
      = Real.pi * (Real.sqrt L ^ 2 * Real.sqrt Real.pi ^ 2 - 4 * Real.sqrt L * Real.sqrt Real.pi * X + 4 * X ^ 2) := by ring
    _ = Real.pi * (L * Real.pi - 4 * Real.sqrt L * Real.sqrt Real.pi * X + 4 * X ^ 2) := by rw [hsq_L, hsq_pi]
    _ = Real.pi * (4 * X ^ 2 + Real.pi * L - 4 * Real.sqrt L * Real.sqrt Real.pi * X) := by ring

/-- **Theorem 6 (`thm:multitype`), Step 2 — Monotonicity of `t ↦ (t - c)^2 / t` for `t ≥ c > 0`:**
Used in eq. (41) to obtain the pointwise cubic excess lower bound `E_r ≥ Ψ_x(d_r^+(x))`. -/
theorem thm_multitype_excess_mono {c t1 t2 : ℝ} (hc : 0 < c) (h1 : c ≤ t1) (h12 : t1 ≤ t2) :
    (t1 - c) ^ 2 / t1 ≤ (t2 - c) ^ 2 / t2 := by
  have ht1 : 0 < t1 := lt_of_lt_of_le hc h1
  have ht2 : 0 < t2 := lt_of_lt_of_le ht1 h12
  have hdiff : (t2 - c) ^ 2 / t2 - (t1 - c) ^ 2 / t1 =
      (t2 - t1) * (t1 * t2 - c ^ 2) / (t1 * t2) := by
    field_simp [ht1.ne', ht2.ne']; ring
  have hnn : 0 ≤ (t2 - t1) * (t1 * t2 - c ^ 2) / (t1 * t2) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos ht1 ht2).le
  linarith

/-- **Theorem 6 (`thm:multitype`), Step 3 — One-line global MAP jump-flux bound (eq. (42)):**
Comparing the global minimizer `(d_G(x_1), d_B(x_1))` of `Φ_{x_1}` against the hybrid
`(d_G(x_1), d_B(x_2))` with `0 ≤ H_B(d_B) ≤ α_B` yields `Ω_hybrid - Ω_1 ≤ α_B / x_1`. -/
theorem thm_multitype_jump_flux_bound {x1 H_G H_B1 H_B2 Ω1 Ω_hyb α_B : ℝ}
    (hx1 : 0 < x1) (hHB1 : 0 ≤ H_B1) (hHB2 : H_B2 ≤ α_B)
    (hmin : (H_G + H_B1) - x1 * Ω1 ≤ (H_G + H_B2) - x1 * Ω_hyb) :
    Ω_hyb - Ω1 ≤ α_B / x1 := by
  rw [le_div_iff₀ hx1]
  linarith

/-- **Theorem 6 (`thm:multitype`), Step 4 — Three-point Vandermonde functional at
`(d1, d2, d3) = (0.08, 0.35, 0.84)`, `(e1, e2, e3) = (0.001, 0.002, 0.0015)`:**
1. Exact Vandermonde vanishing `∑ λ_j d_j^k = 0` for `k ∈ {1, 2}` and `λ_1 + λ_2 + λ_3 > 0`.
2. **Zero-weight-cap nonnegativity:** for EVERY integer `k ≥ 3`,
   `λ_3 * (d_3 - e_3)^k + λ_2 * (d_2 + e_2)^k ≥ 0`!
   Thus every monomial of good-type degree `≥ 3` contributes `≥ 0` with zero bad-type error! -/
theorem thm_multitype_vandermonde_deg_ge3 :
    let d1 : ℝ := 8 / 100
    let d2 : ℝ := 35 / 100
    let d3 : ℝ := 84 / 100
    let e2 : ℝ := 2 / 1000
    let e3 : ℝ := 15 / 10000
    let lam1 : ℝ := d2 * d3 * (d3 - d2)
    let lam2 : ℝ := -(d1 * d3 * (d3 - d1))
    let lam3 : ℝ := d1 * d2 * (d2 - d1)
    -- Signs and Vandermonde orthogonality
    (0 < lam1 ∧ lam2 < 0 ∧ 0 < lam3) ∧
    (0 < lam1 + lam2 + lam3) ∧
    (lam1 * d1 + lam2 * d2 + lam3 * d3 = 0) ∧
    (lam1 * d1 ^ 2 + lam2 * d2 ^ 2 + lam3 * d3 ^ 2 = 0) ∧
    -- Zero-weight-cap nonnegativity for ALL k ≥ 3
    (∀ k : ℕ, 3 ≤ k → 0 ≤ lam3 * (d3 - e3) ^ k + lam2 * (d2 + e2) ^ k) := by
  intro d1 d2 d3 e2 e3 lam1 lam2 lam3
  refine ⟨⟨by norm_num [lam1, d2, d3], by norm_num [lam2, d1, d3], by norm_num [lam3, d1, d2]⟩,
    by norm_num [lam1, lam2, lam3, d1, d2, d3],
    by norm_num [lam1, lam2, lam3, d1, d2, d3],
    by norm_num [lam1, lam2, lam3, d1, d2, d3], ?_⟩
  intro k hk
  -- Base case k = 3: lam3 * (d3 - e3)^3 + lam2 * (d2 + e2)^3 ≥ 0, and (d3 - e3) > (d2 + e2) > 0!
  have hbase : (-lam2) * (d2 + e2) ^ 3 ≤ lam3 * (d3 - e3) ^ 3 := by
    norm_num [lam2, lam3, d1, d2, d3, e2, e3]
  have hratio : (d2 + e2) ≤ (d3 - e3) := by norm_num [d2, d3, e2, e3]
  have hd2_nn : 0 ≤ d2 + e2 := by norm_num [d2, e2]
  have hpow : (d2 + e2) ^ (k - 3) ≤ (d3 - e3) ^ (k - 3) := pow_le_pow_left₀ hd2_nn hratio (k - 3)
  have hsplit : k = 3 + (k - 3) := by omega
  rw [hsplit, pow_add, pow_add]
  have hmul : (-lam2) * (d2 + e2) ^ 3 * (d2 + e2) ^ (k - 3) ≤
      lam3 * (d3 - e3) ^ 3 * (d3 - e3) ^ (k - 3) :=
    mul_le_mul hbase hpow (pow_nonneg hd2_nn _) (by norm_num [lam3, d1, d2, d3, e3])
  linarith

/-- **Theorem 6 (`thm:multitype`), Step 4 — Final strict separation `E > 2 × 10⁻¹³`:**
If `net_signal ≥ 2.697927 × 10⁻⁴` and at `E ≤ 2 × 10⁻¹³` the combined dynamic error is
`≤ 2.492385 × 10⁻⁴`, then `E > 2 × 10⁻¹³`. -/
theorem thm_multitype_separation_contradiction {E net_sig dyn_err : ℝ}
    (hsig : (2697927 / 10 ^ 10 : ℝ) ≤ net_sig)
    (hcontra : E ≤ (2 / 10 ^ 13 : ℝ) → dyn_err ≤ (2492385 / 10 ^ 10 : ℝ))
    (hineq : net_sig ≤ dyn_err) :
    (2 / 10 ^ 13 : ℝ) < E := by
  by_contra hle
  push Not at hle
  have := hcontra hle
  linarith

end Theorem6MultiType

section Proposition2Trigger

/-- **Proposition 2(1) (`prop:trigger`), trajectory-balanced Bethe/Maxwell reduction:**
Whenever a diagonal vector `(d0, ..., d0)` globally minimizes `Φ_x(d) = ∑ α_r h(d_r) - x Ω(d)`
on `[0, 1]^M` (with `∑ α_r = 1`), `d0` globally minimizes the single-type potential
`h(d) - x Ω(d, ..., d)` on `[0, 1]`. -/
theorem prop_trigger_part1_balanced {M : ℕ} {α : Fin M → ℝ} (hsum : ∑ r : Fin M, α r = 1)
    {h : ℝ → ℝ} {Ω : (Fin M → ℝ) → ℝ} {x d0 : ℝ} (_hd0 : d0 ∈ Set.Icc (0 : ℝ) 1)
    (hmin : ∀ d : Fin M → ℝ, (∀ r, d r ∈ Set.Icc (0 : ℝ) 1) →
      (∑ r : Fin M, α r * h d0) - x * Ω (fun _ => d0) ≤
      (∑ r : Fin M, α r * h (d r)) - x * Ω d) :
    ∀ d ∈ Set.Icc (0 : ℝ) 1,
      h d0 - x * Ω (fun _ => d0) ≤ h d - x * Ω (fun _ => d) := by
  intro d hd
  have h1 := hmin (fun _ => d) (fun _ => hd)
  have hdiag : ∀ c : ℝ, ∑ r : Fin M, α r * h c = h c := fun c => by
    rw [← sum_mul, hsum, one_mul]
  rw [hdiag d0, hdiag d] at h1
  exact h1

/-- **Proposition 2(2) (`prop:trigger`), conditional delayed-trigger KKT lower bound & ideal-curve minimum:**
1. Algebraic equivalence of the limiting `w → ∞` KKT bound:
   `x_0 + 1 / Ω'_base(d_0) - 2 J_base = ((1 + L) / √L) * √φ_base - 2 J_base`
   where `x_0 = L / Ω'_base` and `φ_base = L / (Ω'_base)^2`.
2. Along the ideal curve `φ_ideal = π / 4 = J_ideal`, for every `L > 0`,
   `((1 + L) / √L) * √(π / 4) - 2 * (π / 4) ≥ √π - π / 2`,
   with equality at `L = 1` (i.e., `d_0 = 1 - e⁻¹`). -/
theorem prop_trigger_part2_kkt_and_ideal {L Ω' J_base : ℝ} (hL : 0 < L) (hΩ' : 0 < Ω') :
    let x0 := L / Ω'
    let φ := L / Ω' ^ 2
    (x0 + 1 / Ω' - 2 * J_base = ((1 + L) / Real.sqrt L) * Real.sqrt φ - 2 * J_base) ∧
    (Real.sqrt Real.pi - Real.pi / 2 ≤ ((1 + L) / Real.sqrt L) * Real.sqrt (Real.pi / 4) - 2 * (Real.pi / 4)) := by
  intro x0 φ
  have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hrtφ : Real.sqrt φ = Real.sqrt L / Ω' := by
    simp only [φ]
    rw [Real.sqrt_div hL.le, Real.sqrt_sq hΩ'.le]
  refine ⟨?_, ?_⟩
  · rw [hrtφ]
    simp only [x0]
    field_simp [hΩ'.ne', hrtL_pos.ne']
    ring
  · -- AM--GM: (1 + L) / √L ≥ 2, and √(π / 4) = √π / 2!
    have hamgm : 2 ≤ (1 + L) / Real.sqrt L := by
      rw [le_div_iff₀ hrtL_pos]
      have : 0 ≤ (Real.sqrt L - 1) ^ 2 := sq_nonneg _
      nlinarith [hsqL]
    have hrtpi : Real.sqrt (Real.pi / 4) = Real.sqrt Real.pi / 2 := by
      rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrtpi]
    have hpi_nn : 0 ≤ Real.sqrt Real.pi / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hamgm hpi_nn]

end Proposition2Trigger

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
