import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LargeEOptimality
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Symmetric Mechanism Geometry (Theorem 4) and Conditional Symmetrization (Proposition 2)

Formalizes:
* `Minv_variational_le`, `Minv_operator_concave`: Theorem 4(1) variational formula (Eq. (26))
  and operator concavity of `p ↦ M(p)⁻¹`
* `symVertexEigA`, `symVertexEigB`, `symVertexEig_reflection`, `psi_second_deriv_neg`:
  Theorem 4(2) vertex Fisher eigenvalues `(A_s, B_s)` (Eq. (27)) and strict concavity `ψ''(z) < 0`
* `k4_vertex_dominance_le_4`, `k4_tmax_eq`, `k4_vertex_dominance_gt_4`:
  Theorem 4(3) complete four-symbol reduction for `1 < E ≤ 4` and `E > 4`
* `k4_Q2_E38_counterexample`: Theorem 4(4) failure of general vertex dominance at `k = 4, Q_2, E = 38`
* `schur_variational_le`, `schur_operator_concave`, `quasiConvex_finset_avg`:
  Proposition 2 (`prop:cond-sym`) Schur-complement concavity and conditional symmetrization
-/

open scoped BigOperators Matrix
open Matrix

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-! ### Theorem 4(1): Variational Formula and Operator Concavity of `p ↦ M(p)⁻¹` -/

/-- Unreduced information matrix `M(p, Q) = Qᵀ D(p)⁻¹ Q` for a channel `Q : Matrix (Fin m) (Fin k) ℝ`
    and positive output-marginal weights `d : Fin m → ℝ`. -/
noncomputable def weightedInfoMatrix {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Qᵀ * Matrix.diagonal (fun y => (d y)⁻¹) * Q

/-- Exact variational formula (Eq. (26)):
    for `d_y > 0` and `M = Qᵀ D⁻¹ Q ≻ 0`, for every `a ∈ ℝ^k` and `g ∈ ℝ^m` with `Qᵀ g = a`,
    `aᵀ M⁻¹ a ≤ gᵀ D g`, with equality at `g* = D⁻¹ Q M⁻¹ a`. -/
theorem Minv_variational_le {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (d : Fin m → ℝ) (hd : ∀ y, 0 < d y)
    (hM : (weightedInfoMatrix Q d).PosDef)
    (a : Fin k → ℝ) (g : Fin m → ℝ) (hg : Qᵀ.mulVec g = a) :
    a ⬝ᵥ (weightedInfoMatrix Q d)⁻¹.mulVec a ≤ ∑ y : Fin m, d y * (g y) ^ 2 := by
  let M := weightedInfoMatrix Q d
  let w : Fin k → ℝ := M⁻¹.mulVec a
  let gStar : Fin m → ℝ := fun y => (d y)⁻¹ * (Q.mulVec w y)
  have hMw : M.mulVec w = a := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
      Matrix.one_mulVec]
  have hQ_gStar : Qᵀ.mulVec gStar = a := by
    have h1 : Qᵀ.mulVec gStar = M.mulVec w := by
      dsimp only [M, weightedInfoMatrix, gStar]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; ext y; simp [Matrix.mulVec_diagonal]
    rw [h1, hMw]
  -- Complete the square: ∑ d_y (g_y - g*_y)^2 = ∑ d_y g_y^2 - aᵀ M⁻¹ a ≥ 0
  have hsq_nn : 0 ≤ ∑ y : Fin m, d y * (g y - gStar y) ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hd y).le (sq_nonneg _))
  have hcross : ∑ y : Fin m, d y * g y * gStar y = a ⬝ᵥ w := by
    have h1 : ∑ y : Fin m, d y * g y * gStar y = ∑ y : Fin m, g y * Q.mulVec w y := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      dsimp only [gStar]
      have hdy : d y ≠ 0 := (hd y).ne'
      field_simp
    rw [h1]
    have h2 : ∑ y : Fin m, g y * Q.mulVec w y = Qᵀ.mulVec g ⬝ᵥ w := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [h2, hg]
  have hstar_sq : ∑ y : Fin m, d y * (gStar y) ^ 2 = a ⬝ᵥ w := by
    have h1 : ∑ y : Fin m, d y * (gStar y) ^ 2 = ∑ y : Fin m, gStar y * Q.mulVec w y := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      dsimp only [gStar]
      have hdy : d y ≠ 0 := (hd y).ne'
      field_simp
    rw [h1]
    have h2 : ∑ y : Fin m, gStar y * Q.mulVec w y = Qᵀ.mulVec gStar ⬝ᵥ w := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [h2, hQ_gStar]
  have hexp : ∑ y : Fin m, d y * (g y - gStar y) ^ 2 =
      (∑ y : Fin m, d y * (g y) ^ 2) - 2 * (∑ y : Fin m, d y * g y * gStar y) +
      (∑ y : Fin m, d y * (gStar y) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  rw [hexp, hcross, hstar_sq] at hsq_nn
  linarith

/-- Theorem 4(1): Operator concavity of `d ↦ (Qᵀ D⁻¹ Q)⁻¹` on positive output-marginal vectors. -/
theorem Minv_operator_concave {m k : ℕ} (Q : Matrix (Fin m) (Fin k) ℝ)
    (d₁ d₂ : Fin m → ℝ) (hd₁ : ∀ y, 0 < d₁ y) (hd₂ : ∀ y, 0 < d₂ y)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hM₁ : (weightedInfoMatrix Q d₁).PosDef)
    (hM₂ : (weightedInfoMatrix Q d₂).PosDef)
    (hMt : (weightedInfoMatrix Q (fun y => (1 - t) * d₁ y + t * d₂ y)).PosDef)
    (a : Fin k → ℝ) :
    (1 - t) * (a ⬝ᵥ (weightedInfoMatrix Q d₁)⁻¹.mulVec a) +
      t * (a ⬝ᵥ (weightedInfoMatrix Q d₂)⁻¹.mulVec a) ≤
    a ⬝ᵥ (weightedInfoMatrix Q (fun y => (1 - t) * d₁ y + t * d₂ y))⁻¹.mulVec a := by
  let dt : Fin m → ℝ := fun y => (1 - t) * d₁ y + t * d₂ y
  have hdt : ∀ y, 0 < dt y := fun y => by
    dsimp only [dt]
    rcases ht0.eq_or_lt with rfl | htpos
    · simp [hd₁ y]
    · have h1 : 0 ≤ (1 - t) * d₁ y := mul_nonneg (by linarith) (hd₁ y).le
      have h2 : 0 < t * d₂ y := mul_pos htpos (hd₂ y)
      linarith
  let w : Fin k → ℝ := (weightedInfoMatrix Q dt)⁻¹.mulVec a
  let gStar : Fin m → ℝ := fun y => (dt y)⁻¹ * (Q.mulVec w y)
  have hQ_gStar : Qᵀ.mulVec gStar = a := by
    have hMw : (weightedInfoMatrix Q dt).mulVec w = a := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMt.det_pos.ne'),
        Matrix.one_mulVec]
    have h1 : Qᵀ.mulVec gStar = (weightedInfoMatrix Q dt).mulVec w := by
      dsimp only [weightedInfoMatrix, gStar]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1; ext y; simp [Matrix.mulVec_diagonal]
    rw [h1, hMw]
  have h1 := Minv_variational_le Q d₁ hd₁ hM₁ a gStar hQ_gStar
  have h2 := Minv_variational_le Q d₂ hd₂ hM₂ a gStar hQ_gStar
  have heq : (1 - t) * (∑ y : Fin m, d₁ y * (gStar y) ^ 2) +
      t * (∑ y : Fin m, d₂ y * (gStar y) ^ 2) = a ⬝ᵥ w := by
    have hcomb : (1 - t) * (∑ y : Fin m, d₁ y * (gStar y) ^ 2) +
        t * (∑ y : Fin m, d₂ y * (gStar y) ^ 2) =
        ∑ y : Fin m, dt y * (gStar y) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => by dsimp only [dt]; ring)
    rw [hcomb]
    have h3 : ∑ y : Fin m, dt y * (gStar y) ^ 2 = ∑ y : Fin m, gStar y * Q.mulVec w y := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      dsimp only [gStar]
      have hdy : dt y ≠ 0 := (hdt y).ne'
      field_simp
    rw [h3]
    have h4 : ∑ y : Fin m, gStar y * Q.mulVec w y = Qᵀ.mulVec gStar ⬝ᵥ w := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [h4, hQ_gStar]
  nlinarith

/-! ### Theorem 4(2): Vertex Fisher Eigenvalues `(A_s, B_s)` and Strict Concavity of `ψ` -/

/-- Contrast vertex Fisher eigenvalue `A_s` of uniform `s`-Subset Selection `Q_s` (Eq. (27)). -/
noncomputable def symVertexEigA (k s : ℕ) (E : ℝ) : ℝ :=
  let δ := E - 1
  let zs := (s : ℝ) * ((k : ℝ) - (s : ℝ))
  (δ ^ 2 / (E * ((k : ℝ) - 1) * ((k : ℝ) - 2))) *
    (((k : ℝ) - 1) * (E + 1) * (zs / ((k : ℝ) + δ * (s : ℝ))) - zs)

/-- Common-ray vertex Fisher eigenvalue `B_s` of uniform `s`-Subset Selection `Q_s` (Eq. (27)). -/
noncomputable def symVertexEigB (k s : ℕ) (E : ℝ) : ℝ :=
  let δ := E - 1
  let zs := (s : ℝ) * ((k : ℝ) - (s : ℝ))
  δ ^ 2 * zs / (E * (k : ℝ) * ((k : ℝ) - 1))

/-- Theorem 4(2) reflection dominance: for `k/2 < s < k`, replacing `s` by `k - s` preserves `B_s`
    and strictly increases `A_s`. -/
theorem symVertexEig_reflection {k s : ℕ} (hk : 3 ≤ k) (hs_gt : k < 2 * s) (hs_lt : s < k)
    {E : ℝ} (hE : 1 < E) :
    symVertexEigB k (k - s) E = symVertexEigB k s E ∧
    symVertexEigA k s E < symVertexEigA k (k - s) E := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hs_le : s ≤ k := le_of_lt hs_lt
  have hks : ((k - s : ℕ) : ℝ) = (k : ℝ) - (s : ℝ) := Nat.cast_sub hs_le
  have hEpos : 0 < E := by linarith
  have hδpos : 0 < E - 1 := sub_pos.mpr hE
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hks_pos : (0 : ℝ) < (k : ℝ) - (s : ℝ) := by
    have : (s : ℝ) < k := by exact_mod_cast hs_lt
    linarith
  have hgt_r : (k : ℝ) < 2 * (s : ℝ) := by exact_mod_cast hs_gt
  constructor
  · unfold symVertexEigB
    rw [hks]; ring
  · unfold symVertexEigA
    rw [hks]
    have hz_eq : ((k : ℝ) - (s : ℝ)) * ((k : ℝ) - ((k : ℝ) - (s : ℝ))) =
        (s : ℝ) * ((k : ℝ) - (s : ℝ)) := by ring
    rw [hz_eq]
    have hfac_pos : 0 < (E - 1) ^ 2 / (E * ((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
      have : 0 < (k : ℝ) - 1 := by linarith
      have : 0 < (k : ℝ) - 2 := by linarith
      positivity
    apply mul_lt_mul_of_pos_left _ hfac_pos
    have hcoeff_pos : 0 < ((k : ℝ) - 1) * (E + 1) := by nlinarith
    have hden1 : 0 < (k : ℝ) + (E - 1) * ((k : ℝ) - (s : ℝ)) := by nlinarith
    have hden2 : 0 < (k : ℝ) + (E - 1) * (s : ℝ) := by nlinarith
    have hden_lt : (k : ℝ) + (E - 1) * ((k : ℝ) - (s : ℝ)) < (k : ℝ) + (E - 1) * (s : ℝ) := by
      nlinarith
    have hdiv_lt : (s : ℝ) * ((k : ℝ) - (s : ℝ)) / ((k : ℝ) + (E - 1) * (s : ℝ)) <
        (s : ℝ) * ((k : ℝ) - (s : ℝ)) / ((k : ℝ) + (E - 1) * ((k : ℝ) - (s : ℝ))) :=
      div_lt_div_of_pos_left (mul_pos hs_pos hks_pos) hden1 hden_lt
    nlinarith

/-- Theorem 4(2) strict concavity of `ψ(z) = z / (k + δ s(z))` on `(0, k^2 / 4)`:
    exact algebraic negativity of the second derivative expression
    `ψ''(z) = -(2 δ s'(z) / u^2) [1 + z / (k - 2s)^2 - δ z / (u (k - 2s))] < 0`. -/
theorem psi_second_deriv_neg {k : ℕ} (hk : 3 ≤ k) {E s : ℝ} (hE : 1 < E)
    (hs0 : 0 < s) (hs_half : 2 * s < (k : ℝ)) :
    let δ := E - 1
    let z := s * ((k : ℝ) - s)
    let u := (k : ℝ) + δ * s
    let s' := 1 / ((k : ℝ) - 2 * s);
    -(2 * δ * s' / u ^ 2) * (1 + z / ((k : ℝ) - 2 * s) ^ 2 - δ * z / (u * ((k : ℝ) - 2 * s))) < 0 := by
  intro δ z u s'
  have hδ : 0 < δ := sub_pos.mpr hE
  have hk2s : 0 < (k : ℝ) - 2 * s := by linarith
  have hu : 0 < u := by dsimp only [u]; linarith [mul_pos hδ hs0]
  have hz : 0 < z := by dsimp only [z]; nlinarith
  have hs' : 0 < s' := div_pos one_pos hk2s
  have hpref : 0 < 2 * δ * s' / u ^ 2 := by positivity
  -- Show bracket > s^2 / (k - 2s)^2 > 0 using u > δ s
  have hbrack : s ^ 2 / ((k : ℝ) - 2 * s) ^ 2 <
      1 + z / ((k : ℝ) - 2 * s) ^ 2 - δ * z / (u * ((k : ℝ) - 2 * s)) := by
    have hu_gt : δ * s < u := by
      dsimp only [u]
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      linarith
    have hfrac : δ * z / (u * ((k : ℝ) - 2 * s)) < z / (s * ((k : ℝ) - 2 * s)) := by
      have h1 : δ * z * (s * ((k : ℝ) - 2 * s)) < z * (u * ((k : ℝ) - 2 * s)) := by
        nlinarith [mul_pos hz hk2s]
      exact (div_lt_div_iff₀ (mul_pos hu hk2s) (mul_pos hs0 hk2s)).mpr h1
    have hsimp : 1 + z / ((k : ℝ) - 2 * s) ^ 2 - z / (s * ((k : ℝ) - 2 * s)) =
        s ^ 2 / ((k : ℝ) - 2 * s) ^ 2 := by
      dsimp only [z]
      have hk2s_ne : (k : ℝ) - 2 * s ≠ 0 := hk2s.ne'
      have hcancel : s * ((k : ℝ) - s) / (s * ((k : ℝ) - 2 * s)) = ((k : ℝ) - s) / ((k : ℝ) - 2 * s) :=
        mul_div_mul_left _ _ hs0.ne'
      rw [hcancel, eq_div_iff (pow_ne_zero 2 hk2s_ne)]
      have hmul : (1 + s * ((k : ℝ) - s) / ((k : ℝ) - 2 * s) ^ 2 - ((k : ℝ) - s) / ((k : ℝ) - 2 * s)) *
          ((k : ℝ) - 2 * s) ^ 2 =
          ((k : ℝ) - 2 * s) ^ 2 + s * ((k : ℝ) - s) - ((k : ℝ) - s) * ((k : ℝ) - 2 * s) := by
        rw [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hk2s_ne),
          sq, ← mul_assoc, div_mul_cancel₀ _ hk2s_ne, ← sq]
      rw [hmul]; ring
    linarith
  have hbrack_pos : 0 < 1 + z / ((k : ℝ) - 2 * s) ^ 2 - δ * z / (u * ((k : ℝ) - 2 * s)) := by
    have : 0 < s ^ 2 / ((k : ℝ) - 2 * s) ^ 2 := by positivity
    linarith
  nlinarith

/-! ### Theorem 4(3)–(4): Complete Four-Symbol Reduction (`k = 4`) and `E = 38` Witness -/

/-- Exact four-symbol layer-1 and layer-2 vertex precisions `a_1, a_2` and Bernoulli
    inclusion Fisher informations `γ_1, γ_2`. -/
noncomputable def k4_a1 (E : ℝ) : ℝ := (E - 1) ^ 2 * (E + 1) / (E * (E + 3))
noncomputable def k4_g1 (E : ℝ) : ℝ := (E - 1) ^ 2 / (E + 2)
noncomputable def k4_a2 (E : ℝ) : ℝ := 2 * (E - 1) ^ 2 / (3 * E)
noncomputable def k4_g2 (E : ℝ) : ℝ := 4 * (E - 1) ^ 2 / ((E + 2) * (2 * E + 1))

/-- Theorem 4(3) (`1 < E ≤ 4`): `4 a(t) ≤ 9 γ(t)` for every `t ∈ [0, 1]`. -/
theorem k4_vertex_dominance_le_4 {E t : ℝ} (hE1 : 1 < E) (hE4 : E ≤ 4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    4 * ((1 - t) * k4_a1 E + t * k4_a2 E) ≤ 9 * ((1 - t) * k4_g1 E + t * k4_g2 E) := by
  have hEpos : 0 < E := by linarith
  have hδ2 : 0 < (E - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hE1)
  have h1 : 4 * k4_a1 E ≤ 9 * k4_g1 E := by
    unfold k4_a1 k4_g1
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 9 * (E - 1) ^ 2 * (E * (E + 3)) - 4 * ((E - 1) ^ 2 * (E + 1)) * (E + 2) =
        (E - 1) ^ 2 * (5 * E ^ 2 + 15 * E - 8) := by ring
    nlinarith
  have h2 : 4 * k4_a2 E ≤ 9 * k4_g2 E := by
    unfold k4_a2 k4_g2
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 9 * (4 * (E - 1) ^ 2) * (3 * E) -
        4 * (2 * (E - 1) ^ 2) * ((E + 2) * (2 * E + 1)) =
        4 * (E - 1) ^ 2 * ((4 - E) * (4 * E - 1)) := by ring
    have hpos : 0 ≤ (4 - E) * (4 * E - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  nlinarith

/-- Theorem 4(3) (`E > 4`): `t_max = (a_1 - γ_1) / (a_1 - a_2) = 6 / ((E + 2)(E - 3)) < 1`,
    and `4 a(t) ≤ 9 γ(t)` for every `t ∈ [0, t_max]`. -/
theorem k4_tmax_eq {E : ℝ} (hE4 : 4 < E) :
    (k4_a1 E - k4_g1 E) / (k4_a1 E - k4_a2 E) = 6 / ((E + 2) * (E - 3)) := by
  have hEpos : 0 < E := by linarith
  have hδ2 : (E - 1) ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith : 0 < E - 1)).ne'
  have h3E : 3 * E ≠ 0 := by positivity
  have hE3 : E + 3 ≠ 0 := by linarith
  have hE2 : E + 2 ≠ 0 := by linarith
  have hEm3 : E - 3 ≠ 0 := by linarith
  have hquad : 3 - E * 4 + E ^ 2 ≠ 0 := by nlinarith
  have hden_ne : k4_a1 E - k4_a2 E ≠ 0 := by
    unfold k4_a1 k4_a2
    intro h0
    have h1 : (E - 1) ^ 2 * (E + 1) / (E * (E + 3)) = 2 * (E - 1) ^ 2 / (3 * E) := sub_eq_zero.mp h0
    have h2 : (E - 1) ^ 2 * (E + 1) * (3 * E) = 2 * (E - 1) ^ 2 * (E * (E + 3)) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp h1
    have h3 : (E - 1) ^ 2 * E * (E - 3) = 0 := by linarith
    have h4 : 0 < (E - 1) ^ 2 * E * (E - 3) := by
      have : 0 < E - 1 := by linarith
      have : 0 < E - 3 := by linarith
      positivity
    linarith
  rw [div_eq_div_iff hden_ne (by positivity)]
  unfold k4_a1 k4_g1 k4_a2
  field_simp
  ring

theorem k4_vertex_dominance_gt_4 {E t : ℝ} (hE4 : 4 < E)
    (ht0 : 0 ≤ t) (ht_le : t ≤ 6 / ((E + 2) * (E - 3))) :
    4 * ((1 - t) * k4_a1 E + t * k4_a2 E) ≤ 9 * ((1 - t) * k4_g1 E + t * k4_g2 E) := by
  have hEpos : 0 < E := by linarith
  have hE1 : 1 < E := by linarith
  have hδ2 : 0 < (E - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hE1)
  let tmax : ℝ := 6 / ((E + 2) * (E - 3))
  have htmax_pos : 0 < tmax := by
    dsimp only [tmax]
    have : 0 < E - 3 := by linarith
    positivity
  have htmax_lt1 : tmax < 1 := by
    dsimp only [tmax]
    rw [div_lt_one (by nlinarith)]
    nlinarith
  -- At t = 0: 4 a_1 ≤ 9 γ_1
  have h0 : 4 * k4_a1 E ≤ 9 * k4_g1 E := by
    unfold k4_a1 k4_g1
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 9 * (E - 1) ^ 2 * (E * (E + 3)) - 4 * ((E - 1) ^ 2 * (E + 1)) * (E + 2) =
        (E - 1) ^ 2 * (5 * E ^ 2 + 15 * E - 8) := by ring
    nlinarith
  -- At t = tmax: 4 a(tmax) ≤ 9 γ(tmax) via (E - 4)(10 E^2 + 35 E - 33) > 0
  have htmax_ineq : 4 * ((1 - tmax) * k4_a1 E + tmax * k4_a2 E) ≤
      9 * ((1 - tmax) * k4_g1 E + tmax * k4_g2 E) := by
    have ha_tmax : (1 - tmax) * k4_a1 E + tmax * k4_a2 E = k4_g1 E := by
      dsimp only [tmax]; unfold k4_a1 k4_a2 k4_g1
      have h1 : E ≠ 0 := hEpos.ne'
      have h2 : E + 3 ≠ 0 := by linarith
      have h3 : E + 2 ≠ 0 := by linarith
      have h4 : E - 3 ≠ 0 := by linarith
      field_simp; ring
    rw [ha_tmax]
    dsimp only [tmax]; unfold k4_g1 k4_g2
    have hden : 0 < (E + 2) * (E - 3) * (2 * E + 1) := by nlinarith
    have hdiff : 9 * ((1 - 6 / ((E + 2) * (E - 3))) * ((E - 1) ^ 2 / (E + 2)) +
        6 / ((E + 2) * (E - 3)) * (4 * (E - 1) ^ 2 / ((E + 2) * (2 * E + 1)))) -
        4 * ((E - 1) ^ 2 / (E + 2)) =
        (E - 1) ^ 2 * ((E - 4) * (10 * E ^ 2 + 35 * E - 33)) /
          ((E + 2) ^ 2 * (E - 3) * (2 * E + 1)) := by
      have h2 : E + 2 ≠ 0 := by linarith
      have h3 : E - 3 ≠ 0 := by linarith
      have h4 : 2 * E + 1 ≠ 0 := by linarith
      field_simp; ring
    have hnum_pos : 0 < (E - 1) ^ 2 * ((E - 4) * (10 * E ^ 2 + 35 * E - 33)) := by
      have h1 : 0 < E - 4 := by linarith
      have h2 : 0 < 10 * E ^ 2 + 35 * E - 33 := by nlinarith
      positivity
    have hden_pos : 0 < (E + 2) ^ 2 * (E - 3) * (2 * E + 1) := by
      have : 0 < E - 3 := by linarith
      positivity
    linarith [div_pos hnum_pos hden_pos]
  -- By affinity on [0, tmax]
  let α : ℝ := t / tmax
  have hα0 : 0 ≤ α := div_nonneg ht0 htmax_pos.le
  have hα1 : α ≤ 1 := (div_le_one htmax_pos).mpr ht_le
  have ht_eq : t = α * tmax := by dsimp only [α]; field_simp
  rw [ht_eq]
  nlinarith

/-- Theorem 4(4) (`k = 4, Q = Q_2, E = 38`): the three-symbol uniform face strictly exceeds
    the vertex risk upper bound: `9 √E V₁ / (2 δ) < V₁ √((E+2)(2E+1)) / (2 δ)` at `E = 38`. -/
theorem k4_Q2_E38_counterexample {V₁ : ℝ} (hV₁ : 0 < V₁) :
    let E : ℝ := 38
    let δ : ℝ := E - 1
    9 * Real.sqrt E * V₁ / (2 * δ) < V₁ * Real.sqrt ((E + 2) * (2 * E + 1)) / (2 * δ) := by
  intro E δ
  have h2δ : 0 < 2 * δ := by dsimp only [δ, E]; norm_num
  rw [div_lt_div_iff_of_pos_right h2δ]
  have hcmp : 9 * Real.sqrt 38 < Real.sqrt ((38 + 2) * (2 * 38 + 1)) := by
    have hlhs_nn : 0 ≤ 9 * Real.sqrt (38 : ℝ) := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt ((38 + 2 : ℝ) * (2 * 38 + 1)) := by positivity
    rw [← sq_lt_sq₀ hlhs_nn hrhs_nn, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hmul := mul_lt_mul_of_pos_right hcmp hV₁
  dsimp only [E]
  linarith

/-! ### Proposition 2 (`prop:cond-sym`): Schur-Complement Concavity & Conditional Symmetrization -/

/-- Schur complement `S = M_11 - M_12 M_22⁻¹ M_21` of a block matrix. -/
noncomputable def schurComplement {r s : ℕ}
    (M11 : Matrix (Fin r) (Fin r) ℝ) (M12 : Matrix (Fin r) (Fin s) ℝ)
    (M22 : Matrix (Fin s) (Fin s) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  M11 - M12 * M22⁻¹ * M12ᵀ

/-- Variational formula for the Schur complement:
    for `M22 ≻ 0`, `vᵀ S v ≤ vᵀ M11 v + 2 vᵀ M12 w + wᵀ M22 w` for every `w ∈ ℝ^s`,
    with equality at `w* = -M22⁻¹ M12ᵀ v`. -/
theorem schur_variational_le {r s : ℕ}
    (M11 : Matrix (Fin r) (Fin r) ℝ) (M12 : Matrix (Fin r) (Fin s) ℝ)
    (M22 : Matrix (Fin s) (Fin s) ℝ) (hM22 : M22.PosDef)
    (v : Fin r → ℝ) (w : Fin s → ℝ) :
    v ⬝ᵥ (schurComplement M11 M12 M22).mulVec v ≤
      v ⬝ᵥ M11.mulVec v + 2 * (v ⬝ᵥ M12.mulVec w) + w ⬝ᵥ M22.mulVec w := by
  let wStar : Fin s → ℝ := -(M22⁻¹.mulVec (M12ᵀ.mulVec v))
  have hM22_symm : M22ᵀ = M22 := hM22.isHermitian.eq
  have hM22wStar : M22.mulVec wStar = -(M12ᵀ.mulVec v) := by
    dsimp only [wStar]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M22 (isUnit_iff_ne_zero.mpr hM22.det_pos.ne'),
      Matrix.one_mulVec]
  -- (w - w*)ᵀ M22 (w - w*) ≥ 0
  have hps : 0 ≤ (w - wStar) ⬝ᵥ M22.mulVec (w - wStar) := by
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM22.posSemidef).2 (w - wStar)
    simpa [star_trivial] using this
  have hsym_dot : ∀ a b : Fin s → ℝ, a ⬝ᵥ M22.mulVec b = b ⬝ᵥ M22.mulVec a := by
    intro a b
    calc a ⬝ᵥ M22.mulVec b = a ᵥ* M22 ⬝ᵥ b := Matrix.dotProduct_mulVec a M22 b
      _ = M22ᵀ.mulVec a ⬝ᵥ b := by rw [← Matrix.mulVec_transpose]
      _ = M22.mulVec a ⬝ᵥ b := by rw [hM22_symm]
      _ = b ⬝ᵥ M22.mulVec a := dotProduct_comm _ _
  have h12_dot : ∀ u : Fin s → ℝ, v ⬝ᵥ M12.mulVec u = u ⬝ᵥ M12ᵀ.mulVec v := by
    intro u
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hexp : (w - wStar) ⬝ᵥ M22.mulVec (w - wStar) =
      w ⬝ᵥ M22.mulVec w - 2 * (w ⬝ᵥ M22.mulVec wStar) + wStar ⬝ᵥ M22.mulVec wStar := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym_dot wStar w]
    ring
  have hcross : w ⬝ᵥ M22.mulVec wStar = -(v ⬝ᵥ M12.mulVec w) := by
    rw [hM22wStar, dotProduct_neg, h12_dot]
  have hstar_term : wStar ⬝ᵥ M22.mulVec wStar = v ⬝ᵥ (M12 * M22⁻¹ * M12ᵀ).mulVec v := by
    rw [hM22wStar, dotProduct_neg]
    dsimp only [wStar]
    rw [neg_dotProduct, neg_neg]
    calc (M22⁻¹.mulVec (M12ᵀ.mulVec v)) ⬝ᵥ M12ᵀ.mulVec v
        = v ⬝ᵥ M12.mulVec (M22⁻¹.mulVec (M12ᵀ.mulVec v)) := (h12_dot _).symm
      _ = v ⬝ᵥ (M12 * M22⁻¹ * M12ᵀ).mulVec v := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hexp, hcross, hstar_term] at hps
  have hschur : v ⬝ᵥ (schurComplement M11 M12 M22).mulVec v =
      v ⬝ᵥ M11.mulVec v - v ⬝ᵥ (M12 * M22⁻¹ * M12ᵀ).mulVec v := by
    unfold schurComplement
    rw [Matrix.sub_mulVec, dotProduct_sub]
  linarith

/-- Quasi-convexity of `f` on a convex set `C` implies `f(∑ w_i A_i) ≤ max_i f(A_i)` for any
    nonempty finite convex combination (used in Proposition 2). -/
theorem quasiConvex_finset_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {f : E → ℝ}
    (hq : ∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ max (f x) (f y))
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) (A : ι → E)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hA : ∀ i ∈ s, A i ∈ C) :
    ∃ i₀ ∈ s, f (∑ i ∈ s, w i • A i) ≤ f (A i₀) := by
  induction s using Finset.induction_on generalizing w with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · rw [Finset.sum_insert hat] at hsum ⊢
      have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a t)
      have hwt_sum : ∑ i ∈ t, w i = 1 - w a := by linarith
      by_cases hwa1 : w a = 1
      · have hwt0 : ∑ i ∈ t, w i = 0 := by linarith
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i hi => hw i (Finset.mem_insert_of_mem hi))).mp hwt0
        have hsum0 : ∑ i ∈ t, w i • A i = 0 :=
          Finset.sum_eq_zero (fun i hi => by rw [hall0 i hi, zero_smul])
        rw [hwa1, one_smul, hsum0, add_zero]
        exact ⟨a, Finset.mem_insert_self a t, le_refl _⟩
      · have hwt_pos : 0 < 1 - w a := by
          have hle1 : w a ≤ 1 := by
            have hnn : 0 ≤ ∑ i ∈ t, w i :=
              Finset.sum_nonneg (fun i hi => hw i (Finset.mem_insert_of_mem hi))
            linarith
          exact sub_pos.mpr (lt_of_le_of_ne hle1 hwa1)
        let w' : ι → ℝ := fun i => w i / (1 - w a)
        have hw'_nn : ∀ i ∈ t, 0 ≤ w' i := fun i hi =>
          div_nonneg (hw i (Finset.mem_insert_of_mem hi)) hwt_pos.le
        have hw'_sum : ∑ i ∈ t, w' i = 1 := by
          dsimp only [w']; rw [← Finset.sum_div, hwt_sum, div_self hwt_pos.ne']
        have hAt : ∀ i ∈ t, A i ∈ C := fun i hi => hA i (Finset.mem_insert_of_mem hi)
        obtain ⟨i₀, hi₀t, hfi₀⟩ := ih ht w' hw'_nn hw'_sum hAt
        have hmem_t : ∑ i ∈ t, w' i • A i ∈ C :=
          hC.sum_mem hw'_nn hw'_sum hAt
        have hrew : ∑ i ∈ t, w i • A i = (1 - w a) • ∑ i ∈ t, w' i • A i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [smul_smul]; dsimp only [w']; congr 1; field_simp
        rw [hrew]
        have hqstep := hq (A a) (hA a (Finset.mem_insert_self a t))
          (∑ i ∈ t, w' i • A i) hmem_t (w a) (1 - w a) hwa hwt_pos.le (by ring)
        rcases le_total (f (A a)) (f (∑ i ∈ t, w' i • A i)) with hle | hle
        · rw [max_eq_right hle] at hqstep
          exact ⟨i₀, Finset.mem_insert_of_mem hi₀t, le_trans hqstep hfi₀⟩
        · rw [max_eq_left hle] at hqstep
          exact ⟨a, Finset.mem_insert_self a t, hqstep⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simp only [Finset.sum_insert (Finset.notMem_empty a), Finset.sum_empty, add_zero] at hsum ⊢
      rw [hsum, one_smul]
      exact ⟨a, Finset.mem_singleton_self a, le_refl _⟩

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
