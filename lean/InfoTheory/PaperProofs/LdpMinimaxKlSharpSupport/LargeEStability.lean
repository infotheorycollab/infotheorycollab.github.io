import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LargeEOptimality
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Theorem 3 (Quantitative Stability for `E ≥ 8000 k^{5/2}`) and Proposition 1 (Global Lower Bound)

Formalizes:
* `secant_lower_bound`: Eq. (18) secant lower bound around `A_0` from `SemiconvexProp`
* `singleton_deviation`: Eq. (19) singleton deviation identity
* `vertex_perturbation_frob_le`: Eq. (20) `‖A_j(μ) - A_0‖_F ≤ 7 k t(μ)`
* `avg_inv_sqrt_ge`: Jensen's inequality for `u ↦ u^{-1/2}`
* `avg_g_ge_jensen_trace`: `(1/k) ∑_j g_d(A_j(μ)) ≥ d V₁ / √(⟨tr A_j(μ)⟩ / d)`
* `global_lower_bound`: Proposition 1(1) global lower bound `(k-1) V₁ / √A_* ≤ C(μ)`
* `global_E0_ratio_and_t`: Proposition 1(2) ratio `≤ √(1+ρ)` and `t(μ*) ≤ ρ / ((1+ρ) η)`
* `large_E_stability`: Theorem 3(1) quantitative stability
  `(1 + t(μ) / (12 d)) g_d(A_0) ≤ (1/k) ∑_j g_d(A_j(μ))` for `k ≥ 3` and `E ≥ 8000 k^{5/2}`
-/

open scoped BigOperators Matrix
open Matrix

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-! ### Frobenius Norm Triangle Inequality & Parallelogram Identity -/

/-- Exact Frobenius parallelogram identity for convex combinations:
    `‖(1-t) A + t B‖_F^2 = (1-t) ‖A‖_F^2 + t ‖B‖_F^2 - t(1-t) ‖B - A‖_F^2`. -/
lemma frobSq_convex_comb {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    frobSq ((1 - t) • A + t • B) =
      (1 - t) * frobSq A + t * frobSq B - t * (1 - t) * frobSq (B - A) := by
  unfold frobSq
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- Frobenius norm triangle inequality: `‖A + B‖_F ≤ ‖A‖_F + ‖B‖_F`. -/
lemma frobNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hcs : (∑ i : Fin d, ∑ j : Fin d, A i j * B i j) ^ 2 ≤ frobSq A * frobSq B := by
    let f : Fin d × Fin d → ℝ := fun p => A p.1 p.2
    let g : Fin d × Fin d → ℝ := fun p => B p.1 p.2
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d)) f g
    simp only [f, g, Fintype.sum_prod_type] at h
    exact h
  have hcross : ∑ i : Fin d, ∑ j : Fin d, A i j * B i j ≤ frobNorm A * frobNorm B := by
    have hrhs_nn : 0 ≤ frobNorm A * frobNorm B :=
      mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
    have hsq : (∑ i : Fin d, ∑ j : Fin d, A i j * B i j) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [mul_pow, frobNorm_sq, frobNorm_sq]; exact hcs
    exact le_of_sq_le_sq hsq hrhs_nn
  have hexp : frobSq (A + B) = frobSq A + 2 * (∑ i : Fin d, ∑ j : Fin d, A i j * B i j) + frobSq B := by
    unfold frobSq
    simp only [Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hrhs_nn : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  rw [← sq_le_sq₀ (frobNorm_nonneg _) hrhs_nn, frobNorm_sq, hexp]
  have hsqA : (frobNorm A) ^ 2 = frobSq A := frobNorm_sq A
  have hsqB : (frobNorm B) ^ 2 = frobSq B := frobNorm_sq B
  nlinarith

lemma frobNorm_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  unfold frobNorm frobSq
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma frobNorm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have h : A - B = A + (-1 : ℝ) • B := by ext i j; simp [sub_eq_add_neg]
  rw [h]
  calc frobNorm (A + (-1 : ℝ) • B) ≤ frobNorm A + frobNorm ((-1 : ℝ) • B) := frobNorm_add_le _ _
    _ = frobNorm A + frobNorm B := by rw [frobNorm_smul]; simp

lemma frobNorm_sum_le {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, frobNorm (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [frobNorm, frobSq]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    linarith [frobNorm_add_le (F a) (∑ i ∈ t, F i)]

lemma frobNorm_allOnes (d : ℕ) : frobNorm (allOnesMatrix d) = (d : ℝ) := by
  unfold frobNorm frobSq allOnesMatrix
  simp only [Matrix.of_apply, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [← sq, Real.sqrt_sq (Nat.cast_nonneg d)]

/-! ### Theorem 3, Step 1: Secant Lower Bound Around `A_0` (Eq. (18)) -/

/-- Secant lower bound around `A_0` (Eq. (18)):
    for `k ≥ 3` (`d = k - 1`), `E ≥ 8000 k^{5/2}`, and symmetric `D` with `q = ‖D‖_F ≤ 1/2`,
    `(g_d(A_0 + D) - g_d(A_0)) / V₁ ≥ -½ tr(D) - q (60 k^{3/2} / E + 800 d q)`. -/
theorem secant_lower_bound (M : GaussianRiskModel) (hsemi : SemiconvexProp M)
    {d : ℕ} (hd : 2 ≤ d) {E : ℝ}
    (hE : 8000 * ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ E)
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : D.IsSymm) (hq_le : frobNorm D ≤ 1 / 2) :
    let k : ℝ := ((d + 1 : ℕ) : ℝ)
    let q : ℝ := frobNorm D;
    -(1 / 2 : ℝ) * D.trace - q * (60 * k ^ ((3 : ℝ) / 2) / E + 800 * (d : ℝ) * q) ≤
      (M.g d (A0 d E + D) - M.g d (A0 d E)) / M.V₁ := by
  intro k q
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk3 : (3 : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith
  have hk_pos : 0 < k := by linarith
  have hsqrt_k_gt1 : 1 < Real.sqrt k := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hk52_eq : k ^ ((5 : ℝ) / 2) = k ^ 2 * Real.sqrt k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_add hk_pos]
    norm_num
  have hk32_eq : k ^ ((3 : ℝ) / 2) = k * Real.sqrt k := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos,
      Real.rpow_one]
  have hE_ge_k2 : 8000 * k ^ 2 ≤ E := by
    have : k ^ 2 ≤ k ^ ((5 : ℝ) / 2) := by rw [hk52_eq]; nlinarith
    linarith
  have hEpos : 0 < E := by nlinarith
  have hV₁ : 0 < M.V₁ := M.V₁_pos
  by_cases hq0 : q = 0
  · -- If ‖D‖_F = 0, then D = 0
    have hD0 : D = 0 := by
      have hsq0 : frobSq D = 0 := by
        have := frobNorm_sq D; dsimp only [q] at hq0; rw [hq0] at this; linarith
      ext i j
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
        Finset.sum_nonneg (fun c _ => sq_nonneg (D r c)))).mp hsq0 i (Finset.mem_univ i)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
        sq_nonneg (D i c))).mp hi0 j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj0
    rw [hD0, add_zero, sub_self, zero_div, Matrix.trace_zero, hq0]
    simp
  · have hq_pos : 0 < q := lt_of_le_of_ne (frobNorm_nonneg D) (Ne.symm hq0)
    let U : Matrix (Fin d) (Fin d) ℝ := q⁻¹ • D
    have hU_symm : U.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, hD.eq]
    have hU_norm : frobNorm U = 1 := by
      dsimp only [U]
      rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hq_pos)]
      exact inv_mul_cancel₀ hq_pos.ne'
    have hU_sq : frobSq U = 1 := by rw [← frobNorm_sq, hU_norm, one_pow]
    let r : ℝ := Real.sqrt k / (30 * E)
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    -- Bound ‖(1/E) J_d‖_F = d/E and ‖(1/E) J_d - r U‖_F ≤ d/E + r < 1/2
    have hJE_norm : frobNorm ((1 / E) • allOnesMatrix d) = (d : ℝ) / E := by
      rw [frobNorm_smul, abs_of_pos (by positivity), frobNorm_allOnes]; ring
    have hK0_le : frobNorm ((1 / E) • allOnesMatrix d) ≤ 1 / 2 := by
      have hdk : (d : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith
      rw [hJE_norm, div_le_iff₀ hEpos]; nlinarith
    have hKr_le_sum : frobNorm ((1 / E) • allOnesMatrix d - r • U) ≤ (d : ℝ) / E + r := by
      calc frobNorm ((1 / E) • allOnesMatrix d - r • U)
          ≤ frobNorm ((1 / E) • allOnesMatrix d) + frobNorm (r • U) := frobNorm_sub_le _ _
        _ = (d : ℝ) / E + r := by rw [hJE_norm, frobNorm_smul, abs_of_pos hr_pos, hU_norm, mul_one]
    have hKr_le_half : frobNorm ((1 / E) • allOnesMatrix d - r • U) ≤ 1 / 2 := by
      have h1 : (d : ℝ) / E + r ≤ 31 * k / (30 * E) := by
        dsimp only [r]
        have hsqrt_le : Real.sqrt k ≤ k := by
          rw [Real.sqrt_le_left hk_pos.le]; nlinarith
        have hdk : (d : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith
        have heq : (d : ℝ) / E + Real.sqrt k / (30 * E) = (30 * (d : ℝ) + Real.sqrt k) / (30 * E) := by
          field_simp
        rw [heq, div_le_div_iff_of_pos_right (by positivity)]
        linarith
      have h2 : 31 * k / (30 * E) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    -- Check A = A0 - r U and B = A0 + D are PosDef and ≥ (1/2) I_d
    let A := A0 d E - r • U
    let B := A0 d E + D
    have hA_eq : A = 1 + ((1 / E) • allOnesMatrix d - r • U) := by
      dsimp only [A, A0]; abel
    have hKr_symm : ((1 / E) • allOnesMatrix d - r • U).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        allOnesMatrix, Matrix.of_apply]
      have hUij : U j i = U i j := congrFun (congrFun hU_symm.eq i) j
      rw [hUij]
    have hA_half : (A - (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
      rw [hA_eq]; exact one_add_K_sub_half_posSemidef hKr_symm hKr_le_half
    have hA_pd : A.PosDef := by
      rw [hA_eq]; exact one_add_K_posDef hKr_symm hKr_le_half
    have hJ_psd : ((1 / E) • allOnesMatrix d).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp [allOnesMatrix], fun x => ?_⟩
      have hq' : star x ⬝ᵥ ((1 / E) • allOnesMatrix d).mulVec x =
          (1 / E) * (∑ i : Fin d, x i) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.smul_apply, allOnesMatrix,
          Matrix.of_apply, smul_eq_mul, mul_one]
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, sq]; ring
      rw [hq']; positivity
    have hB_half : (B - (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
      have hsplit : B - (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) =
          (1 + D - (1 / 2 : ℝ) • 1) + (1 / E) • allOnesMatrix d := by
        dsimp only [B, A0]; abel
      rw [hsplit]
      exact (one_add_K_sub_half_posSemidef hD hq_le).add hJ_psd
    have hB_pd : B.PosDef := by
      have hsplit : B = (1 + D) + (1 / E) • allOnesMatrix d := by
        dsimp only [B, A0]; abel
      rw [hsplit]
      exact (one_add_K_posDef hD hq_le).add_posSemidef hJ_psd
    -- Apply semiconvexity with t = r / (r + q) so (1 - t) A + t B = A_0
    let t : ℝ := r / (r + q)
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one (by linarith)]; linarith
    have hcomb : (1 - t) • A + t • B = A0 d E := by
      ext i j
      simp only [A, B, U, t, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hrq : r + q ≠ 0 := by linarith
      field_simp; ring
    have hsc := hsemi d A B t hA_pd hB_pd hA_half hB_half ht0 ht1
    rw [hcomb] at hsc
    -- Simplify the Frobenius quadratic difference via frobSq_convex_comb
    have hpar := frobSq_convex_comb A B t
    rw [hcomb] at hpar
    have hBA_eq : B - A = (r + q) • U := by
      ext i j
      simp only [A, B, U, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp; ring
    have hBA_sq : frobSq (B - A) = (r + q) ^ 2 := by
      rw [hBA_eq, ← frobNorm_sq, frobNorm_smul, abs_of_pos (by linarith : 0 < r + q), hU_norm, mul_one]
    have hpar' : (1 - t) * frobSq A + t * frobSq B - frobSq (A0 d E) = r * q := by
      have hrq : r + q ≠ 0 := by linarith
      have htprod : t * (1 - t) * (r + q) ^ 2 = r * q := by
        dsimp only [t]; field_simp; ring
      rw [hBA_sq] at hpar
      linarith
    have hsec1 : (1 - t) * (M.g d (A0 d E) - M.g d A) - 800 * (d : ℝ) * M.V₁ * (r * q) ≤
        t * (M.g d B - M.g d (A0 d E)) := by
      have hmul : 800 * (d : ℝ) * M.V₁ * ((1 - t) * frobSq A + t * frobSq B - frobSq (A0 d E)) =
          800 * (d : ℝ) * M.V₁ * (r * q) := by rw [hpar']
      linarith
    -- Divide by t * V₁ (note (1-t)/t = q/r and r*q/t = q*(r+q))
    have ht_pos : 0 < t := by dsimp only [t]; positivity
    have hsec2 : (q / r) * ((M.g d (A0 d E) - M.g d A) / M.V₁) - 800 * (d : ℝ) * q * (r + q) ≤
        (M.g d B - M.g d (A0 d E)) / M.V₁ := by
      have hdiv := div_le_div_of_nonneg_right hsec1 (mul_pos ht_pos hV₁).le
      have hlhs_eq : ((1 - t) * (M.g d (A0 d E) - M.g d A) - 800 * (d : ℝ) * M.V₁ * (r * q)) /
            (t * M.V₁) =
          (q / r) * ((M.g d (A0 d E) - M.g d A) / M.V₁) - 800 * (d : ℝ) * q * (r + q) := by
        dsimp only [t]
        have hrq : r + q ≠ 0 := by linarith
        field_simp; ring
      have hrhs_eq : t * (M.g d B - M.g d (A0 d E)) / (t * M.V₁) =
          (M.g d B - M.g d (A0 d E)) / M.V₁ := by field_simp
      linarith
    -- Apply quad_expansion_I_plus_K at A0 (lower bound) and A (upper bound)
    have hJ_symm : ((1 / E) • allOnesMatrix d).IsSymm := by ext i j; simp [allOnesMatrix]
    have hqA0 := (quad_expansion_I_plus_K M hJ_symm hK0_le).1
    have hqA := (quad_expansion_I_plus_K M hKr_symm hKr_le_half).2
    rw [← hA_eq] at hqA
    have hA0_eq : (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / E) • allOnesMatrix d = A0 d E := rfl
    rw [hA0_eq] at hqA0
    have htr_diff : ((1 / E) • allOnesMatrix d - r • U).trace - ((1 / E) • allOnesMatrix d).trace =
        -(r * U.trace) := by
      rw [Matrix.trace_sub, sub_sub_cancel_left, Matrix.trace_smul, smul_eq_mul]
    have hgap_A : -(1 / 2 : ℝ) * (r * U.trace) - ((d : ℝ) / E + r) ^ 2 ≤
        (M.g d (A0 d E) - M.g d A) / M.V₁ := by
      have hfrob_sq_le : frobSq ((1 / E) • allOnesMatrix d - r • U) ≤ ((d : ℝ) / E + r) ^ 2 := by
        rw [← frobNorm_sq]
        exact sq_le_sq' (by linarith [frobNorm_nonneg ((1 / E) • allOnesMatrix d - r • U)]) hKr_le_sum
      have hsub : (M.g d (A0 d E) - M.g d A) / M.V₁ = M.g d (A0 d E) / M.V₁ - M.g d A / M.V₁ := by
        ring
      rw [hsub]
      linarith
    have hqU_tr : q * U.trace = D.trace := by
      dsimp only [U]; rw [Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul]
    have hmul_qr := mul_le_mul_of_nonneg_left hgap_A (div_nonneg hq_pos.le hr_pos.le)
    have hconst_le : ((d : ℝ) / E + r) ^ 2 / r + 800 * (d : ℝ) * r ≤ 60 * k ^ ((3 : ℝ) / 2) / E := by
      have hdk : (d : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith only []
      have hsqrt_le : Real.sqrt k ≤ k := by
        rw [Real.sqrt_le_left hk_pos.le]; nlinarith only [hk3]
      have hsum_le : (d : ℝ) / E + r ≤ (31 / 30 : ℝ) * k / E := by
        dsimp only [r]
        have heq : (d : ℝ) / E + Real.sqrt k / (30 * E) = (30 * (d : ℝ) + Real.sqrt k) / (30 * E) := by
          field_simp
        have heq2 : (31 / 30 : ℝ) * k / E = (31 * k) / (30 * E) := by ring
        rw [heq, heq2, div_le_div_iff_of_pos_right (by positivity)]
        linarith only [hdk, hsqrt_le]
      have hsq_le : ((d : ℝ) / E + r) ^ 2 ≤ ((31 / 30 : ℝ) * k / E) ^ 2 := by
        have hnn : 0 ≤ (d : ℝ) / E + r := add_nonneg (div_nonneg (Nat.cast_nonneg d) hEpos.le) hr_pos.le
        exact sq_le_sq₀ hnn (by positivity) |>.mpr hsum_le
      have hterm1 : ((d : ℝ) / E + r) ^ 2 / r ≤ 30 * (31 / 30 : ℝ) ^ 2 * k ^ ((3 : ℝ) / 2) / E := by
        rw [div_le_iff₀ hr_pos]
        calc ((d : ℝ) / E + r) ^ 2 ≤ ((31 / 30 : ℝ) * k / E) ^ 2 := hsq_le
          _ = 30 * (31 / 30 : ℝ) ^ 2 * k ^ ((3 : ℝ) / 2) / E * r := by
            dsimp only [r]; rw [hk32_eq]
            have hsqk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk_pos.le
            have h1 : 30 * (31 / 30 : ℝ) ^ 2 * (k * Real.sqrt k) / E * (Real.sqrt k / (30 * E)) =
                (31 / 30 : ℝ) ^ 2 * k * (Real.sqrt k * Real.sqrt k) / E ^ 2 := by
              field_simp
            rw [h1, hsqk]; ring
      have hterm2 : 800 * (d : ℝ) * r ≤ (800 / 30 : ℝ) * k ^ ((3 : ℝ) / 2) / E := by
        dsimp only [r]; rw [hk32_eq]
        have h1 : 800 * (d : ℝ) * (Real.sqrt k / (30 * E)) ≤
            800 * k * (Real.sqrt k / (30 * E)) := by
          have hnn : 0 ≤ Real.sqrt k / (30 * E) := by positivity
          nlinarith only [hdk, hnn]
        have h2 : 800 * k * (Real.sqrt k / (30 * E)) = (800 / 30 : ℝ) * (k * Real.sqrt k) / E := by
          ring
        linarith only [h1, h2]
      have hnum : 30 * (31 / 30 : ℝ) ^ 2 + 800 / 30 ≤ 60 := by norm_num
      have hfac_nn : 0 ≤ k ^ ((3 : ℝ) / 2) / E := by rw [hk32_eq]; positivity
      have hcomb2 : (30 * (31 / 30 : ℝ) ^ 2 + 800 / 30) * (k ^ ((3 : ℝ) / 2) / E) ≤
          60 * (k ^ ((3 : ℝ) / 2) / E) := mul_le_mul_of_nonneg_right hnum hfac_nn
      have hrew1 : 30 * (31 / 30 : ℝ) ^ 2 * k ^ ((3 : ℝ) / 2) / E + (800 / 30 : ℝ) * k ^ ((3 : ℝ) / 2) / E =
          (30 * (31 / 30 : ℝ) ^ 2 + 800 / 30) * (k ^ ((3 : ℝ) / 2) / E) := by ring
      have hrew2 : 60 * (k ^ ((3 : ℝ) / 2) / E) = 60 * k ^ ((3 : ℝ) / 2) / E := by ring
      linarith only [hterm1, hterm2, hcomb2, hrew1, hrew2]
    have hfinal1 : (q / r) * (-(1 / 2 : ℝ) * (r * U.trace) - ((d : ℝ) / E + r) ^ 2) =
        -(1 / 2 : ℝ) * D.trace - q * (((d : ℝ) / E + r) ^ 2 / r) := by
      rw [← hqU_tr]; field_simp
    have hfinal2 : q * (((d : ℝ) / E + r) ^ 2 / r) + 800 * (d : ℝ) * q * (r + q) =
        q * (((d : ℝ) / E + r) ^ 2 / r + 800 * (d : ℝ) * r) + 800 * (d : ℝ) * q ^ 2 := by ring
    have hq_mul := mul_le_mul_of_nonneg_left hconst_le hq_pos.le
    have hrew3 : q * (60 * k ^ ((3 : ℝ) / 2) / E + 800 * (d : ℝ) * q) =
        q * (60 * k ^ ((3 : ℝ) / 2) / E) + 800 * (d : ℝ) * q ^ 2 := by ring
    linarith only [hsec2, hmul_qr, hfinal1, hfinal2, hq_mul, hrew3]

/-! ### Jensen's Inequality for `u ↦ u^{-1/2}` & Global Lower Bound (Proposition 1) -/

/-- Jensen's inequality for `u ↦ u^{-1/2}` on `(0, ∞)`:
    for positive weights `x_i > 0` (`i ∈ s`, `s.Nonempty`),
    `((∑ x_i) / |s|)^{-1/2} ≤ (1 / |s|) ∑ x_i^{-1/2}`. -/
lemma avg_inv_sqrt_ge {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) :
    (Real.sqrt ((∑ i ∈ s, x i) / (s.card : ℝ)))⁻¹ ≤
      (∑ i ∈ s, (Real.sqrt (x i))⁻¹) / (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  let xbar : ℝ := (∑ i ∈ s, x i) / (s.card : ℝ)
  have hxbar_pos : 0 < xbar := div_pos (Finset.sum_pos hx hs) hcard_pos
  have hsq_xbar : 0 < Real.sqrt xbar := Real.sqrt_pos.mpr hxbar_pos
  -- Tangent-line inequality: 1/√u ≥ 1/√xbar - (u - xbar)/(2 xbar √xbar)
  have htan : ∀ i ∈ s,
      (Real.sqrt xbar)⁻¹ - (x i - xbar) / (2 * xbar * Real.sqrt xbar) ≤ (Real.sqrt (x i))⁻¹ := by
    intro i hi
    have hxi : 0 < x i := hx i hi
    have hsq_xi : 0 < Real.sqrt (x i) := Real.sqrt_pos.mpr hxi
    have hden : 0 < 2 * xbar * Real.sqrt xbar * Real.sqrt (x i) := by positivity
    rw [← sub_nonneg]
    have hrew : (Real.sqrt (x i))⁻¹ - ((Real.sqrt xbar)⁻¹ - (x i - xbar) / (2 * xbar * Real.sqrt xbar)) =
        (Real.sqrt (x i) - Real.sqrt xbar) ^ 2 * (Real.sqrt (x i) + 2 * Real.sqrt xbar) /
          (2 * xbar * Real.sqrt xbar * Real.sqrt (x i)) := by
      have h1 : (Real.sqrt (x i)) ^ 2 = x i := Real.sq_sqrt hxi.le
      have h2 : (Real.sqrt xbar) ^ 2 = xbar := Real.sq_sqrt hxbar_pos.le
      field_simp
      nlinarith [h1, h2]
    rw [hrew]
    positivity
  have hsum := Finset.sum_le_sum htan
  have hsum_zero : ∑ i ∈ s, (x i - xbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [xbar]; field_simp; ring
  have hlhs_eval : ∑ i ∈ s, ((Real.sqrt xbar)⁻¹ - (x i - xbar) / (2 * xbar * Real.sqrt xbar)) =
      (s.card : ℝ) * (Real.sqrt xbar)⁻¹ := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_zero, zero_div, sub_zero,
      Finset.sum_const, nsmul_eq_mul]
  rw [hlhs_eval] at hsum
  rw [le_div_iff₀ hcard_pos]
  linarith

/-- Jensen lower bound on vertex-average Gaussian risk (used in Theorem 3 Case 2 & Proposition 1):
    `(1/k) ∑_j g_d(A_j(μ)) ≥ d V₁ / √(⟨tr A_j(μ)⟩ / d)`. -/
theorem avg_g_ge_jensen_trace (M : GaussianRiskModel) {d : ℕ} (hd : 1 ≤ d)
    (A : Fin (d + 1) → Matrix (Fin d) (Fin d) ℝ) (hpd : ∀ j, (A j).PosDef) :
    let avgTr : ℝ := (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), (A j).trace
    (d : ℝ) * M.V₁ / Real.sqrt (avgTr / (d : ℝ)) ≤
      (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), M.g d (A j) := by
  intro avgTr
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hk_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  -- Apply avg_inv_sqrt_ge on Fin (d + 1) × Fin d to x(j, i) = A j i i
  let s : Finset (Fin (d + 1) × Fin d) := Finset.univ
  have hs : s.Nonempty := ⟨(⟨0, by omega⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
  have hcard : (s.card : ℝ) = ((d + 1 : ℕ) : ℝ) * (d : ℝ) := by
    simp [s, Fintype.card_prod]
  have hx_pos : ∀ p ∈ s, 0 < A p.1 p.2 p.2 := fun p _ => (hpd p.1).diag_pos
  have hj := avg_inv_sqrt_ge s hs (fun p => A p.1 p.2 p.2) hx_pos
  have hsum_x : ∑ p ∈ s, A p.1 p.2 p.2 = ∑ j : Fin (d + 1), (A j).trace := by
    simp only [s, Fintype.sum_prod_type, Matrix.trace, Matrix.diag]
  have hsum_inv : ∑ p ∈ s, (Real.sqrt (A p.1 p.2 p.2))⁻¹ =
      ∑ j : Fin (d + 1), ∑ i : Fin d, (Real.sqrt (A j i i))⁻¹ := by
    simp only [s, Fintype.sum_prod_type]
  rw [hsum_x, hsum_inv, hcard] at hj
  have havg_eq : (∑ j : Fin (d + 1), (A j).trace) / (((d + 1 : ℕ) : ℝ) * (d : ℝ)) =
      avgTr / (d : ℝ) := by dsimp only [avgTr]; ring
  rw [havg_eq] at hj
  -- Multiply by d * V₁ > 0 and apply M.lower_bound on each j
  have hlb_sum : M.V₁ * ∑ j : Fin (d + 1), ∑ i : Fin d, (Real.sqrt (A j i i))⁻¹ ≤
      ∑ j : Fin (d + 1), M.g d (A j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => M.lower_bound (hpd j))
  have hmul := mul_le_mul_of_nonneg_left hj (mul_pos hd_pos M.V₁_pos).le
  have hlhs_eq : (d : ℝ) * M.V₁ * (Real.sqrt (avgTr / (d : ℝ)))⁻¹ =
      (d : ℝ) * M.V₁ / Real.sqrt (avgTr / (d : ℝ)) := by rw [← div_eq_mul_inv]
  have hrhs_eq : (d : ℝ) * M.V₁ *
        ((∑ j : Fin (d + 1), ∑ i : Fin d, (Real.sqrt (A j i i))⁻¹) /
          (((d + 1 : ℕ) : ℝ) * (d : ℝ))) =
      (1 / ((d + 1 : ℕ) : ℝ)) *
        (M.V₁ * ∑ j : Fin (d + 1), ∑ i : Fin d, (Real.sqrt (A j i i))⁻¹) := by
    field_simp
  rw [hlhs_eq, hrhs_eq] at hmul
  have hstep := mul_le_mul_of_nonneg_left hlb_sum (by positivity : (0 : ℝ) ≤ 1 / ((d + 1 : ℕ) : ℝ))
  linarith

/-! ### Theorem 3, Step 3: Case 2 (`t > 12 k^2 / E^2`) and Proposition 1(2) Ratio Bound -/

/-- Exact Case-2 ratio inequality (Eq. (24) in Theorem 3 & Proposition 1(2)):
    for `k ≥ 3` (`d = k - 1`), `E > E_0`, and `μ ∈ 𝒰` with `t = t(μ)`,
    `(1/k) ∑_j g_d(A_j(μ)) / g_d(A_0) ≥ 1 / √((1 - η t)(1 + ρ))`,
    where `ρ = (d - 1) / (E (E + d))`. -/
theorem large_t_ratio_lower_bound (M : GaussianRiskModel) {d : ℕ} (hd : 2 ≤ d)
    {E : ℝ} (hE0 : (d : ℝ) * ((d : ℝ) - 1) / 2 < E)
    {μ : Finset (Fin (d + 1)) → ℝ} (hμ : InStaircasePolytope (d + 1) E μ)
    (hpd : ∀ j : Fin (d + 1), (vertexPrecision d E μ j).PosDef) :
    let η : ℝ := layerGap (d + 1) E
    let t : ℝ := nonSingletonWeight (d + 1) E μ
    let ρ : ℝ := ((d : ℝ) - 1) / (E * (E + (d : ℝ)))
    (1 / Real.sqrt ((1 - η * t) * (1 + ρ))) * M.g d (A0 d E) ≤
      (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), M.g d (vertexPrecision d E μ j) := by
  intro η t ρ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hE1 : 1 < E := by nlinarith
  have hEpos : 0 < E := by linarith
  have hδpos : 0 < E - 1 := sub_pos.mpr hE1
  have hEd : 0 < E + (d : ℝ) := by linarith
  have hEd1 : 0 < E + (d : ℝ) - 1 := by linarith
  have havg_tr := avg_vertex_trace_eq (by omega : 1 ≤ d) hE1 μ
  -- Bound ∑_{s=1}^d w_s F_s ≤ w_1 F_1 + (1 - w_1) F_2 = F_1 (1 - η t)
  have hF1_eq : (E + (d : ℝ)) * layerScore (d + 1) 1 E = (d : ℝ) := by
    unfold layerScore
    have hk : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hk]
    have hden : (d : ℝ) + 1 + (E - 1) * 1 = E + (d : ℝ) := by ring
    push_cast; rw [hden]; field_simp; ring
  have hF1_pos : 0 < layerScore (d + 1) 1 E := by
    unfold layerScore; push_cast
    have : (0 : ℝ) < (d : ℝ) + 1 - 1 := by linarith
    positivity
  have hws_nn : ∀ s, 0 ≤ layerWeight (d + 1) s E μ := fun s =>
    Finset.sum_nonneg (fun S _ => mul_nonneg (hμ.1 S) (by positivity))
  have hsum_w : ∑ s ∈ Finset.Ico 1 (d + 1), layerWeight (d + 1) s E μ * layerScore (d + 1) s E ≤
      layerScore (d + 1) 1 E * (1 - η * t) := by
    have hsplit : Finset.Ico 1 (d + 1) = insert 1 (Finset.Ico 2 (d + 1)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest : ∑ s ∈ Finset.Ico 2 (d + 1), layerWeight (d + 1) s E μ * layerScore (d + 1) s E ≤
        (∑ s ∈ Finset.Ico 2 (d + 1), layerWeight (d + 1) s E μ) * layerScore (d + 1) 2 E := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun s hs => ?_)
      simp only [Finset.mem_Ico] at hs
      refine mul_le_mul_of_nonneg_left ?_ (hws_nn s)
      have hE0' : (((d + 1 : ℕ) : ℝ) - 1) * (((d + 1 : ℕ) : ℝ) - 2) / 2 ≤ E := by
        push_cast; linarith
      exact layerScore_le_F2 (by omega) hs.1 hs.2 hE0'
    have hsum_rest_le : ∑ s ∈ Finset.Ico 2 (d + 1), layerWeight (d + 1) s E μ ≤ t := by
      have htot := sum_layerWeight_eq_one (by omega : 1 ≤ d + 1) hμ
      have hsub : insert 1 (Finset.Ico 2 (d + 1)) ⊆ Finset.range (d + 2) := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hws_nn s)
      rw [Finset.sum_insert (by simp), htot] at hle
      dsimp only [t, nonSingletonWeight]; linarith
    have hF2_nn : 0 ≤ layerScore (d + 1) 2 E := by
      unfold layerScore; push_cast
      have : (0 : ℝ) ≤ (d : ℝ) + 1 - 2 := by linarith
      positivity
    have hη_eq : layerScore (d + 1) 1 E * (1 - η * t) =
        (1 - t) * layerScore (d + 1) 1 E + t * layerScore (d + 1) 2 E := by
      dsimp only [η, layerGap]; field_simp; ring
    have hw1_eq : layerWeight (d + 1) 1 E μ = 1 - t := by
      dsimp only [t, nonSingletonWeight]; ring
    rw [hη_eq, hw1_eq]
    nlinarith
  -- Hence avgTr / d ≤ (1 + 1/E)(1 - η t)
  let avgTr : ℝ := (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), (vertexPrecision d E μ j).trace
  have havgTr_pos : 0 < avgTr := by
    dsimp only [avgTr]
    apply mul_pos (by positivity)
    refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
    unfold Matrix.trace Matrix.diag
    exact Finset.sum_pos (fun i _ => (hpd j).diag_pos) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have havgTr_le : avgTr / (d : ℝ) ≤ (1 + 1 / E) * (1 - η * t) := by
    have h1 : avgTr ≤ (E + (d : ℝ)) * (1 + 1 / E) * (layerScore (d + 1) 1 E * (1 - η * t)) := by
      rw [show avgTr = (E + (d : ℝ)) * (1 + 1 / E) *
          ∑ s ∈ Finset.Ico 1 (d + 1), layerWeight (d + 1) s E μ * layerScore (d + 1) s E from havg_tr]
      exact mul_le_mul_of_nonneg_left hsum_w (by positivity)
    have h2 : (E + (d : ℝ)) * (1 + 1 / E) * (layerScore (d + 1) 1 E * (1 - η * t)) =
        (d : ℝ) * ((1 + 1 / E) * (1 - η * t)) := by
      have := hF1_eq; nlinarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < d)]; linarith
  have h1ηt_pos : 0 < 1 - η * t := by
    have hpos : 0 < avgTr / (d : ℝ) := div_pos havgTr_pos (by positivity)
    have h1E : 0 < 1 + 1 / E := by positivity
    nlinarith
  have hj := avg_g_ge_jensen_trace M (by omega : 1 ≤ d) (vertexPrecision d E μ) hpd
  -- Upper bound g_d(A_0) ≤ d V₁ √((E + d - 1)/(E + d))
  have hub := M.upper_bound (A0_posDef d hEpos)
  simp only [A0_inv_diag d hEpos, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hub
  have h1ρ : (1 + 1 / E) * ((E + (d : ℝ) - 1) / (E + (d : ℝ))) = 1 + ρ := by
    dsimp only [ρ]; field_simp; ring
  have h1ρ_pos : 0 < 1 + ρ := by rw [← h1ρ]; positivity
  -- Compare 1/√((1 - η t)(1 + ρ)) * g_d(A_0) ≤ d V₁ / √((1 + 1/E)(1 - η t)) ≤ d V₁ / √(avgTr / d)
  have hstep1 : (1 / Real.sqrt ((1 - η * t) * (1 + ρ))) * M.g d (A0 d E) ≤
      (d : ℝ) * M.V₁ / Real.sqrt ((1 + 1 / E) * (1 - η * t)) := by
    calc (1 / Real.sqrt ((1 - η * t) * (1 + ρ))) * M.g d (A0 d E)
        ≤ (1 / Real.sqrt ((1 - η * t) * (1 + ρ))) *
            (M.V₁ * ((d : ℝ) * Real.sqrt ((E + (d : ℝ) - 1) / (E + (d : ℝ))))) :=
          mul_le_mul_of_nonneg_left hub (by positivity)
      _ = (d : ℝ) * M.V₁ / Real.sqrt ((1 + 1 / E) * (1 - η * t)) := by
          rw [← h1ρ, show (1 - η * t) * ((1 + 1 / E) * ((E + (d : ℝ) - 1) / (E + (d : ℝ)))) =
              ((1 + 1 / E) * (1 - η * t)) * ((E + (d : ℝ) - 1) / (E + (d : ℝ))) by ring]
          rw [Real.sqrt_mul (by positivity)]
          have hsq1 : Real.sqrt ((E + (d : ℝ) - 1) / (E + (d : ℝ))) ≠ 0 :=
            (Real.sqrt_pos.mpr (div_pos hEd1 hEd)).ne'
          field_simp
  have hstep2 : (d : ℝ) * M.V₁ / Real.sqrt ((1 + 1 / E) * (1 - η * t)) ≤
      (d : ℝ) * M.V₁ / Real.sqrt (avgTr / (d : ℝ)) := by
    have hV₁nn : 0 ≤ M.V₁ := M.V₁_pos.le
    exact div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (div_pos havgTr_pos (by positivity)))
      (Real.sqrt_le_sqrt havgTr_le)
  linarith

/-- Theorem 3(1) Case 2 arithmetic: for `k ≥ 3` (`d = k - 1`), `E ≥ 8000 k^{5/2}`, and
    `t > 12 k^2 / E^2`, `1 + t / (12 d) ≤ 1 / √((1 - η t)(1 + ρ))`. -/
theorem large_E_case2_factor {d : ℕ} (hd : 2 ≤ d) {E t : ℝ}
    (hE : 8000 * ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ E)
    (ht_gt : 12 * ((d + 1 : ℕ) : ℝ) ^ 2 / E ^ 2 < t)
    (h1ηt : 0 < 1 - layerGap (d + 1) E * t) :
    let η : ℝ := layerGap (d + 1) E
    let ρ : ℝ := ((d : ℝ) - 1) / (E * (E + (d : ℝ)))
    1 + t / (12 * (d : ℝ)) ≤ 1 / Real.sqrt ((1 - η * t) * (1 + ρ)) := by
  intro η ρ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk3 : (3 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hk_sq_le : ((d + 1 : ℕ) : ℝ) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) := by
    have h1 : ((d + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    simpa [Real.rpow_two] using h1
  have hE_ge : 8000 * ((d + 1 : ℕ) : ℝ) ^ 2 ≤ E := by linarith
  have hEpos : 0 < E := by nlinarith
  have hη_ge : 1 / (3 * (d : ℝ)) ≤ η := by
    have h := eta_ge_inv_3d (k := d + 1) (by omega) hE
    have hcast : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by push_cast; ring
    rwa [hcast] at h
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη_ge
  have ht_pos : 0 < t := lt_trans (by positivity) ht_gt
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    have : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity
  have hρ_le1 : ρ ≤ 1 := by
    dsimp only [ρ]
    have hE_gt_d : (d : ℝ) < E := by
      have : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    rw [div_le_one (by positivity)]
    nlinarith
  have hρ_lt : ρ < t / (12 * (d : ℝ)) := by
    have h1 : ρ < (d : ℝ) / E ^ 2 := by
      dsimp only [ρ]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1' : (d : ℝ) * (E * (E + (d : ℝ))) - ((d : ℝ) - 1) * E ^ 2 = E ^ 2 + (d : ℝ) ^ 2 * E := by
        ring
      have h2' : 0 < E ^ 2 + (d : ℝ) ^ 2 * E := by positivity
      linarith
    have h2 : (d : ℝ) / E ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 / ((d : ℝ) * E ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdk : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsq : (d : ℝ) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (sq_nonneg E)
      linarith
    have h3 : ((d + 1 : ℕ) : ℝ) ^ 2 / ((d : ℝ) * E ^ 2) < t / (12 * (d : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have ht' : 12 * ((d + 1 : ℕ) : ℝ) ^ 2 < t * E ^ 2 := (div_lt_iff₀ (by positivity)).mp ht_gt
      nlinarith
    linarith
  have hstep1 : 1 + t / (12 * (d : ℝ)) ≤ (1 + η * t / 2) / (1 + ρ / 2) := by
    rw [le_div_iff₀ (by linarith)]
    have hηt_ge : t / (3 * (d : ℝ)) ≤ η * t := by
      have := mul_le_mul_of_nonneg_right hη_ge ht_pos.le
      have : 1 / (3 * (d : ℝ)) * t = t / (3 * (d : ℝ)) := by ring
      linarith
    have hdiff : (1 + η * t / 2) - (1 + t / (12 * (d : ℝ))) * (1 + ρ / 2) =
        (η * t - ρ) / 2 - t / (12 * (d : ℝ)) * (1 + ρ / 2) := by ring
    have h4 : t / (3 * (d : ℝ)) - t / (12 * (d : ℝ)) = t / (4 * (d : ℝ)) := by ring
    have h1 : t / (4 * (d : ℝ)) ≤ η * t - ρ := by linarith
    have h2 : t / (12 * (d : ℝ)) * (1 + ρ / 2) ≤ t / (12 * (d : ℝ)) * (3 / 2) := by
      have : 0 ≤ t / (12 * (d : ℝ)) := by positivity
      nlinarith
    have h3 : t / (12 * (d : ℝ)) * (3 / 2) = t / (8 * (d : ℝ)) := by ring
    have h5 : (t / (4 * (d : ℝ))) / 2 = t / (8 * (d : ℝ)) := by ring
    linarith
  have hstep2 : (1 + η * t / 2) / (1 + ρ / 2) ≤ 1 / Real.sqrt ((1 - η * t) * (1 + ρ)) := by
    rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by positivity)), one_mul]
    rw [← sq_le_sq₀ (by positivity) (by linarith), mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : (1 + η * t / 2) ^ 2 * (1 - η * t) ≤ 1 := by
      have hdiff : 1 - (1 + η * t / 2) ^ 2 * (1 - η * t) = (η * t) ^ 2 * (3 + η * t) / 4 := by ring
      have : 0 ≤ (η * t) ^ 2 * (3 + η * t) / 4 := by positivity
      linarith
    have h2 : 1 + ρ ≤ (1 + ρ / 2) ^ 2 := by nlinarith
    nlinarith
  exact le_trans hstep1 hstep2

/-- Theorem 3(1) Case 1 arithmetic: for `k ≥ 3` (`d = k - 1`), `E ≥ 8000 k^{5/2}`, and
    `0 ≤ t ≤ 12 k^2 / E^2`, the bracket in Eq. (23) exceeds `1/12`. -/
theorem large_E_case1_bracket {d : ℕ} (hd : 2 ≤ d) {E t : ℝ}
    (hE : 8000 * ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ E)
    (ht_le : t ≤ 12 * ((d + 1 : ℕ) : ℝ) ^ 2 / E ^ 2) :
    let k : ℝ := ((d + 1 : ℕ) : ℝ)
    let η : ℝ := layerGap (d + 1) E
    (1 : ℝ) / 12 < (1 / 2 : ℝ) * (d : ℝ) * (1 + 1 / E) * η -
      420 * k ^ ((5 : ℝ) / 2) / E - 39200 * (d : ℝ) * k ^ 2 * t := by
  intro k η
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hk3 : (3 : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith
  have hk_pos : 0 < k := by linarith
  have hEpos : 0 < E := by
    have : 0 < k ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hk_pos _
    linarith
  have hη_ge : 1 / (3 * (d : ℝ)) ≤ η := by
    have h := eta_ge_inv_3d (k := d + 1) (by omega) hE
    have hcast : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by push_cast; ring
    rwa [hcast] at h
  have hterm1 : (1 : ℝ) / 6 ≤ (1 / 2 : ℝ) * (d : ℝ) * (1 + 1 / E) * η := by
    have h1 : (1 / 2 : ℝ) * (d : ℝ) * η ≥ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left hη_ge (by positivity : (0 : ℝ) ≤ (1 / 2) * d)
      have heq : (1 / 2 : ℝ) * (d : ℝ) * (1 / (3 * (d : ℝ))) = 1 / 6 := by field_simp; ring
      linarith
    have h2 : 0 ≤ (1 / 2 : ℝ) * (d : ℝ) * (1 / E) * η := by
      have : 0 ≤ η := le_trans (by positivity) hη_ge
      positivity
    nlinarith
  have hterm2 : 420 * k ^ ((5 : ℝ) / 2) / E ≤ 420 / 8000 := by
    rw [div_le_div_iff₀ hEpos (by norm_num)]
    linarith
  have hterm3 : 39200 * (d : ℝ) * k ^ 2 * t ≤ 470400 / 8000 ^ 2 := by
    have hk5 : k ^ 5 = (k ^ ((5 : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast k 5, ← Real.rpow_two, ← Real.rpow_mul hk_pos.le]
      norm_num
    have hdk : (d : ℝ) ≤ k := by dsimp only [k]; push_cast; linarith
    have h1 : (d : ℝ) * k ^ 2 * t ≤ 12 * k ^ 5 / E ^ 2 := by
      calc (d : ℝ) * k ^ 2 * t ≤ k * k ^ 2 * (12 * k ^ 2 / E ^ 2) := by
            have h1' : (d : ℝ) * k ^ 2 * t ≤ (d : ℝ) * k ^ 2 * (12 * k ^ 2 / E ^ 2) :=
              mul_le_mul_of_nonneg_left ht_le (by positivity)
            have h2' : (d : ℝ) * k ^ 2 * (12 * k ^ 2 / E ^ 2) ≤ k * k ^ 2 * (12 * k ^ 2 / E ^ 2) := by
              have : 0 ≤ k ^ 2 * (12 * k ^ 2 / E ^ 2) := by positivity
              nlinarith
            linarith
        _ = 12 * k ^ 5 / E ^ 2 := by ring
    have h2 : k ^ 5 / E ^ 2 ≤ 1 / 8000 ^ 2 := by
      rw [hk5, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hpos : 0 ≤ k ^ ((5 : ℝ) / 2) := Real.rpow_nonneg hk_pos.le _
      nlinarith
    have h3 : 12 * k ^ 5 / E ^ 2 = 12 * (k ^ 5 / E ^ 2) := by ring
    linarith
  linarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
