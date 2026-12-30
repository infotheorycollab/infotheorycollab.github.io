import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.TernaryAndVertex

/-!
# General-Alphabet Optimality, Stability, Uniqueness (Theorem 3),
# and Global Fixed-Privacy Bounds (Proposition 1)

Formalizes:
* `quad_expansion_I_plus_K`: Eq. (17) quadratic expansion around `I_d`
* `secant_lower_bound`: Eq. (18) semiconvexity secant lower bound around `A_0`
* `singleton_deviation`: Eq. (19) singleton deviation identity
* `vertex_perturbation_frob_le`: Eq. (20) Frobenius norm bound `‖A_j(μ) - A_0‖_F ≤ 7 k t`
* `layerScore`, `avg_vertex_trace_eq`: Eq. (21) ordered-pair average trace identity
* `layerScore_le_F2`, `eta_ge_inv_3d`: Eq. (22) layer gap `η ≥ 1 / (3 d)`
* `large_E_stability`: Theorem 3(1) quantitative stability `max_j g_d(A_j(μ)) / g_d(A_0) ≥ 1 + t / (12 d)`
  for `k ≥ 3` and `E ≥ 8000 k^{5/2}`
* `global_lower_bound`, `global_upper_bound`, `global_E0_ratio_and_t`, `ss_exclusion_E0_plus_2`:
  Proposition 1 (`prop:global-bounds`) Parts 1–3
-/

open scoped BigOperators Matrix
open Matrix

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-! ### Matrix Norm & Loewner Helper Lemmas -/

/-- Cauchy-Schwarz for bilinear form: `|xᵀ K x| ≤ ‖K‖_F * ‖x‖_2^2`. -/
lemma abs_dotProduct_mulVec_le_frob {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    |x ⬝ᵥ K.mulVec x| ≤ frobNorm K * ∑ i : Fin d, (x i) ^ 2 := by
  have hcs1 : (∑ i : Fin d, ∑ j : Fin d, K i j * (x i * x j)) ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin d, (K i j) ^ 2) *
      (∑ i : Fin d, ∑ j : Fin d, (x i * x j) ^ 2) := by
    let f : Fin d × Fin d → ℝ := fun p => K p.1 p.2
    let g : Fin d × Fin d → ℝ := fun p => x p.1 * x p.2
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d)) f g
    simp only [f, g, Fintype.sum_prod_type] at h
    exact h
  have h1 : x ⬝ᵥ K.mulVec x = ∑ i : Fin d, ∑ j : Fin d, K i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have h2 : ∑ i : Fin d, ∑ j : Fin d, (x i * x j) ^ 2 = (∑ i : Fin d, (x i) ^ 2) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [h1]
  have hrhs_nn : 0 ≤ frobNorm K * ∑ i : Fin d, (x i) ^ 2 :=
    mul_nonneg (frobNorm_nonneg K) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [← sq_le_sq₀ (abs_nonneg _) hrhs_nn, sq_abs, mul_pow, frobNorm_sq, ← h2]
  exact hcs1

/-- If `K` is symmetric and `‖K‖_F ≤ 1/2`, then `I_d + K - (1/2) I_d ⪰ 0` and `I_d + K ≻ 0`. -/
lemma one_add_K_sub_half_posSemidef {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsSymm) (hfrob : frobNorm K ≤ 1 / 2) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) + K - (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, eq_comm]
    have hKij : K j i = K i j := congrFun (congrFun hK.eq i) j
    rw [hKij]
  · have hquad : star x ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) + K -
        (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x =
        (1 / 2 : ℝ) * (∑ i : Fin d, (x i) ^ 2) + x ⬝ᵥ K.mulVec x := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hdot : x ⬝ᵥ x = ∑ i : Fin d, (x i) ^ 2 := by
        simp [dotProduct, sq]
      rw [hdot]; ring
    rw [hquad]
    have hcs := abs_dotProduct_mulVec_le_frob K x
    have hle := neg_abs_le (x ⬝ᵥ K.mulVec x)
    have hx2 : 0 ≤ ∑ i : Fin d, (x i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith

lemma one_add_K_posDef {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsSymm) (hfrob : frobNorm K ≤ 1 / 2) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) + K).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.one_apply, eq_comm]
    have hKij : K j i = K i j := congrFun (congrFun hK.eq i) j
    rw [hKij], fun x hx => ?_⟩
  have hps := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (one_add_K_sub_half_posSemidef hK hfrob)).2 x
  have hquad : star x ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) + K).mulVec x =
      star x ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℝ) + K -
        (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x +
      (1 / 2 : ℝ) * (∑ i : Fin d, (x i) ^ 2) := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hdot : x ⬝ᵥ x = ∑ i : Fin d, (x i) ^ 2 := by simp [dotProduct, sq]
    rw [hdot]; ring
  rw [hquad]
  have hx2 : 0 < ∑ i : Fin d, (x i) ^ 2 := by
    have hex : ∃ i : Fin d, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  linarith

/-- If `A ⪰ (1/2) I_d` and `A` is symmetric, then `xᵀ A⁻¹ x ≤ 2 ‖x‖_2^2` for all `x`. -/
lemma inv_quad_le_two_norm_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAhalf : (A - (1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (x : Fin d → ℝ) :
    x ⬝ᵥ A⁻¹.mulVec x ≤ 2 * ∑ i : Fin d, (x i) ^ 2 := by
  let z : Fin d → ℝ := A⁻¹.mulVec x
  have hAz : A.mulVec z = x := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
      Matrix.one_mulVec]
  -- By hAhalf, zᵀ A z ≥ (1/2) ‖z‖^2
  have hge : (1 / 2 : ℝ) * (∑ i : Fin d, (z i) ^ 2) ≤ z ⬝ᵥ x := by
    have hps := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAhalf).2 z
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hAz] at hps
    have hdot : z ⬝ᵥ z = ∑ i : Fin d, (z i) ^ 2 := by simp [dotProduct, sq]
    linarith
  -- By Cauchy-Schwarz, (z ⬝ᵥ x)^2 ≤ (∑ z_i^2)(∑ x_i^2)
  have hcs : (z ⬝ᵥ x) ^ 2 ≤ (∑ i : Fin d, (z i) ^ 2) * (∑ i : Fin d, (x i) ^ 2) := by
    simpa [dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z x
  have hxz_eq : x ⬝ᵥ z = z ⬝ᵥ x := dotProduct_comm x z
  have hzx_nn : 0 ≤ z ⬝ᵥ x := by
    have : 0 ≤ ∑ i : Fin d, (z i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  rw [hxz_eq]
  by_cases hzx0 : z ⬝ᵥ x = 0
  · rw [hzx0]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  · have hzx_pos : 0 < z ⬝ᵥ x := lt_of_le_of_ne hzx_nn (Ne.symm hzx0)
    have hx2_nn : 0 ≤ ∑ i : Fin d, (x i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h1 : (z ⬝ᵥ x) ^ 2 ≤ 2 * (z ⬝ᵥ x) * ∑ i : Fin d, (x i) ^ 2 := by nlinarith
    nlinarith

/-! ### Theorem 3, Step 1: Quadratic Expansion (Eq. (17)) and Secant Lower Bound (Eq. (18)) -/

/-- Quadratic expansion around `I_d` (Eq. (17)):
    for any symmetric `K` with `‖K‖_F ≤ 1/2`,
    `0 ≤ g_d(I_d + K)/V₁ - d + ½ tr(K) ≤ ‖K‖_F^2`. -/
theorem quad_expansion_I_plus_K (M : GaussianRiskModel) {d : ℕ}
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsSymm) (hfrob : frobNorm K ≤ 1 / 2) :
    0 ≤ M.g d (1 + K) / M.V₁ - (d : ℝ) + (1 / 2 : ℝ) * K.trace ∧
    M.g d (1 + K) / M.V₁ - (d : ℝ) + (1 / 2 : ℝ) * K.trace ≤ frobSq K := by
  have hV₁ : 0 < M.V₁ := M.V₁_pos
  have hpd := one_add_K_posDef hK hfrob
  have hhalf := one_add_K_sub_half_posSemidef hK hfrob
  constructor
  · -- Lower bound: (1 + K_{ii})^{-1/2} ≥ 1 - (1/2) K_{ii}
    have hlb := M.lower_bound hpd
    have hterm : ∀ i : Fin d, 1 - (1 / 2 : ℝ) * K i i ≤ (Real.sqrt ((1 + K) i i))⁻¹ := by
      intro i
      have hKii_abs : |K i i| ≤ 1 / 2 := by
        have hsq : (K i i) ^ 2 ≤ frobSq K := by
          unfold frobSq
          calc (K i i) ^ 2 ≤ ∑ j : Fin d, (K i j) ^ 2 :=
                Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
            _ ≤ ∑ r : Fin d, ∑ j : Fin d, (K r j) ^ 2 :=
                Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
                  (Finset.mem_univ i)
        have hsq2 : (K i i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [← frobNorm_sq] at hsq
          nlinarith [frobNorm_nonneg K]
        nlinarith [sq_abs (K i i)]
      have h1K : 0 < 1 + K i i := by linarith [(abs_le.mp hKii_abs).1]
      have h1K_ge : 1 / 2 ≤ 1 + K i i := by linarith [(abs_le.mp hKii_abs).1]
      have h1_sub_nn : 0 ≤ 1 - (1 / 2 : ℝ) * K i i := by linarith [(abs_le.mp hKii_abs).2]
      have hsimp : (1 + K i i) * (1 - (1 / 2 : ℝ) * K i i) ^ 2 ≤ 1 := by
        have hdiff : 1 - (1 + K i i) * (1 - (1 / 2 : ℝ) * K i i) ^ 2 =
            (K i i) ^ 2 * (3 - K i i) / 4 := by ring
        have h3 : 0 ≤ 3 - K i i := by linarith [(abs_le.mp hKii_abs).2]
        nlinarith [sq_nonneg (K i i)]
      have hsq_le : (1 - (1 / 2 : ℝ) * K i i) ^ 2 ≤ ((Real.sqrt (1 + K i i))⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt h1K.le, ← one_div, le_div_iff₀ h1K]
        linarith
      have hsqrt_eq : (1 + K) i i = 1 + K i i := by simp
      rw [hsqrt_eq]
      exact le_of_sq_le_sq hsq_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    have hsum_eval : ∑ i : Fin d, (1 - (1 / 2 : ℝ) * K i i) = (d : ℝ) - (1 / 2 : ℝ) * K.trace := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Matrix.trace, Matrix.diag]
    rw [hsum_eval] at hsum
    have hdiv : (d : ℝ) - (1 / 2 : ℝ) * K.trace ≤ M.g d (1 + K) / M.V₁ := by
      rw [le_div_iff₀ hV₁]; nlinarith
    linarith
  · -- Upper bound: (1 + K)⁻¹ = 1 - K + K (1 + K)⁻¹ K ⪯ 1 - K + 2 K^2
    have hub := M.upper_bound hpd
    have hinv_id : (1 + K)⁻¹ = 1 - K + K * (1 + K)⁻¹ * K := by
      have hmul : (1 + K) * (1 - K + K * (1 + K)⁻¹ * K) = 1 := by
        have h1 : (1 + K) * (K * (1 + K)⁻¹) = K := by
          have hcomm : (1 + K) * K = K * (1 + K) := by
            rw [add_mul, mul_add, one_mul, mul_one]
          rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv (1 + K) (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'), Matrix.mul_one]
        calc (1 + K) * (1 - K + K * (1 + K)⁻¹ * K)
            = (1 + K) * (1 - K) + ((1 + K) * (K * (1 + K)⁻¹)) * K := by
                rw [mul_add, ← Matrix.mul_assoc]
          _ = (1 + K) * (1 - K) + K * K := by rw [h1]
          _ = 1 := by rw [mul_sub, add_mul, add_mul, one_mul, one_mul, mul_one]; abel
      exact Matrix.inv_eq_right_inv hmul
    have hterm : ∀ i : Fin d,
        Real.sqrt ((1 + K)⁻¹ i i) ≤ 1 - (1 / 2 : ℝ) * K i i + ∑ j : Fin d, (K i j) ^ 2 := by
      intro i
      -- Compute ((1 + K)⁻¹)_{ii} = 1 - K_{ii} + (K e_i)ᵀ (1 + K)⁻¹ (K e_i)
      have hdiag : (1 + K)⁻¹ i i = 1 - K i i + (fun j => K i j) ⬝ᵥ (1 + K)⁻¹.mulVec (fun j => K i j) := by
        conv_lhs => rw [hinv_id]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq]
        congr 1
        simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
        have hKsym : K l i = K i l := congrFun (congrFun hK.eq i) l
        rw [hKsym]; ring
      have hquad_le := inv_quad_le_two_norm_sq hpd hhalf (fun j => K i j)
      have hdiag_le : (1 + K)⁻¹ i i ≤ 1 - K i i + 2 * ∑ j : Fin d, (K i j) ^ 2 := by
        linarith
      -- √u ≤ 1 + (u - 1)/2 for u ≥ 0
      have hu_nn : 0 ≤ (1 + K)⁻¹ i i := hpd.inv.diag_pos.le
      have hsqrt_le : Real.sqrt ((1 + K)⁻¹ i i) ≤ 1 + ((1 + K)⁻¹ i i - 1) / 2 := by
        have hsq : (Real.sqrt ((1 + K)⁻¹ i i) - 1) ^ 2 ≥ 0 := sq_nonneg _
        have hsq' : (Real.sqrt ((1 + K)⁻¹ i i)) ^ 2 = (1 + K)⁻¹ i i := Real.sq_sqrt hu_nn
        nlinarith
      linarith
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    have hsum_eval : ∑ i : Fin d, (1 - (1 / 2 : ℝ) * K i i + ∑ j : Fin d, (K i j) ^ 2) =
        (d : ℝ) - (1 / 2 : ℝ) * K.trace + frobSq K := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Matrix.trace, Matrix.diag, frobSq]
    rw [hsum_eval] at hsum
    have hdiv : M.g d (1 + K) / M.V₁ ≤ (d : ℝ) - (1 / 2 : ℝ) * K.trace + frobSq K := by
      rw [div_le_iff₀ hV₁]; nlinarith
    linarith

/-! ### Theorem 3, Step 2: Layer Score `F_s`, Ordered-Pair Trace Identity, and Gap `η` -/

/-- Layer score `F_s = s (k - s) / (k + (E - 1) s)` (Eq. (21) & Proposition 1). -/
noncomputable def layerScore (k s : ℕ) (E : ℝ) : ℝ :=
  (s : ℝ) * ((k : ℝ) - (s : ℝ)) / ((k : ℝ) + (E - 1) * (s : ℝ))

/-- Layer-2 relative gap `η = 1 - F_2 / F_1 = (2E - d(d-1)) / (d (2E + k - 2))` (Eq. (22)). -/
noncomputable def layerGap (k : ℕ) (E : ℝ) : ℝ :=
  1 - layerScore k 2 E / layerScore k 1 E

lemma layerGap_eq {k : ℕ} (hk : 3 ≤ k) {E : ℝ} (hE : 1 < E) :
    layerGap k E = (2 * E - ((k : ℝ) - 1) * ((k : ℝ) - 2)) /
      (((k : ℝ) - 1) * (2 * E + (k : ℝ) - 2)) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < (k : ℝ) + (E - 1) * 1 := by linarith
  have h2 : (0 : ℝ) < (k : ℝ) + (E - 1) * 2 := by linarith
  have h3 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h4 : (0 : ℝ) < 2 * E + (k : ℝ) - 2 := by linarith
  unfold layerGap layerScore
  push_cast
  field_simp
  ring

/-- `F_s ≤ F_2` for all `2 ≤ s < k` whenever `E ≥ E_0 = (k-1)(k-2)/2` (Theorem 3 Step 2). -/
theorem layerScore_le_F2 {k s : ℕ} (hk : 3 ≤ k) (hs2 : 2 ≤ s) (hsk : s < k)
    {E : ℝ} (hE : ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 ≤ E) :
    layerScore k s E ≤ layerScore k 2 E := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hs2r : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hskr : (s : ℝ) ≤ (k : ℝ) - 1 := by
    have : s + 1 ≤ k := hsk
    have : (s : ℝ) + 1 ≤ k := by exact_mod_cast this
    linarith
  have hE1 : 1 ≤ E := by nlinarith
  have hden2 : 0 < (k : ℝ) + (E - 1) * 2 := by nlinarith
  have hdens : 0 < (k : ℝ) + (E - 1) * (s : ℝ) := by nlinarith
  unfold layerScore
  push_cast
  rw [div_le_div_iff₀ hdens hden2]
  have hdiff : (2 : ℝ) * ((k : ℝ) - 2) * ((k : ℝ) + (E - 1) * (s : ℝ)) -
      (s : ℝ) * ((k : ℝ) - (s : ℝ)) * ((k : ℝ) + (E - 1) * 2) =
      ((s : ℝ) - 2) * (2 * (E - 1) * (s : ℝ) - (k : ℝ) * ((k : ℝ) - 2 - (s : ℝ))) := by ring
  have hfac : 0 ≤ 2 * (E - 1) * (s : ℝ) - (k : ℝ) * ((k : ℝ) - 2 - (s : ℝ)) := by
    have h1 : 2 * (E - 1) * (s : ℝ) ≥ ((k : ℝ) - 1) * ((k : ℝ) - 2) * (s : ℝ) - 2 * (s : ℝ) := by
      nlinarith
    have h2 : ((k : ℝ) - 1) * ((k : ℝ) - 2) * (s : ℝ) - 2 * (s : ℝ) -
        (k : ℝ) * ((k : ℝ) - 2 - (s : ℝ)) =
        ((s : ℝ) - 1) * (k : ℝ) * ((k : ℝ) - 2) := by ring
    nlinarith
  have hprod : 0 ≤ ((s : ℝ) - 2) * (2 * (E - 1) * (s : ℝ) - (k : ℝ) * ((k : ℝ) - 2 - (s : ℝ))) :=
    mul_nonneg (by linarith) hfac
  linarith

/-- `F_2 < F_1` whenever `E > E_0 = (k-1)(k-2)/2`. -/
theorem layerScore_F2_lt_F1 {k : ℕ} (hk : 3 ≤ k) {E : ℝ}
    (hE : ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 < E) :
    layerScore k 2 E < layerScore k 1 E := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hE1 : 1 < E := by nlinarith
  have hden1 : 0 < (k : ℝ) + (E - 1) * 1 := by linarith
  have hden2 : 0 < (k : ℝ) + (E - 1) * 2 := by linarith
  unfold layerScore
  push_cast
  rw [div_lt_div_iff₀ hden2 hden1]
  nlinarith

/-- `η ≥ 1 / (3 d)` for `k ≥ 3` (`d = k - 1`) and `E ≥ 8000 k^{5/2}` (Eq. (22)). -/
theorem eta_ge_inv_3d {k : ℕ} (hk : 3 ≤ k) {E : ℝ}
    (hE : 8000 * (k : ℝ) ^ ((5 : ℝ) / 2) ≤ E) :
    1 / (3 * ((k : ℝ) - 1)) ≤ layerGap k E := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_sq_le : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ ((5 : ℝ) / 2) := by
    have h1 : (k : ℝ) ^ (2 : ℝ) ≤ (k : ℝ) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    simpa [Real.rpow_two] using h1
  have hE_ge_k2 : 8000 * (k : ℝ) ^ 2 ≤ E := by linarith
  have hE1 : 1 < E := by nlinarith
  rw [layerGap_eq hk hE1]
  have hd : 0 < (k : ℝ) - 1 := by linarith
  have hden : 0 < 2 * E + (k : ℝ) - 2 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Exact ordered-pair average vertex trace identity (Eq. (21)):
    `(1/k) ∑_j tr(A_j(μ)) = (E + d)(1 + 1/E) ∑_{s=1}^{k-1} w_s(μ) F_s`. -/
theorem avg_vertex_trace_eq {d : ℕ} (hd : 1 ≤ d) {E : ℝ} (hE : 1 < E)
    (μ : Finset (Fin (d + 1)) → ℝ) :
    (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), (vertexPrecision d E μ j).trace =
      (E + (d : ℝ)) * (1 + 1 / E) *
        ∑ s ∈ Finset.Ico 1 (d + 1), layerWeight (d + 1) s E μ * layerScore (d + 1) s E := by
  have hEpos : 0 < E := by linarith
  have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  -- First compute ∑_j tr(A_j(μ)) by swapping sums over j and S
  have htr_j : ∀ j : Fin (d + 1), (vertexPrecision d E μ j).trace =
      (E + (d : ℝ)) * ∑ S : Finset (Fin (d + 1)),
        μ S * (∑ r : Fin d, (vertexContrast j S r) ^ 2) / staircasePattern E S j := by
    intro j
    unfold Matrix.trace Matrix.diag vertexPrecision
    simp only [Matrix.of_apply, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => by ring)
  -- For a fixed subset S and vertex j:
  -- if j ∉ S, ∑_r (z_{j,S,r})^2 = |S| and staircasePattern E S j = 1
  -- if j ∈ S, ∑_r (z_{j,S,r})^2 = (d + 1 - |S|) and staircasePattern E S j = E
  have hinner_S : ∀ S : Finset (Fin (d + 1)),
      ∑ j : Fin (d + 1),
        (∑ r : Fin d, (vertexContrast j S r) ^ 2) / staircasePattern E S j =
      (1 + 1 / E) * ((S.card : ℝ) * (((d + 1 : ℕ) : ℝ) - (S.card : ℝ))) := by
    intro S
    have hj_val : ∀ j : Fin (d + 1),
        (∑ r : Fin d, (vertexContrast j S r) ^ 2) / staircasePattern E S j =
        if j ∈ S then (((d + 1 : ℕ) : ℝ) - (S.card : ℝ)) / E else (S.card : ℝ) := by
      intro j
      -- Map r : Fin d to x = j.succAbove r ∈ univ.erase j
      have hsum_erase : ∑ r : Fin d, (vertexContrast j S r) ^ 2 =
          ∑ x ∈ Finset.univ.erase j,
            ((if x ∈ S then (1 : ℝ) else 0) - (if j ∈ S then 1 else 0)) ^ 2 := by
        refine Finset.sum_nbij (fun r : Fin d => j.succAbove r) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j r, Finset.mem_univ _⟩
        · intro r₁ _ r₂ _ h; exact Fin.succAbove_right_injective h
        · intro x hx
          have hne : x ≠ j := (Finset.mem_erase.mp hx).1
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨r, Finset.mem_univ r, rfl⟩
        · intro r _; rfl
      rw [hsum_erase]
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, staircasePattern]
        congr 1
        have hterm : ∀ x ∈ Finset.univ.erase j,
            ((if x ∈ S then (1 : ℝ) else 0) - 1) ^ 2 = if x ∈ Sᶜ then 1 else 0 := by
          intro x _; by_cases hx : x ∈ S <;> simp [hx]
        rw [Finset.sum_congr rfl hterm]
        have hfilt : (Finset.univ.erase j).filter (fun x => x ∈ Sᶜ) = Sᶜ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_compl, and_iff_right_iff_imp]
          intro hx hxj; subst hxj; exact hx hj
        rw [Finset.sum_boole, hfilt]
        have hcompl : (Sᶜ).card + S.card = d + 1 := by
          simpa using Finset.card_compl_add_card S
        have hcompl_r : ((Sᶜ).card : ℝ) + (S.card : ℝ) = ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hcompl
        linarith
      · simp only [hj, ↓reduceIte, sub_zero, staircasePattern, div_one]
        have hterm : ∀ x ∈ Finset.univ.erase j,
            (if x ∈ S then (1 : ℝ) else 0) ^ 2 = if x ∈ S then 1 else 0 := by
          intro x _; split_ifs <;> norm_num
        rw [Finset.sum_congr rfl hterm]
        have hfilt : (Finset.univ.erase j).filter (fun x => x ∈ S) = S := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            and_iff_right_iff_imp]
          intro hx hxj; subst hxj; exact hj hx
        rw [Finset.sum_boole, hfilt]
    simp_rw [hj_val]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    have hnot : (Finset.univ.filter (fun j : Fin (d + 1) => j ∉ S)).card = d + 1 - S.card := by
      have h1 : Finset.univ.filter (fun j : Fin (d + 1) => j ∉ S) = Sᶜ := by
        ext j; simp
      rw [h1, Finset.card_compl, Fintype.card_fin]
    rw [hnot, nsmul_eq_mul, nsmul_eq_mul]
    have hle : S.card ≤ d + 1 := by simpa using S.card_le_univ
    rw [Nat.cast_sub hle]
    field_simp
    ring
  -- Assemble LHS
  simp_rw [htr_j, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∑ S : Finset (Fin (d + 1)), ∑ j : Fin (d + 1),
        μ S * (∑ r : Fin d, (vertexContrast j S r) ^ 2) / staircasePattern E S j =
      (1 + 1 / E) * ∑ S : Finset (Fin (d + 1)),
        μ S * ((S.card : ℝ) * (((d + 1 : ℕ) : ℝ) - (S.card : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    have hpull : ∑ j : Fin (d + 1),
          μ S * (∑ r : Fin d, (vertexContrast j S r) ^ 2) / staircasePattern E S j =
        μ S * ∑ j : Fin (d + 1),
          (∑ r : Fin d, (vertexContrast j S r) ^ 2) / staircasePattern E S j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hpull, hinner_S S]
    ring
  rw [hswap]
  -- Now simplify RHS: layerWeight * layerScore = (1/k) * ∑_{|S|=s} μ_S * s * (k - s)
  have hrhs_s : ∀ s ∈ Finset.Ico 1 (d + 1),
      layerWeight (d + 1) s E μ * layerScore (d + 1) s E =
      (1 / ((d + 1 : ℕ) : ℝ)) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d + 1)) => S.card = s),
          μ S * ((S.card : ℝ) * (((d + 1 : ℕ) : ℝ) - (S.card : ℝ))) := by
    intro s hs
    unfold layerWeight layerScore
    have hden : 0 < ((d + 1 : ℕ) : ℝ) + (E - 1) * (s : ℝ) := by positivity
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [hS]
    field_simp
  rw [Finset.sum_congr rfl hrhs_s, ← Finset.mul_sum]
  -- Note s = 0 and s = d + 1 have s * (d + 1 - s) = 0, so summing over Ico 1 (d + 1) equals summing over all S!
  have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.range (d + 2)) (g := fun S : Finset (Fin (d + 1)) => S.card)
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))
    (f := fun S : Finset (Fin (d + 1)) => μ S * ((S.card : ℝ) * (((d + 1 : ℕ) : ℝ) - (S.card : ℝ))))
  have hrange_eq : ∑ s ∈ Finset.range (d + 2),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d + 1)) => S.card = s),
          μ S * ((S.card : ℝ) * (((d + 1 : ℕ) : ℝ) - (S.card : ℝ))) =
      ∑ s ∈ Finset.Ico 1 (d + 1),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d + 1)) => S.card = s),
          μ S * ((S.card : ℝ) * (((d + 1 : ℕ) : ℝ) - (S.card : ℝ))) := by
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1)]
    have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d + 1)) => S.card = 0),
        μ S * ((S.card : ℝ) * (((d + 1 : ℕ) : ℝ) - (S.card : ℝ))) = 0 := by
      refine Finset.sum_eq_zero (fun S hS => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      simp [hS]
    have hd1_zero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d + 1)) => S.card = d + 1),
        μ S * ((S.card : ℝ) * (((d + 1 : ℕ) : ℝ) - (S.card : ℝ))) = 0 := by
      refine Finset.sum_eq_zero (fun S hS => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      simp [hS]
    rw [h0, hd1_zero, zero_add, add_zero]
  rw [← hrange_eq, hpart]
  ring

/-! ### Proposition 1 (`prop:global-bounds`): Global Bounds & Restricted SS Exclusion -/

/-- Exact cutoff inequality of Proposition 1(3):
    For `k ≥ 3` and `E ≥ E_0 + 2 = (k-1)(k-2)/2 + 2`, `η > ρ / (1 + ρ)`,
    where `ρ = (k - 2) / (E (E + k - 1))`. -/
theorem prop1_eta_gt_rho_div {k : ℕ} (hk : 3 ≤ k) {E : ℝ}
    (hE : ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 + 2 ≤ E) :
    let ρ : ℝ := ((k : ℝ) - 2) / (E * (E + (k : ℝ) - 1))
    ρ / (1 + ρ) < layerGap k E := by
  intro ρ
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hE0 : ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 < E := by linarith
  have hE1 : 1 < E := by nlinarith
  have hEpos : 0 < E := by linarith
  have hEk1 : 0 < E + (k : ℝ) - 1 := by linarith
  have hEk2 : 0 < E + (k : ℝ) - 2 := by linarith
  have hEplus1 : 0 < E + 1 := by linarith
  have h2Ek2 : 0 < 2 * E + (k : ℝ) - 2 := by linarith
  have h1ρ : 1 + ρ = (E + 1) * (E + (k : ℝ) - 2) / (E * (E + (k : ℝ) - 1)) := by
    dsimp only [ρ]; field_simp; ring
  have hρ_div : ρ / (1 + ρ) = ((k : ℝ) - 2) / ((E + 1) * (E + (k : ℝ) - 2)) := by
    rw [h1ρ]; dsimp only [ρ]; field_simp
  have hkm1 : 0 < (k : ℝ) - 1 := by linarith
  rw [hρ_div, layerGap_eq hk hE1, div_lt_div_iff₀ (by positivity) (by positivity)]
  let E0 : ℝ := ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2
  have hΔ : 2 ≤ E - E0 := by dsimp only [E0]; linarith
  have hE0_ge1 : 1 ≤ E0 := by dsimp only [E0]; nlinarith
  have h2E0 : ((k : ℝ) - 1) * ((k : ℝ) - 2) = 2 * E0 := by dsimp only [E0]; ring
  have hdiff : (2 * E - ((k : ℝ) - 1) * ((k : ℝ) - 2)) * ((E + 1) * (E + (k : ℝ) - 2)) -
      ((k : ℝ) - 2) * (((k : ℝ) - 1) * (2 * E + (k : ℝ) - 2)) =
      2 * (E - E0) * (E + 1) * (E + (k : ℝ) - 2) - 2 * E0 * (2 * E + (k : ℝ) - 2) := by
    rw [h2E0]; ring
  have hpos : 0 < 2 * (E - E0) * (E + 1) * (E + (k : ℝ) - 2) - 2 * E0 * (2 * E + (k : ℝ) - 2) := by
    have hmul : 0 < (E + 1) * (E + (k : ℝ) - 2) := mul_pos hEplus1 hEk2
    have h1 : 4 * (E + 1) * (E + (k : ℝ) - 2) ≤ 2 * (E - E0) * (E + 1) * (E + (k : ℝ) - 2) := by
      have : 4 * ((E + 1) * (E + (k : ℝ) - 2)) ≤ 2 * (E - E0) * ((E + 1) * (E + (k : ℝ) - 2)) := by
        nlinarith
      linarith
    have h2 : 2 * E0 * (2 * E + (k : ℝ) - 2) ≤ 2 * (E - 2) * (2 * E + (k : ℝ) - 2) := by
      nlinarith
    have h3 : 4 * (E + 1) * (E + (k : ℝ) - 2) - 2 * (E - 2) * (2 * E + (k : ℝ) - 2) =
        (2 * (k : ℝ) + 8) * E + 8 * ((k : ℝ) - 2) := by ring
    nlinarith
  linarith

/-- Global upper bound on `C(Q_1)` (Proposition 1(1)):
    `a^{-1/2} g_d(A_0) ≤ d V₁ √(E + d - 1) / (E - 1)`. -/
theorem global_upper_bound_Q1 (M : GaussianRiskModel) {d : ℕ} (hd : 1 ≤ d) {E : ℝ} (hE : 1 < E) :
    (Real.sqrt (scaleFactor (d + 1) E))⁻¹ * M.g d (A0 d E) ≤
      (d : ℝ) * M.V₁ * Real.sqrt (E + (d : ℝ) - 1) / (E - 1) := by
  have hEpos : 0 < E := by linarith
  have hδpos : 0 < E - 1 := sub_pos.mpr hE
  have hEd : 0 < E + (d : ℝ) := by positivity
  have hEd1 : 0 < E + (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hub := M.upper_bound (A0_posDef d hEpos)
  simp only [A0_inv_diag d hEpos, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hub
  have ha_pos : 0 < (Real.sqrt (scaleFactor (d + 1) E))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (scaleFactor_pos (by omega) hE))
  have hmul := mul_le_mul_of_nonneg_left hub ha_pos.le
  have hsimp : (Real.sqrt (scaleFactor (d + 1) E))⁻¹ *
        (M.V₁ * ((d : ℝ) * Real.sqrt ((E + (d : ℝ) - 1) / (E + (d : ℝ))))) =
      (d : ℝ) * M.V₁ * Real.sqrt (E + (d : ℝ) - 1) / (E - 1) := by
    unfold scaleFactor
    have hk : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by push_cast; ring
    rw [hk, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hδpos.le, Real.sqrt_div hEd1.le, inv_div]
    have hsqEd : Real.sqrt (E + (d : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hEd).ne'
    field_simp
  linarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
