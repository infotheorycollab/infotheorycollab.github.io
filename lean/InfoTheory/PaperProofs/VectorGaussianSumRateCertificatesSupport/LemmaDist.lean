import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.MatrixHelpers
import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.LemmaCube
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lemma 6 (`lem:dist`): Ellipsoid characterization of `𝒱` and `dist(2C, 𝒱) ≤ δ(σ) < 1`

Matches Lemma 6 and Appendix A of `paper/vector-gaussian-sum-rate-certificates/main.tex`.
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

open Matrix

lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert x s hx ih =>
    have hfun : (fun a => ∑ i ∈ insert x s, f i a) = fun a => f x a + ∑ i ∈ s, f i a := by
      ext a; exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: Cauchy-Schwarz for `dotProduct` on `Fin d → ℝ`. -/
lemma dotProduct_sq_le_mul {d : ℕ} (u v : Fin d → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have h0 : 0 ≤ ∑ i, ∑ j, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i, ∑ j, (u i * v j - u j * v i) ^ 2 =
      2 * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) := by
    have h1 : ∀ i j, (u i * v j - u j * v i) ^ 2 =
        (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) - 2 * (u i * v i) * (u j * v j) :=
      fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [dotProduct]
    have hs1 : ∑ i : Fin d, ∑ j : Fin d, u i * u i * (v j * v j) =
        (∑ i : Fin d, u i * u i) * (∑ j : Fin d, v j * v j) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hs2 : ∑ i : Fin d, ∑ j : Fin d, u j * u j * (v i * v i) =
        (∑ i : Fin d, u i * u i) * (∑ j : Fin d, v j * v j) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hs3 : ∑ i : Fin d, ∑ j : Fin d, 2 * (u i * v i) * (u j * v j) =
        2 * (∑ i : Fin d, u i * v i) ^ 2 := by
      have : ∀ i j : Fin d, 2 * (u i * v i) * (u j * v j) = 2 * ((u i * v i) * (u j * v j)) :=
        fun i j => by ring
      simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    linarith
  linarith

/-- Helper: if `x ⬝ᵥ x = 0`, then `x = 0`. -/
lemma eq_zero_of_dotProduct_self_eq_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ⬝ᵥ x = 0) : x = 0 := by
  ext i
  have hle : x i * x i ≤ ∑ j, x j * x j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h0 : ∑ j, x j * x j = 0 := hx
  exact mul_self_eq_zero.mp (le_antisymm (by linarith) (mul_self_nonneg _))

/-- Helper: `vecMulVec e e *ᵥ x = (e ⬝ᵥ x) • e`. -/
lemma vecMulVec_mulVec_eq {d : ℕ} (e x : Fin d → ℝ) :
    Matrix.vecMulVec e e *ᵥ x = (e ⬝ᵥ x) • e := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [mul_comm (∑ j, e j * x j) (e i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Lemma 6 (`lem:dist`), part 1 (ellipsoid characterization):
When `d₂ = 1`, `Y ∈ 𝒱` iff `Y = c₁ + √m₂ M₁^{1/2} z` for some `z` with `‖z‖ ≤ 1`. -/
theorem mem_VSet_iff_ellipsoid {d₁ : ℕ} (nk : NormalizedKKT d₁ 1)
    (Y : Matrix (Fin d₁) (Fin 1) ℝ) :
    Y ∈ nk.VSet ↔
      ∃ z : Fin d₁ → ℝ, z ⬝ᵥ z ≤ 1 ∧
        (fun i => Y i 0) =
          (fun i => nk.c1 i 0) + Real.sqrt (nk.M₂ 0 0) • (posSemidefSqrt nk.hM₁ *ᵥ z) := by
  set d : Fin d₁ → ℝ := fun i => Y i 0 - nk.c1 i 0
  set m₂ : ℝ := nk.M₂ 0 0
  have hM₁psd : nk.M₁.PosSemidef := nk.hM₁
  have hM₂psd : nk.M₂.PosSemidef := nk.hM₂
  set S : Matrix (Fin d₁) (Fin d₁) ℝ := posSemidefSqrt hM₁psd
  have hSsym : Sᵀ = S := posSemidef_isSymm (posSemidefSqrt_posSemidef hM₁psd)
  have hSsq : S * S = nk.M₁ := posSemidefSqrt_sq hM₁psd
  have hm₂_nn : 0 ≤ m₂ := hM₂psd.diag_nonneg (i := 0)
  have hquad_exp : ∀ (u : Fin d₁ → ℝ) (t : ℝ),
      (Sum.elim u (fun _ => t)) ⬝ᵥ
        (Matrix.fromBlocks nk.M₁ (Y - nk.c1) (Y - nk.c1)ᵀ nk.M₂ *ᵥ Sum.elim u (fun _ => t)) =
      u ⬝ᵥ (nk.M₁ *ᵥ u) + 2 * t * (u ⬝ᵥ d) + m₂ * t ^ 2 := by
    intro u t
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
      Matrix.sub_apply, d, m₂]
    have h1 : ∑ i : Fin d₁, u i * ((∑ j : Fin d₁, nk.M₁ i j * u j) + (Y i 0 - nk.c1 i 0) * t) =
        (∑ i : Fin d₁, u i * ∑ j : Fin d₁, nk.M₁ i j * u j) +
        t * ∑ i : Fin d₁, u i * (Y i 0 - nk.c1 i 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : t * ((∑ i : Fin d₁, (Y i 0 - nk.c1 i 0) * u i) + nk.M₂ 0 0 * t) =
        t * (∑ i : Fin d₁, u i * (Y i 0 - nk.c1 i 0)) + nk.M₂ 0 0 * t ^ 2 := by
      have hcomm : ∑ i : Fin d₁, (Y i 0 - nk.c1 i 0) * u i =
          ∑ i : Fin d₁, u i * (Y i 0 - nk.c1 i 0) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]; ring
    rw [h1, h2]; ring
  have hquad_iff : Y ∈ nk.VSet ↔
      ∀ (u : Fin d₁ → ℝ) (t : ℝ),
        0 ≤ u ⬝ᵥ (nk.M₁ *ᵥ u) + 2 * t * (u ⬝ᵥ d) + m₂ * t ^ 2 := by
    unfold NormalizedKKT.VSet
    rw [Set.mem_setOf_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hHerm : (Matrix.fromBlocks nk.M₁ (Y - nk.c1) (Y - nk.c1)ᵀ nk.M₂).IsHermitian := by
      have ht : (Matrix.fromBlocks nk.M₁ (Y - nk.c1) (Y - nk.c1)ᵀ nk.M₂)ᵀ =
          Matrix.fromBlocks nk.M₁ (Y - nk.c1) (Y - nk.c1)ᵀ nk.M₂ := by
        simp [Matrix.fromBlocks_transpose, posSemidef_isSymm hM₁psd, posSemidef_isSymm hM₂psd]
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using ht
    constructor
    · intro h u t
      have hv := h.2 (Sum.elim u (fun _ => t))
      have heq := hquad_exp u t
      simp only [star_trivial] at hv
      linarith
    · intro h
      refine ⟨hHerm, fun v => ?_⟩
      set u : Fin d₁ → ℝ := v ∘ Sum.inl
      set t : ℝ := v (Sum.inr 0)
      have hv_eq : v = Sum.elim u (fun _ => t) := by
        ext i; cases i with
        | inl j => rfl
        | inr j => fin_cases j; rfl
      rw [hv_eq]
      have heq := hquad_exp u t
      have h0 := h u t
      simp only [star_trivial]
      linarith
  rw [hquad_iff]
  constructor
  · intro hq
    by_cases hm0 : m₂ = 0
    · have hd0 : d = 0 := by
        ext i
        by_contra hdi
        have h1 := hq (Pi.single i 1) (-((Pi.single i (1 : ℝ)) ⬝ᵥ (nk.M₁ *ᵥ Pi.single i 1) + 1) / (2 * d i))
        have hud : (Pi.single i (1 : ℝ)) ⬝ᵥ d = d i := by simp [dotProduct, Pi.single_apply]
        rw [hm0, zero_mul, add_zero, hud] at h1
        have hcalc : 2 * (-((Pi.single i (1 : ℝ)) ⬝ᵥ (nk.M₁ *ᵥ Pi.single i 1) + 1) / (2 * d i)) * d i =
            -((Pi.single i (1 : ℝ)) ⬝ᵥ (nk.M₁ *ᵥ Pi.single i 1) + 1) := by
          have hdi' : d i ≠ 0 := hdi
          have h2di : 2 * d i ≠ 0 := mul_ne_zero two_ne_zero hdi'
          calc 2 * (-((Pi.single i (1 : ℝ)) ⬝ᵥ (nk.M₁ *ᵥ Pi.single i 1) + 1) / (2 * d i)) * d i
              = (-((Pi.single i (1 : ℝ)) ⬝ᵥ (nk.M₁ *ᵥ Pi.single i 1) + 1) / (2 * d i)) * (2 * d i) := by ring
            _ = -((Pi.single i (1 : ℝ)) ⬝ᵥ (nk.M₁ *ᵥ Pi.single i 1) + 1) := div_mul_cancel₀ _ h2di
        linarith
      refine ⟨0, by simp, ?_⟩
      ext i
      have hdi : Y i 0 - nk.c1 i 0 = 0 := congrFun hd0 i
      simp [hm0, sub_eq_zero.mp hdi]
    · have hm_pos : 0 < m₂ := lt_of_le_of_ne hm₂_nn (Ne.symm hm0)
      have hcs : ∀ u : Fin d₁ → ℝ, (u ⬝ᵥ d) ^ 2 ≤ m₂ * (u ⬝ᵥ (nk.M₁ *ᵥ u)) := by
        intro u
        have h1 := hq u (-(u ⬝ᵥ d) / m₂)
        have hcalc : 2 * (-(u ⬝ᵥ d) / m₂) * (u ⬝ᵥ d) + m₂ * (-(u ⬝ᵥ d) / m₂) ^ 2 =
            -((u ⬝ᵥ d) ^ 2 / m₂) := by
          field_simp [hm_pos.ne']; ring
        have h2 : (u ⬝ᵥ d) ^ 2 / m₂ ≤ u ⬝ᵥ (nk.M₁ *ᵥ u) := by linarith
        exact (div_le_iff₀ hm_pos).mp h2 |> fun h => by linarith
      set U : Matrix (Fin d₁) (Fin d₁) ℝ :=
        (hM₁psd.isHermitian.eigenvectorUnitary : Matrix (Fin d₁) (Fin d₁) ℝ)
      set lam : Fin d₁ → ℝ := hM₁psd.isHermitian.eigenvalues
      have hUU : U * Uᵀ = 1 := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hM₁psd.isHermitian.eigenvectorUnitary
      have hUUt : Uᵀ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self hM₁psd.isHermitian.eigenvectorUnitary
      have hM₁_spec : nk.M₁ = U * Matrix.diagonal lam * Uᵀ := by
        simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hM₁psd.isHermitian.spectral_theorem
      have hS_spec : S = U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ := by
        simp [S, posSemidefSqrt, U, lam, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial]
      set w := Uᵀ *ᵥ d
      have hUt_mulVec : ∀ v : Fin d₁ → ℝ, Uᵀ *ᵥ (U *ᵥ v) = v := fun v => by
        rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      have hU_dot : ∀ v : Fin d₁ → ℝ, (U *ᵥ v) ⬝ᵥ d = v ⬝ᵥ w := fun v => by
        calc (U *ᵥ v) ⬝ᵥ d = d ⬝ᵥ (U *ᵥ v) := dotProduct_comm _ _
          _ = (Uᵀ *ᵥ d) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = v ⬝ᵥ w := dotProduct_comm _ _
      have hM1_quad : ∀ v : Fin d₁ → ℝ, (U *ᵥ v) ⬝ᵥ (nk.M₁ *ᵥ (U *ᵥ v)) =
          v ⬝ᵥ (Matrix.diagonal lam *ᵥ v) := fun v => by
        calc (U *ᵥ v) ⬝ᵥ (nk.M₁ *ᵥ (U *ᵥ v))
            = (U *ᵥ v) ⬝ᵥ ((U * Matrix.diagonal lam * Uᵀ) *ᵥ (U *ᵥ v)) := by
              conv_lhs => rw [hM₁_spec]
          _ = (U *ᵥ v) ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ v)) := by
              simp only [← Matrix.mulVec_mulVec, hUt_mulVec]
          _ = (Uᵀ *ᵥ (U *ᵥ v)) ⬝ᵥ (Matrix.diagonal lam *ᵥ v) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = v ⬝ᵥ (Matrix.diagonal lam *ᵥ v) := by rw [hUt_mulVec]
      have hw0 : ∀ i, lam i = 0 → w i = 0 := by
        intro i hi
        have hM1u : (U *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (nk.M₁ *ᵥ (U *ᵥ Pi.single i 1)) = 0 := by
          rw [hM1_quad]
          simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, hi]
        have hud : (U *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ d = w i := by
          rw [hU_dot]; simp [dotProduct, Pi.single_apply]
        have hle := hcs (U *ᵥ Pi.single i 1)
        rw [hM1u, hud, mul_zero] at hle
        nlinarith [sq_nonneg (w i)]
      set zc : Fin d₁ → ℝ := fun i => if lam i = 0 then 0 else w i / (Real.sqrt m₂ * Real.sqrt (lam i))
      set z : Fin d₁ → ℝ := U *ᵥ zc
      have hz_norm : z ⬝ᵥ z ≤ 1 := by
        have hz_eq : z ⬝ᵥ z = zc ⬝ᵥ zc := by
          calc z ⬝ᵥ z = (U *ᵥ zc) ⬝ᵥ (U *ᵥ zc) := rfl
            _ = (Uᵀ *ᵥ (U *ᵥ zc)) ⬝ᵥ zc := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            _ = zc ⬝ᵥ zc := by rw [hUt_mulVec]
        rw [hz_eq]
        set v : Fin d₁ → ℝ := fun i => if lam i = 0 then 0 else w i / lam i
        have hsum : ∑ i, (if lam i = 0 then 0 else w i ^ 2 / lam i) = (U *ᵥ v) ⬝ᵥ d := by
          rw [hU_dot, dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : lam i = 0 <;> simp [v, hi]; ring
        have hM1u : (U *ᵥ v) ⬝ᵥ (nk.M₁ *ᵥ (U *ᵥ v)) = (U *ᵥ v) ⬝ᵥ d := by
          rw [hM1_quad, ← hsum]
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : lam i = 0
          · simp [v, hi]
          · simp [v, hi]; field_simp [hi]
        have hcs_u := hcs (U *ᵥ v)
        rw [hM1u] at hcs_u
        have hud_le : (U *ᵥ v) ⬝ᵥ d ≤ m₂ := by
          have hnn : 0 ≤ (U *ᵥ v) ⬝ᵥ d := by
            rw [← hsum]
            refine Finset.sum_nonneg fun i _ => ?_
            by_cases hi : lam i = 0
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              exact div_nonneg (sq_nonneg _) (hM₁psd.eigenvalues_nonneg i)
          by_cases h0 : (U *ᵥ v) ⬝ᵥ d = 0
          · linarith
          · have hpos : 0 < (U *ᵥ v) ⬝ᵥ d := lt_of_le_of_ne hnn (Ne.symm h0)
            nlinarith
        have hzc_eq : zc ⬝ᵥ zc = ((U *ᵥ v) ⬝ᵥ d) / m₂ := by
          rw [← hsum, dotProduct, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : lam i = 0
          · simp [zc, hi]
          · simp only [zc, hi, ↓reduceIte]
            have hlam_pos : 0 < lam i :=
              lt_of_le_of_ne (hM₁psd.eigenvalues_nonneg i) (Ne.symm hi)
            have hsm : Real.sqrt m₂ * Real.sqrt m₂ = m₂ := Real.mul_self_sqrt hm_pos.le
            have hsl : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
              Real.mul_self_sqrt hlam_pos.le
            have hsm_ne : Real.sqrt m₂ ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
            have hsl_ne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
            field_simp [hm_pos.ne', hlam_pos.ne', hsm_ne, hsl_ne]
            have : (Real.sqrt m₂ * Real.sqrt (lam i)) ^ 2 = m₂ * lam i := by
              rw [mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hlam_pos.le]
            nlinarith [this]
        rw [hzc_eq]
        exact (div_le_one hm_pos).mpr hud_le
      refine ⟨z, hz_norm, ?_⟩
      have hSz : Real.sqrt m₂ • (S *ᵥ z) = d := by
        rw [hS_spec]
        have h1 : Matrix.diagonal (fun i => Real.sqrt (lam i)) *ᵥ (Uᵀ *ᵥ z) =
            (Real.sqrt m₂)⁻¹ • w := by
          rw [hUt_mulVec]
          ext i
          simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
          by_cases hi : lam i = 0
          · simp [zc, hi, hw0 i hi]
          · simp only [zc, hi, ↓reduceIte]
            have hlam_pos : 0 < lam i :=
              lt_of_le_of_ne (hM₁psd.eigenvalues_nonneg i) (Ne.symm hi)
            field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hlam_pos).ne']
        calc Real.sqrt m₂ • ((U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ) *ᵥ z)
            = Real.sqrt m₂ • (U *ᵥ (Matrix.diagonal (fun i => Real.sqrt (lam i)) *ᵥ (Uᵀ *ᵥ z))) := by
              simp only [← Matrix.mulVec_mulVec]
          _ = Real.sqrt m₂ • (U *ᵥ ((Real.sqrt m₂)⁻¹ • w)) := by rw [h1]
          _ = U *ᵥ w := by
              rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hm_pos).ne',
                one_smul]
          _ = d := by simp [w, Matrix.mulVec_mulVec, hUU]
      ext i
      have hi := congrFun hSz i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d] at hi ⊢
      have hEq : Real.sqrt (nk.M₂ 0 0) * (posSemidefSqrt nk.hM₁ *ᵥ z) i = Y i 0 - nk.c1 i 0 := hi
      linarith
  · rintro ⟨z, hz, hYeq⟩ u t
    have hd_eq : d = Real.sqrt m₂ • (S *ᵥ z) := by
      ext i
      have hi := congrFun hYeq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d] at hi ⊢
      have hEq : Y i 0 = nk.c1 i 0 + Real.sqrt m₂ * (S *ᵥ z) i := hi
      linarith
    have hM1_eq : u ⬝ᵥ (nk.M₁ *ᵥ u) = (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by
      rw [← hSsq]
      calc u ⬝ᵥ ((S * S) *ᵥ u) = u ⬝ᵥ (S *ᵥ (S *ᵥ u)) := by rw [← Matrix.mulVec_mulVec]
        _ = (Sᵀ *ᵥ u) ⬝ᵥ (S *ᵥ u) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by rw [hSsym]
    have hud_eq : u ⬝ᵥ d = Real.sqrt m₂ * ((S *ᵥ u) ⬝ᵥ z) := by
      rw [hd_eq, dotProduct_smul, smul_eq_mul]
      congr 1
      calc u ⬝ᵥ (S *ᵥ z) = (Sᵀ *ᵥ u) ⬝ᵥ z := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (S *ᵥ u) ⬝ᵥ z := by rw [hSsym]
    set v := S *ᵥ u
    have hcs : (v ⬝ᵥ z) ^ 2 ≤ v ⬝ᵥ v := by
      have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      nlinarith [dotProduct_sq_le_mul v z]
    rw [hM1_eq, hud_eq]
    have hsm : Real.sqrt m₂ ^ 2 = m₂ := Real.sq_sqrt hm₂_nn
    have h2 : (t * Real.sqrt m₂ + v ⬝ᵥ z) ^ 2 + (v ⬝ᵥ v - (v ⬝ᵥ z) ^ 2) =
        v ⬝ᵥ v + 2 * t * Real.sqrt m₂ * (v ⬝ᵥ z) + m₂ * t ^ 2 := by
      nlinarith [hsm]
    nlinarith [sq_nonneg (t * Real.sqrt m₂ + v ⬝ᵥ z)]

/-- Step 2 of Appendix A: `A = σ (2 - ℓ₁ - ℓ₂) - x y ≤ σ`. -/
lemma step2_A_le_sigma {σ l1 l2 : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hα : 0 ≤ 1 - l1 - σ ^ 2 * l2) (hm2 : 0 ≤ 1 - l2 - σ ^ 2 * l1) :
    σ * (2 - l1 - l2) - Real.sqrt (1 - l1 - σ ^ 2 * l2) * Real.sqrt (1 - l2 - σ ^ 2 * l1) ≤ σ := by
  set s := σ ^ 2
  set x := Real.sqrt (1 - l1 - s * l2)
  set y := Real.sqrt (1 - l2 - s * l1)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = 1 - l1 - s * l2 := Real.sq_sqrt hα
  have hy2 : y ^ 2 = 1 - l2 - s * l1 := Real.sq_sqrt hm2
  have hs0 : 0 ≤ s := sq_nonneg σ
  have hs1 : s < 1 := by nlinarith
  have h1ps : 0 < 1 + s := by linarith
  have hsum : (1 + s) * (2 - l1 - l2) = 2 * s + x ^ 2 + y ^ 2 := by linarith
  have hxy_bnd1 : x ^ 2 ≤ 1 - s + s * y ^ 2 := by
    have : 1 - s + s * y ^ 2 - x ^ 2 = (1 - s ^ 2) * l1 := by
      have : s * y ^ 2 = s * (1 - l2 - s * l1) := by rw [hy2]
      linarith
    have h1s2 : 0 ≤ 1 - s ^ 2 := by nlinarith
    nlinarith
  have hxy_bnd2 : y ^ 2 ≤ 1 - s + s * x ^ 2 := by
    have : 1 - s + s * x ^ 2 - y ^ 2 = (1 - s ^ 2) * l2 := by
      have : s * x ^ 2 = s * (1 - l1 - s * l2) := by rw [hx2]
      linarith
    have h1s2 : 0 ≤ 1 - s ^ 2 := by nlinarith
    nlinarith
  have hdiff_sq : (x - y) ^ 2 ≤ 1 - s := by
    have hstep : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ≤ a → a ^ 2 ≤ 1 - s + s * b ^ 2 →
        (a - b) ^ 2 ≤ 1 - s := by
      intro a b ha hb hba hab
      have h1ms : 0 ≤ 1 - s := by linarith
      have hr : a ≤ b + Real.sqrt (1 - s) := by
        have hsq : a ^ 2 ≤ (b + Real.sqrt (1 - s)) ^ 2 := by
          have hsr : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt h1ms
          have hsr0 : 0 ≤ Real.sqrt (1 - s) := Real.sqrt_nonneg _
          nlinarith [sq_nonneg b]
        nlinarith [Real.sqrt_nonneg (1 - s)]
      have hsub : 0 ≤ a - b := by linarith
      have hsub_le : a - b ≤ Real.sqrt (1 - s) := by linarith
      calc (a - b) ^ 2 ≤ Real.sqrt (1 - s) ^ 2 := by nlinarith
        _ = 1 - s := Real.sq_sqrt h1ms
    rcases le_total y x with hyx | hxy
    · exact hstep x y hx0 hy0 hyx hxy_bnd1
    · have := hstep y x hy0 hx0 hxy hxy_bnd2
      linarith [show (x - y) ^ 2 = (y - x) ^ 2 by ring]
  have h2σ : 2 * σ ≤ 1 + s := by nlinarith [sq_nonneg (1 - σ)]
  have hA_mul : (1 + s) * (σ * (2 - l1 - l2) - x * y) ≤ σ * (1 + s) := by
    have h1 : (1 + s) * (σ * (2 - l1 - l2) - x * y) =
        σ * (2 * s + x ^ 2 + y ^ 2) - (1 + s) * (x * y) := by
      linear_combination σ * hsum
    rw [h1]
    have hxy_nn : 0 ≤ x * y := mul_nonneg hx0 hy0
    nlinarith
  nlinarith

/-- Helper derivative for `t ↦ √(a - b * t)`. -/
lemma hasDerivAt_sqrt_sub_mul (a b t : ℝ) (hpos : 0 < a - b * t) :
    HasDerivAt (fun u => Real.sqrt (a - b * u)) (-b / (2 * Real.sqrt (a - b * t))) t := by
  have h1 : HasDerivAt (fun u => a - b * u) (-b) t := by
    have hconst : HasDerivAt (fun _ : ℝ => a) (0 : ℝ) t := hasDerivAt_const t a
    have hmul : HasDerivAt (fun u : ℝ => b * u) b t := by simpa using (hasDerivAt_id t).const_mul b
    have hsub : HasDerivAt (fun u : ℝ => a - b * u) (0 - b) t := hconst.sub hmul
    rwa [zero_sub] at hsub
  exact h1.sqrt hpos.ne'

/-- Step 3 of Appendix A: monotonicity of `A_+² + B_+²` in `ℓ₂` and evaluation at the
endpoint `l2_bar = min((1 - l1)/s, 1 - s l1)`. -/
lemma step3_AB_sq_le {σ l1 l2 : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hα : 0 < 1 - l1 - σ ^ 2 * l2) (hm2 : 0 ≤ 1 - l2 - σ ^ 2 * l1) :
    let s := σ ^ 2
    let x := Real.sqrt (1 - l1 - s * l2)
    let y := Real.sqrt (1 - l2 - s * l1)
    let A := σ * (2 - l1 - l2) - x * y
    let B := (σ * x - y) * Real.sqrt (l1 / (1 - s * l2))
    (max A 0) ^ 2 + (max B 0) ^ 2 ≤ deltaSigma σ ^ 2 := by
  intro s x y A B
  have hs0 : 0 < s := sq_pos_of_pos hσ0
  have hs1 : s < 1 := by nlinarith
  have h1ps : 0 < 1 + s := by linarith
  have hl1_le1 : l1 ≤ 1 := by nlinarith
  set l2bar := min ((1 - l1) / s) (1 - s * l1)
  have hl2_le_bar : l2 ≤ l2bar := by
    refine le_min ?_ (by linarith)
    rw [le_div_iff₀ hs0]; linarith
  let xf : ℝ → ℝ := fun t => Real.sqrt (1 - l1 - s * t)
  let yf : ℝ → ℝ := fun t => Real.sqrt (1 - s * l1 - 1 * t)
  have hyf_eq : ∀ t, yf t = Real.sqrt (1 - t - s * l1) := fun t => by
    simp only [yf, one_mul]; congr 1; ring
  let Af : ℝ → ℝ := fun t => σ * (2 - l1 - t) - xf t * yf t
  let Df : ℝ → ℝ := fun t => σ * xf t - yf t
  have hxf_cont : Continuous xf :=
    Continuous.sqrt (continuous_const.sub (continuous_const.mul continuous_id))
  have hyf_cont : Continuous yf :=
    Continuous.sqrt (continuous_const.sub (continuous_const.mul continuous_id))
  have hDf_cont : Continuous Df := (continuous_const.mul hxf_cont).sub hyf_cont
  -- Show Af is monotone on [l2, l2bar]
  have hAf_mono : Af l2 ≤ Af l2bar := by
    by_cases heq : l2 = l2bar
    · rw [heq]
    · have hlt : l2 < l2bar := lt_of_le_of_ne hl2_le_bar heq
      have hcont : ContinuousOn Af (Set.Icc l2 l2bar) :=
        ((continuous_const.mul (continuous_const.sub continuous_id)).sub (hxf_cont.mul hyf_cont)).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo l2 l2bar, ∃ d, HasDerivAt Af d t ∧ 0 ≤ d := by
        intro t ⟨_, ht2⟩
        have htx : 0 < 1 - l1 - s * t := by
          have : t < (1 - l1) / s := lt_of_lt_of_le ht2 (min_le_left _ _)
          have := (lt_div_iff₀ hs0).mp this; linarith
        have hty : 0 < 1 - s * l1 - 1 * t := by
          have : t < 1 - s * l1 := lt_of_lt_of_le ht2 (min_le_right _ _); linarith
        have hdx := hasDerivAt_sqrt_sub_mul (1 - l1) s t htx
        have hdy := hasDerivAt_sqrt_sub_mul (1 - s * l1) 1 t hty
        have hlin : HasDerivAt (fun u => σ * (2 - l1 - u)) (-σ) t := by
          simpa using ((hasDerivAt_const t (2 - l1)).sub (hasDerivAt_id t)).const_mul σ
        refine ⟨_, hlin.sub (hdx.mul hdy), ?_⟩
        have hxt_pos : 0 < xf t := Real.sqrt_pos.mpr htx
        have hyt_pos : 0 < yf t := Real.sqrt_pos.mpr hty
        have hamgm : σ ≤ s * yf t / (2 * xf t) + xf t / (2 * yf t) := by
          have hsq : 0 ≤ (σ * yf t - xf t) ^ 2 := sq_nonneg _
          have hden : 0 < 2 * xf t * yf t := by positivity
          rw [← sub_nonneg]
          have heq' : s * yf t / (2 * xf t) + xf t / (2 * yf t) - σ =
              (σ * yf t - xf t) ^ 2 / (2 * xf t * yf t) := by
            field_simp [hxt_pos.ne', hyt_pos.ne']
            simp only [s]; ring
          rw [heq']; exact div_nonneg hsq hden.le
        have hsimp : -σ - (-s / (2 * xf t) * yf t + xf t * (-1 / (2 * yf t))) =
            s * yf t / (2 * xf t) + xf t / (2 * yf t) - σ := by ring
        linarith
      exact monotoneOn_of_deriv_nonneg (convex_Icc l2 l2bar) hcont
        (fun t ht => by
          rw [interior_Icc] at ht
          obtain ⟨d, hd, _⟩ := hderiv t ht
          exact hd.differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          obtain ⟨d, hd, hd0⟩ := hderiv t ht
          rw [hd.deriv]; exact hd0)
        (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le
  -- Derivative helper for Df when Df t > 0
  have hDf_deriv : ∀ t, t < l2bar → 0 < Df t →
      ∃ d, HasDerivAt Df d t ∧ 0 ≤ d := by
    intro t ht2 hDt_pos
    have htx : 0 < 1 - l1 - s * t := by
      have : t < (1 - l1) / s := lt_of_lt_of_le ht2 (min_le_left _ _)
      have := (lt_div_iff₀ hs0).mp this; linarith
    have hty : 0 < 1 - s * l1 - 1 * t := by
      have : t < 1 - s * l1 := lt_of_lt_of_le ht2 (min_le_right _ _); linarith
    have hdx := hasDerivAt_sqrt_sub_mul (1 - l1) s t htx
    have hdy := hasDerivAt_sqrt_sub_mul (1 - s * l1) 1 t hty
    refine ⟨_, (hdx.const_mul σ).sub hdy, ?_⟩
    have hxt_pos : 0 < xf t := Real.sqrt_pos.mpr htx
    have hyt_pos : 0 < yf t := Real.sqrt_pos.mpr hty
    have hcomp : σ * s * yf t < xf t := by
      have : σ * (σ * xf t) > σ * yf t := by nlinarith
      have : s * xf t < xf t := by nlinarith
      nlinarith [show s = σ ^ 2 from rfl]
    have heq' : σ * (-s / (2 * xf t)) - (-1 / (2 * yf t)) =
        (xf t - σ * s * yf t) / (2 * xf t * yf t) := by
      field_simp [hxt_pos.ne', hyt_pos.ne']; ring
    rw [heq']
    exact div_nonneg (by linarith) (by positivity)
  -- Show max (Df l2) 0 ≤ max (Df l2bar) 0
  have hDf_mono : max (Df l2) 0 ≤ max (Df l2bar) 0 := by
    by_cases hDpos : Df l2 ≤ 0
    · rw [max_eq_right hDpos]; exact le_max_right _ _
    · push Not at hDpos
      suffices hle : Df l2 ≤ Df l2bar by exact max_le_max hle le_rfl
      by_cases heq : l2 = l2bar
      · rw [heq]
      · have hlt : l2 < l2bar := lt_of_le_of_ne hl2_le_bar heq
        have hD_always_pos : ∀ t ∈ Set.Icc l2 l2bar, 0 < Df t := by
          by_contra hnot
          push Not at hnot
          set S0 := Set.Icc l2 l2bar ∩ Df ⁻¹' Set.Iic 0
          have hS0_ne : S0.Nonempty := by
            rcases hnot with ⟨t, ht, hle⟩; exact ⟨t, ht, hle⟩
          have hS0_comp : IsCompact S0 :=
            isCompact_Icc.of_isClosed_subset
              (isClosed_Icc.inter (isClosed_Iic.preimage hDf_cont)) Set.inter_subset_left
          obtain ⟨t0, ht0_mem, ht0_min⟩ := hS0_comp.exists_isMinOn hS0_ne continuousOn_id
          have ht0_gt : l2 < t0 := by
            rcases eq_or_lt_of_le ht0_mem.1.1 with rfl | hgt
            · have : Df l2 ≤ 0 := ht0_mem.2; linarith
            · exact hgt
          have hmono_t0 : Df l2 ≤ Df t0 := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc l2 t0) hDf_cont.continuousOn ?_ ?_
              (Set.left_mem_Icc.mpr ht0_gt.le) (Set.right_mem_Icc.mpr ht0_gt.le) ht0_gt.le
            · intro t ht
              rw [interior_Icc] at ht
              have hDt : 0 < Df t := by
                by_contra hle; push Not at hle
                have ht_mem : t ∈ S0 := ⟨⟨ht.1.le, le_trans ht.2.le ht0_mem.1.2⟩, hle⟩
                have hmin_t : t0 ≤ t := ht0_min ht_mem
                linarith [ht.2]
              obtain ⟨d, hd, _⟩ := hDf_deriv t (lt_of_lt_of_le ht.2 ht0_mem.1.2) hDt
              exact hd.differentiableAt.differentiableWithinAt
            · intro t ht
              rw [interior_Icc] at ht
              have hDt : 0 < Df t := by
                by_contra hle; push Not at hle
                have ht_mem : t ∈ S0 := ⟨⟨ht.1.le, le_trans ht.2.le ht0_mem.1.2⟩, hle⟩
                have hmin_t : t0 ≤ t := ht0_min ht_mem
                linarith [ht.2]
              obtain ⟨d, hd, hd0⟩ := hDf_deriv t (lt_of_lt_of_le ht.2 ht0_mem.1.2) hDt
              rw [hd.deriv]; exact hd0
          have : Df t0 ≤ 0 := ht0_mem.2
          linarith
        refine monotoneOn_of_deriv_nonneg (convex_Icc l2 l2bar) hDf_cont.continuousOn ?_ ?_
          (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le
        · intro t ht
          rw [interior_Icc] at ht
          obtain ⟨d, hd, _⟩ := hDf_deriv t ht.2 (hD_always_pos t ⟨ht.1.le, ht.2.le⟩)
          exact hd.differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          obtain ⟨d, hd, hd0⟩ := hDf_deriv t ht.2 (hD_always_pos t ⟨ht.1.le, ht.2.le⟩)
          rw [hd.deriv]; exact hd0
  -- Combine A and B monotonicity
  have h1sl2bar_pos : 0 < 1 - s * l2bar := by
    have : l2bar ≤ 1 - s * l1 := min_le_right _ _
    have hden : 0 < 1 - s + s ^ 2 * l1 := denom_pos hs1 hl1
    nlinarith
  have h1sl2_pos : 0 < 1 - s * l2 := by linarith
  have hrat_mono : Real.sqrt (l1 / (1 - s * l2)) ≤ Real.sqrt (l1 / (1 - s * l2bar)) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left hl1 h1sl2bar_pos (by nlinarith)
  have hA_eq : A = Af l2 := by simp only [A, Af, xf, hyf_eq, x, y]
  have hA_le : max A 0 ≤ max (Af l2bar) 0 := by rw [hA_eq]; exact max_le_max hAf_mono le_rfl
  have hB_le : max B 0 ≤ max (Df l2bar) 0 * Real.sqrt (l1 / (1 - s * l2bar)) := by
    have hB_eq : max B 0 = max (Df l2) 0 * Real.sqrt (l1 / (1 - s * l2)) := by
      simp only [B, Df, xf, hyf_eq, x, y]
      have hsr : 0 ≤ Real.sqrt (l1 / (1 - s * l2)) := Real.sqrt_nonneg _
      rw [max_mul_of_nonneg _ _ hsr, zero_mul]
    rw [hB_eq]
    exact mul_le_mul hDf_mono hrat_mono (Real.sqrt_nonneg _) (le_max_right _ _)
  have hsq_le : (max A 0) ^ 2 + (max B 0) ^ 2 ≤
      (max (Af l2bar) 0) ^ 2 + (max (Df l2bar) 0 * Real.sqrt (l1 / (1 - s * l2bar))) ^ 2 := by
    have h1 : 0 ≤ max A 0 := le_max_right _ _
    have h2 : 0 ≤ max B 0 := le_max_right _ _
    nlinarith
  refine le_trans hsq_le ?_
  by_cases hsplit : l1 ≤ 1 / (1 + s)
  · have hbar_eq : l2bar = 1 - s * l1 := by
      apply min_eq_right
      rw [le_div_iff₀ hs0]
      have : (1 + s) * l1 ≤ 1 := by
        have := (le_div_iff₀' h1ps).mp hsplit; linarith
      nlinarith
    have hyf_bar : yf l2bar = 0 := by rw [hyf_eq, hbar_eq]; simp
    have hxf_sq : xf l2bar ^ 2 = (1 - s) * (1 - (1 + s) * l1) := by
      have hnn : 0 ≤ 1 - l1 - s * l2bar := by
        rw [hbar_eq]
        have : (1 + s) * l1 ≤ 1 := by
          have := (le_div_iff₀' h1ps).mp hsplit; linarith
        nlinarith
      simp only [xf]; rw [Real.sq_sqrt hnn, hbar_eq]; ring
    have hAf_bar : Af l2bar = σ * (1 - (1 - s) * l1) := by
      simp only [Af]; rw [hyf_bar, mul_zero, sub_zero, hbar_eq]; ring
    have hAf_nn : 0 ≤ Af l2bar := by
      rw [hAf_bar]
      have : (1 - s) * l1 ≤ 1 := by nlinarith only [hs0, hs1, hl1, hl1_le1]
      exact mul_nonneg hσ0.le (by linarith)
    have hDf_bar : Df l2bar = σ * xf l2bar := by simp [Df, hyf_bar]
    have hDf_nn : 0 ≤ Df l2bar := by rw [hDf_bar]; exact mul_nonneg hσ0.le (Real.sqrt_nonneg _)
    have h1sl2bar_eq : 1 - s * l2bar = 1 - s + s ^ 2 * l1 := by rw [hbar_eq]; ring
    have hval_eq : (max (Af l2bar) 0) ^ 2 +
        (max (Df l2bar) 0 * Real.sqrt (l1 / (1 - s * l2bar))) ^ 2 = fS s l1 := by
      rw [max_eq_left hAf_nn, max_eq_left hDf_nn, hAf_bar, hDf_bar, h1sl2bar_eq]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hl1 (denom_pos hs1 hl1).le)]
      have hsq : xf l2bar ^ 2 = (1 - s) * (1 - (1 + s) * l1) := hxf_sq
      rw [mul_pow, hsq]
      unfold fS psiS
      simp only [s]; ring
    rw [hval_eq]
    have hle := sqrt_fS_le_deltaSigma hσ0.le hσ1 hl1 hsplit
    have hf_nn : 0 ≤ fS s l1 := fS_nonneg hs0.le hs1 hl1 hsplit
    have hδ_nn : 0 ≤ deltaSigma σ := le_trans hσ0.le (le_deltaSigma σ)
    calc fS s l1 = Real.sqrt (fS s l1) ^ 2 := (Real.sq_sqrt hf_nn).symm
      _ ≤ deltaSigma σ ^ 2 := by nlinarith [Real.sqrt_nonneg (fS s l1)]
  · push Not at hsplit
    have hbar_eq : l2bar = (1 - l1) / s := by
      apply min_eq_left
      rw [div_le_iff₀ hs0]
      have : 1 < (1 + s) * l1 := by
        have := (div_lt_iff₀' h1ps).mp hsplit; linarith
      nlinarith
    have hxf_bar : xf l2bar = 0 := by
      simp only [xf, hbar_eq]
      rw [mul_div_cancel₀ _ hs0.ne', sub_self, Real.sqrt_zero]
    have hDf_bar : Df l2bar ≤ 0 := by
      simp only [Df, hxf_bar, mul_zero, zero_sub]
      linarith [Real.sqrt_nonneg (1 - s * l1 - 1 * l2bar)]
    have hAf_le_σ : Af l2bar ≤ σ := by
      have hbar_nn : 0 ≤ l2bar := le_trans hl2 hl2_le_bar
      have hα_bar : 0 ≤ 1 - l1 - s * l2bar := by
        rw [hbar_eq, mul_div_cancel₀ _ hs0.ne', sub_self]
      have hm2_bar : 0 ≤ 1 - l2bar - s * l1 := by
        have : l2bar ≤ 1 - s * l1 := min_le_right _ _; linarith
      have h1 := step2_A_le_sigma hσ0.le hσ1 hl1 hbar_nn hα_bar hm2_bar
      simpa only [Af, xf, hyf_eq, s] using h1
    rw [max_eq_right hDf_bar, zero_mul, zero_pow two_ne_zero, add_zero]
    have hmax_le : max (Af l2bar) 0 ≤ σ := max_le hAf_le_σ hσ0.le
    have hδ_ge : σ ≤ deltaSigma σ := le_deltaSigma σ
    have h1 : 0 ≤ max (Af l2bar) 0 := le_max_right _ _
    nlinarith only [hmax_le, hδ_ge, h1, hσ0]

/-- Pure 2D scalar core of Step 1 (Appendix A): bounds the reduced support function by `δ(σ)`. -/
lemma step1_two_dim_bound {σ l1 l2 p0 r κ ν ww : ℝ}
    (hσ_pos : 0 < σ) (hσ1 : σ < 1)
    (hl1_nn : 0 ≤ l1) (hl2_nn : 0 ≤ l2) (hν_nn : 0 ≤ ν)
    (hkn_sq : κ ^ 2 + ν ^ 2 = 1) (hww : ww ≤ 1) (hwr_nn : 0 ≤ ww - r)
    (hα_nn : 0 ≤ 1 - l1 - σ ^ 2 * l2) (hm2_nn : 0 ≤ 1 - l2 - σ ^ 2 * l1)
    (hL1_det : p0 ^ 2 ≤ l1 * r) (hM1_det : p0 ^ 2 ≤ (1 - l1 - σ ^ 2 * l2) * (ww - r)) :
    σ * ((2 - l1 - l2) * κ - ν * p0) -
      Real.sqrt ((1 - l2 - σ ^ 2 * l1) * (κ ^ 2 * (1 - l1 - σ ^ 2 * l2) - 2 * κ * ν * p0 + ν ^ 2 * (ww - r))) ≤
    deltaSigma σ := by
  set s := σ ^ 2
  have hs0 : 0 ≤ s := sq_nonneg σ
  have hs1 : s < 1 := by nlinarith
  set α := 1 - l1 - s * l2
  set m₂ := 1 - l2 - s * l1
  have hl1_le1 : l1 ≤ 1 := by have : 0 ≤ s * l2 := mul_nonneg hs0 hl2_nn; linarith
  have hl2_le1 : l2 ≤ 1 := by have : 0 ≤ s * l1 := mul_nonneg hs0 hl1_nn; linarith
  have hM1_det1 : p0 ^ 2 ≤ α * (1 - r) := by nlinarith [hα_nn, hww]
  by_cases hα0 : α = 0
  · have hp0 : p0 = 0 := by rw [hα0, zero_mul] at hM1_det1; nlinarith [sq_nonneg p0]
    have h2ll : 2 - l1 - l2 = 1 - (1 - s) * l2 := by linarith [show α = 1 - l1 - s * l2 from rfl]
    have h1msl2_le : 1 - (1 - s) * l2 ≤ 1 := by nlinarith
    have h1msl2_nn : 0 ≤ 1 - (1 - s) * l2 := by nlinarith
    have hκ_le : κ ≤ 1 := by nlinarith [sq_nonneg ν]
    have hκ_ge : -1 ≤ κ := by nlinarith [sq_nonneg ν]
    have hsr_nn : 0 ≤ Real.sqrt (m₂ * (κ ^ 2 * α - 2 * κ * ν * p0 + ν ^ 2 * (ww - r))) :=
      Real.sqrt_nonneg _
    rw [hp0, mul_zero, sub_zero, h2ll]
    have h1 : σ * ((1 - (1 - s) * l2) * κ) ≤ σ := by
      have : (1 - (1 - s) * l2) * κ ≤ 1 := by nlinarith
      nlinarith
    have h2 : σ * ((1 - (1 - s) * l2) * κ) -
        Real.sqrt (m₂ * (κ ^ 2 * α - 2 * κ * ν * 0 + ν ^ 2 * (ww - r))) ≤ σ := by
      have hsr0 : 0 ≤ Real.sqrt (m₂ * (κ ^ 2 * α - 2 * κ * ν * 0 + ν ^ 2 * (ww - r))) :=
        Real.sqrt_nonneg _
      linarith
    exact le_trans h2 (le_deltaSigma σ)
  · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
    set x := Real.sqrt α
    set y := Real.sqrt m₂
    have hx_pos : 0 < x := Real.sqrt_pos.mpr hα_pos
    have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
    have hx_sq : x ^ 2 = α := Real.sq_sqrt hα_pos.le
    have hy_sq : y ^ 2 = m₂ := Real.sq_sqrt hm2_nn
    set t := -ν * p0
    have hwr_ge : p0 ^ 2 / α ≤ ww - r := (div_le_iff₀ hα_pos).mpr (by linarith)
    have hquad_ge : (κ * x + t / x) ^ 2 ≤ κ ^ 2 * α - 2 * κ * ν * p0 + ν ^ 2 * (ww - r) := by
      have hsq : (κ * x + t / x) ^ 2 = κ ^ 2 * α - 2 * κ * ν * p0 + ν ^ 2 * (p0 ^ 2 / α) := by
        simp only [t]
        have hx2 : x ^ 2 = α := hx_sq
        field_simp [hx_pos.ne', hα_pos.ne']
        calc (κ * x ^ 2 + -(ν * p0)) ^ 2 * α
            = (κ * α - ν * p0) ^ 2 * α := by rw [hx2]; ring
          _ = x ^ 2 * (κ * α * (κ * α - ν * p0 * 2) + ν ^ 2 * p0 ^ 2) := by rw [hx2]; ring
      rw [hsq]; nlinarith only [hwr_ge, sq_nonneg ν]
    have hRu_ge : y * |κ * x + t / x| ≤
        Real.sqrt (m₂ * (κ ^ 2 * α - 2 * κ * ν * p0 + ν ^ 2 * (ww - r))) := by
      have h1 : (y * |κ * x + t / x|) ^ 2 ≤ m₂ * (κ ^ 2 * α - 2 * κ * ν * p0 + ν ^ 2 * (ww - r)) := by
        rw [mul_pow, hy_sq, sq_abs]
        exact mul_le_mul_of_nonneg_left hquad_ge hm2_nn
      have h2 : 0 ≤ y * |κ * x + t / x| := mul_nonneg hy_nn (abs_nonneg _)
      have h3 : 0 ≤ m₂ * (κ ^ 2 * α - 2 * κ * ν * p0 + ν ^ 2 * (ww - r)) :=
        le_trans (sq_nonneg _) h1
      nlinarith [Real.sq_sqrt h3, Real.sqrt_nonneg (m₂ * (κ ^ 2 * α - 2 * κ * ν * p0 + ν ^ 2 * (ww - r)))]
    have hΦ_le : σ * ((2 - l1 - l2) * κ - ν * p0) -
        Real.sqrt (m₂ * (κ ^ 2 * α - 2 * κ * ν * p0 + ν ^ 2 * (ww - r))) ≤
        σ * (2 - l1 - l2) * κ + σ * t - y * |κ * x + t / x| := by
      have : σ * ((2 - l1 - l2) * κ - ν * p0) = σ * (2 - l1 - l2) * κ + σ * t := by
        simp only [t]; ring
      linarith
    refine le_trans hΦ_le ?_
    have h1sl2_pos : 0 < 1 - s * l2 := by linarith [show α = 1 - l1 - s * l2 from rfl]
    have hp0_sq_le : p0 ^ 2 ≤ α * (l1 / (1 - s * l2)) := by
      have h1 : p0 ^ 2 * (α + l1) ≤ α * l1 := by
        have h2 : α * p0 ^ 2 ≤ α * (l1 * r) := mul_le_mul_of_nonneg_left hL1_det hα_pos.le
        nlinarith [hM1_det1]
      have hsum : α + l1 = 1 - s * l2 := by simp only [α]; ring
      rw [hsum] at h1
      rw [mul_div_assoc', le_div_iff₀ h1sl2_pos]; linarith
    have hp0_le_1 : |p0| ≤ 1 := by
      have hr_le : r ≤ 1 := by linarith only [hww, hwr_nn]
      have h1 : l1 * r ≤ 1 := by nlinarith only [hl1_nn, hl1_le1, hr_le]
      have h2 : p0 ^ 2 ≤ 1 := le_trans hL1_det h1
      nlinarith only [h2, sq_abs p0]
    rcases le_or_gt κ 0 with hκ_le | hκ_pos
    · have h2ll_nn : 0 ≤ 2 - l1 - l2 := by linarith only [hl1_le1, hl2_le1]
      have h1 : σ * (2 - l1 - l2) * κ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hσ_pos.le h2ll_nn) hκ_le
      have h2 : t ≤ 1 := by
        have hν_le : ν ≤ 1 := by nlinarith only [hkn_sq, hν_nn, sq_nonneg κ]
        have h3 : t ≤ ν * |p0| := by simp only [t]; nlinarith only [hν_nn, neg_le_abs p0]
        nlinarith only [h3, hν_nn, hν_le, hp0_le_1, abs_nonneg p0]
      have h3 : 0 ≤ y * |κ * x + t / x| := mul_nonneg hy_nn (abs_nonneg _)
      have h4 : σ * (2 - l1 - l2) * κ + σ * t - y * |κ * x + t / x| ≤ σ := by
        nlinarith only [h1, h2, h3, hσ_pos]
      exact le_trans h4 (le_deltaSigma σ)
    · have hA_le_σ : σ * (2 - l1 - l2) - x * y ≤ σ :=
        step2_A_le_sigma hσ_pos.le hσ1 hl1_nn hl2_nn hα_pos.le hm2_nn
      have h1msl2_le : 1 - (1 - s) * l2 ≤ 1 := by
        have : 0 ≤ (1 - s) * l2 := mul_nonneg (by linarith only [hs1]) hl2_nn
        linarith only [this]
      have h1msl2_nn : 0 ≤ 1 - (1 - s) * l2 := by
        have : 0 ≤ s * l2 := mul_nonneg hs0 hl2_nn
        linarith only [hl2_le1, this]
      rcases le_or_gt t 0 with ht_le | ht_pos
      · have hκ_le : κ ≤ 1 := by nlinarith only [hkn_sq, hκ_pos, sq_nonneg ν]
        have hσ_term_le : σ * (1 - (1 - s) * l2) * κ ≤ σ := by
          have h1 : σ * (1 - (1 - s) * l2) ≤ σ := by nlinarith only [hσ_pos, h1msl2_le]
          have h2 : 0 ≤ σ * (1 - (1 - s) * l2) := mul_nonneg hσ_pos.le h1msl2_nn
          nlinarith only [h1, h2, hκ_pos, hκ_le]
        rcases le_or_gt (κ * x + t / x) 0 with hneg | hpos
        · rw [abs_of_nonpos hneg]
          have ht_le_kx2 : t + κ * x ^ 2 ≤ 0 := by
            have hmul := mul_nonpos_of_nonpos_of_nonneg hneg hx_pos.le
            have hcalc : (κ * x + t / x) * x = κ * x ^ 2 + t := by field_simp [hx_pos.ne']
            linarith only [hmul, hcalc]
          have hval : σ * (2 - l1 - l2) * κ + σ * t - y * -(κ * x + t / x) ≤
              σ * (1 - (1 - s) * l2) * κ := by
            have hslope : 0 ≤ σ + y / x := add_nonneg hσ_pos.le (div_nonneg hy_nn hx_pos.le)
            have hdiff : (σ * (2 - l1 - l2) * κ + σ * t - y * -(κ * x + t / x)) -
                σ * (1 - (1 - s) * l2) * κ = (σ + y / x) * (t + κ * x ^ 2) := by
              have h3 : x ^ 2 = 2 - l1 - l2 - (1 - (1 - s) * l2) := by
                rw [hx_sq]; simp only [α]; ring
              field_simp [hx_pos.ne']
              rw [h3]; ring
            have hprod : (σ + y / x) * (t + κ * x ^ 2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hslope ht_le_kx2
            linarith only [hdiff, hprod]
          linarith only [hval, hσ_term_le, le_deltaSigma σ]
        · rw [abs_of_pos hpos]
          have hlin : σ * (2 - l1 - l2) * κ + σ * t - y * (κ * x + t / x) =
              (σ * (2 - l1 - l2) - x * y) * κ + (σ - y / x) * t := by ring
          rw [hlin]
          by_cases hslope : 0 ≤ σ - y / x
          · have h1 : (σ - y / x) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hslope ht_le
            have h2 : (σ * (2 - l1 - l2) - x * y) * κ ≤ σ := by
              nlinarith only [hA_le_σ, hκ_pos, hκ_le, hσ_pos]
            linarith only [h1, h2, le_deltaSigma σ]
          · push Not at hslope
            have ht_ge : 0 < t + κ * x ^ 2 := by
              have hmul := mul_pos hpos hx_pos
              have hcalc : (κ * x + t / x) * x = κ * x ^ 2 + t := by field_simp [hx_pos.ne']
              linarith only [hmul, hcalc]
            have hval : (σ * (2 - l1 - l2) - x * y) * κ + (σ - y / x) * t ≤
                σ * (1 - (1 - s) * l2) * κ := by
              have hdiff : ((σ * (2 - l1 - l2) - x * y) * κ + (σ - y / x) * t) -
                  σ * (1 - (1 - s) * l2) * κ = (σ - y / x) * (t + κ * x ^ 2) := by
                have h3 : x ^ 2 = 1 - l1 - s * l2 := hx_sq
                field_simp [hx_pos.ne']
                linear_combination -σ * x * κ * h3
              have hprod : (σ - y / x) * (t + κ * x ^ 2) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hslope.le ht_ge.le
              linarith only [hdiff, hprod]
            linarith only [hval, hσ_term_le, le_deltaSigma σ]
      · have hpos : 0 < κ * x + t / x := by positivity
        rw [abs_of_pos hpos]
        set Aval := σ * (2 - l1 - l2) - x * y
        set Bval := (σ * x - y) * Real.sqrt (l1 / (1 - s * l2))
        have h1 : σ * (2 - l1 - l2) * κ + σ * t - y * (κ * x + t / x) =
            Aval * κ + t * (σ * x - y) / x := by
          simp only [Aval]; field_simp [hx_pos.ne']; ring
        rw [h1]
        have ht_le : t ≤ ν * (x * Real.sqrt (l1 / (1 - s * l2))) := by
          have habs : |p0| ≤ x * Real.sqrt (l1 / (1 - s * l2)) := by
            have hsq : (x * Real.sqrt (l1 / (1 - s * l2))) ^ 2 = α * (l1 / (1 - s * l2)) := by
              rw [mul_pow, hx_sq, Real.sq_sqrt (div_nonneg hl1_nn h1sl2_pos.le)]
            have hnn : 0 ≤ x * Real.sqrt (l1 / (1 - s * l2)) :=
              mul_nonneg hx_pos.le (Real.sqrt_nonneg _)
            nlinarith only [hp0_sq_le, hsq, hnn, sq_abs p0, abs_nonneg p0]
          have : t ≤ ν * |p0| := by simp only [t]; nlinarith only [hν_nn, neg_le_abs p0]
          exact le_trans this (mul_le_mul_of_nonneg_left habs hν_nn)
        have h2 : t * (σ * x - y) / x ≤ max Bval 0 * ν := by
          rcases le_or_gt (σ * x - y) 0 with hneg | hpos'
          · have h3 : t * (σ * x - y) / x ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hneg) hx_pos.le
            have h4 : 0 ≤ max Bval 0 * ν := mul_nonneg (le_max_right _ _) hν_nn
            linarith only [h3, h4]
          · have h3 : t * (σ * x - y) / x ≤
                (ν * (x * Real.sqrt (l1 / (1 - s * l2)))) * (σ * x - y) / x :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le hpos'.le) hx_pos.le
            have h4 : (ν * (x * Real.sqrt (l1 / (1 - s * l2)))) * (σ * x - y) / x = Bval * ν := by
              simp only [Bval]; field_simp [hx_pos.ne']
            have h5 : Bval * ν ≤ max Bval 0 * ν :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hν_nn
            linarith only [h3, h4, h5]
        have h3 : Aval * κ + t * (σ * x - y) / x ≤ max Aval 0 * κ + max Bval 0 * ν := by
          have hA : Aval * κ ≤ max Aval 0 * κ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hκ_pos.le
          linarith only [hA, h2]
        have hstep3 := step3_AB_sq_le hσ_pos hσ1 hl1_nn hl2_nn hα_pos hm2_nn
        have hcs : (max Aval 0 * κ + max Bval 0 * ν) ^ 2 ≤
            (max Aval 0) ^ 2 + (max Bval 0) ^ 2 := by
          have h4 : ((max Aval 0) ^ 2 + (max Bval 0) ^ 2) * (κ ^ 2 + ν ^ 2) -
              (max Aval 0 * κ + max Bval 0 * ν) ^ 2 =
              (max Aval 0 * ν - max Bval 0 * κ) ^ 2 := by ring
          rw [hkn_sq, mul_one] at h4
          nlinarith only [h4, sq_nonneg (max Aval 0 * ν - max Bval 0 * κ)]
        have hsum_le : (max Aval 0 * κ + max Bval 0 * ν) ^ 2 ≤ deltaSigma σ ^ 2 := by
          have hstep3' : (max Aval 0) ^ 2 + (max Bval 0) ^ 2 ≤ deltaSigma σ ^ 2 := by
            simpa only [Aval, Bval, x, y, α, m₂, s] using hstep3
          linarith only [hcs, hstep3']
        have hδ_nn : 0 ≤ deltaSigma σ := le_trans hσ_pos.le (le_deltaSigma σ)
        have h4 : max Aval 0 * κ + max Bval 0 * ν ≤ deltaSigma σ := by
          nlinarith only [hsum_le, hδ_nn, mul_nonneg (le_max_right Aval 0) hκ_pos.le,
            mul_nonneg (le_max_right Bval 0) hν_nn]
        linarith only [h3, h4]

/-- Lemma 6 (`lem:dist`), part 2 (distance bound):
For normalized KKT data with `d₂ = 1`, setting `σ = ‖C‖ < 1`, there exists `Y ∈ 𝒱` with
`‖Y - 2C‖ ≤ δ(σ) < 1`. -/
theorem exists_mem_VSet_dist_le_deltaSigma {d₁ : ℕ} (nk : NormalizedKKT d₁ 1) :
    let c : Fin d₁ → ℝ := fun i => nk.C i 0
    let σ : ℝ := vecNorm c
    σ < 1 ∧ ∃ Y ∈ nk.VSet, vecNorm (fun i => Y i 0 - 2 * c i) ≤ deltaSigma σ := by
  have hM₁psd : nk.M₁.PosSemidef := nk.hM₁
  have hM₂psd : nk.M₂.PosSemidef := nk.hM₂
  have hL₁psd : nk.L₁.PosSemidef := nk.hL₁
  have hL₂psd : nk.L₂.PosSemidef := nk.hL₂
  set c : Fin d₁ → ℝ := fun i => nk.C i 0
  set σ : ℝ := vecNorm c
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hc_sq_lt : c ⬝ᵥ c < 1 := by
    have h1CtC : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - nk.Cᵀ * nk.C).PosDef := by
      have hpd := (posDef_fromBlocks₁₁_iff (A := (1 : Matrix (Fin d₁) (Fin d₁) ℝ))
        (B := nk.C) (D := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by
          simpa using (posDef_smul_one (n := Fin d₁) one_pos))).mp nk.hE
      simpa [inv_one] using hpd
    have hpos : 0 < ((1 : Matrix (Fin 1) (Fin 1) ℝ) - nk.Cᵀ * nk.C) 0 0 := h1CtC.diag_pos
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply] at hpos
    change 0 < 1 - c ⬝ᵥ c at hpos
    linarith
  have hσ1 : σ < 1 := by
    rw [show σ = Real.sqrt (c ⬝ᵥ c) from rfl, Real.sqrt_lt' one_pos]
    simpa using hc_sq_lt
  refine ⟨hσ1, ?_⟩
  by_cases hσ_zero : σ = 0
  · have hc0 : c = 0 := by
      apply eq_zero_of_dotProduct_self_eq_zero
      have hnn : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun i _ => mul_self_nonneg (c i)
      have := Real.sq_sqrt hnn
      rw [show Real.sqrt (c ⬝ᵥ c) = σ from rfl, hσ_zero] at this
      linarith
    have hC0 : nk.C = 0 := by ext i j; fin_cases j; exact congrFun hc0 i
    have hc10 : nk.c1 = 0 := by simp [NormalizedKKT.c1, hC0]
    refine ⟨nk.c1, ?_, ?_⟩
    · rw [mem_VSet_iff_ellipsoid]; exact ⟨0, by simp, by simp⟩
    · have h0 : (fun i => nk.c1 i 0 - 2 * c i) = 0 := by ext i; simp [hc10, hc0]
      rw [h0]
      simp only [vecNorm, dotProduct_zero, Real.sqrt_zero]
      exact le_trans hσ0 (le_deltaSigma σ)
  · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ_zero)
    set s := σ ^ 2
    have hs_eq : s = c ⬝ᵥ c := Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (c i))
    set e : Fin d₁ → ℝ := σ⁻¹ • c
    have he_unit : e ⬝ᵥ e = 1 := by
      simp only [e, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hs_eq]
      have : σ⁻¹ * (σ⁻¹ * s) = 1 := by simp only [s]; field_simp [hσ_pos.ne']
      exact this
    have hc_eq : c = σ • e := by
      ext i; simp only [e, Pi.smul_apply, smul_eq_mul]
      field_simp [hσ_pos.ne']
    set m₂ : ℝ := nk.M₂ 0 0
    set S : Matrix (Fin d₁) (Fin d₁) ℝ := posSemidefSqrt hM₁psd
    have hSsym : Sᵀ = S := posSemidef_isSymm (posSemidefSqrt_posSemidef hM₁psd)
    have hSsq : S * S = nk.M₁ := posSemidefSqrt_sq hM₁psd
    set R : Matrix (Fin d₁) (Fin d₁) ℝ := Real.sqrt m₂ • S
    have hRsym : Rᵀ = R := by simp [R, Matrix.transpose_smul, hSsym]
    set p : Fin d₁ → ℝ := fun i => 2 * c i - nk.c1 i 0
    set Ball : Set (Fin d₁ → ℝ) := {z | z ⬝ᵥ z ≤ 1}
    have hBall_ne : Ball.Nonempty := ⟨0, by simp [Ball]⟩
    have hball_closed : IsClosed Ball := isClosed_le
      (continuous_sum_finset Finset.univ (fun i (z : Fin d₁ → ℝ) => z i * z i)
        (fun i _ => (continuous_apply i).mul (continuous_apply i)))
      continuous_const
    have hBall_comp : IsCompact Ball := by
      have hbdd : Bornology.IsBounded Ball := by
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨1, fun z hz => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hi : (z i) ^ 2 ≤ 1 := by
          calc (z i) ^ 2 = z i * z i := sq (z i)
            _ ≤ ∑ j, z j * z j := Finset.single_le_sum (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)
            _ = z ⬝ᵥ z := rfl
            _ ≤ 1 := hz
        rw [Real.norm_eq_abs]; nlinarith [sq_abs (z i)]
      exact Metric.isCompact_of_isClosed_isBounded hball_closed hbdd
    set obj : (Fin d₁ → ℝ) → ℝ := fun z => vecNorm (p - R *ᵥ z)
    have hobj_cont : ContinuousOn obj Ball := by
      refine Continuous.continuousOn (Continuous.sqrt ?_)
      have hlin : Continuous (fun z : Fin d₁ → ℝ => p - R *ᵥ z) :=
        continuous_const.sub (continuous_pi fun i =>
          continuous_sum_finset Finset.univ (fun j (z : Fin d₁ → ℝ) => R i j * z j)
            (fun j _ => continuous_const.mul (continuous_apply j)))
      exact continuous_sum_finset Finset.univ
        (fun i (z : Fin d₁ → ℝ) => (p - R *ᵥ z) i * (p - R *ᵥ z) i)
        (fun i _ => ((continuous_apply i).comp hlin).mul ((continuous_apply i).comp hlin))
    obtain ⟨z₀, hz₀, hz₀_min⟩ := hBall_comp.exists_isMinOn hBall_ne hobj_cont
    set Y₀ : Matrix (Fin d₁) (Fin 1) ℝ := Matrix.of (fun i _ => nk.c1 i 0 + (R *ᵥ z₀) i)
    have hY₀_mem : Y₀ ∈ nk.VSet := by
      rw [mem_VSet_iff_ellipsoid]
      refine ⟨z₀, hz₀, ?_⟩
      ext i
      simp only [Y₀, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, R, Matrix.smul_mulVec]
      rfl
    refine ⟨Y₀, hY₀_mem, ?_⟩
    set r₀ : Fin d₁ → ℝ := p - R *ᵥ z₀
    have hdist_eq : vecNorm (fun i => Y₀ i 0 - 2 * c i) = vecNorm r₀ := by
      unfold vecNorm; congr 1
      simp only [dotProduct, Y₀, Matrix.of_apply, r₀, Pi.sub_apply, p]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdist_eq]
    by_cases hd0 : vecNorm r₀ = 0
    · rw [hd0]; exact le_trans hσ0 (le_deltaSigma σ)
    · have hd_pos : 0 < vecNorm r₀ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd0)
      set dval := vecNorm r₀
      have hd_sq : dval ^ 2 = r₀ ⬝ᵥ r₀ :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (r₀ i))
      set u : Fin d₁ → ℝ := dval⁻¹ • r₀
      have hu_unit : u ⬝ᵥ u = 1 := by
        simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hd_sq]
        field_simp [hd_pos.ne']
      -- Support function inequality: dval ≤ u ⬝ᵥ p - vecNorm (R *ᵥ u)
      have hsupp : dval ≤ u ⬝ᵥ p - vecNorm (R *ᵥ u) := by
        have hproj : ∀ z ∈ Ball, u ⬝ᵥ (R *ᵥ z) ≤ u ⬝ᵥ (R *ᵥ z₀) := by
          intro z hz
          have hball_t : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • z₀ + t • z ∈ Ball := by
            intro t ht0 ht1
            change ((1 - t) • z₀ + t • z) ⬝ᵥ ((1 - t) • z₀ + t • z) ≤ 1
            have hzz0 : z₀ ⬝ᵥ z ≤ 1 := by
              have hz0_nn : 0 ≤ z₀ ⬝ᵥ z₀ := Finset.sum_nonneg fun i _ => mul_self_nonneg (z₀ i)
              have hz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
              have hcs := dotProduct_sq_le_mul z₀ z
              have hz0_le : z₀ ⬝ᵥ z₀ ≤ 1 := hz₀
              have hz_le : z ⬝ᵥ z ≤ 1 := hz
              have : (z₀ ⬝ᵥ z) ^ 2 ≤ 1 := by nlinarith
              nlinarith
            have hexp : ((1 - t) • z₀ + t • z) ⬝ᵥ ((1 - t) • z₀ + t • z) =
                (1 - t) ^ 2 * (z₀ ⬝ᵥ z₀) + 2 * (1 - t) * t * (z₀ ⬝ᵥ z) + t ^ 2 * (z ⬝ᵥ z) := by
              simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
                smul_eq_mul, dotProduct_comm z z₀]
              ring
            rw [hexp]
            have hz0_le : z₀ ⬝ᵥ z₀ ≤ 1 := hz₀
            have hz_le : z ⬝ᵥ z ≤ 1 := hz
            have h1 : (1 - t) ^ 2 * (z₀ ⬝ᵥ z₀) ≤ (1 - t) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hz0_le (sq_nonneg _)
            have h2 : 2 * (1 - t) * t * (z₀ ⬝ᵥ z) ≤ 2 * (1 - t) * t * 1 :=
              mul_le_mul_of_nonneg_left hzz0 (by nlinarith only [ht0, ht1])
            have h3 : t ^ 2 * (z ⬝ᵥ z) ≤ t ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hz_le (sq_nonneg _)
            linarith
          set wv := R *ᵥ (z - z₀)
          have hlin : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * (r₀ ⬝ᵥ wv) ≤ t * (wv ⬝ᵥ wv) := by
            intro t ht0 ht1
            have hmin := hz₀_min (hball_t t ht0.le ht1)
            change dval ≤ vecNorm (p - R *ᵥ ((1 - t) • z₀ + t • z)) at hmin
            have hdiff : p - R *ᵥ ((1 - t) • z₀ + t • z) = r₀ - t • wv := by
              ext i
              simp only [r₀, wv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
              ring
            rw [hdiff] at hmin
            have hsq : r₀ ⬝ᵥ r₀ ≤ (r₀ - t • wv) ⬝ᵥ (r₀ - t • wv) := by
              have hnn : 0 ≤ (r₀ - t • wv) ⬝ᵥ (r₀ - t • wv) :=
                Finset.sum_nonneg fun i _ => mul_self_nonneg _
              have hsq1 : dval ^ 2 ≤ vecNorm (r₀ - t • wv) ^ 2 := by
                have := Real.sqrt_nonneg ((r₀ - t • wv) ⬝ᵥ (r₀ - t • wv))
                nlinarith [hd_pos]
              have hsq2 : vecNorm (r₀ - t • wv) ^ 2 = (r₀ - t • wv) ⬝ᵥ (r₀ - t • wv) :=
                Real.sq_sqrt hnn
              linarith
            have hexp : (r₀ - t • wv) ⬝ᵥ (r₀ - t • wv) =
                r₀ ⬝ᵥ r₀ - 2 * t * (r₀ ⬝ᵥ wv) + t ^ 2 * (wv ⬝ᵥ wv) := by
              simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
                smul_eq_mul, dotProduct_comm wv r₀]
              ring
            rw [hexp] at hsq
            nlinarith
          have hrw_le : r₀ ⬝ᵥ wv ≤ 0 := by
            by_contra hpos; push Not at hpos
            set C0 := wv ⬝ᵥ wv + 1
            have hC0 : 0 < C0 := by
              have : 0 ≤ wv ⬝ᵥ wv := Finset.sum_nonneg fun i _ => mul_self_nonneg _; linarith
            set t := min 1 (r₀ ⬝ᵥ wv / C0)
            have ht0 : 0 < t := lt_min one_pos (div_pos hpos hC0)
            have ht1 : t ≤ 1 := min_le_left _ _
            have h1 := hlin t ht0 ht1
            have h2 : t * (wv ⬝ᵥ wv) ≤ r₀ ⬝ᵥ wv := by
              have hle : t ≤ r₀ ⬝ᵥ wv / C0 := min_le_right _ _
              have hnn : 0 ≤ wv ⬝ᵥ wv := Finset.sum_nonneg fun i _ => mul_self_nonneg _
              calc t * (wv ⬝ᵥ wv) ≤ (r₀ ⬝ᵥ wv / C0) * (wv ⬝ᵥ wv) :=
                    mul_le_mul_of_nonneg_right hle hnn
                _ ≤ (r₀ ⬝ᵥ wv / C0) * C0 :=
                    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hpos.le hC0.le)
                _ = r₀ ⬝ᵥ wv := div_mul_cancel₀ _ hC0.ne'
            linarith
          have hu_eq : u ⬝ᵥ (R *ᵥ z) - u ⬝ᵥ (R *ᵥ z₀) = dval⁻¹ * (r₀ ⬝ᵥ wv) := by
            simp only [u, wv, Matrix.mulVec_sub, dotProduct_sub, smul_dotProduct, smul_eq_mul]; ring
          have : dval⁻¹ * (r₀ ⬝ᵥ wv) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd_pos.le) hrw_le
          linarith
        have hd_as_u : dval = u ⬝ᵥ p - u ⬝ᵥ (R *ᵥ z₀) := by
          have : u ⬝ᵥ r₀ = dval := by
            simp only [u, smul_dotProduct, smul_eq_mul, ← hd_sq]; field_simp [hd_pos.ne']
          rw [← this]; simp only [r₀, dotProduct_sub]
        rw [hd_as_u]
        by_cases hRu0 : vecNorm (R *ᵥ u) = 0
        · rw [hRu0, sub_zero]
          have := hproj 0 (by simp [Ball])
          simp only [Matrix.mulVec_zero, dotProduct_zero] at this
          linarith
        · have hRu_pos : 0 < vecNorm (R *ᵥ u) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hRu0)
          set z1 := (vecNorm (R *ᵥ u))⁻¹ • (R *ᵥ u)
          have hz1_mem : z1 ∈ Ball := by
            change z1 ⬝ᵥ z1 ≤ 1
            have hsq : vecNorm (R *ᵥ u) ^ 2 = (R *ᵥ u) ⬝ᵥ (R *ᵥ u) :=
              Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
            simp only [z1, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hsq]
            have : (vecNorm (R *ᵥ u))⁻¹ * ((vecNorm (R *ᵥ u))⁻¹ * vecNorm (R *ᵥ u) ^ 2) = 1 := by
              field_simp [hRu_pos.ne']
            linarith
          have hval : u ⬝ᵥ (R *ᵥ z1) = vecNorm (R *ᵥ u) := by
            calc u ⬝ᵥ (R *ᵥ z1) = (Rᵀ *ᵥ u) ⬝ᵥ z1 := by
                  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
              _ = (R *ᵥ u) ⬝ᵥ z1 := by rw [hRsym]
              _ = vecNorm (R *ᵥ u) := by
                  have hsq : vecNorm (R *ᵥ u) ^ 2 = (R *ᵥ u) ⬝ᵥ (R *ᵥ u) :=
                    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
                  simp only [z1, dotProduct_smul, smul_eq_mul, ← hsq]
                  field_simp [hRu_pos.ne']
          linarith [hproj z1 hz1_mem]
      -- Step 1: reduce to 2D and apply `step1_two_dim_bound`
      refine le_trans hsupp ?_
      set l2 : ℝ := nk.L₂ 0 0
      set l1 : ℝ := e ⬝ᵥ (nk.L₁ *ᵥ e)
      have hl1_nn : 0 ≤ l1 := by simpa using hL₁psd.dotProduct_mulVec_nonneg e
      have hl2_nn : 0 ≤ l2 := hL₂psd.diag_nonneg (i := 0)
      have hm2_eq : m₂ = 1 - l2 - s * l1 := by
        have hm2_def : nk.M₂ 0 0 = 1 - nk.L₂ 0 0 - (nk.Cᵀ * nk.L₁ * nk.C) 0 0 := by
          simp [NormalizedKKT.M₂]
        have hCLC : (nk.Cᵀ * nk.L₁ * nk.C) 0 0 = s * l1 := by
          have h1 : (nk.Cᵀ * nk.L₁ * nk.C) 0 0 = c ⬝ᵥ (nk.L₁ *ᵥ c) := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, c,
              Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1, hc_eq]
          simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, s, l1]; ring
        change nk.M₂ 0 0 = 1 - l2 - s * l1
        rw [hm2_def, hCLC]
      have hm2_nn : 0 ≤ 1 - l2 - s * l1 := by rw [← hm2_eq]; exact hM₂psd.diag_nonneg (i := 0)
      have hM1_eq : nk.M₁ = 1 - nk.L₁ - (s * l2) • Matrix.vecMulVec e e := by
        ext i j
        simp only [NormalizedKKT.M₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
        have hCi : nk.C i 0 = σ * e i := by simpa [c] using congrFun hc_eq i
        have hCj : nk.C j 0 = σ * e j := by simpa [c] using congrFun hc_eq j
        rw [hCi, hCj]; simp only [s, l2]; ring
      have hp_eq : p = σ • (nk.M₁ *ᵥ e + (1 - (1 - s) * l2) • e) := by
        have hL1e : nk.L₁ *ᵥ e = e - nk.M₁ *ᵥ e - (s * l2) • e := by
          have h1 : nk.M₁ *ᵥ e = e - nk.L₁ *ᵥ e - (s * l2) • e := by
            rw [hM1_eq]
            simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq,
              he_unit]
          ext i; have hi := congrFun h1 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
        have hc1_vec : (fun i => nk.c1 i 0) = σ • (nk.L₁ *ᵥ e + l2 • e) := by
          ext i
          simp only [NormalizedKKT.c1, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
            Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
          have hCi : nk.C i 0 = σ * e i := by simpa [c] using congrFun hc_eq i
          have hL1c : ∑ j, nk.L₁ i j * nk.C j 0 = σ * ∑ j, nk.L₁ i j * e j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hCj : nk.C j 0 = σ * e j := by simpa [c] using congrFun hc_eq j
            rw [hCj]; ring
          rw [hL1c, hCi]; simp only [l2]; ring
        ext i
        have h1 := congrFun hc1_vec i; have h2 := congrFun hL1e i; have h3 := congrFun hc_eq i
        simp only [p, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 h3 ⊢
        rw [h1, h2, h3]; ring
      set κ : ℝ := u ⬝ᵥ e
      set u_perp : Fin d₁ → ℝ := u - κ • e
      set ν : ℝ := vecNorm u_perp
      have hν_nn : 0 ≤ ν := Real.sqrt_nonneg _
      have hup_orth : e ⬝ᵥ u_perp = 0 := by
        simp only [u_perp, dotProduct_sub, dotProduct_smul, smul_eq_mul, he_unit, mul_one,
          dotProduct_comm e u, κ, sub_self]
      have hkn_sq : κ ^ 2 + ν ^ 2 = 1 := by
        have h1 : ν ^ 2 = u_perp ⬝ᵥ u_perp :=
          Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        rw [h1]
        have h2 : u_perp ⬝ᵥ u_perp = u ⬝ᵥ u - κ ^ 2 := by
          simp only [u_perp, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, he_unit, dotProduct_comm e u, κ]
          ring
        rw [h2, hu_unit]; ring
      set w : Fin d₁ → ℝ := if ν = 0 then 0 else ν⁻¹ • u_perp
      have hu_decomp : u = κ • e + ν • w := by
        by_cases hν0 : ν = 0
        · have hup0 : u_perp = 0 := by
            apply eq_zero_of_dotProduct_self_eq_zero
            have hnn : 0 ≤ u_perp ⬝ᵥ u_perp := Finset.sum_nonneg fun i _ => mul_self_nonneg _
            have := Real.sq_sqrt hnn
            rw [show Real.sqrt (u_perp ⬝ᵥ u_perp) = ν from rfl, hν0] at this; linarith
          ext i; have hi : u i - κ * e i = 0 := congrFun hup0 i
          simp [w, hν0, sub_eq_zero.mp hi]
        · ext i; simp only [w, hν0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            u_perp, Pi.sub_apply]
          field_simp [hν0]; ring
      have hew : e ⬝ᵥ w = 0 := by
        by_cases hν0 : ν = 0 <;> simp [w, hν0, dotProduct_smul, hup_orth]
      have hww : w ⬝ᵥ w ≤ 1 := by
        by_cases hν0 : ν = 0
        · simp [w, hν0]
        · have hsq : ν ^ 2 = u_perp ⬝ᵥ u_perp :=
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
          simp only [w, hν0, ↓reduceIte, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← hsq]
          have : ν⁻¹ * (ν⁻¹ * ν ^ 2) = 1 := by field_simp [hν0]
          linarith
      set α : ℝ := 1 - l1 - s * l2
      set p0 : ℝ := e ⬝ᵥ (nk.L₁ *ᵥ w)
      set r : ℝ := w ⬝ᵥ (nk.L₁ *ᵥ w)
      have hα_eq : e ⬝ᵥ (nk.M₁ *ᵥ e) = α := by
        rw [hM1_eq]
        simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, he_unit, α, l1]
      have hα_nn : 0 ≤ α := by rw [← hα_eq]; simpa using hM₁psd.dotProduct_mulVec_nonneg e
      have hM1ew : e ⬝ᵥ (nk.M₁ *ᵥ w) = -p0 := by
        rw [hM1_eq]
        simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq,
          dotProduct_sub, hew, p0]
      have hM1ww : w ⬝ᵥ (nk.M₁ *ᵥ w) = w ⬝ᵥ w - r := by
        rw [hM1_eq]
        simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq,
          dotProduct_sub, hew, r]
      have hM1we : w ⬝ᵥ (nk.M₁ *ᵥ e) = -p0 := by
        calc w ⬝ᵥ (nk.M₁ *ᵥ e) = (nk.M₁ᵀ *ᵥ w) ⬝ᵥ e := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = -p0 := by rw [posSemidef_isSymm hM₁psd, dotProduct_comm, hM1ew]
      have hL1_det : p0 ^ 2 ≤ l1 * r := by
        have hwe : w ⬝ᵥ (nk.L₁ *ᵥ e) = p0 := by
          calc w ⬝ᵥ (nk.L₁ *ᵥ e) = (nk.L₁ᵀ *ᵥ w) ⬝ᵥ e := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            _ = p0 := by rw [posSemidef_isSymm hL₁psd, dotProduct_comm]
        have hq : ∀ a b : ℝ, 0 ≤ a ^ 2 * l1 + 2 * a * b * p0 + b ^ 2 * r := fun a b => by
          have h := hL₁psd.dotProduct_mulVec_nonneg (a • e + b • w)
          have hexp : (a • e + b • w) ⬝ᵥ (nk.L₁ *ᵥ (a • e + b • w)) =
              a ^ 2 * l1 + 2 * a * b * p0 + b ^ 2 * r := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
              dotProduct_smul, smul_dotProduct, smul_eq_mul, hwe, l1, p0, r]; ring
          simpa [star_trivial, hexp] using h
        by_cases hr0 : r = 0
        · have hp0 : p0 = 0 := by
            by_contra hne
            have h1 := hq 1 (-(l1 + 1) / (2 * p0))
            rw [hr0] at h1
            have : 2 * 1 * (-(l1 + 1) / (2 * p0)) * p0 = -(l1 + 1) := by field_simp [hne]
            linarith
          simp [hp0, hr0]
        · have hr_pos : 0 < r := lt_of_le_of_ne (by simpa using hL₁psd.dotProduct_mulVec_nonneg w) (Ne.symm hr0)
          have h1 := hq r (-p0); nlinarith
      have hwr_nn : 0 ≤ w ⬝ᵥ w - r := by rw [← hM1ww]; simpa using hM₁psd.dotProduct_mulVec_nonneg w
      have hM1_det : p0 ^ 2 ≤ α * (w ⬝ᵥ w - r) := by
        have hq : ∀ a b : ℝ, 0 ≤ a ^ 2 * α - 2 * a * b * p0 + b ^ 2 * (w ⬝ᵥ w - r) := fun a b => by
          have h := hM₁psd.dotProduct_mulVec_nonneg (a • e + b • w)
          have hexp : (a • e + b • w) ⬝ᵥ (nk.M₁ *ᵥ (a • e + b • w)) =
              a ^ 2 * α - 2 * a * b * p0 + b ^ 2 * (w ⬝ᵥ w - r) := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
              dotProduct_smul, smul_dotProduct, smul_eq_mul, hα_eq, hM1ew, hM1we, hM1ww]; ring
          simpa [star_trivial, hexp] using h
        by_cases hwr0 : w ⬝ᵥ w - r = 0
        · have hp0 : p0 = 0 := by
            by_contra hne
            have h2 := hq 1 ((α + 1) / (2 * p0))
            rw [hwr0] at h2
            have : 2 * 1 * ((α + 1) / (2 * p0)) * p0 = α + 1 := by field_simp [hne]
            linarith
          simp [hp0, hwr0]
        · have hwr_pos : 0 < w ⬝ᵥ w - r := lt_of_le_of_ne hwr_nn (Ne.symm hwr0)
          have h2 := hq (w ⬝ᵥ w - r) p0
          nlinarith only [h2, hwr_pos]
      have hup_val : u ⬝ᵥ p = σ * ((2 - l1 - l2) * κ - ν * p0) := by
        rw [hu_decomp, hp_eq]
        simp only [dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct, smul_eq_mul,
          hα_eq, he_unit, hM1we, dotProduct_comm w e, hew]
        simp only [α]; ring
      have hRu_val : vecNorm (R *ᵥ u) =
          Real.sqrt (m₂ * (κ ^ 2 * α - 2 * κ * ν * p0 + ν ^ 2 * (w ⬝ᵥ w - r))) := by
        unfold vecNorm; congr 1
        have hsm : Real.sqrt m₂ * Real.sqrt m₂ = m₂ := Real.mul_self_sqrt (by rw [hm2_eq]; exact hm2_nn)
        have hSSu : (S *ᵥ u) ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (nk.M₁ *ᵥ u) := by
          calc (S *ᵥ u) ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ u)) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                  dotProduct_comm]
            _ = u ⬝ᵥ (S *ᵥ (S *ᵥ u)) := by rw [hSsym]
            _ = u ⬝ᵥ ((S * S) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
            _ = u ⬝ᵥ (nk.M₁ *ᵥ u) := by rw [hSsq]
        have h1 : (R *ᵥ u) ⬝ᵥ (R *ᵥ u) = m₂ * (u ⬝ᵥ (nk.M₁ *ᵥ u)) := by
          calc (R *ᵥ u) ⬝ᵥ (R *ᵥ u)
              = (Real.sqrt m₂ * Real.sqrt m₂) * ((S *ᵥ u) ⬝ᵥ (S *ᵥ u)) := by
                simp [R, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
            _ = m₂ * (u ⬝ᵥ (nk.M₁ *ᵥ u)) := by rw [hsm, hSSu]
        have h2 : u ⬝ᵥ (nk.M₁ *ᵥ u) = κ ^ 2 * α - 2 * κ * ν * p0 + ν ^ 2 * (w ⬝ᵥ w - r) := by
          rw [hu_decomp]
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
            dotProduct_smul, smul_dotProduct, smul_eq_mul, hα_eq, hM1ew, hM1we, hM1ww]; ring
        rw [h1, h2]
      rw [hup_val, hRu_val, hm2_eq]
      exact step1_two_dim_bound hσ_pos hσ1 hl1_nn hl2_nn hν_nn hkn_sq hww hwr_nn hα_nn hm2_nn
        hL1_det hM1_det

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
