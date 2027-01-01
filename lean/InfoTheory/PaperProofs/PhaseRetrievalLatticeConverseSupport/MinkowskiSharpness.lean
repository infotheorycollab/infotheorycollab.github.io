import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.Perturbation
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Proposition 1 (`prop:minkowski-sharpness`): Minkowski necessary condition for
    worst-case `F`-approximate SVP separation in the exact-data real lattice `L_N(ℤ^m)`. -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Finset Matrix MeasureTheory Real Set
open scoped BigOperators Matrix.Norms.L2Operator

/-- Real lattice vector `L_N(u) = (u, N P D u)` encoded as a function on `Fin m ⊕ Fin m`. -/
noncomputable def realLatticeVec {m : ℕ} (P D : Matrix (Fin m) (Fin m) ℝ) (N : ℝ)
    (u : Fin m → ℝ) : Fin m ⊕ Fin m → ℝ :=
  Sum.elim u (N • (P *ᵥ (D *ᵥ u)))

/-- Squared Euclidean norm `‖L_N(u)‖₂² = ‖u‖₂² + N² ‖P D u‖₂²`. -/
noncomputable def realLatticeEnergy {m : ℕ} (P D : Matrix (Fin m) (Fin m) ℝ) (N : ℝ)
    (u : Fin m → ℝ) : ℝ :=
  realEnergy u + N ^ 2 * realEnergy (P *ᵥ (D *ᵥ u))

/-- Extend `w : Fin n → α` to `Fin (n + 1) → α` by prepending `0` at index `0`. -/
def extendZero {n : ℕ} {α : Type*} [Zero α] (w : Fin n → α) : Fin (n + 1) → α :=
  Fin.cons 0 w

/-- Delete the first column of an `(n+1) × (n+1)` matrix. -/
def dropFirstCol {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  fun i j => D i j.succ

theorem dropFirstCol_mulVec {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (w : Fin n → ℝ) :
    dropFirstCol D *ᵥ w = D *ᵥ extendZero w := by
  ext i
  simp [dropFirstCol, extendZero, mulVec, dotProduct, Fin.sum_univ_succ]

theorem realEnergy_extendZero {n : ℕ} (w : Fin n → ℝ) :
    realEnergy (extendZero w) = realEnergy w := by
  simp [realEnergy, extendZero, Fin.sum_univ_succ]

/-- For symmetric idempotent `P` (`Pᵀ = P`, `P * P = P`), the Gram matrix
    `G₀ = I + N² D₀ᵀ P D₀` represents `realLatticeEnergy` on `u = extendZero w`. -/
theorem gram_quadForm_eq_latticeEnergy {n : ℕ} (P D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hP_sym : Pᵀ = P) (hP_sq : P * P = P) (N : ℝ) (w : Fin n → ℝ) :
    let D₀ := dropFirstCol D
    let G₀ := (1 : Matrix (Fin n) (Fin n) ℝ) + N ^ 2 • (D₀ᵀ * P * D₀)
    dotProduct w (G₀ *ᵥ w) = realLatticeEnergy P D N (extendZero w) := by
  intro D₀ G₀
  have h1 : dotProduct w (G₀ *ᵥ w) =
      realEnergy w + N ^ 2 * dotProduct w ((D₀ᵀ * P * D₀) *ᵥ w) := by
    dsimp [G₀]
    rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    unfold realEnergy dotProduct
    congr 1; ext i; ring
  have h2 : dotProduct w ((D₀ᵀ * P * D₀) *ᵥ w) = realEnergy (P *ᵥ (D *ᵥ extendZero w)) := by
    have hD : D₀ *ᵥ w = D *ᵥ extendZero w := dropFirstCol_mulVec D w
    have hM : D₀ᵀ * P * D₀ = (P * D₀)ᵀ * (P * D₀) := by
      calc
        D₀ᵀ * P * D₀ = D₀ᵀ * (P * P) * D₀ := by rw [hP_sq]
        _ = (D₀ᵀ * Pᵀ) * (P * D₀) := by rw [hP_sym]; simp only [Matrix.mul_assoc]
        _ = (P * D₀)ᵀ * (P * D₀) := by rw [transpose_mul]
    rw [hM, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, hD]
    unfold realEnergy dotProduct; congr 1; ext i; ring
  rw [h1, h2, realLatticeEnergy, realEnergy_extendZero]

/-- General Minkowski theorem in `ℝⁿ` for a symmetric positive-definite Gram matrix `G`:
    there exists a nonzero integer vector `w : Fin n → ℤ` with
    `w ⬝ᵥ (G *ᵥ w) ≤ n * (det G)^{1/n}`. -/
theorem exists_short_int_vec_of_posDef_gram {n : ℕ} (hn : 1 ≤ n)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) :
    ∃ w : Fin n → ℤ, w ≠ 0 ∧
      dotProduct (fun i => (w i : ℝ)) (G *ᵥ fun i => (w i : ℝ)) ≤
        (n : ℝ) * (G.det) ^ ((n : ℝ)⁻¹) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdet_pos : 0 < G.det := hG.det_pos
  -- Spectral decomposition: G = U * diagonal λ * Uᵀ with λ i > 0
  let hH := hG.isHermitian
  let lam := hH.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := hG.eigenvalues_pos
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hU_mul' : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hspec : G = U * diagonal lam * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  -- Square-root factor B = diagonal (√lam) * Uᵀ so Bᵀ * B = G
  let B : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => Real.sqrt (lam i)) * Uᵀ
  have hB_gram : Bᵀ * B = G := by
    dsimp [B]
    rw [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal _) (diagonal _) Uᵀ, diagonal_mul_diagonal]
    have hsq : diagonal (fun i => Real.sqrt (lam i) * Real.sqrt (lam i)) = diagonal lam := by
      congr 1; ext i; exact Real.mul_self_sqrt (hlam_pos i).le
    rw [hsq, ← Matrix.mul_assoc, ← hspec]
  have hB_det_sq : B.det ^ 2 = G.det := by
    calc
      B.det ^ 2 = Bᵀ.det * B.det := by rw [sq, det_transpose]
      _ = (Bᵀ * B).det := (det_mul _ _).symm
      _ = G.det := by rw [hB_gram]
  have hB_abs_det : |B.det| = Real.sqrt G.det := by
    rw [← Real.sqrt_sq_eq_abs, hB_det_sq]
  have hB_det_ne : B.det ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hB_det_sq; linarith
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det_ne
  -- Basis of ℝⁿ given by columns of B (i.e., rows of Bᵀ)
  let eB : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' B) (Matrix.toLin' B⁻¹)
      (by rw [← Matrix.toLin'_mul, mul_nonsing_inv B hB_unit, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, nonsing_inv_mul B hB_unit, Matrix.toLin'_one])
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := (Pi.basisFun ℝ (Fin n)).map eB
  have hb_apply : ∀ j : Fin n, b j = fun i => B i j := by
    intro j
    ext i
    simp [b, eB, Pi.basisFun_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hmat_b : Matrix.of b = Bᵀ := by
    ext j i
    simp [Matrix.of_apply, hb_apply]
  have hvol_fund : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (Real.sqrt G.det) := by
    rw [ZSpan.volume_fundamentalDomain b, hmat_b, det_transpose, hB_abs_det]
  -- Compact symmetric convex hypercube [-r, r]^n with r = (det G)^{1/(2n)}
  let r : ℝ := (Real.sqrt G.det) ^ ((n : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hdet_pos) _
  let s : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-r) r)
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx i _
    have hi := hx i (Set.mem_univ i)
    simp only [Pi.neg_apply, Set.mem_Icc] at hi ⊢
    constructor <;> linarith
  have hs_conv : Convex ℝ s := convex_pi fun _ _ => convex_Icc (-r) r
  have hs_cpt : IsCompact s := isCompact_univ_pi fun _ => isCompact_Icc
  have hs_vol : volume s = ENNReal.ofReal ((2 * r) ^ n) := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r)]
  have hr_pow : (2 * r) ^ n = Real.sqrt G.det * 2 ^ n := by
    rw [mul_pow, mul_comm (2 ^ n)]
    congr 1
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _),
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  have hmink_cond : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin n → ℝ) ≤
      volume s := by
    rw [hvol_fund, hs_vol, hr_pow, Module.finrank_pi, Fintype.card_fin,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
  -- Apply Mathlib's Minkowski convex body theorem
  have hfund := ZSpan.isAddFundamentalDomain' b volume
  haveI : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    let f : (Fin n → ℤ) → (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
      fun c => ⟨∑ i, c i • b i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
    have hf : Function.Surjective f := by
      rintro ⟨v, hv⟩
      have hv' : v ∈ Submodule.span ℤ (Set.range b) := hv
      rw [Submodule.mem_span_range_iff_exists_fun] at hv'
      obtain ⟨c, rfl⟩ := hv'
      exact ⟨c, rfl⟩
    exact hf.countable
  obtain ⟨⟨v, hv_mem⟩, hv_ne, hv_s⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure hfund hs_symm hs_conv hs_cpt
      hmink_cond
  have hv_ne0 : v ≠ 0 := by
    intro h0; apply hv_ne; exact Subtype.ext h0
  -- Recover integer coordinates w : Fin n → ℤ such that v = B *ᵥ w
  have hv_span : v ∈ Submodule.span ℤ (Set.range b) := hv_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
  obtain ⟨w, hw_eq⟩ := hv_span
  have hw_ne : w ≠ 0 := by
    intro h0; apply hv_ne0; rw [← hw_eq, h0]; simp
  have hv_mulVec : v = B *ᵥ (fun j => (w j : ℝ)) := by
    rw [← hw_eq]
    ext i
    simp [hb_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, zsmul_eq_mul, mul_comm]
  refine ⟨w, hw_ne, ?_⟩
  have hquad : dotProduct (fun i => (w i : ℝ)) (G *ᵥ fun i => (w i : ℝ)) = realEnergy v := by
    rw [hv_mulVec, ← hB_gram, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    unfold realEnergy dotProduct
    congr 1; ext i; ring
  rw [hquad]
  have hv_bound : realEnergy v ≤ (n : ℝ) * r ^ 2 := by
    unfold realEnergy
    calc
      ∑ i : Fin n, (v i) ^ 2
        ≤ ∑ _i : Fin n, r ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          have hi := hv_s i (Set.mem_univ i)
          rw [Set.mem_Icc] at hi
          have habs : |v i| ≤ r := abs_le.mpr hi
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (n : ℝ) * r ^ 2 := by simp [nsmul_eq_mul]
  have hr_sq : r ^ 2 = G.det ^ ((n : ℝ)⁻¹) := by
    dsimp [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hdet_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hdet_pos.le]
    congr 1; push_cast; ring
  rw [hr_sq] at hv_bound
  exact hv_bound

/-- Determinant bound for `G₀ = I_{m-1} + N² D₀ᵀ P D₀` when `P` has rank at most `k` and
    `‖D‖_op ≤ m`: `det G₀ ≤ (1 + N² m²)^k`. -/
theorem gram_det_le_of_rank_and_opNorm {n k : ℕ} (P D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hP_sym : Pᵀ = P) (hP_sq : P * P = P)
    (hP_rank : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin P)) ≤ k)
    (N m : ℝ) (hm : 0 ≤ m) (hD_op : ‖D‖ ≤ m) :
    let D₀ := dropFirstCol D
    let G₀ := (1 : Matrix (Fin n) (Fin n) ℝ) + N ^ 2 • (D₀ᵀ * P * D₀)
    G₀.PosDef ∧ G₀.det ≤ (1 + N ^ 2 * m ^ 2) ^ k := by
  intro D₀ G₀
  let A₀ : Matrix (Fin (n + 1)) (Fin n) ℝ := P * D₀
  have hM_eq : D₀ᵀ * P * D₀ = A₀ᵀ * A₀ := by
    dsimp [A₀]
    calc
      D₀ᵀ * P * D₀ = D₀ᵀ * (P * P) * D₀ := by rw [hP_sq]
      _ = (D₀ᵀ * Pᵀ) * (P * D₀) := by rw [hP_sym]; simp only [Matrix.mul_assoc]
      _ = (P * D₀)ᵀ * (P * D₀) := by rw [transpose_mul]
  have hM_psd : (D₀ᵀ * P * D₀).PosSemidef := by
    rw [hM_eq]; exact Matrix.posSemidef_conjTranspose_mul_self A₀
  have hG₀_pd : G₀.PosDef := by
    dsimp [G₀]
    exact Matrix.PosDef.one.add_posSemidef (hM_psd.smul (sq_nonneg N))
  refine ⟨hG₀_pd, ?_⟩
  let hH := (hM_psd.smul (sq_nonneg N)).isHermitian
  let lam := hH.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => (hM_psd.smul (sq_nonneg N)).eigenvalues_nonneg i
  -- Eigenvalues of G₀ = 1 + N² (D₀ᵀ P D₀) are 1 + lam i, so det G₀ = ∏ (1 + lam i)
  have hdet_prod : G₀.det = ∏ i : Fin n, (1 + lam i) := by
    let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hU_mul : U * Uᵀ = 1 := by
      have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
    have hU_mul' : Uᵀ * U = 1 := by
      have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
    have hspec : N ^ 2 • (D₀ᵀ * P * D₀) = U * diagonal lam * Uᵀ := by
      have h := hH.spectral_theorem
      simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
    have hG_spec : G₀ = U * diagonal (fun i => 1 + lam i) * Uᵀ := by
      dsimp [G₀]
      rw [hspec, show diagonal (fun i => 1 + lam i) = (1 : Matrix (Fin n) (Fin n) ℝ) + diagonal lam by
        ext i j; by_cases hij : i = j <;> simp [hij]]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_mul]
    rw [hG_spec, det_mul, det_mul, det_diagonal, mul_comm (U.det), mul_assoc, ← det_mul, hU_mul,
      det_one, mul_one]
  -- Every eigenvalue lam i ≤ N² m²
  have hlam_le : ∀ i, lam i ≤ N ^ 2 * m ^ 2 := by
    intro i
    let v : Fin n → ℝ := fun j => (hH.eigenvectorBasis i).ofLp j
    have hv_norm : realEnergy v = 1 := by
      have h1 : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have h2 := norm_toLp_sq_eq_realEnergy v
      have hv_eq : WithLp.toLp 2 v = hH.eigenvectorBasis i := rfl
      rw [hv_eq, h1, one_pow] at h2
      exact h2.symm
    have heig : (N ^ 2 • (D₀ᵀ * P * D₀)) *ᵥ v = lam i • v := by
      have h := hH.mulVec_eigenvectorBasis i
      simpa [v, lam] using h
    have hquad : lam i = N ^ 2 * realEnergy (P *ᵥ (D *ᵥ extendZero v)) := by
      have h1 : dotProduct v ((N ^ 2 • (D₀ᵀ * P * D₀)) *ᵥ v) = lam i := by
        rw [heig, dotProduct_smul, smul_eq_mul]
        have hdot : dotProduct v v = realEnergy v := by
          unfold realEnergy dotProduct; congr 1; ext j; ring
        rw [hdot, hv_norm, mul_one]
      have h2 := gram_quadForm_eq_latticeEnergy P D hP_sym hP_sq N v
      dsimp only [realLatticeEnergy] at h2
      rw [add_mulVec, one_mulVec, dotProduct_add, realEnergy_extendZero] at h2
      have hdot : dotProduct v v = realEnergy v := by
        unfold realEnergy dotProduct; congr 1; ext j; ring
      linarith
    rw [hquad]
    have hP_op : realEnergy (P *ᵥ (D *ᵥ extendZero v)) ≤ realEnergy (D *ᵥ extendZero v) := by
      have hPyth : realEnergy (D *ᵥ extendZero v) =
          realEnergy (P *ᵥ (D *ᵥ extendZero v)) + realEnergy ((1 - P) *ᵥ (D *ᵥ extendZero v)) := by
        let w := D *ᵥ extendZero v
        have hcross : dotProduct (P *ᵥ w) ((1 - P) *ᵥ w) = 0 := by
          calc
            dotProduct (P *ᵥ w) ((1 - P) *ᵥ w)
              = dotProduct w (Pᵀ *ᵥ ((1 - P) *ᵥ w)) := by
                  rw [← vecMul_transpose, ← dotProduct_mulVec]
            _ = dotProduct w ((P * (1 - P)) *ᵥ w) := by rw [hP_sym, mulVec_mulVec]
            _ = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP_sq, sub_self, zero_mulVec, dotProduct_zero]
        have hsum : w = P *ᵥ w + (1 - P) *ᵥ w := by
          rw [← add_mulVec, add_sub_cancel, one_mulVec]
        have hdot : ∀ u : Fin (n + 1) → ℝ, realEnergy u = dotProduct u u := fun u => by
          unfold realEnergy dotProduct; congr 1; ext j; ring
        rw [hdot w, hdot (P *ᵥ w), hdot ((1 - P) *ᵥ w)]
        conv_lhs => rw [hsum]
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hcross,
          dotProduct_comm ((1 - P) *ᵥ w) (P *ᵥ w), hcross]
        ring
      linarith [show 0 ≤ realEnergy ((1 - P) *ᵥ (D *ᵥ extendZero v)) from
        sum_nonneg fun _ _ => sq_nonneg _]
    have hD_en : realEnergy (D *ᵥ extendZero v) ≤ m ^ 2 := by
      calc
        realEnergy (D *ᵥ extendZero v)
          ≤ ‖D‖ ^ 2 * realEnergy (extendZero v) := realEnergy_mulVec_le D (extendZero v)
        _ = ‖D‖ ^ 2 := by rw [realEnergy_extendZero, hv_norm, mul_one]
        _ ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg D) hD_op 2
    exact mul_le_mul_of_nonneg_left (hP_op.trans hD_en) (sq_nonneg N)
  -- At most k eigenvalues of N² (D₀ᵀ P D₀) are nonzero
  let S := (univ : Finset (Fin n)).filter (fun i => lam i ≠ 0)
  have hS_card : S.card ≤ k := by
    -- The eigenvectors with lam i ≠ 0 are linearly independent and lie in range(mulVecLin (N² • D₀ᵀ P D₀))
    have hrank_le : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (N ^ 2 • (D₀ᵀ * P * D₀)))) ≤ k := by
      have hsub : LinearMap.range (Matrix.mulVecLin (N ^ 2 • (D₀ᵀ * P * D₀))) ≤
          LinearMap.range (Matrix.mulVecLin (N ^ 2 • (D₀ᵀ * P))) := by
        intro y hy
        obtain ⟨x, rfl⟩ := hy
        refine ⟨D₀ *ᵥ x, ?_⟩
        simp [Matrix.mulVecLin_apply, Matrix.mul_assoc, smul_mulVec, mulVec_mulVec]
      have hle1 := Submodule.finrank_mono hsub
      have hle2 : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (N ^ 2 • (D₀ᵀ * P)))) ≤
          Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin P)) := by
        have hcomp : Matrix.mulVecLin (N ^ 2 • (D₀ᵀ * P)) =
            (Matrix.mulVecLin (N ^ 2 • D₀ᵀ)).comp (Matrix.mulVecLin P) := by
          ext x i
          simp [Matrix.mulVecLin_apply, smul_mulVec, Matrix.smul_mul, mulVec_mulVec]
        rw [hcomp, LinearMap.range_comp]
        exact Submodule.finrank_map_le _ _
      exact hle1.trans (hle2.trans hP_rank)
    -- Map i ∈ S to eigenvectorBasis i; linearly independent family in the range
    have hli : LinearIndependent ℝ (fun i : S => (hH.eigenvectorBasis i.1).ofLp) := by
      have h1 := hH.eigenvectorBasis.orthonormal.linearIndependent.comp (Subtype.val : S → Fin n)
        Subtype.val_injective
      exact h1.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap (LinearEquiv.ker _)
    have hmem : ∀ i : S, (hH.eigenvectorBasis i.1).ofLp ∈
        LinearMap.range (Matrix.mulVecLin (N ^ 2 • (D₀ᵀ * P * D₀))) := by
      intro i
      have hne : lam i.1 ≠ 0 := (mem_filter.mp i.2).2
      refine ⟨(lam i.1)⁻¹ • (hH.eigenvectorBasis i.1).ofLp, ?_⟩
      simp only [Matrix.mulVecLin_apply, mulVec_smul]
      have heig := hH.mulVec_eigenvectorBasis i.1
      change (lam i.1)⁻¹ • ((N ^ 2 • (D₀ᵀ * P * D₀)) *ᵥ (hH.eigenvectorBasis i.1).ofLp) = _
      rw [heig, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hspan_le : Submodule.span ℝ (Set.range (fun i : S => (hH.eigenvectorBasis i.1).ofLp)) ≤
        LinearMap.range (Matrix.mulVecLin (N ^ 2 • (D₀ᵀ * P * D₀))) :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    have hcard_le : S.card ≤
        Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (N ^ 2 • (D₀ᵀ * P * D₀)))) := by
      have h1 := Submodule.finrank_mono hspan_le
      rw [finrank_span_eq_card hli, Fintype.card_coe] at h1
      exact h1
    exact hcard_le.trans hrank_le
  rw [hdet_prod]
  have hprod_S : ∏ i : Fin n, (1 + lam i) = ∏ i ∈ S, (1 + lam i) := by
    rw [← Finset.prod_subset (filter_subset (fun i => lam i ≠ 0) univ)]
    intro i _ hi
    have h0 : lam i = 0 := by
      by_contra hne; exact hi (mem_filter.mpr ⟨mem_univ i, hne⟩)
    simp [h0]
  rw [hprod_S]
  have hprod_le : ∏ i ∈ S, (1 + lam i) ≤ (1 + N ^ 2 * m ^ 2) ^ S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (by linarith [hlam_le a]) ih
        (Finset.prod_nonneg fun i _ => by linarith [hlam_nn i])
        (by nlinarith [sq_nonneg N, sq_nonneg m])
  exact hprod_le.trans (pow_le_pow_right₀ (by nlinarith [sq_nonneg N, sq_nonneg m]) hS_card)

/-- Proposition 1 (`prop:minkowski-sharpness`):
    On `max_i D_ii ≤ m`, there exists a nonzero `u ∈ ℤ^m \ ℤ s` with `u_0 = 0` satisfying
    `‖L_N(u)‖₂ ≤ √(m-1) (1 + N² m²)^{k/(2(m-1))} ≤ √m (1 + N m)^{k/(m-1)}`.
    Consequently, whenever `(1 + N m)^{k/(m-1)} < F`, the exact-data lattice `L_N(ℤ^m)` admits
    a nonzero `F`-approximate shortest vector outside `ℤ s`. -/
theorem minkowski_sharpness_exact_lattice {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (P D : Matrix (Fin m) (Fin m) ℝ)
    (hP_sym : Pᵀ = P) (hP_sq : P * P = P)
    (hP_rank : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin P)) ≤ k)
    (s : Fin m → ℤ) (hs_sign : ∀ i, s i = 1 ∨ s i = -1)
    (hs_null : P *ᵥ (D *ᵥ fun i => (s i : ℝ)) = 0)
    (N : ℝ) (hN : 0 ≤ N) (hD_op : ‖D‖ ≤ (m : ℝ)) :
    (∃ u : Fin m → ℤ, u ≠ 0 ∧ u ⟨0, by omega⟩ = 0 ∧ (∀ c : ℤ, u ≠ c • s) ∧
      Real.sqrt (realLatticeEnergy P D N (fun i => (u i : ℝ))) ≤
        Real.sqrt ((m : ℝ) - 1) * (1 + N ^ 2 * (m : ℝ) ^ 2) ^ ((k : ℝ) / (2 * ((m : ℝ) - 1))) ∧
      Real.sqrt ((m : ℝ) - 1) * (1 + N ^ 2 * (m : ℝ) ^ 2) ^ ((k : ℝ) / (2 * ((m : ℝ) - 1))) ≤
        Real.sqrt (m : ℝ) * (1 + N * (m : ℝ)) ^ ((k : ℝ) / ((m : ℝ) - 1))) ∧
    (∀ F : ℝ, 1 ≤ F → (1 + N * (m : ℝ)) ^ ((k : ℝ) / ((m : ℝ) - 1)) < F →
      ∃ u : Fin m → ℤ, u ≠ 0 ∧ (∀ c : ℤ, u ≠ c • s) ∧
        ∀ v : Fin m → ℤ, v ≠ 0 →
          Real.sqrt (realLatticeEnergy P D N (fun i => (u i : ℝ))) ≤
            F * Real.sqrt (realLatticeEnergy P D N (fun i => (v i : ℝ)))) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hm_sub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  have hgram := gram_det_le_of_rank_and_opNorm P D hP_sym hP_sq hP_rank N ((n + 1 : ℕ) : ℝ)
    (Nat.cast_nonneg _) hD_op
  obtain ⟨hG_pd, hG_det⟩ := hgram
  obtain ⟨w, hw_ne, hw_bound⟩ := exists_short_int_vec_of_posDef_gram hn _ hG_pd
  let u : Fin (n + 1) → ℤ := extendZero w
  have hu_ne : u ≠ 0 := by
    intro h0; apply hw_ne; ext j
    have := congrFun h0 j.succ
    simpa [u, extendZero] using this
  have hu_zero : u ⟨0, by omega⟩ = 0 := by simp [u, extendZero]
  have hu_not_line : ∀ c : ℤ, u ≠ c • s := by
    intro c hc
    have h0 := congrFun hc ⟨0, by omega⟩
    rw [hu_zero] at h0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    have hs0 : s ⟨0, by omega⟩ ≠ 0 := by rcases hs_sign ⟨0, by omega⟩ with h | h <;> omega
    have hc0 : c = 0 := (mul_eq_zero.mp h0.symm).resolve_right hs0
    rw [hc0, zero_smul] at hc
    exact hu_ne hc
  have hu_cast : (fun i => (u i : ℝ)) = extendZero (fun j => (w j : ℝ)) := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [u, extendZero]
  have hu_energy : realLatticeEnergy P D N (fun i => (u i : ℝ)) ≤
      (n : ℝ) * ((1 + N ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ k) ^ ((n : ℝ)⁻¹) := by
    rw [hu_cast, ← gram_quadForm_eq_latticeEnergy P D hP_sym hP_sq N (fun j => (w j : ℝ))]
    exact hw_bound.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hG_pd.det_pos.le hG_det (inv_nonneg.mpr hn_pos.le)) hn_pos.le)
  have hbound1 : Real.sqrt (realLatticeEnergy P D N (fun i => (u i : ℝ))) ≤
      Real.sqrt (((n + 1 : ℕ) : ℝ) - 1) *
        (1 + N ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ ((k : ℝ) / (2 * (((n + 1 : ℕ) : ℝ) - 1))) := by
    rw [hm_sub]
    calc
      Real.sqrt (realLatticeEnergy P D N (fun i => (u i : ℝ)))
        ≤ Real.sqrt ((n : ℝ) * ((1 + N ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ k) ^ ((n : ℝ)⁻¹)) :=
          Real.sqrt_le_sqrt hu_energy
      _ = Real.sqrt (n : ℝ) *
            Real.sqrt (((1 + N ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ k) ^ ((n : ℝ)⁻¹)) :=
          Real.sqrt_mul hn_pos.le _
      _ = Real.sqrt (n : ℝ) *
            (1 + N ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ ((k : ℝ) / (2 * (n : ℝ))) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity)]
          congr 1; ring
  have hbound2 : Real.sqrt (((n + 1 : ℕ) : ℝ) - 1) *
        (1 + N ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ ((k : ℝ) / (2 * (((n + 1 : ℕ) : ℝ) - 1))) ≤
      Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (1 + N * ((n + 1 : ℕ) : ℝ)) ^ ((k : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)) := by
    rw [hm_sub]
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hbase : 1 + N ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + N * ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      have hNm : 0 ≤ N * ((n + 1 : ℕ) : ℝ) := mul_nonneg hN (Nat.cast_nonneg _)
      nlinarith
    have hrpow_le : (1 + N ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ ((k : ℝ) / (2 * (n : ℝ))) ≤
        (1 + N * ((n + 1 : ℕ) : ℝ)) ^ ((k : ℝ) / (n : ℝ)) := by
      calc
        (1 + N ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ ((k : ℝ) / (2 * (n : ℝ)))
          ≤ ((1 + N * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ ((k : ℝ) / (2 * (n : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ = (1 + N * ((n + 1 : ℕ) : ℝ)) ^ ((k : ℝ) / (n : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; field_simp [hn_pos.ne']
    exact mul_le_mul hsqrt_le hrpow_le (by positivity) (Real.sqrt_nonneg _)
  refine ⟨⟨u, hu_ne, hu_zero, hu_not_line, hbound1, hbound2⟩, ?_⟩
  -- Part 2: case split on whether there exists v ≠ 0 with ‖L_N(v)‖₂ < √m
  intro F hF hlt
  by_cases hex : ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧
      Real.sqrt (realLatticeEnergy P D N (fun i => (v i : ℝ))) < Real.sqrt ((n + 1 : ℕ) : ℝ)
  · -- λ₁(L_N) < √m: pick the shortest nonzero lattice vector u* (which exists since ‖v‖₂ ≤ √m is finite)
    let Tset : Finset (Fin (n + 1) → ℤ) :=
      Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ))
    let Cands := Tset.filter (fun v => v ≠ 0)
    have hCands_ne : Cands.Nonempty := by
      obtain ⟨v, hv_ne, hv_lt⟩ := hex
      refine ⟨v, mem_filter.mpr ⟨?_, hv_ne⟩⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hsq : ((v i : ℝ)) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
        have h1 : ((v i : ℝ)) ^ 2 ≤ realEnergy (fun j => (v j : ℝ)) :=
          Finset.single_le_sum (fun j _ => sq_nonneg ((v j : ℝ))) (mem_univ i)
        have h2 : realEnergy (fun j => (v j : ℝ)) ≤ realLatticeEnergy P D N (fun j => (v j : ℝ)) := by
          unfold realLatticeEnergy
          linarith [mul_nonneg (sq_nonneg N) (show 0 ≤ realEnergy (P *ᵥ (D *ᵥ fun j => (v j : ℝ))) from
            sum_nonneg fun _ _ => sq_nonneg _)]
        have h3 : realLatticeEnergy P D N (fun j => (v j : ℝ)) < ((n + 1 : ℕ) : ℝ) := by
          have := (Real.sqrt_lt_sqrt_iff (by
            unfold realLatticeEnergy; exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)))).mp hv_lt
          exact this
        linarith
      have habs : |(v i : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) := by
        have h1 : ((v i : ℝ)) ^ 2 ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := by
          have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
          nlinarith
        nlinarith [sq_abs (v i : ℝ), abs_nonneg (v i : ℝ)]
      have hint := abs_le.mp habs
      have hlo : (-(n + 1 : ℤ) : ℝ) ≤ (v i : ℝ) := by push_cast; linarith [hint.1]
      have hhi : (v i : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith [hint.2]
      exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp hhi⟩
    obtain ⟨ustar, hustar_mem, hustar_min⟩ :=
      Finset.exists_min_image Cands (fun v => Real.sqrt (realLatticeEnergy P D N (fun i => (v i : ℝ)))) hCands_ne
    have hustar_ne : ustar ≠ 0 := (mem_filter.mp hustar_mem).2
    have hustar_lt : Real.sqrt (realLatticeEnergy P D N (fun i => (ustar i : ℝ))) <
        Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      obtain ⟨v, hv_ne, hv_lt⟩ := hex
      have hv_mem : v ∈ Cands := by
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_, hv_ne⟩
        have h1 : ((v i : ℝ)) ^ 2 ≤ realEnergy (fun j => (v j : ℝ)) :=
          Finset.single_le_sum (fun j _ => sq_nonneg ((v j : ℝ))) (mem_univ i)
        have h2 : realEnergy (fun j => (v j : ℝ)) ≤ realLatticeEnergy P D N (fun j => (v j : ℝ)) := by
          unfold realLatticeEnergy
          linarith [mul_nonneg (sq_nonneg N) (show 0 ≤ realEnergy (P *ᵥ (D *ᵥ fun j => (v j : ℝ))) from
            sum_nonneg fun _ _ => sq_nonneg _)]
        have h3 : realLatticeEnergy P D N (fun j => (v j : ℝ)) < ((n + 1 : ℕ) : ℝ) :=
          (Real.sqrt_lt_sqrt_iff (by
            unfold realLatticeEnergy; exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)))).mp hv_lt
        have habs : |(v i : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) := by
          have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
          nlinarith [sq_abs (v i : ℝ), abs_nonneg (v i : ℝ)]
        have hint := abs_le.mp habs
        have hlo : (-(n + 1 : ℤ) : ℝ) ≤ (v i : ℝ) := by push_cast; linarith [hint.1]
        have hhi : (v i : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith [hint.2]
        exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp hhi⟩
      exact (hustar_min v hv_mem).trans_lt hv_lt
    have hustar_not_line : ∀ c : ℤ, ustar ≠ c • s := by
      intro c hc
      have hc0 : c ≠ 0 := by intro h; rw [h, zero_smul] at hc; exact hustar_ne hc
      have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
      have hcs : realLatticeEnergy P D N (fun i => (ustar i : ℝ)) = (c : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) := by
        have hcast : (fun i => (ustar i : ℝ)) = (c : ℝ) • (fun i => (s i : ℝ)) := by
          ext i; simp [hc]
        rw [hcast, realLatticeEnergy, mulVec_smul, mulVec_smul, hs_null, smul_zero]
        have hzero : realEnergy (0 : Fin (n + 1) → ℝ) = 0 := by simp [realEnergy]
        rw [hzero, mul_zero, add_zero]
        unfold realEnergy
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
        have hs1 : ∑ i : Fin (n + 1), ((s i : ℝ)) ^ 2 = ((n + 1 : ℕ) : ℝ) := by
          have : ∀ i, ((s i : ℝ)) ^ 2 = 1 := fun i => by rcases hs_sign i with h | h <;> simp [h]
          simp [this]
        rw [hs1]
      have hge : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
          Real.sqrt (realLatticeEnergy P D N (fun i => (ustar i : ℝ))) := by
        rw [hcs]
        apply Real.sqrt_le_sqrt
        have hc_sq : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith [sq_abs (c : ℝ)]
        nlinarith
      linarith
    refine ⟨ustar, hustar_ne, hustar_not_line, fun v hv_ne => ?_⟩
    by_cases hv_lt : Real.sqrt (realLatticeEnergy P D N (fun i => (v i : ℝ))) <
        Real.sqrt ((n + 1 : ℕ) : ℝ)
    · have hv_mem : v ∈ Cands := by
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_, hv_ne⟩
        have h1 : ((v i : ℝ)) ^ 2 ≤ realEnergy (fun j => (v j : ℝ)) :=
          Finset.single_le_sum (fun j _ => sq_nonneg ((v j : ℝ))) (mem_univ i)
        have h2 : realEnergy (fun j => (v j : ℝ)) ≤ realLatticeEnergy P D N (fun j => (v j : ℝ)) := by
          unfold realLatticeEnergy
          linarith [mul_nonneg (sq_nonneg N) (show 0 ≤ realEnergy (P *ᵥ (D *ᵥ fun j => (v j : ℝ))) from
            sum_nonneg fun _ _ => sq_nonneg _)]
        have h3 : realLatticeEnergy P D N (fun j => (v j : ℝ)) < ((n + 1 : ℕ) : ℝ) :=
          (Real.sqrt_lt_sqrt_iff (by
            unfold realLatticeEnergy; exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
              (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)))).mp hv_lt
        have habs : |(v i : ℝ)| ≤ ((n + 1 : ℕ) : ℝ) := by
          have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
          nlinarith [sq_abs (v i : ℝ), abs_nonneg (v i : ℝ)]
        have hint := abs_le.mp habs
        have hlo : (-(n + 1 : ℤ) : ℝ) ≤ (v i : ℝ) := by push_cast; linarith [hint.1]
        have hhi : (v i : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith [hint.2]
        exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp hhi⟩
      exact (hustar_min v hv_mem).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hF)
    · push Not at hv_lt
      exact (hustar_lt.le.trans hv_lt).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hF)
  · -- λ₁(L_N) = √m: the Minkowski vector u satisfies ‖L_N(u)‖₂ < F √m ≤ F ‖L_N(v)‖₂ for all v ≠ 0
    push Not at hex
    refine ⟨u, hu_ne, hu_not_line, fun v hv_ne => ?_⟩
    have hv_ge : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        Real.sqrt (realLatticeEnergy P D N (fun i => (v i : ℝ))) := hex v hv_ne
    calc
      Real.sqrt (realLatticeEnergy P D N (fun i => (u i : ℝ)))
        ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) *
            (1 + N * ((n + 1 : ℕ) : ℝ)) ^ ((k : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)) :=
          hbound1.trans hbound2
      _ ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) * F :=
          mul_le_mul_of_nonneg_left hlt.le (Real.sqrt_nonneg _)
      _ = F * Real.sqrt ((n + 1 : ℕ) : ℝ) := mul_comm _ _
      _ ≤ F * Real.sqrt (realLatticeEnergy P D N (fun i => (v i : ℝ))) :=
          mul_le_mul_of_nonneg_left hv_ge (by linarith)

/-- Algebraic equivalence and logarithm lower bound in Proposition 1:
    `(1 + N m)^{k/(m-1)} ≥ F ↔ N ≥ (F^{(m-1)/k} - 1) / m`, and when `F^{(m-1)/k} ≥ 2`,
    `log₂ N ≥ ((m-1)/k) log₂ F - log₂ (2m)`. -/
theorem minkowski_sharpness_log_bound {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    {N F : ℝ} (hN : 0 ≤ N) (hF : 1 ≤ F) :
    ((1 + N * (m : ℝ)) ^ ((k : ℝ) / ((m : ℝ) - 1)) ≥ F ↔
      N ≥ (F ^ (((m : ℝ) - 1) / (k : ℝ)) - 1) / (m : ℝ)) ∧
    ((1 + N * (m : ℝ)) ^ ((k : ℝ) / ((m : ℝ) - 1)) ≥ F →
      2 ≤ F ^ (((m : ℝ) - 1) / (k : ℝ)) →
      Real.logb 2 N ≥ (((m : ℝ) - 1) / (k : ℝ)) * Real.logb 2 F - Real.logb 2 (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1Nm : 0 < 1 + N * (m : ℝ) := by positivity
  have heq : (1 + N * (m : ℝ)) ^ ((k : ℝ) / ((m : ℝ) - 1)) ≥ F ↔
      N ≥ (F ^ (((m : ℝ) - 1) / (k : ℝ)) - 1) / (m : ℝ) := by
    constructor
    · intro h
      have h1 : F ^ (((m : ℝ) - 1) / (k : ℝ)) ≤
          ((1 + N * (m : ℝ)) ^ ((k : ℝ) / ((m : ℝ) - 1))) ^ (((m : ℝ) - 1) / (k : ℝ)) :=
        Real.rpow_le_rpow (by linarith) h (by positivity)
      rw [← Real.rpow_mul h1Nm.le,
        show (k : ℝ) / ((m : ℝ) - 1) * (((m : ℝ) - 1) / (k : ℝ)) = 1 by
          field_simp [hm1_pos.ne', hk_pos.ne'],
        Real.rpow_one] at h1
      rw [ge_iff_le, div_le_iff₀ hm_pos]
      linarith
    · intro h
      rw [ge_iff_le, div_le_iff₀ hm_pos] at h
      have h1 : F ^ (((m : ℝ) - 1) / (k : ℝ)) ≤ 1 + N * (m : ℝ) := by linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ (k : ℝ) / ((m : ℝ) - 1))
      rw [← Real.rpow_mul (by linarith),
        show (((m : ℝ) - 1) / (k : ℝ)) * ((k : ℝ) / ((m : ℝ) - 1)) = 1 by
          field_simp [hm1_pos.ne', hk_pos.ne'],
        Real.rpow_one] at h2
      exact h2
  refine ⟨heq, fun h hF2 => ?_⟩
  have hNm : N * (m : ℝ) ≥ 2⁻¹ * F ^ (((m : ℝ) - 1) / (k : ℝ)) := by
    have h1 := (heq.mp h)
    rw [ge_iff_le, div_le_iff₀ hm_pos] at h1
    linarith
  have hN_pos : 0 < N := by
    have : 0 < N * (m : ℝ) := lt_of_lt_of_le (by positivity) hNm
    exact pos_of_mul_pos_left this hm_pos.le
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hNm
  rw [Real.logb_mul hN_pos.ne' hm_pos.ne',
    Real.logb_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne',
    Real.logb_inv, Real.logb_self_eq_one (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by linarith)] at hlog
  rw [Real.logb_mul (by norm_num) hm_pos.ne', Real.logb_self_eq_one (by norm_num)]
  linarith

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
