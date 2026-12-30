import InfoTheory.PaperProofs.PauliHashingGapSupport.FidelityCore

/-!
# Fidelity Data Processing, Purified Distance Triangle Inequality, and Flip Contraction

Builds on `FidelityCore.lean` to prove the three fidelity/purified-distance theorems used in
Proposition 1 (Appendix A, Item 8):
- `norm_trace_purification_le_rootFidelity`: `‖(Aᴴ * B).trace‖ ≤ rootFidelity (A * Aᴴ) (B * Bᴴ)`
  for rectangular purifications `A, B : Matrix (Fin d) (Fin k) ℂ`.
- `rootFidelity_le_unitaryMix`: monotonicity of `rootFidelity` under unitary mixtures
  `M_u(ω) = (1 - u) ω + u V ω Vᴴ`.
- `purifiedDist_triangle`: triangle inequality `P(ω, τ) ≤ P(ω, ν) + P(ν, τ)`.
- `purifiedDist_flip_contraction`: `P(M_u(ω), U M_u(ω) U) ≤ |1 - 2u| P(ω, U ω U)`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Private linear-algebra helpers -/

private theorem dotProduct_mul_conjTranspose_mulVec {d k : ℕ}
    (M : Matrix (Fin d) (Fin k) ℂ) (v : Fin d → ℂ) :
    star v ⬝ᵥ (M * Mᴴ).mulVec v = star (Mᴴ.mulVec v) ⬝ᵥ Mᴴ.mulVec v := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1; funext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

private theorem dotProduct_conjTranspose_mul_mulVec {d k : ℕ}
    (M : Matrix (Fin d) (Fin k) ℂ) (v : Fin k → ℂ) :
    star v ⬝ᵥ (Mᴴ * M).mulVec v = star (M.mulVec v) ⬝ᵥ M.mulVec v := by
  have h := dotProduct_mul_conjTranspose_mulVec Mᴴ v
  simpa using h

/-- Horizontal 2-block concatenation `[X₀ | X₁]` of size `d × (2 * d)`. -/
private def blockHoriz {d : ℕ} (X₀ X₁ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin (2 * d)) ℂ :=
  Matrix.of fun r idx =>
    let p := finProdFinEquiv.symm idx
    if p.1 = 0 then X₀ r p.2 else X₁ r p.2

private theorem blockHoriz_mul_conjTranspose {d : ℕ} (X₀ X₁ : Matrix (Fin d) (Fin d) ℂ) :
    blockHoriz X₀ X₁ * (blockHoriz X₀ X₁)ᴴ = X₀ * X₀ᴴ + X₁ * X₁ᴴ := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockHoriz, Matrix.of_apply, Matrix.add_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d)), Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff]
  rfl

private theorem blockHoriz_conjTranspose_mul_trace {d : ℕ} (X₀ X₁ Y₀ Y₁ : Matrix (Fin d) (Fin d) ℂ) :
    ((blockHoriz X₀ X₁)ᴴ * blockHoriz Y₀ Y₁).trace = (X₀ᴴ * Y₀).trace + (X₁ᴴ * Y₁).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    blockHoriz, Matrix.of_apply]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := d)), Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Equiv.symm_apply_apply, ↓reduceIte, Fin.one_eq_zero_iff]
  rfl

/-! ### Rectangular purification bound -/

/-- General rectangular purification bound: if `A * Aᴴ = ω` and `B * Bᴴ = ν` for
`A, B : Matrix (Fin d) (Fin k) ℂ`, then `‖(Aᴴ * B).trace‖ ≤ rootFidelity ω ν`. -/
theorem norm_trace_purification_le_rootFidelity {d k : ℕ}
    (A B : Matrix (Fin d) (Fin k) ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ rootFidelity (A * Aᴴ) (B * Bᴴ) := by
  let ω := A * Aᴴ
  let ν := B * Bᴴ
  have hω : ω.PosSemidef := by simpa [ω] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ
  have hν : ν.PosSemidef := by simpa [ν] using Matrix.posSemidef_conjTranspose_mul_self Bᴴ
  have hfactor : ∀ (M : Matrix (Fin d) (Fin k) ℂ),
      ∃ U : Matrix (Fin d) (Fin k) ℂ,
        matSqrt (M * Mᴴ) * U = M ∧ (1 - U * Uᴴ).PosSemidef := by
    intro M
    have hM : (M * Mᴴ).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self Mᴴ
    have hH := hM.isHermitian
    let V : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
    have hV'V : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    let σ : Fin d → ℝ := fun i => Real.sqrt (max (hH.eigenvalues i) 0)
    let invσ : Fin d → ℝ := fun i => if 0 < σ i then (σ i)⁻¹ else 0
    let Dσ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (σ i : ℂ))
    let Dinv : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (invσ i : ℂ))
    let Dproj : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => if 0 < σ i then (1 : ℂ) else 0)
    let U : Matrix (Fin d) (Fin k) ℂ := V * Dinv * Vᴴ * M
    refine ⟨U, ?_, ?_⟩
    · have hsqrt : matSqrt (M * Mᴴ) = V * Dσ * Vᴴ := by
        unfold matSqrt; rw [dite_eq_left hH]
      have hDmul : Dσ * Dinv = Dproj := by
        dsimp only [Dσ, Dinv, Dproj]; rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i; dsimp [invσ]; split_ifs with hi
        · rw [← Complex.ofReal_mul, mul_inv_cancel₀ hi.ne', Complex.ofReal_one]
        · simp
      have hprod : matSqrt (M * Mᴴ) * U = V * Dproj * Vᴴ * M := by
        rw [hsqrt]; dsimp [U]
        calc V * Dσ * Vᴴ * (V * Dinv * Vᴴ * M)
            = V * (Dσ * (Vᴴ * V) * Dinv) * Vᴴ * M := by simp only [Matrix.mul_assoc]
          _ = V * Dproj * Vᴴ * M := by rw [hV'V, Matrix.mul_one, hDmul]
      rw [hprod]
      have hrow0 : ∀ i : Fin d, ¬ (0 < σ i) → ∀ j : Fin k, (Vᴴ * M) i j = 0 := by
        intro i hi j
        have hσ0 : σ i = 0 := le_antisymm (not_lt.mp hi) (Real.sqrt_nonneg _)
        have hgram : (Vᴴ * M) * (Vᴴ * M)ᴴ = Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) := by
          have hspec : M * Mᴴ = V * Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) * Vᴴ := by
            simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
              RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
          calc (Vᴴ * M) * (Vᴴ * M)ᴴ = Vᴴ * (M * Mᴴ) * V := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            _ = (Vᴴ * V) * Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) * (Vᴴ * V) := by
                conv_lhs => rw [hspec]
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hV'V, Matrix.one_mul, Matrix.mul_one]
        have hdiag := congrFun (congrFun hgram i) i
        have heig0 : hH.eigenvalues i = 0 := by
          have h1 : σ i ^ 2 = hH.eigenvalues i := by
            dsimp [σ]; rw [Real.sq_sqrt (le_max_right _ _), max_eq_left (hM.eigenvalues_nonneg i)]
          rw [hσ0] at h1; linarith
        rw [Matrix.diagonal_apply_eq, heig0, Complex.ofReal_zero] at hdiag
        have hre := congrArg Complex.re hdiag
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.zero_re] at hre
        have hsum : ∑ c : Fin k, Complex.normSq ((Vᴴ * M) i c) = 0 := by
          rw [← hre]; refine Finset.sum_congr rfl fun c _ => ?_
          symm
          rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq, Matrix.mul_apply]
          simp only [Matrix.conjTranspose_apply, Complex.star_def]
        exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hsum j (Finset.mem_univ j))
      have hdiag_VM : Dproj * (Vᴴ * M) = Vᴴ * M := by
        ext i j; simp only [Dproj, Matrix.diagonal_mul]
        split_ifs with hi
        · simp
        · simp [hrow0 i hi j]
      calc V * Dproj * Vᴴ * M = V * (Dproj * (Vᴴ * M)) := by simp only [Matrix.mul_assoc]
        _ = (V * Vᴴ) * M := by rw [hdiag_VM, Matrix.mul_assoc]
        _ = M := by rw [hVV', Matrix.one_mul]
    · have hUU : U * Uᴴ = V * Dproj * Vᴴ := by
        have hspec : M * Mᴴ = V * Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) * Vᴴ := by
          simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
            RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
        have hD_H : Dinvᴴ = Dinv := by
          ext i j; by_cases h : i = j
          · subst h; simp [Dinv]
          · simp [Dinv, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
        have hD3 : Dinv * Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) * Dinv = Dproj := by
          dsimp only [Dinv, Dproj]
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 1; funext i; dsimp [invσ]; split_ifs with hi
          · have hsq : σ i ^ 2 = hH.eigenvalues i := by
              dsimp [σ]; rw [Real.sq_sqrt (le_max_right _ _), max_eq_left (hM.eigenvalues_nonneg i)]
            rw [← hsq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            have : (σ i)⁻¹ * σ i ^ 2 * (σ i)⁻¹ = 1 := by field_simp [hi.ne']
            rw [this, Complex.ofReal_one]
          · simp
        calc U * Uᴴ
            = V * Dinv * Vᴴ * (M * Mᴴ) * V * Dinv * Vᴴ := by
              dsimp [U]
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_H, Matrix.mul_assoc]
          _ = V * (Dinv * (Vᴴ * V) * Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) * (Vᴴ * V) * Dinv) * Vᴴ := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
          _ = V * Dproj * Vᴴ := by rw [hV'V, Matrix.mul_one, Matrix.mul_one, hD3]
      rw [hUU]
      have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) - V * Dproj * Vᴴ =
          V * Matrix.diagonal (fun i => if 0 < σ i then (0 : ℂ) else 1) * Vᴴ := by
        have hsubD : (1 : Matrix (Fin d) (Fin d) ℂ) - Dproj =
            Matrix.diagonal (fun i => if 0 < σ i then (0 : ℂ) else 1) := by
          ext i j; by_cases h : i = j
          · subst h; simp only [Dproj, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
            split_ifs <;> simp
          · simp [Dproj, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        calc (1 : Matrix (Fin d) (Fin d) ℂ) - V * Dproj * Vᴴ
            = V * 1 * Vᴴ - V * Dproj * Vᴴ := by rw [Matrix.mul_one, hVV']
          _ = V * (1 - Dproj) * Vᴴ := by simp only [Matrix.mul_sub, Matrix.sub_mul]
          _ = _ := by rw [hsubD]
      rw [h1]
      have hd : (Matrix.diagonal (fun i : Fin d => if 0 < σ i then (0 : ℂ) else 1)).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; split_ifs <;> simp [Complex.le_def]
      exact hd.mul_mul_conjTranspose_same V
  obtain ⟨U_A, hUA_eq, hUA_le⟩ := hfactor A
  obtain ⟨U_B, hUB_eq, hUB_le⟩ := hfactor B
  let X : Matrix (Fin d) (Fin d) ℂ := U_B * U_Aᴴ
  have hnorm_nn : ∀ {m : ℕ} (x : Fin m → ℂ), (star x ⬝ᵥ x).re = ∑ i : Fin m, ‖x i‖ ^ 2 := fun x => by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hUB_norm : ∀ w : Fin k → ℂ, (star (U_B.mulVec w) ⬝ᵥ U_B.mulVec w).re ≤ (star w ⬝ᵥ w).re := by
    intro w
    let v := U_B.mulVec w
    have hv_le : (star (U_Bᴴ.mulVec v) ⬝ᵥ U_Bᴴ.mulVec v).re ≤ (star v ⬝ᵥ v).re := by
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hUB_le).2 v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_mul_conjTranspose_mulVec] at h1
      have hre := (Complex.le_def.mp h1).1
      simp only [Complex.zero_re, Complex.sub_re] at hre
      linarith
    have hinner_eq : star v ⬝ᵥ v = star (U_Bᴴ.mulVec v) ⬝ᵥ w := by
      dsimp [v]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun x _ => by ring
    have hcs : ((star v ⬝ᵥ v).re) ^ 2 ≤ (star (U_Bᴴ.mulVec v) ⬝ᵥ U_Bᴴ.mulVec v).re * (star w ⬝ᵥ w).re := by
      have hnorm : (star v ⬝ᵥ v).re ≤ ‖star (U_Bᴴ.mulVec v) ⬝ᵥ w‖ := by
        rw [hinner_eq]; exact Complex.re_le_norm _
      have htri : ‖star (U_Bᴴ.mulVec v) ⬝ᵥ w‖ ≤ ∑ j : Fin k, ‖U_Bᴴ.mulVec v j‖ * ‖w j‖ := by
        calc ‖∑ j : Fin k, star (U_Bᴴ.mulVec v j) * w j‖
            ≤ ∑ j : Fin k, ‖star (U_Bᴴ.mulVec v j) * w j‖ := norm_sum_le _ _
          _ = ∑ j : Fin k, ‖U_Bᴴ.mulVec v j‖ * ‖w j‖ := by
              refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_star]
      have hnn : 0 ≤ (star v ⬝ᵥ v).re := by rw [hnorm_nn]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc ((star v ⬝ᵥ v).re) ^ 2
          ≤ (∑ j : Fin k, ‖U_Bᴴ.mulVec v j‖ * ‖w j‖) ^ 2 :=
            pow_le_pow_left₀ hnn (hnorm.trans htri) 2
        _ ≤ (∑ j : Fin k, ‖U_Bᴴ.mulVec v j‖ ^ 2) * (∑ j : Fin k, ‖w j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (star (U_Bᴴ.mulVec v) ⬝ᵥ U_Bᴴ.mulVec v).re * (star w ⬝ᵥ w).re := by
            rw [hnorm_nn, hnorm_nn]
    have hnn_v : 0 ≤ (star v ⬝ᵥ v).re := by rw [hnorm_nn]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_w : 0 ≤ (star w ⬝ᵥ w).re := by rw [hnorm_nn]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hv0 : (star v ⬝ᵥ v).re = 0
    · linarith
    · have hv_pos : 0 < (star v ⬝ᵥ v).re := lt_of_le_of_ne hnn_v (Ne.symm hv0)
      nlinarith
  have hX_contr : (1 - Xᴴ * X).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one).sub (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian, fun v => ?_⟩
    have h1 : star v ⬝ᵥ (1 - Xᴴ * X).mulVec v =
        star v ⬝ᵥ v - star (X.mulVec v) ⬝ᵥ X.mulVec v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_conjTranspose_mul_mulVec]
    have hA_le : (star (U_Aᴴ.mulVec v) ⬝ᵥ U_Aᴴ.mulVec v).re ≤ (star v ⬝ᵥ v).re := by
      have h1' := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hUA_le).2 v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_mul_conjTranspose_mulVec] at h1'
      have hre := (Complex.le_def.mp h1').1
      simp only [Complex.zero_re, Complex.sub_re] at hre
      linarith
    have hX_le : (star (X.mulVec v) ⬝ᵥ X.mulVec v).re ≤ (star v ⬝ᵥ v).re := by
      dsimp [X]; rw [← Matrix.mulVec_mulVec]
      exact (hUB_norm (U_Aᴴ.mulVec v)).trans hA_le
    have him : (star v ⬝ᵥ (1 - Xᴴ * X).mulVec v).im = 0 := by
      rw [h1, Complex.sub_im]
      have him0 : ∀ {m : ℕ} (x : Fin m → ℂ), (star x ⬝ᵥ x).im = 0 := fun x => by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
      rw [him0, him0, sub_self]
    rw [Complex.le_def]; refine ⟨?_, by simp [him]⟩
    rw [h1, Complex.sub_re, Complex.zero_re]; linarith
  have htr_eq : (Aᴴ * B).trace = (X * matSqrt ω * matSqrt ν).trace := by
    calc (Aᴴ * B).trace
        = ((matSqrt ω * U_A)ᴴ * (matSqrt ν * U_B)).trace := by rw [hUA_eq, hUB_eq]
      _ = ((U_Aᴴ * matSqrt ω * matSqrt ν) * U_B).trace := by
          rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian hω).eq]; simp only [Matrix.mul_assoc]
      _ = (U_B * (U_Aᴴ * matSqrt ω * matSqrt ν)).trace := Matrix.trace_mul_comm _ _
      _ = (X * matSqrt ω * matSqrt ν).trace := by simp only [X, Matrix.mul_assoc]
  rw [htr_eq]
  exact norm_trace_le_rootFidelity hω hν hX_contr

/-! ### Monotonicity of root fidelity under unitary-mixture channels -/

/-- **Monotonicity of root fidelity under unitary-mixture channels**
`M_u(ω) = (1 - u) ω + u V ω Vᴴ`. -/
theorem rootFidelity_le_unitaryMix {d : ℕ} {ω ν V : Matrix (Fin d) (Fin d) ℂ}
    (hω : ω.PosSemidef) (hν : ν.PosSemidef) (hV : Vᴴ * V = 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    rootFidelity ω ν ≤
      rootFidelity (((1 - u : ℝ) : ℂ) • ω + (u : ℂ) • (V * ω * Vᴴ))
                   (((1 - u : ℝ) : ℂ) • ν + (u : ℂ) • (V * ν * Vᴴ)) := by
  obtain ⟨W, hW, htr⟩ := exists_unitary_rootFidelity hω hν
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have h1u : 0 ≤ 1 - u := by linarith
  let s1u : ℂ := ((Real.sqrt (1 - u) : ℝ) : ℂ)
  let su : ℂ := ((Real.sqrt u : ℝ) : ℂ)
  have hs1u : s1u * star s1u = ((1 - u : ℝ) : ℂ) := by
    dsimp [s1u]; rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1u]
  have hsu : su * star su = (u : ℂ) := by
    dsimp [su]; rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hu0]
  have hs1u_star : star s1u = s1u := by simp [s1u]
  have hsu_star : star su = su := by simp [su]
  let X₀ := matSqrt ω * W
  let Y₀ := matSqrt ν
  have hX₀ : X₀ * X₀ᴴ = ω := by
    dsimp [X₀]; rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian hω).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc W Wᴴ, hWW', Matrix.one_mul, matSqrt_mul_self hω]
  have hY₀ : Y₀ * Y₀ᴴ = ν := by
    dsimp [Y₀]; rw [(matSqrt_isHermitian hν).eq, matSqrt_mul_self hν]
  let A := blockHoriz (s1u • X₀) (su • (V * X₀))
  let B := blockHoriz (s1u • Y₀) (su • (V * Y₀))
  have hAA : A * Aᴴ = ((1 - u : ℝ) : ℂ) • ω + (u : ℂ) • (V * ω * Vᴴ) := by
    dsimp [A]; rw [blockHoriz_mul_conjTranspose]
    simp only [Matrix.conjTranspose_smul, hs1u_star, hsu_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    have h1 : s1u * s1u = ((1 - u : ℝ) : ℂ) := by simpa [hs1u_star] using hs1u
    have h2 : su * su = (u : ℂ) := by simpa [hsu_star] using hsu
    rw [h1, h2, hX₀]
    have hVX : (V * X₀) * (V * X₀)ᴴ = V * ω * Vᴴ := by
      calc (V * X₀) * (V * X₀)ᴴ = V * (X₀ * X₀ᴴ) * Vᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = V * ω * Vᴴ := by rw [hX₀]
    rw [hVX]; ext r c; simp [Complex.real_smul]
  have hBB : B * Bᴴ = ((1 - u : ℝ) : ℂ) • ν + (u : ℂ) • (V * ν * Vᴴ) := by
    dsimp [B]; rw [blockHoriz_mul_conjTranspose]
    simp only [Matrix.conjTranspose_smul, hs1u_star, hsu_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    have h1 : s1u * s1u = ((1 - u : ℝ) : ℂ) := by simpa [hs1u_star] using hs1u
    have h2 : su * su = (u : ℂ) := by simpa [hsu_star] using hsu
    rw [h1, h2, hY₀]
    have hVY : (V * Y₀) * (V * Y₀)ᴴ = V * ν * Vᴴ := by
      calc (V * Y₀) * (V * Y₀)ᴴ = V * (Y₀ * Y₀ᴴ) * Vᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = V * ν * Vᴴ := by rw [hY₀]
    rw [hVY]; ext r c; simp [Complex.real_smul]
  have hAB : (Aᴴ * B).trace = (Wᴴ * matSqrt ω * matSqrt ν).trace := by
    dsimp [A, B]; rw [blockHoriz_conjTranspose_mul_trace]
    simp only [Matrix.conjTranspose_smul, hs1u_star, hsu_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul, smul_eq_mul]
    have h1 : s1u * s1u = ((1 - u : ℝ) : ℂ) := by simpa [hs1u_star] using hs1u
    have h2 : su * su = (u : ℂ) := by simpa [hsu_star] using hsu
    have hXY : X₀ᴴ * Y₀ = Wᴴ * matSqrt ω * matSqrt ν := by
      dsimp [X₀, Y₀]; rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian hω).eq]
    have hVXY : (V * X₀)ᴴ * (V * Y₀) = Wᴴ * matSqrt ω * matSqrt ν := by
      calc (V * X₀)ᴴ * (V * Y₀) = X₀ᴴ * (Vᴴ * V) * Y₀ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = X₀ᴴ * Y₀ := by rw [hV, Matrix.mul_one]
        _ = Wᴴ * matSqrt ω * matSqrt ν := hXY
    rw [h1, h2, hXY, hVXY]; push_cast; ring
  have hle := norm_trace_purification_le_rootFidelity A B
  rw [hAA, hBB, hAB, htr, Complex.norm_real] at hle
  exact le_trans (le_abs_self _) hle

/-! ### Triangle inequality and flip-mixture contraction for `purifiedDist` -/

/-- **Purified distance triangle inequality**: `P(ω, τ) ≤ P(ω, ν) + P(ν, τ)` for density matrices. -/
theorem purifiedDist_triangle {d : ℕ} (ω ν τ : DensityMatrix d) :
    purifiedDist ω.mat τ.mat ≤ purifiedDist ω.mat ν.mat + purifiedDist ν.mat τ.mat := by
  obtain ⟨W₁, hW₁, htr₁⟩ := exists_unitary_rootFidelity ω.posSemidef ν.posSemidef
  obtain ⟨W₂, hW₂, htr₂⟩ := exists_unitary_rootFidelity ν.posSemidef τ.posSemidef
  let F₁₂ := rootFidelity ω.mat ν.mat
  let F₂₃ := rootFidelity ν.mat τ.mat
  let F₁₃ := rootFidelity ω.mat τ.mat
  have hF₁₂ := rootFidelity_bounds ω ν
  have hF₂₃ := rootFidelity_bounds ν τ
  have hF₁₃ := rootFidelity_bounds ω τ
  let z : ℂ := ((matSqrt ω.mat * W₁)ᴴ * (matSqrt τ.mat * W₂ᴴ)).trace
  have hz_le : ‖z‖ ≤ F₁₃ := by
    have hz_eq : z = ((W₂ᴴ * W₁ᴴ) * matSqrt ω.mat * matSqrt τ.mat).trace := by
      dsimp [z]
      calc ((matSqrt ω.mat * W₁)ᴴ * (matSqrt τ.mat * W₂ᴴ)).trace
          = ((W₁ᴴ * matSqrt ω.mat * matSqrt τ.mat) * W₂ᴴ).trace := by
            rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian ω.posSemidef).eq]; simp only [Matrix.mul_assoc]
        _ = (W₂ᴴ * (W₁ᴴ * matSqrt ω.mat * matSqrt τ.mat)).trace := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    have hcontr : (1 - (W₂ᴴ * W₁ᴴ)ᴴ * (W₂ᴴ * W₁ᴴ)).PosSemidef := by
      have h1 : (W₂ᴴ * W₁ᴴ)ᴴ * (W₂ᴴ * W₁ᴴ) = 1 := by
        calc (W₂ᴴ * W₁ᴴ)ᴴ * (W₂ᴴ * W₁ᴴ)
            = W₁ * (W₂ * W₂ᴴ) * W₁ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [mul_eq_one_comm.mp hW₂, Matrix.mul_one, mul_eq_one_comm.mp hW₁]
      rw [h1, sub_self]; exact Matrix.PosSemidef.zero
    rw [hz_eq]; exact norm_trace_le_rootFidelity ω.posSemidef τ.posSemidef hcontr
  let A₁ := matSqrt ω.mat * W₁ - (F₁₂ : ℂ) • matSqrt ν.mat
  let A₃ := matSqrt τ.mat * W₂ᴴ - (F₂₃ : ℂ) • matSqrt ν.mat
  have htr2 : ((matSqrt ν.mat)ᴴ * matSqrt ν.mat).trace = 1 := by
    rw [(matSqrt_isHermitian ν.posSemidef).eq, matSqrt_mul_self ν.posSemidef, ν.trace_one]
  have htr12 : ((matSqrt ω.mat * W₁)ᴴ * matSqrt ν.mat).trace = (F₁₂ : ℂ) := by
    rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian ω.posSemidef).eq]; exact htr₁
  have htr21 : ((matSqrt ν.mat)ᴴ * (matSqrt ω.mat * W₁)).trace = (F₁₂ : ℂ) := by
    have := congrArg star htr12
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal] at this
    exact this
  have htr23 : ((matSqrt ν.mat)ᴴ * (matSqrt τ.mat * W₂ᴴ)).trace = (F₂₃ : ℂ) := by
    calc ((matSqrt ν.mat)ᴴ * (matSqrt τ.mat * W₂ᴴ)).trace
        = ((matSqrt ν.mat * matSqrt τ.mat) * W₂ᴴ).trace := by
          rw [(matSqrt_isHermitian ν.posSemidef).eq, Matrix.mul_assoc]
      _ = (W₂ᴴ * (matSqrt ν.mat * matSqrt τ.mat)).trace := Matrix.trace_mul_comm _ _
      _ = (W₂ᴴ * matSqrt ν.mat * matSqrt τ.mat).trace := by rw [Matrix.mul_assoc]
      _ = (F₂₃ : ℂ) := htr₂
  have htr32 : ((matSqrt τ.mat * W₂ᴴ)ᴴ * matSqrt ν.mat).trace = (F₂₃ : ℂ) := by
    have := congrArg star htr23
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal] at this
    exact this
  have hA₁_norm : ((A₁ᴴ * A₁).trace).re = 1 - F₁₂ ^ 2 := by
    have htr1 : ((matSqrt ω.mat * W₁)ᴴ * (matSqrt ω.mat * W₁)).trace = 1 := by
      rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian ω.posSemidef).eq, Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W₁ W₁ᴴ, mul_eq_one_comm.mp hW₁, Matrix.one_mul,
        matSqrt_mul_self ω.posSemidef, ω.trace_one]
    have hexp : (A₁ᴴ * A₁).trace = ((1 - F₁₂ ^ 2 : ℝ) : ℂ) := by
      dsimp [A₁]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, Complex.real_smul, htr1, htr2, htr12, htr21]
      push_cast; ring
    rw [hexp, Complex.ofReal_re]
  have hA₃_norm : ((A₃ᴴ * A₃).trace).re = 1 - F₂₃ ^ 2 := by
    have htr3 : ((matSqrt τ.mat * W₂ᴴ)ᴴ * (matSqrt τ.mat * W₂ᴴ)).trace = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (matSqrt_isHermitian τ.posSemidef).eq,
        Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W₂ᴴ W₂, hW₂, Matrix.one_mul, matSqrt_mul_self τ.posSemidef, τ.trace_one]
    have hexp : (A₃ᴴ * A₃).trace = ((1 - F₂₃ ^ 2 : ℝ) : ℂ) := by
      dsimp [A₃]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, Complex.real_smul, htr3, htr2, htr23, htr32]
      push_cast; ring
    rw [hexp, Complex.ofReal_re]
  have hA₁₃ : (A₁ᴴ * A₃).trace = z - ((F₁₂ * F₂₃ : ℝ) : ℂ) := by
    dsimp [A₁, A₃, z]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, Complex.real_smul, htr2, htr12, htr23]
    push_cast; ring
  have hcs : ‖z - ((F₁₂ * F₂₃ : ℝ) : ℂ)‖ ≤
      Real.sqrt (1 - F₁₂ ^ 2) * Real.sqrt (1 - F₂₃ ^ 2) := by
    rw [← hA₁₃]
    have hnorm : ∀ M : Matrix (Fin d) (Fin d) ℂ, ((Mᴴ * M).trace).re = ∑ i : Fin d, ∑ j : Fin d, ‖M j i‖ ^ 2 := fun M => by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have htr : (A₁ᴴ * A₃).trace = ∑ i : Fin d, ∑ j : Fin d, star (A₁ j i) * A₃ j i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [htr, ← Real.sqrt_mul (by nlinarith [hF₁₂.1, hF₁₂.2])]
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖∑ i : Fin d, ∑ j : Fin d, star (A₁ j i) * A₃ j i‖ ^ 2
        ≤ (∑ p : Fin d × Fin d, ‖A₁ p.2 p.1‖ * ‖A₃ p.2 p.1‖) ^ 2 := by
          have h1 : ‖∑ i : Fin d, ∑ j : Fin d, star (A₁ j i) * A₃ j i‖ ≤
              ∑ p : Fin d × Fin d, ‖A₁ p.2 p.1‖ * ‖A₃ p.2 p.1‖ := by
            rw [Fintype.sum_prod_type]
            calc ‖∑ i : Fin d, ∑ j : Fin d, star (A₁ j i) * A₃ j i‖
                ≤ ∑ i : Fin d, ‖∑ j : Fin d, star (A₁ j i) * A₃ j i‖ := norm_sum_le _ _
              _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖star (A₁ j i) * A₃ j i‖ :=
                  Finset.sum_le_sum fun i _ => norm_sum_le _ _
              _ = _ := by refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_star]
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ p : Fin d × Fin d, ‖A₁ p.2 p.1‖ ^ 2) * (∑ p : Fin d × Fin d, ‖A₃ p.2 p.1‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (1 - F₁₂ ^ 2) * (1 - F₂₃ ^ 2) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← hnorm A₁, ← hnorm A₃, hA₁_norm, hA₃_norm]
  unfold purifiedDist
  rw [max_eq_left (by nlinarith [hF₁₃.1, hF₁₃.2]),
      max_eq_left (by nlinarith [hF₁₂.1, hF₁₂.2]),
      max_eq_left (by nlinarith [hF₂₃.1, hF₂₃.2])]
  set P₁₂ := Real.sqrt (1 - F₁₂ ^ 2)
  set P₂₃ := Real.sqrt (1 - F₂₃ ^ 2)
  have hP₁₂_nn : 0 ≤ P₁₂ := Real.sqrt_nonneg _
  have hP₂₃_nn : 0 ≤ P₂₃ := Real.sqrt_nonneg _
  have hP₁₂_sq : P₁₂ ^ 2 = 1 - F₁₂ ^ 2 := Real.sq_sqrt (by nlinarith [hF₁₂.1, hF₁₂.2])
  have hP₂₃_sq : P₂₃ ^ 2 = 1 - F₂₃ ^ 2 := Real.sq_sqrt (by nlinarith [hF₂₃.1, hF₂₃.2])
  have hF₁₃_ge : F₁₂ * F₂₃ - P₁₂ * P₂₃ ≤ F₁₃ := by
    have h1 : F₁₂ * F₂₃ - ‖z‖ ≤ ‖z - ((F₁₂ * F₂₃ : ℝ) : ℂ)‖ := by
      have h2 := norm_sub_norm_le ((F₁₂ * F₂₃ : ℝ) : ℂ) z
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hF₁₂.1 hF₂₃.1), norm_sub_rev] at h2
      exact h2
    linarith
  by_cases hbig : 1 ≤ P₁₂ + P₂₃
  · have hP₁₃_le1 : Real.sqrt (1 - F₁₃ ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [hF₁₃.1, hF₁₃.2])
    linarith
  · push_neg at hbig
    have hpos_rhs : 0 ≤ F₁₂ * F₂₃ - P₁₂ * P₂₃ := by
      have h1 : P₁₂ ^ 2 + P₂₃ ^ 2 < 1 := by nlinarith
      have h2 : P₁₂ ^ 2 * P₂₃ ^ 2 ≤ F₁₂ ^ 2 * F₂₃ ^ 2 := by nlinarith [hP₁₂_sq, hP₂₃_sq]
      nlinarith [mul_nonneg hF₁₂.1 hF₂₃.1, mul_nonneg hP₁₂_nn hP₂₃_nn]
    have hF_sq : (F₁₂ * F₂₃ - P₁₂ * P₂₃) ^ 2 ≤ F₁₃ ^ 2 :=
      pow_le_pow_left₀ hpos_rhs hF₁₃_ge 2
    have hmain : 1 - F₁₃ ^ 2 ≤ (P₁₂ + P₂₃) ^ 2 := by
      have h1 : F₁₂ ^ 2 = 1 - P₁₂ ^ 2 := by linarith
      have h2 : F₂₃ ^ 2 = 1 - P₂₃ ^ 2 := by linarith
      have hid : (P₁₂ + P₂₃) ^ 2 + (F₁₂ * F₂₃ - P₁₂ * P₂₃) ^ 2 =
          1 + 2 * P₁₂ ^ 2 * P₂₃ ^ 2 + 2 * P₁₂ * P₂₃ * (1 - F₁₂ * F₂₃) := by
        calc (P₁₂ + P₂₃) ^ 2 + (F₁₂ * F₂₃ - P₁₂ * P₂₃) ^ 2
            = P₁₂ ^ 2 + P₂₃ ^ 2 + 2 * P₁₂ * P₂₃ + F₁₂ ^ 2 * F₂₃ ^ 2 -
              2 * F₁₂ * F₂₃ * P₁₂ * P₂₃ + P₁₂ ^ 2 * P₂₃ ^ 2 := by ring
          _ = P₁₂ ^ 2 + P₂₃ ^ 2 + 2 * P₁₂ * P₂₃ + (1 - P₁₂ ^ 2) * (1 - P₂₃ ^ 2) -
              2 * F₁₂ * F₂₃ * P₁₂ * P₂₃ + P₁₂ ^ 2 * P₂₃ ^ 2 := by rw [h1, h2]
          _ = 1 + 2 * P₁₂ ^ 2 * P₂₃ ^ 2 + 2 * P₁₂ * P₂₃ * (1 - F₁₂ * F₂₃) := by ring
      have h1_ge : 0 ≤ 1 - F₁₂ * F₂₃ := by nlinarith [hF₁₂.1, hF₁₂.2, hF₂₃.1, hF₂₃.2]
      nlinarith [mul_nonneg (mul_nonneg hP₁₂_nn hP₂₃_nn) h1_ge, sq_nonneg (P₁₂ * P₂₃)]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, hmain⟩

/-- **Purified distance contraction under a flip mixture** (Appendix A, line 449):
for any density matrix `ω`, Hermitian unitary `U` (`Uᴴ = U`, `U * U = 1`), and `u ∈ [0, 1]`,
`P(M_u(ω), U M_u(ω) U) ≤ |1 - 2u| * P(ω, U ω U)`, where `M_u(ω) = (1-u) ω + u U ω U`. -/
theorem purifiedDist_flip_contraction {d : ℕ} (ω : DensityMatrix d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hUH : U.IsHermitian) (hU2 : U * U = 1)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let ν := U * ω.mat * U
    let Mu := ((1 - u : ℝ) : ℂ) • ω.mat + (u : ℂ) • ν
    purifiedDist Mu (U * Mu * U) ≤ |1 - 2 * u| * purifiedDist ω.mat ν := by
  intro ν Mu
  have hν_psd : ν.PosSemidef := by
    have := ω.posSemidef.mul_mul_conjTranspose_same U
    rwa [hUH.eq] at this
  have hν_tr : ν.trace = 1 := by
    rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, ω.trace_one]
  let νD : DensityMatrix d := ⟨ν, hν_psd, hν_tr⟩
  have hUMuU : U * Mu * U = (u : ℂ) • ω.mat + ((1 - u : ℝ) : ℂ) • ν := by
    dsimp [Mu, ν]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h1 : U * (U * ω.mat * U) * U = ω.mat := by
      calc U * (U * ω.mat * U) * U = (U * U) * ω.mat * (U * U) := by simp only [Matrix.mul_assoc]
        _ = ω.mat := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    rw [h1, add_comm]
  obtain ⟨W, hW, htr⟩ := exists_unitary_rootFidelity ω.posSemidef hν_psd
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  set F := rootFidelity ω.mat ν
  have hF := rootFidelity_bounds ω νD
  have h1u : 0 ≤ 1 - u := by linarith
  set α : ℝ := 2 * Real.sqrt (u * (1 - u))
  set β : ℝ := (1 - 2 * u) * F
  set R_val : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
  have hR_sq : R_val ^ 2 = 1 - (1 - 2 * u) ^ 2 * (1 - F ^ 2) := by
    have hα_sq : α ^ 2 = 4 * u * (1 - u) := by
      dsimp [α]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hu0 h1u)]; ring
    have hsum : α ^ 2 + β ^ 2 = 1 - (1 - 2 * u) ^ 2 * (1 - F ^ 2) := by
      rw [hα_sq]; dsimp [β]; ring
    rw [Real.sq_sqrt (by positivity), hsum]
  have hMu_psd : Mu.PosSemidef :=
    (ω.posSemidef.smul (by rw [Complex.le_def]; exact ⟨h1u, rfl⟩)).add
      (hν_psd.smul (by rw [Complex.le_def]; exact ⟨hu0, rfl⟩))
  have hUMuU_psd : (U * Mu * U).PosSemidef := by
    have := hMu_psd.mul_mul_conjTranspose_same U; rwa [hUH.eq] at this
  have hMu_tr : Mu.trace = 1 := by
    dsimp [Mu]; rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ω.trace_one, hν_tr]; simp
  have hUMuU_tr : (U * Mu * U).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, hMu_tr]
  have hF_ge : R_val ≤ rootFidelity Mu (U * Mu * U) := by
    by_cases hR0 : R_val = 0
    · rw [hR0]
      exact (rootFidelity_bounds ⟨Mu, hMu_psd, hMu_tr⟩ ⟨U * Mu * U, hUMuU_psd, hUMuU_tr⟩).1
    · have hR_pos : 0 < R_val := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
      let c : ℝ := α / R_val
      let s : ℝ := β / R_val
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp [c, s]; rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hR_pos.ne')]
        exact (Real.sq_sqrt (by positivity)).symm
      have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
      let s1u : ℂ := ((Real.sqrt (1 - u) : ℝ) : ℂ)
      let su : ℂ := ((Real.sqrt u : ℝ) : ℂ)
      have hs1u_star : star s1u = s1u := by simp [s1u]
      have hsu_star : star su = su := by simp [su]
      have hs1u_sq : s1u * s1u = ((1 - u : ℝ) : ℂ) := by
        dsimp [s1u]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1u]
      have hsu_sq : su * su = (u : ℂ) := by
        dsimp [su]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu0]
      have hs1u_su : s1u * su = ((Real.sqrt (u * (1 - u)) : ℝ) : ℂ) := by
        dsimp [s1u, su]; rw [← Complex.ofReal_mul, ← Real.sqrt_mul h1u, mul_comm (1 - u)]
      let X := matSqrt ω.mat * W
      let Y := matSqrt ν
      have hXX : X * Xᴴ = ω.mat := by
        dsimp [X]; rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian ω.posSemidef).eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc W Wᴴ, hWW', Matrix.one_mul, matSqrt_mul_self ω.posSemidef]
      have hYY : Y * Yᴴ = ν := by
        dsimp [Y]; rw [(matSqrt_isHermitian hν_psd).eq, matSqrt_mul_self hν_psd]
      have htrXX : (Xᴴ * X).trace = 1 := by
        rw [Matrix.trace_mul_comm, hXX, ω.trace_one]
      have htrYY : (Yᴴ * Y).trace = 1 := by
        rw [Matrix.trace_mul_comm, hYY, hν_tr]
      have htrXY : (Xᴴ * Y).trace = (F : ℂ) := by
        dsimp [X, Y]; rw [Matrix.conjTranspose_mul, (matSqrt_isHermitian ω.posSemidef).eq]; exact htr
      have htrYX : (Yᴴ * X).trace = (F : ℂ) := by
        have := congrArg star htrXY
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Complex.star_def, Complex.conj_ofReal] at this
        exact this
      let B₀ := (c : ℂ) • (su • X) + (s : ℂ) • (s1u • Y)
      let B₁ := (-(s : ℂ)) • (su • X) + (c : ℂ) • (s1u • Y)
      let A := blockHoriz (s1u • X) (su • Y)
      let B := blockHoriz B₀ B₁
      have hAA : A * Aᴴ = Mu := by
        dsimp [A, Mu]; rw [blockHoriz_mul_conjTranspose]
        simp only [Matrix.conjTranspose_smul, hs1u_star, hsu_star, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, hs1u_sq, hsu_sq, hXX, hYY]
        ext r c'; simp [Complex.real_smul]
      have hBB : B * Bᴴ = U * Mu * U := by
        rw [hUMuU]; dsimp [B, B₀, B₁]; rw [blockHoriz_mul_conjTranspose]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
          hs1u_star, hsu_star, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, hXX, hYY]
        ext r c'
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
          star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, hsu_star, hs1u_star]
        have hsu2 : su * su = (u : ℂ) := hsu_sq
        have hs1u2 : s1u * s1u = ((1 - u : ℝ) : ℂ) := hs1u_sq
        linear_combination (ω.mat r c' * (su * su) + ν r c' * (s1u * s1u)) * hcsC +
          ω.mat r c' * hsu2 + ν r c' * hs1u2
      have hAB : (Aᴴ * B).trace = (R_val : ℂ) := by
        dsimp [A, B, B₀, B₁]; rw [blockHoriz_conjTranspose_mul_trace]
        simp only [Matrix.conjTranspose_smul, hs1u_star, hsu_star, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
          Complex.real_smul, htrXX, htrYY, htrXY, htrYX]
        have hval : (c : ℂ) * (α : ℂ) + (s : ℂ) * (β : ℂ) = (R_val : ℂ) := by
          have hr : c * α + s * β = R_val := by
            dsimp [c, s]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq,
              ← Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + β ^ 2), sq, mul_div_cancel_right₀ _ hR_pos.ne']
          exact_mod_cast hr
        rw [← hval]
        have hαC : (α : ℂ) = 2 * (s1u * su) := by rw [hs1u_su]; dsimp [α]; push_cast; ring
        have hβC : (β : ℂ) = (s1u * s1u - su * su) * (F : ℂ) := by
          rw [hs1u_sq, hsu_sq]; dsimp [β]; push_cast; ring
        rw [hαC, hβC]; ring
      have hle := norm_trace_purification_le_rootFidelity A B
      rw [hAA, hBB, hAB, Complex.norm_real] at hle
      exact le_trans (le_abs_self _) hle
  have hFM_bounds := rootFidelity_bounds ⟨Mu, hMu_psd, hMu_tr⟩ ⟨U * Mu * U, hUMuU_psd, hUMuU_tr⟩
  unfold purifiedDist
  rw [max_eq_left (by nlinarith [hFM_bounds.1, hFM_bounds.2]),
      max_eq_left (by nlinarith [hF.1, hF.2])]
  have hR_nn : 0 ≤ R_val := Real.sqrt_nonneg _
  have hsq_le : R_val ^ 2 ≤ rootFidelity Mu (U * Mu * U) ^ 2 :=
    pow_le_pow_left₀ hR_nn hF_ge 2
  have h1 : 1 - rootFidelity Mu (U * Mu * U) ^ 2 ≤ (1 - 2 * u) ^ 2 * (1 - F ^ 2) := by
    linarith [hR_sq, hsq_le]
  calc Real.sqrt (1 - rootFidelity Mu (U * Mu * U) ^ 2)
      ≤ Real.sqrt ((1 - 2 * u) ^ 2 * (1 - F ^ 2)) := Real.sqrt_le_sqrt h1
    _ = |1 - 2 * u| * Real.sqrt (1 - F ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end

end InfoTheory.PaperProofs.PauliHashingGap
