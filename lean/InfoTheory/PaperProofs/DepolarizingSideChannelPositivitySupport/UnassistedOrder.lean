import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedThreshold

/-!
# Theorem 1 Assembly: Full Unassisted Less-Noisy Order for `D_p`

Completes **Theorem 1 (`thm:unassisted-ln`)** of `depolarizing-side-channel-positivity`:
1. `FaithfulChannelMap` instances `depolChannel` and `depolCompChannel` for `p ∈ (0, 1)`.
2. Unitary covariance of `depolCompApply p` (`U(2) → O(3)` on `{1,2,3}`), and reduction of any
   faithful qubit state `σ` and traceless Hermitian `X` to `(blochStateZ r, x X + z Z)`.
3. Environment BKM cross-term vanishing `bkm_depolComp_lincomb_XZ` via block parity conjugation.
4. Full order equivalence `IsLessNoisy (depolChannel p) (depolCompChannel p) ↔ pLn ≤ p` on `(0, 1)`,
   boundary cases `p = 0` and `p = 1`, and `P^{(1)}(D_p) = 0` on `[pLn, 1]`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

/-! ### Section 1: Pauli Basis & FaithfulChannelMap Instances -/

lemma pauliX_isHermitian : pauliX.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.conjTranspose_apply]

lemma pauliY_isHermitian : pauliY.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY, Matrix.conjTranspose_apply]

lemma pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.conjTranspose_apply]

lemma pauliMat_isHermitian (j : Fin 4) : (pauliMat j).IsHermitian := by
  fin_cases j
  · ext a b; fin_cases a <;> fin_cases b <;> simp [pauliMat, pauliI, Matrix.conjTranspose_apply]
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

lemma pauliMat_mul_self (j : Fin 4) : pauliMat j * pauliMat j = 1 := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_sq]

lemma pauliMat_trace_mul (j k : Fin 4) :
    (pauliMat j * pauliMat k).trace = if j = k then 2 else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq] <;> ring

lemma pauli_basis_expansion (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = ∑ l : Fin 4, ((1 / 2 : ℂ) * (pauliMat l * M).trace) • pauliMat l := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, pauliMat, pauliI, pauliX, pauliY, pauliZ,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma pauli_linear_indep {c : Fin 4 → ℂ} (h : ∑ k : Fin 4, c k • pauliMat k = 0) :
    ∀ k : Fin 4, c k = 0 := by
  intro k
  have h1 : (pauliMat k * ∑ j : Fin 4, c j • pauliMat j).trace = 0 := by
    rw [h, Matrix.mul_zero, Matrix.trace_zero]
  rw [Matrix.mul_sum, Matrix.trace_sum] at h1
  have h2 : ∑ j : Fin 4, (pauliMat k * (c j • pauliMat j)).trace = 2 * c k := by
    calc ∑ j : Fin 4, (pauliMat k * (c j • pauliMat j)).trace
        = ∑ j : Fin 4, c j * (pauliMat k * pauliMat j).trace := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = ∑ j : Fin 4, c j * (if k = j then 2 else 0) := by
            refine Finset.sum_congr rfl fun j _ => by rw [pauliMat_trace_mul]
      _ = 2 * c k := by simp [mul_comm]
  rw [h2] at h1
  exact (mul_eq_zero.mp h1).resolve_left two_ne_zero

lemma isStrictlyPos_of_posSemidef_quad_pos {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : A.PosSemidef)
    (hpos : ∀ v : I → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ A.mulVec v).re) :
    IsStrictlyPos A := by
  refine ⟨hA, fun j => ?_⟩
  have hH := hA.1
  let v : I → ℂ := fun i => (hH.eigenvectorUnitary : Matrix I I ℂ) i j
  have hv_norm : star v ⬝ᵥ v = 1 := eigenvec_norm_one hH j
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, dotProduct_zero] at hv_norm; exact zero_ne_one hv_norm
  have hq : (star v ⬝ᵥ A.mulVec v).re = hH.eigenvalues j := by
    rw [eigenvec_mulVec hH j, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
  rw [← hq]
  exact hpos v hv_ne

lemma isStrictlyPos_quad_pos {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : IsStrictlyPos A) {v : I → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ A.mulVec v).re := by
  have hH := hA.isHermitian
  let U : Matrix I I ℂ := hH.eigenvectorUnitary
  let w : I → ℂ := Uᴴ.mulVec v
  have hw_ne : w ≠ 0 := by
    intro h0; apply hv
    have := congrArg U.mulVec h0
    rw [Matrix.mulVec_mulVec, eigenvectorUnitary_mul_right hH, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hw_ne
  have hq : (star v ⬝ᵥ A.mulVec v).re = ∑ k : I, hH.eigenvalues k * Complex.normSq (w k) := by
    conv_lhs => rw [spectral_decomp_mat hH]
    have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ).mulVec v =
        ∑ k : I, ((hH.eigenvalues k * Complex.normSq (w k) : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hsw : star v ᵥ* U = star w := by
        ext k
        simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsw]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, ← Complex.mul_conj (w k)]; ring
    rw [h1]; simp [Complex.re_sum]
  rw [hq]
  exact Finset.sum_pos'
    (fun k _ => mul_nonneg (hA.eigenvalues_pos k).le (Complex.normSq_nonneg _))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (hA.eigenvalues_pos k₀) (Complex.normSq_pos.mpr hk₀)⟩

lemma trace_conjTranspose_mul_posSemidef_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {X M : Matrix I I ℂ} (hX : X.PosSemidef) :
    0 ≤ (Mᴴ * X * M).trace.re := by
  have hpsd : (Mᴴ * X * M).PosSemidef := hX.conjTranspose_mul_mul_same M
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h := hpsd.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply, Matrix.diag] using h

lemma trace_conjTranspose_mul_strictlyPos_pos {I : Type*} [Fintype I] [DecidableEq I]
    {X M : Matrix I I ℂ} (hX : IsStrictlyPos X) (hM : M ≠ 0) :
    0 < (Mᴴ * X * M).trace.re := by
  have hcol : ∃ j : I, (fun i => M i j) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hM; ext i j; exact congrFun (hall j) i
  obtain ⟨j₀, hj₀⟩ := hcol
  have hterm : ∀ j : I, (Mᴴ * X * M) j j = star (fun i => M i j) ⬝ᵥ X.mulVec (fun i => M i j) := by
    intro j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · rw [Matrix.diag, hterm j]; exact hX.posSemidef.re_dotProduct_nonneg _
  · rw [Matrix.diag, hterm j₀]; exact isStrictlyPos_quad_pos hX hj₀

lemma depolApply_posSemidef {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.PosSemidef) :
    (depolApply p X).PosSemidef := by
  have ha : (0 : ℂ) ≤ (depolA p : ℂ) := Complex.le_def.mpr ⟨by simp [depolA]; linarith, by simp⟩
  have hb : (0 : ℂ) ≤ (depolB p : ℂ) := Complex.le_def.mpr ⟨by simp [depolB]; linarith, by simp⟩
  have h1 : (pauliX * X * pauliX).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same pauliX; rwa [pauliX_isHermitian.eq] at h
  have h2 : (pauliY * X * pauliY).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same pauliY; rwa [pauliY_isHermitian.eq] at h
  have h3 : (pauliZ * X * pauliZ).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same pauliZ; rwa [pauliZ_isHermitian.eq] at h
  unfold depolApply
  exact (hX.smul ha).add (((h1.add h2).add h3).smul hb)

lemma depolApply_strictlyPos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsStrictlyPos X) :
    IsStrictlyPos (depolApply p X) := by
  have hpsd := depolApply_posSemidef hp0 hp1.le hX.posSemidef
  refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
  have ha : 0 < depolA p := by simp [depolA]; linarith
  have hb : (0 : ℂ) ≤ (depolB p : ℂ) := Complex.le_def.mpr ⟨by simp [depolB]; linarith, by simp⟩
  have h1 : (pauliX * X * pauliX).PosSemidef := by
    have h := hX.posSemidef.conjTranspose_mul_mul_same pauliX; rwa [pauliX_isHermitian.eq] at h
  have h2 : (pauliY * X * pauliY).PosSemidef := by
    have h := hX.posSemidef.conjTranspose_mul_mul_same pauliY; rwa [pauliY_isHermitian.eq] at h
  have h3 : (pauliZ * X * pauliZ).PosSemidef := by
    have h := hX.posSemidef.conjTranspose_mul_mul_same pauliZ; rwa [pauliZ_isHermitian.eq] at h
  have hrest : ((depolB p : ℂ) • (pauliX * X * pauliX + pauliY * X * pauliY + pauliZ * X * pauliZ)).PosSemidef :=
    (((h1.add h2).add h3).smul hb)
  have hq_add : (star v ⬝ᵥ (depolApply p X).mulVec v).re =
      depolA p * (star v ⬝ᵥ X.mulVec v).re +
      (star v ⬝ᵥ ((depolB p : ℂ) • (pauliX * X * pauliX + pauliY * X * pauliY + pauliZ * X * pauliZ)).mulVec v).re := by
    unfold depolApply
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
  rw [hq_add]
  have hpos1 : 0 < depolA p * (star v ⬝ᵥ X.mulVec v).re :=
    mul_pos ha (isStrictlyPos_quad_pos hX hv)
  have hnn2 : 0 ≤ (star v ⬝ᵥ ((depolB p : ℂ) • (pauliX * X * pauliX + pauliY * X * pauliY + pauliZ * X * pauliZ)).mulVec v).re :=
    hrest.re_dotProduct_nonneg v
  linarith

lemma depolApply_trace (p : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (depolApply p X).trace = X.trace := by
  rw [depolApply_eq_eta_add_trace, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace, Matrix.diag]
  rw [htr1]; push_cast; ring

/-- `FaithfulChannelMap` instance for `D_p` on `p ∈ (0, 1)`. -/
def depolChannel (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : FaithfulChannelMap (Fin 2) (Fin 2) where
  toFun := depolApply p
  map_add X Y := by
    rw [depolApply_eq_eta_add_trace, depolApply_eq_eta_add_trace, depolApply_eq_eta_add_trace,
      Matrix.trace_add, smul_add, add_smul, smul_add]
    abel
  map_smul c X := by
    rw [depolApply_eq_eta_add_trace, depolApply_eq_eta_add_trace, Matrix.trace_smul, smul_eq_mul,
      smul_add, smul_comm c (depolEta p : ℂ), mul_smul, smul_comm c (((1 - depolEta p) / 2 : ℝ) : ℂ)]
  map_posSemidef hX := depolApply_posSemidef hp0.le hp1.le hX
  map_hermitian {X} hX := by
    rw [depolApply_eq_eta_add_trace, Matrix.IsHermitian, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hX.eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    have htr : star X.trace = X.trace := by rw [← Matrix.trace_conjTranspose, hX.eq]
    rw [← Complex.star_def, htr]
  map_trace X := depolApply_trace p X
  map_strictlyPos hX := depolApply_strictlyPos hp0.le hp1 hX

lemma depolCompApply_quad_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 → ℂ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      ∑ k : Fin 4, ((Real.sqrt (depolWeight p k) : ℂ) * v k) • pauliMat k
    star v ⬝ᵥ (depolCompApply p X).mulVec v = (Mᴴ * X * M).trace := by
  intro M
  have hw_nn : ∀ j : Fin 4, 0 ≤ depolWeight p j := fun j => by
    fin_cases j <;> simp [depolWeight, depolA, depolB] <;> linarith
  have hMh : Mᴴ = ∑ j : Fin 4, ((Real.sqrt (depolWeight p j) : ℂ) * star (v j)) • pauliMat j := by
    simp only [M, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun j _ => by
      rw [(pauliMat_isHermitian j).eq, mul_comm]
  rw [hMh, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  simp only [dotProduct, Matrix.mulVec, depolCompApply, Matrix.of_apply, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Real.sqrt_mul (hw_nn j), Complex.ofReal_mul]
  ring

lemma depolCompApply_isHermitian {p : ℝ} {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    (depolCompApply p X).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, depolCompApply, Matrix.of_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal, mul_comm (depolWeight p k)]
  congr 1
  have htr : star (pauliMat k * X * pauliMat j).trace = (pauliMat j * X * pauliMat k).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (pauliMat_isHermitian j).eq, (pauliMat_isHermitian k).eq, hX.eq, Matrix.mul_assoc]
  simpa [Complex.star_def] using htr

lemma depolCompApply_posSemidef {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.PosSemidef) :
    (depolCompApply p X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨depolCompApply_isHermitian hX.1, fun v => ?_⟩
  rw [depolCompApply_quad_eq hp0 hp1 X v]
  have hpsd : ((∑ k : Fin 4, ((Real.sqrt (depolWeight p k) : ℂ) * v k) • pauliMat k)ᴴ * X *
      (∑ k : Fin 4, ((Real.sqrt (depolWeight p k) : ℂ) * v k) • pauliMat k)).PosSemidef :=
    hX.conjTranspose_mul_mul_same _
  have him : ((∑ k : Fin 4, ((Real.sqrt (depolWeight p k) : ℂ) * v k) • pauliMat k)ᴴ * X *
      (∑ k : Fin 4, ((Real.sqrt (depolWeight p k) : ℂ) * v k) • pauliMat k)).trace.im = 0 := by
    rw [Matrix.trace, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdiag := congrFun (congrFun hpsd.1.eq i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hdiag
    exact Complex.conj_eq_iff_im.mp hdiag
  rw [Complex.le_def]
  exact ⟨by rw [Complex.zero_re]; exact trace_conjTranspose_mul_posSemidef_nonneg hX,
    by rw [Complex.zero_im, him]⟩

lemma depolCompApply_strictlyPos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsStrictlyPos X) :
    IsStrictlyPos (depolCompApply p X) := by
  refine isStrictlyPos_of_posSemidef_quad_pos (depolCompApply_posSemidef hp0.le hp1.le hX.posSemidef)
    fun v hv => ?_
  rw [depolCompApply_quad_eq hp0.le hp1.le X v]
  refine trace_conjTranspose_mul_strictlyPos_pos hX ?_
  intro hM0
  apply hv
  ext k
  have hk := pauli_linear_indep hM0 k
  have hw_pos : 0 < depolWeight p k := by
    fin_cases k <;> simp [depolWeight, depolA, depolB] <;> linarith
  have hsq_ne : (Real.sqrt (depolWeight p k) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hw_pos).ne'
  exact (mul_eq_zero.mp hk).resolve_left hsq_ne

lemma depolCompApply_trace {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (depolCompApply p X).trace = X.trace := by
  have hw_nn : ∀ j : Fin 4, 0 ≤ depolWeight p j := fun j => by
    fin_cases j <;> simp [depolWeight, depolA, depolB] <;> linarith
  have htr : ∀ j : Fin 4, (pauliMat j * X * pauliMat j).trace = X.trace := fun j => by
    rw [Matrix.trace_mul_cycle, pauliMat_mul_self j, Matrix.one_mul]
  have hdiag : ∀ j : Fin 4, depolCompApply p X j j = (depolWeight p j : ℂ) * X.trace := fun j => by
    simp only [depolCompApply, Matrix.of_apply, Real.sqrt_mul_self (hw_nn j), htr j]
  calc (depolCompApply p X).trace
      = ∑ j : Fin 4, depolCompApply p X j j := rfl
    _ = ∑ j : Fin 4, (depolWeight p j : ℂ) * X.trace := Finset.sum_congr rfl fun j _ => hdiag j
    _ = ((depolA p : ℂ) + 3 * (depolB p : ℂ)) * X.trace := by
        simp only [Fin.sum_univ_four, depolWeight]; ring
    _ = X.trace := by
        have h1 : (depolA p : ℂ) + 3 * (depolB p : ℂ) = 1 := by
          unfold depolA depolB; push_cast; ring
        rw [h1, one_mul]

/-- `FaithfulChannelMap` instance for `D_p^c` on `p ∈ (0, 1)`. -/
def depolCompChannel (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : FaithfulChannelMap (Fin 2) (Fin 4) where
  toFun := depolCompApply p
  map_add X Y := by
    ext j k
    simp only [depolCompApply, Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.trace_add, mul_add]
  map_smul c X := by
    ext j k
    simp only [depolCompApply, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
    ring
  map_posSemidef hX := depolCompApply_posSemidef hp0.le hp1.le hX
  map_hermitian hX := depolCompApply_isHermitian hX
  map_trace X := depolCompApply_trace hp0.le hp1.le X
  map_strictlyPos hX := depolCompApply_strictlyPos hp0 hp1 hX

/-! ### Section 2: Unitary Covariance of `D_p^c` and Axial Reduction -/

/-- Orthogonal rotation `1 ⊕ R_U ∈ U(4)` induced by `U ∈ U(2)` via `Uᴴ σ_j U = ∑_l W_U j l • σ_l`. -/
def blochRep (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun j l => (1 / 2 : ℂ) * (pauliMat l * (Uᴴ * pauliMat j * U)).trace

lemma blochRep_real {U : Matrix (Fin 2) (Fin 2) ℂ} (j l : Fin 4) :
    star (blochRep U j l) = blochRep U j l := by
  simp only [blochRep, Matrix.of_apply, star_mul']
  have h1 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [h1]
  have h2 : star (pauliMat l * (Uᴴ * pauliMat j * U)).trace =
      (pauliMat l * (Uᴴ * pauliMat j * U)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (pauliMat_isHermitian l).eq, (pauliMat_isHermitian j).eq, Matrix.trace_mul_comm]
    congr 1; simp only [Matrix.mul_assoc]
  rw [h2]

lemma blochRep_zero_left {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (l : Fin 4) :
    blochRep U 0 l = if l = 0 then 1 else 0 := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [blochRep, Matrix.of_apply]
  have h0 : pauliMat 0 = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliMat, pauliI]
  rw [h0, Matrix.mul_one, hU', Matrix.mul_one]
  have h1 : (pauliMat l).trace = (pauliMat l * pauliMat 0).trace := by rw [h0, Matrix.mul_one]
  rw [h1, pauliMat_trace_mul l 0]
  split_ifs <;> norm_num

lemma blochRep_zero_right {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (j : Fin 4) :
    blochRep U j 0 = if j = 0 then 1 else 0 := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  simp only [blochRep, Matrix.of_apply]
  have h0 : pauliMat 0 = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliMat, pauliI]
  rw [h0, Matrix.one_mul, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have h1 : (pauliMat j).trace = (pauliMat j * pauliMat 0).trace := by rw [h0, Matrix.mul_one]
  rw [h1, pauliMat_trace_mul j 0]
  split_ifs <;> norm_num

lemma blochRep_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    blochRep U ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff]
  ext j k
  change ∑ l : Fin 4, blochRep U j l * (blochRep U)ᴴ l k = if j = k then 1 else 0
  have hstar : ∀ l : Fin 4, (blochRep U)ᴴ l k = blochRep U k l := fun l => by
    rw [Matrix.conjTranspose_apply, blochRep_real]
  simp_rw [hstar]
  have hexp : Uᴴ * pauliMat j * U = ∑ l : Fin 4, blochRep U j l • pauliMat l :=
    pauli_basis_expansion (Uᴴ * pauliMat j * U)
  have htr : ((Uᴴ * pauliMat j * U) * (Uᴴ * pauliMat k * U)).trace =
      2 * ∑ l : Fin 4, blochRep U j l * blochRep U k l := by
    conv_lhs => rw [hexp, pauli_basis_expansion (Uᴴ * pauliMat k * U)]
    rw [Matrix.sum_mul, Matrix.trace_sum]
    calc ∑ l : Fin 4, (blochRep U j l • pauliMat l * ∑ m : Fin 4, blochRep U k m • pauliMat m).trace
        = ∑ l : Fin 4, ∑ m : Fin 4, blochRep U j l * blochRep U k m * (pauliMat l * pauliMat m).trace := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Matrix.mul_sum, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
              smul_eq_mul, smul_eq_mul]; ring
      _ = ∑ l : Fin 4, blochRep U j l * blochRep U k l * 2 := by
            refine Finset.sum_congr rfl fun l _ => ?_
            simp [pauliMat_trace_mul]
      _ = 2 * ∑ l : Fin 4, blochRep U j l * blochRep U k l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  have htr2 : ((Uᴴ * pauliMat j * U) * (Uᴴ * pauliMat k * U)).trace = if j = k then 2 else 0 := by
    have hsimp : (Uᴴ * pauliMat j * U) * (Uᴴ * pauliMat k * U) =
        Uᴴ * (pauliMat j * pauliMat k) * U := by
      calc (Uᴴ * pauliMat j * U) * (Uᴴ * pauliMat k * U)
          = Uᴴ * pauliMat j * (U * Uᴴ) * pauliMat k * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (pauliMat j * pauliMat k) * U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsimp, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, pauliMat_trace_mul]
  rw [htr2] at htr
  split_ifs at htr ⊢
  · linear_combination -htr / 2
  · linear_combination -htr / 2

private lemma blochRep_trace_expand {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin 4) :
    (pauliMat j * (U * ρ * Uᴴ) * pauliMat k).trace =
      ∑ m : Fin 4, ∑ l : Fin 4, blochRep U j m * blochRep U k l * (pauliMat m * ρ * pauliMat l).trace := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have htr : (pauliMat j * (U * ρ * Uᴴ) * pauliMat k).trace =
      ((Uᴴ * pauliMat j * U) * ρ * (Uᴴ * pauliMat k * U)).trace := by
    have hsimp : (Uᴴ * pauliMat j * U) * ρ * (Uᴴ * pauliMat k * U) =
        Uᴴ * (pauliMat j * (U * ρ * Uᴴ) * pauliMat k) * U := by simp only [Matrix.mul_assoc]
    rw [hsimp, Matrix.trace_mul_cycle Uᴴ, hUU, Matrix.one_mul]
  have hj : Uᴴ * pauliMat j * U = ∑ m : Fin 4, blochRep U j m • pauliMat m :=
    pauli_basis_expansion _
  have hk : Uᴴ * pauliMat k * U = ∑ l : Fin 4, blochRep U k l • pauliMat l :=
    pauli_basis_expansion _
  rw [htr, hj, hk, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Unitary covariance of `D_p^c`: `D_p^c(U ρ Uᴴ) = W_U D_p^c(ρ) W_Uᴴ`. -/
lemma depolCompApply_unitary_conj (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolCompApply p (U * ρ * Uᴴ) = blochRep U * depolCompApply p ρ * (blochRep U)ᴴ := by
  have hw_nn : ∀ j : Fin 4, 0 ≤ depolWeight p j := fun j => by
    fin_cases j <;> simp [depolWeight, depolA, depolB] <;> linarith
  have hw_comm : ∀ j l : Fin 4,
      blochRep U j l * (Real.sqrt (depolWeight p l) : ℂ) =
        (Real.sqrt (depolWeight p j) : ℂ) * blochRep U j l := by
    intro j l
    by_cases hj : j = 0
    · subst hj; rw [blochRep_zero_left hU l]; split_ifs with hl
      · subst hl; ring
      · simp
    · by_cases hl : l = 0
      · subst hl; rw [blochRep_zero_right hU j]; simp [hj]
      · have hwl : depolWeight p l = depolB p := by fin_cases l <;> simp_all [depolWeight]
        have hwj : depolWeight p j = depolB p := by fin_cases j <;> simp_all [depolWeight]
        rw [hwl, hwj]; ring
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blochRep_real, depolCompApply,
    Matrix.of_apply]
  have h1 : ∑ l : Fin 4, (∑ m : Fin 4, blochRep U j m *
      (((Real.sqrt (depolWeight p m * depolWeight p l) : ℝ) : ℂ) * (pauliMat m * ρ * pauliMat l).trace)) *
      blochRep U k l =
      ((Real.sqrt (depolWeight p j * depolWeight p k) : ℝ) : ℂ) *
        ∑ m : Fin 4, ∑ l : Fin 4, blochRep U j m * blochRep U k l * (pauliMat m * ρ * pauliMat l).trace := by
    rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext l; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.sqrt_mul (hw_nn m), Real.sqrt_mul (hw_nn j), Complex.ofReal_mul, Complex.ofReal_mul]
    have hm := hw_comm j m
    have hl := hw_comm k l
    calc blochRep U j m * ((Real.sqrt (depolWeight p m) : ℂ) * (Real.sqrt (depolWeight p l) : ℂ) *
            (pauliMat m * ρ * pauliMat l).trace) * blochRep U k l
        = (blochRep U j m * (Real.sqrt (depolWeight p m) : ℂ)) *
          (blochRep U k l * (Real.sqrt (depolWeight p l) : ℂ)) * (pauliMat m * ρ * pauliMat l).trace := by ring
      _ = ((Real.sqrt (depolWeight p j) : ℂ) * blochRep U j m) *
          ((Real.sqrt (depolWeight p k) : ℂ) * blochRep U k l) * (pauliMat m * ρ * pauliMat l).trace := by
            rw [hm, hl]
      _ = (Real.sqrt (depolWeight p j) : ℂ) * (Real.sqrt (depolWeight p k) : ℂ) *
          (blochRep U j m * blochRep U k l * (pauliMat m * ρ * pauliMat l).trace) := by ring
  rw [h1, blochRep_trace_expand hU ρ j k]

/-- Reduction of any faithful qubit state `σ` and traceless Hermitian `X` to an axial state
`blochStateZ r` (`r ∈ [0, 1)`) and an `XZ`-plane direction `x X + z Z`. -/
lemma qubit_axial_reduction {σ X : Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : IsStrictlyPos σ) (hσtr : σ.trace = 1) (hXH : X.IsHermitian) (hXtr : X.trace = 0) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (r x z : ℝ),
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ 0 ≤ r ∧ r < 1 ∧
      σ = U * blochStateZ r * Uᴴ ∧
      X = U * ((x : ℂ) • pauliX + (z : ℂ) • pauliZ) * Uᴴ := by
  have hH := hσ.isHermitian
  let U0 : Matrix (Fin 2) (Fin 2) ℂ := hH.eigenvectorUnitary
  have hU0 : U0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := hH.eigenvectorUnitary.2
  have hl0 : 0 < hH.eigenvalues 0 := hσ.eigenvalues_pos 0
  have hl1 : 0 < hH.eigenvalues 1 := hσ.eigenvalues_pos 1
  have hlsum : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
    have htr := congrArg Matrix.trace (spectral_decomp_mat hH)
    rw [hσtr, Matrix.trace_mul_cycle, eigenvectorUnitary_mul_left hH, Matrix.one_mul] at htr
    have hre := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hre.symm
  have hU1_ex : ∃ (U1 : Matrix (Fin 2) (Fin 2) ℂ) (r : ℝ),
      U1 ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ 0 ≤ r ∧ r < 1 ∧ σ = U1 * blochStateZ r * U1ᴴ := by
    by_cases hge : hH.eigenvalues 1 ≤ hH.eigenvalues 0
    · refine ⟨U0, hH.eigenvalues 0 - hH.eigenvalues 1, hU0, by linarith, by linarith, ?_⟩
      conv_lhs => rw [spectral_decomp_mat hH]
      have hdiag : Matrix.diagonal (fun i : Fin 2 => (hH.eigenvalues i : ℂ)) =
          blochStateZ (hH.eigenvalues 0 - hH.eigenvalues 1) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [blochStateZ]
        · have : (1 + (hH.eigenvalues 0 - hH.eigenvalues 1) : ℂ) = 2 * (hH.eigenvalues 0 : ℂ) := by
            exact_mod_cast (by linarith : (1 + (hH.eigenvalues 0 - hH.eigenvalues 1) : ℝ) = 2 * hH.eigenvalues 0)
          rw [this]; ring
        · have : (1 - (hH.eigenvalues 0 - hH.eigenvalues 1) : ℂ) = 2 * (hH.eigenvalues 1 : ℂ) := by
            exact_mod_cast (by linarith : (1 - (hH.eigenvalues 0 - hH.eigenvalues 1) : ℝ) = 2 * hH.eigenvalues 1)
          rw [this]; ring
      rw [hdiag]
    · push Not at hge
      have hX_u : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        change pauliX * pauliXᴴ = 1
        rw [pauliX_isHermitian.eq]; exact pauliMat_mul_self 1
      refine ⟨U0 * pauliX, hH.eigenvalues 1 - hH.eigenvalues 0,
        Submonoid.mul_mem _ hU0 hX_u, by linarith, by linarith, ?_⟩
      conv_lhs => rw [spectral_decomp_mat hH]
      rw [Matrix.conjTranspose_mul, pauliX_isHermitian.eq]
      have hswap : pauliX * blochStateZ (hH.eigenvalues 1 - hH.eigenvalues 0) * pauliX =
          Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [pauliX, blochStateZ, Matrix.mul_apply, Fin.sum_univ_two]
        · have : (1 - (hH.eigenvalues 1 - hH.eigenvalues 0) : ℂ) = 2 * (hH.eigenvalues 0 : ℂ) := by
            exact_mod_cast (by linarith : (1 - (hH.eigenvalues 1 - hH.eigenvalues 0) : ℝ) = 2 * hH.eigenvalues 0)
          rw [this]; ring
        · have : (1 + (hH.eigenvalues 1 - hH.eigenvalues 0) : ℂ) = 2 * (hH.eigenvalues 1 : ℂ) := by
            exact_mod_cast (by linarith : (1 + (hH.eigenvalues 1 - hH.eigenvalues 0) : ℝ) = 2 * hH.eigenvalues 1)
          rw [this]; ring
      calc U0 * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U0ᴴ
          = U0 * (pauliX * blochStateZ (hH.eigenvalues 1 - hH.eigenvalues 0) * pauliX) * U0ᴴ := by
              rw [hswap]
        _ = U0 * pauliX * blochStateZ (hH.eigenvalues 1 - hH.eigenvalues 0) * (pauliX * U0ᴴ) := by
              simp only [Matrix.mul_assoc]
  obtain ⟨U1, r, hU1, hr0, hr1, hσ_eq⟩ := hU1_ex
  have hU1_r : U1 * U1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU1
  let X1 : Matrix (Fin 2) (Fin 2) ℂ := U1ᴴ * X * U1
  have hX1H : X1.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hXH.eq, ← Matrix.mul_assoc]
  have hX1tr : X1.trace = 0 := by
    rw [Matrix.trace_mul_cycle, hU1_r, Matrix.one_mul, hXtr]
  let w : ℂ := X1 0 1
  let z : ℝ := (X1 0 0).re
  let x : ℝ := ‖w‖
  let c : ℂ := if w = 0 then 1 else w / (x : ℂ)
  have hc_norm : star c * c = 1 := by
    dsimp only [c, x]
    split_ifs with hw
    · simp
    · have hxpos : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, mul_comm (starRingEnd ℂ w),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      field_simp [hxpos]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![c, 0; 0, 1]
  have hD_u : D ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change D * Dᴴ = 1
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [D, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [← Complex.star_def, mul_comm]; exact hc_norm
  have hD_r : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD_u
  have hD_bloch : D * blochStateZ r * Dᴴ = blochStateZ r := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [D, blochStateZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [← Complex.star_def]
    calc c * ((1 + (r : ℂ)) / 2) * star c = (star c * c) * ((1 + (r : ℂ)) / 2) := by ring
      _ = (1 + (r : ℂ)) / 2 := by rw [hc_norm, one_mul]
  have hX1_00 : X1 0 0 = (z : ℂ) := by
    have h00 := congrFun (congrFun hX1H.eq 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h00
    exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp h00])
  have hX1_11 : X1 1 1 = -(z : ℂ) := by
    have htr : X1 0 0 + X1 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hX1tr
    rw [hX1_00] at htr; linear_combination htr
  have hX1_10 : X1 1 0 = star w := by
    have h10 := congrFun (congrFun hX1H.eq 1) 0
    simpa [Matrix.conjTranspose_apply, w] using h10.symm
  have hcw : star c * w = (x : ℂ) := by
    dsimp only [c, x]
    split_ifs with hw
    · rw [hw]; simp
    · have hxpos : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ w),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      field_simp [hxpos]
  have hDX1 : Dᴴ * X1 * D = (x : ℂ) • pauliX + (z : ℂ) • pauliZ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [D, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        hX1_00, hX1_11, hX1_10]
    · rw [← Complex.star_def]
      calc star c * (z : ℂ) * c = (star c * c) * (z : ℂ) := by ring
        _ = (z : ℂ) := by rw [hc_norm, one_mul]
    · rw [← Complex.star_def]; exact hcw
    · have h := congrArg star hcw
      rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal] at h
      simpa [Complex.star_def, mul_comm] using h
  refine ⟨U1 * D, r, x, z, Submonoid.mul_mem _ hU1 hD_u, hr0, hr1, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc σ = U1 * blochStateZ r * U1ᴴ := hσ_eq
      _ = U1 * (D * blochStateZ r * Dᴴ) * U1ᴴ := by rw [hD_bloch]
      _ = U1 * D * blochStateZ r * (Dᴴ * U1ᴴ) := by simp only [Matrix.mul_assoc]
  · rw [← hDX1, Matrix.conjTranspose_mul]
    calc X = (U1 * U1ᴴ) * X * (U1 * U1ᴴ) := by rw [hU1_r, Matrix.one_mul, Matrix.mul_one]
      _ = U1 * X1 * U1ᴴ := by simp only [X1, Matrix.mul_assoc]
      _ = U1 * ((D * Dᴴ) * X1 * (D * Dᴴ)) * U1ᴴ := by rw [hD_r, Matrix.one_mul, Matrix.mul_one]
      _ = U1 * D * (Dᴴ * X1 * D) * (Dᴴ * U1ᴴ) := by simp only [Matrix.mul_assoc]

/-! ### Section 3: Environment Cross-Term Vanishing & Full Order on `(0, 1)` -/

private lemma integrableOn_Ioi_bkm_resolvent {I : Type*} [Fintype I] [DecidableEq I]
    {σ A : Matrix I I ℂ} (hσ : IsStrictlyPos σ) (hAH : A.IsHermitian) :
    IntegrableOn (fun t : ℝ => (A * posResolvent σ t * A * posResolvent σ t).trace.re) (Set.Ioi 0) := by
  have hH := hσ.isHermitian
  let U : Matrix I I ℂ := hH.eigenvectorUnitary
  let A' : Matrix I I ℂ := Uᴴ * A * U
  have hU'U := eigenvectorUnitary_mul_left hH
  have hUU' := eigenvectorUnitary_mul_right hH
  have hA'H : A'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hAH.eq, ← Matrix.mul_assoc]
  have hcongr : Set.EqOn
      (fun t : ℝ => ∑ j : I, ∑ k : I,
        Complex.normSq (A' j k) * ((hH.eigenvalues j + t) * (hH.eigenvalues k + t))⁻¹)
      (fun t : ℝ => (A * posResolvent σ t * A * posResolvent σ t).trace.re) (Set.Ioi 0) := by
    intro t _
    dsimp only
    let D : Matrix I I ℂ := Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ))
    have hres : posResolvent σ t = U * D * Uᴴ := matFunc_eq_of_isHermitian _ hH
    have hsimp : (A * posResolvent σ t * A * posResolvent σ t).trace =
        (A' * D * A' * D).trace := by
      rw [hres]
      have h1 : A * (U * D * Uᴴ) * A * (U * D * Uᴴ) = (U * (A' * D * A' * D)) * Uᴴ := by
        calc A * (U * D * Uᴴ) * A * (U * D * Uᴴ)
            = (U * Uᴴ) * A * U * D * Uᴴ * A * U * D * Uᴴ := by
                rw [hUU', Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = (U * (A' * D * A' * D)) * Uᴴ := by simp only [A', Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul]
    rw [hsimp]
    have htr_eq : (A' * D * A' * D).trace =
        ∑ j : I, ∑ k : I, ((Complex.normSq (A' j k) * ((hH.eigenvalues j + t) * (hH.eigenvalues k + t))⁻¹ : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hjk : A' k j = star (A' j k) := by
        have h := congrFun (congrFun hA'H.eq k) j
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hjk, Complex.star_def]
      have h1 : A' j k * (starRingEnd ℂ) (A' j k) = (Complex.normSq (A' j k) : ℂ) :=
        Complex.mul_conj _
      push_cast; rw [mul_inv]
      linear_combination (((hH.eigenvalues k + t)⁻¹ : ℂ) * ((hH.eigenvalues j + t)⁻¹ : ℂ)) * h1
    rw [htr_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
  refine IntegrableOn.congr_fun ?_ hcongr measurableSet_Ioi
  have hsum : ∀ (s : Finset I) (f : I → ℝ → ℝ),
      (∀ a ∈ s, IntegrableOn (f a) (Set.Ioi 0)) → IntegrableOn (fun t => ∑ a ∈ s, f a t) (Set.Ioi 0) := by
    intro s f hf; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 := (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
      exact h1.congr (Eventually.of_forall fun t => by simp [Finset.sum_insert ha])
  refine hsum Finset.univ
    (fun j t => ∑ k : I, Complex.normSq (A' j k) * ((hH.eigenvalues j + t) * (hH.eigenvalues k + t))⁻¹)
    fun j _ => ?_
  refine hsum Finset.univ
    (fun k t => Complex.normSq (A' j k) * ((hH.eigenvalues j + t) * (hH.eigenvalues k + t))⁻¹)
    fun k _ => ?_
  exact (integrableOn_Ioi_inv_mul (hσ.eigenvalues_pos j) (hσ.eigenvalues_pos k)).const_mul _

/-- Environment BKM cross-term vanishing for `x X + z Z` at `σ(r)`. -/
lemma bkm_depolComp_lincomb_XZ {p r x z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bkmMetric (depolCompApply p ((x : ℂ) • pauliX + (z : ℂ) • pauliZ))
      (depolCompApply p (blochStateZ r)) =
      x ^ 2 * bkmMetric (depolCompApply p pauliX) (depolCompApply p (blochStateZ r)) +
      z ^ 2 * bkmMetric (depolCompApply p pauliZ) (depolCompApply p (blochStateZ r)) := by
  let σE := depolCompApply p (blochStateZ r)
  let AX := depolCompApply p pauliX
  let AZ := depolCompApply p pauliZ
  have hσE : IsStrictlyPos σE := isStrictlyPos_depolComp_blochStateZ hp0 hp1 hr0 hr1
  have hXH : AX.IsHermitian := depolCompApply_isHermitian pauliX_isHermitian
  have hZH : AZ.IsHermitian := depolCompApply_isHermitian pauliZ_isHermitian
  have hlin : depolCompApply p ((x : ℂ) • pauliX + (z : ℂ) • pauliZ) =
      (x : ℂ) • AX + (z : ℂ) • AZ := by
    have hM := (depolCompChannel p hp0 hp1).map_add ((x : ℂ) • pauliX) ((z : ℂ) • pauliZ)
    have hS1 := (depolCompChannel p hp0 hp1).map_smul (x : ℂ) pauliX
    have hS2 := (depolCompChannel p hp0 hp1).map_smul (z : ℂ) pauliZ
    exact hM.trans (by rw [hS1, hS2]; rfl)
  have hXZH : ((x : ℂ) • AX + (z : ℂ) • AZ).IsHermitian := by
    rw [← hlin]; exact depolCompApply_isHermitian (by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [pauliX, pauliZ, Matrix.conjTranspose_apply])
  rw [hlin, bkmMetric_eq_resolvent_integral hXZH hσE, bkmMetric_eq_resolvent_integral hXH hσE,
    bkmMetric_eq_resolvent_integral hZH hσE]
  let S : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, -1, -1, 1]
  have hSS : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_four]
  have hS_σE : S * σE * S = σE := by
    ext i j
    have hσeq := depolCompApply_blochStateZ (r := r) hp0.le hp1.le
    dsimp only [σE]; rw [hσeq]
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_four]
  have hS_AZ : S * AZ * S = AZ := by
    ext i j
    have hZeq := depolCompApply_pauliZ hp0.le hp1.le
    dsimp only [AZ]; rw [hZeq]
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_four]
  have hS_AX : S * AX * S = -AX := by
    ext i j
    have hXeq := depolCompApply_pauliX hp0.le hp1.le
    dsimp only [AX]; rw [hXeq]
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_four]
  have hS_res : ∀ t : ℝ, 0 ≤ t → S * posResolvent σE t * S = posResolvent σE t := fun t ht => by
    refine (posResolvent_eq_of_mul_right hσE ht ?_).symm
    have hshift : σE + (t : ℂ) • 1 = S * (σE + (t : ℂ) • 1) * S := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS, hS_σE]
    calc (σE + (t : ℂ) • 1) * (S * posResolvent σE t * S)
        = (S * (σE + (t : ℂ) • 1) * S) * (S * posResolvent σE t * S) := by rw [← hshift]
      _ = S * ((σE + (t : ℂ) • 1) * (S * S) * posResolvent σE t) * S := by simp only [Matrix.mul_assoc]
      _ = S * ((σE + (t : ℂ) • 1) * posResolvent σE t) * S := by rw [hSS, Matrix.mul_one]
      _ = S * 1 * S := by rw [posResolvent_mul_right hσE ht]
      _ = 1 := by rw [Matrix.mul_one, hSS]
  have hcross : ∀ t : ℝ, 0 ≤ t →
      (AX * posResolvent σE t * AZ * posResolvent σE t).trace = 0 := fun t ht => by
    have hneg : (AX * posResolvent σE t * AZ * posResolvent σE t).trace =
        -(AX * posResolvent σE t * AZ * posResolvent σE t).trace := by
      have h1 : (S * AX * S) * (S * posResolvent σE t * S) * (S * AZ * S) * (S * posResolvent σE t * S) =
          S * (AX * posResolvent σE t * AZ * posResolvent σE t) * S := by
        calc (S * AX * S) * (S * posResolvent σE t * S) * (S * AZ * S) * (S * posResolvent σE t * S)
            = S * AX * (S * S) * posResolvent σE t * (S * S) * AZ * (S * S) * posResolvent σE t * S := by
                simp only [Matrix.mul_assoc]
          _ = S * (AX * posResolvent σE t * AZ * posResolvent σE t) * S := by
                rw [hSS]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      calc (AX * posResolvent σE t * AZ * posResolvent σE t).trace
          = (S * (AX * posResolvent σE t * AZ * posResolvent σE t) * S).trace := by
              rw [Matrix.trace_mul_comm (S * _) S, ← Matrix.mul_assoc, hSS, Matrix.one_mul]
        _ = ((S * AX * S) * (S * posResolvent σE t * S) * (S * AZ * S) * (S * posResolvent σE t * S)).trace := by
              rw [h1]
        _ = ((-AX) * posResolvent σE t * AZ * posResolvent σE t).trace := by
              rw [hS_AX, hS_AZ, hS_res t ht]
        _ = -(AX * posResolvent σE t * AZ * posResolvent σE t).trace := by
              simp only [Matrix.neg_mul, Matrix.trace_neg]
    linear_combination hneg / 2
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (((x : ℂ) • AX + (z : ℂ) • AZ) * posResolvent σE t *
        ((x : ℂ) • AX + (z : ℂ) • AZ) * posResolvent σE t).trace.re =
      x ^ 2 * (AX * posResolvent σE t * AX * posResolvent σE t).trace.re +
      z ^ 2 * (AZ * posResolvent σE t * AZ * posResolvent σE t).trace.re := fun t ht => by
    have hc1 := hcross t (Set.mem_Ioi.mp ht).le
    have hc2 : (AZ * posResolvent σE t * AX * posResolvent σE t).trace = 0 := by
      have hcyc : (AZ * posResolvent σE t * AX * posResolvent σE t).trace =
          (AX * posResolvent σE t * AZ * posResolvent σE t).trace := by
        rw [Matrix.mul_assoc (AZ * posResolvent σE t), Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      rw [hcyc, hc1]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hc1, hc2, mul_zero, add_zero, zero_add,
      Complex.add_re]
    have hre1 : ((x : ℂ) * ((x : ℂ) * (AX * posResolvent σE t * AX * posResolvent σE t).trace)).re =
        x ^ 2 * (AX * posResolvent σE t * AX * posResolvent σE t).trace.re := by
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    have hre2 : ((z : ℂ) * ((z : ℂ) * (AZ * posResolvent σE t * AZ * posResolvent σE t).trace)).re =
        z ^ 2 * (AZ * posResolvent σE t * AZ * posResolvent σE t).trace.re := by
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]
    rw [hre1, hre2]
  rw [setIntegral_congr_fun measurableSet_Ioi htr,
    MeasureTheory.integral_add ((integrableOn_Ioi_bkm_resolvent hσE hXH).const_mul _)
      ((integrableOn_Ioi_bkm_resolvent hσE hZH).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- **Theorem 1 (BKM dominance on `[pLn, 1)`)**:
For all `p ∈ [pLn, 1)`, `IsBkmDominated (depolChannel p) (depolCompChannel p)`. -/
theorem depol_isBkmDominated {p : ℝ} (hp0 : 0 < p) (hp1 : pLn ≤ p) (hp2 : p < 1) :
    IsBkmDominated (depolChannel p hp0 hp2) (depolCompChannel p hp0 hp2) := by
  intro σ X hσ hσtr hXH hXtr
  obtain ⟨U, r, x, z, hU, hr0, hr1, hσ_eq, hX_eq⟩ := qubit_axial_reduction hσ hσtr hXH hXtr
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hW := blochRep_unitary hU
  have hWW : blochRep U * (blochRep U)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hW' : (blochRep U)ᴴ * blochRep U = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hσr : IsStrictlyPos (blochStateZ r) := isStrictlyPos_diag2 (by linarith) (by linarith)
  have hXrzH : ((x : ℂ) • pauliX + (z : ℂ) • pauliZ).IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliZ, Matrix.conjTranspose_apply]
  have hBH : (depolApply p ((x : ℂ) • pauliX + (z : ℂ) • pauliZ)).IsHermitian :=
    (depolChannel p hp0 hp2).map_hermitian hXrzH
  have hBσ : IsStrictlyPos (depolApply p (blochStateZ r)) :=
    (depolChannel p hp0 hp2).map_strictlyPos hσr
  have hEH : (depolCompApply p ((x : ℂ) • pauliX + (z : ℂ) • pauliZ)).IsHermitian :=
    (depolCompChannel p hp0 hp2).map_hermitian hXrzH
  have hEσ : IsStrictlyPos (depolCompApply p (blochStateZ r)) :=
    (depolCompChannel p hp0 hp2).map_strictlyPos hσr
  change bkmMetric (depolApply p X) (depolApply p σ) ≤
    bkmMetric (depolCompApply p X) (depolCompApply p σ)
  rw [hσ_eq, hX_eq, depolApply_unitary_conj p hU, depolApply_unitary_conj p hU,
    depolCompApply_unitary_conj p hp0.le hp2.le hU, depolCompApply_unitary_conj p hp0.le hp2.le hU,
    bkmMetric_unitary_conj hBH hBσ hUU hU',
    bkmMetric_unitary_conj hEH hEσ hWW hW',
    bkm_depol_lincomb_XZ hp0 hp2 hr0 hr1, bkm_depolComp_lincomb_XZ hp0 hp2 hr0 hr1]
  exact thm_unassisted_ln_axial hp1 hp2 hr0 hr1

/-- **Theorem 1 (Order equivalence on `(0, 1)`)**:
For `p ∈ (0, 1)`, `D_p^c ⪰_{l.n.} D_p` if and only if `pLn ≤ p`. -/
theorem thm_unassisted_ln_order {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsLessNoisy (depolChannel p hp0 hp1) (depolCompChannel p hp0 hp1) ↔ pLn ≤ p := by
  have heq := lem_bkm_equiv (depolChannel p hp0 hp1) (depolCompChannel p hp0 hp1)
  have hiff : IsLessNoisy (depolChannel p hp0 hp1) (depolCompChannel p hp0 hp1) ↔
      IsBkmDominated (depolChannel p hp0 hp1) (depolCompChannel p hp0 hp1) :=
    heq.1.trans heq.2
  rw [hiff]
  constructor
  · intro hbkm
    by_contra hlt
    push Not at hlt
    have hgt := bkm_depol_Z_gt_comp_of_lt_pLn hp0 hlt
    have hσ0 : IsStrictlyPos (blochStateZ 0) := isStrictlyPos_diag2 (by norm_num) (by norm_num)
    have htr0 : (blochStateZ 0).trace = 1 := by
      simp [blochStateZ, Matrix.trace, Matrix.diag]; norm_num
    have hZtr : pauliZ.trace = 0 := by simp [pauliZ, Matrix.trace, Matrix.diag]
    have hle := hbkm (blochStateZ 0) pauliZ hσ0 htr0 pauliZ_isHermitian hZtr
    change bkmMetric (depolApply p pauliZ) (depolApply p (blochStateZ 0)) ≤
      bkmMetric (depolCompApply p pauliZ) (depolCompApply p (blochStateZ 0)) at hle
    linarith
  · intro hge
    exact depol_isBkmDominated hp0 hge hp1

/-! ### Section 4: Boundary Cases `p = 0`, `p = 1`, and Single-Letter Private Information `P^{(1)}` -/

/-- General (channel-agnostic) unassisted less-noisy predicate on raw matrix maps. -/
def IsLessNoisyRaw {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I]
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
    (M₁ : Matrix I I ℂ → Matrix O₁ O₁ ℂ) (M₂ : Matrix I I ℂ → Matrix O₂ O₂ ℂ) : Prop :=
  ∀ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix I I ℂ),
    (∀ x, 0 ≤ p x) → (∑ x, p x = 1) → (∀ x, IsDensityMatrix (ρ x)) →
    holevoNat p (fun x => M₁ (ρ x)) ≤ holevoNat p (fun x => M₂ (ρ x))

/-- Single-letter private information `P^{(1)}(M_1, M_2) = sup (χ(M_1) - χ(M_2))` in nats. -/
def singleLetterPrivateInfo {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I]
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
    (M₁ : Matrix I I ℂ → Matrix O₁ O₁ ℂ) (M₂ : Matrix I I ℂ → Matrix O₂ O₂ ℂ) : ℝ :=
  sSup { v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix I I ℂ),
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ x, IsDensityMatrix (ρ x)) ∧
    v = holevoNat p (fun x => M₁ (ρ x)) - holevoNat p (fun x => M₂ (ρ x)) }

private lemma relEntNat_self {I : Type*} [Fintype I] [DecidableEq I]
    {ρ : Matrix I I ℂ} (hρ : ρ.PosSemidef) : relEntNat ρ ρ = 0 := by
  rw [relEntNat_eq_trace_log hρ hρ (fun _ hv => hv), sub_self, Matrix.mul_zero, Matrix.trace_zero,
    Complex.zero_re]

lemma holevoNat_single {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Matrix I I ℂ) (hρ : IsDensityMatrix ρ) :
    holevoNat (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ρ) = 0 := by
  simp only [holevoNat, Fin.sum_univ_one, one_mul, Complex.ofReal_one, one_smul]
  exact relEntNat_self hρ.1

private lemma vecMulVec_posSemidef' {I : Type*} [Fintype I] [DecidableEq I] (u : I → ℂ) :
    (Matrix.vecMulVec u (star u)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul', mul_comm]
  · have hq : star w ⬝ᵥ (Matrix.vecMulVec u (star u)).mulVec w =
        (star u ⬝ᵥ w) * star (star u ⬝ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq, Complex.star_def, Complex.mul_conj, Complex.le_def]
    simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
    exact Complex.normSq_nonneg _

lemma singleLetterPrivateInfo_eq_zero_of_isLessNoisyRaw
    {I O₁ O₂ : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
    {M₁ : Matrix I I ℂ → Matrix O₁ O₁ ℂ} {M₂ : Matrix I I ℂ → Matrix O₂ O₂ ℂ}
    (hln : IsLessNoisyRaw M₁ M₂)
    (hdm1 : ∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (M₁ ρ))
    (hdm2 : ∀ ρ, IsDensityMatrix ρ → IsDensityMatrix (M₂ ρ)) :
    singleLetterPrivateInfo M₁ M₂ = 0 := by
  let S := { v : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix I I ℂ),
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ x, IsDensityMatrix (ρ x)) ∧
    v = holevoNat p (fun x => M₁ (ρ x)) - holevoNat p (fun x => M₂ (ρ x)) }
  have h0_mem : (0 : ℝ) ∈ S := by
    let i₀ : I := Classical.arbitrary I
    let ρ₀ : Matrix I I ℂ := Matrix.vecMulVec (Pi.single i₀ 1) (star (Pi.single i₀ 1))
    have hρ₀ : IsDensityMatrix ρ₀ := by
      refine ⟨vecMulVec_posSemidef' _, ?_⟩
      simp [ρ₀, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.single_apply]
    refine ⟨1, fun _ => 1, fun _ => ρ₀, fun _ => zero_le_one, by simp, fun _ => hρ₀, ?_⟩
    rw [holevoNat_single _ (hdm1 ρ₀ hρ₀), holevoNat_single _ (hdm2 ρ₀ hρ₀), sub_self]
  have hub : ∀ v ∈ S, v ≤ 0 := by
    rintro v ⟨m, p, ρ, hp, hsum, hρ, rfl⟩
    linarith [hln m p ρ hp hsum hρ]
  exact le_antisymm (csSup_le ⟨0, h0_mem⟩ hub) (le_csSup ⟨0, hub⟩ h0_mem)

/-- Boundary case `p = 0`: `D_0^c` is NOT less noisy than `D_0 = id`. -/
theorem thm_unassisted_ln_zero : ¬ IsLessNoisyRaw (depolApply 0) (depolCompApply 0) := by
  intro hln
  let ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
    | 0 => !![1, 0; 0, 0]
    | 1 => !![0, 0; 0, 1]
  have hρ : ∀ x : Fin 2, IsDensityMatrix (ρ x) := fun x => by
    fin_cases x
    · refine ⟨?_, by simp [ρ, Matrix.trace, Matrix.diag]⟩
      have : ρ 0 = Matrix.vecMulVec ![1, 0] (star ![1, 0]) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [ρ, Matrix.vecMulVec_apply]
      rw [this]; exact vecMulVec_posSemidef' _
    · refine ⟨?_, by simp [ρ, Matrix.trace, Matrix.diag]⟩
      have : ρ 1 = Matrix.vecMulVec ![0, 1] (star ![0, 1]) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [ρ, Matrix.vecMulVec_apply]
      rw [this]; exact vecMulVec_posSemidef' _
  have hle := hln 2 (fun _ => 1 / 2) ρ (fun _ => by norm_num) (by simp) hρ
  let e0 : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.vecMulVec (Pi.single (0 : Fin 4) 1) (star (Pi.single (0 : Fin 4) 1))
  have hcomp0 : ∀ x : Fin 2, depolCompApply 0 (ρ x) = e0 := fun x => by
    ext j k
    fin_cases x <;> fin_cases j <;> fin_cases k <;>
      simp [e0, depolCompApply, depolWeight, depolA, depolB, ρ, pauliMat, pauliI, pauliX, pauliY,
        pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMulVec_apply, Pi.single_apply]
  have hE0 : holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun x => depolCompApply 0 (ρ x)) = 0 := by
    simp only [holevoNat, hcomp0, Fin.sum_univ_two]
    have havg : ((1 / 2 : ℝ) : ℂ) • e0 + ((1 / 2 : ℝ) : ℂ) • e0 = e0 := by
      rw [← add_smul]; norm_num
    rw [havg, relEntNat_self (vecMulVec_posSemidef' _)]
    ring
  have hdep0 : ∀ x : Fin 2, depolApply 0 (ρ x) = ρ x := fun x => by
    simp [depolApply, depolA, depolB]
  have hB_pos : 0 < holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun x => depolApply 0 (ρ x)) := by
    simp only [holevoNat, hdep0, Fin.sum_univ_two]
    have havg : ((1 / 2 : ℝ) : ℂ) • ρ 0 + ((1 / 2 : ℝ) : ℂ) • ρ 1 = blochStateZ 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [ρ, blochStateZ]
    rw [havg]
    have hσ0 : IsStrictlyPos (blochStateZ 0) := isStrictlyPos_diag2 (by norm_num) (by norm_num)
    have hlog_σ0 : matLogNat (blochStateZ 0) = ((Real.log (1 / 2) : ℝ) : ℂ) • 1 := by
      have hH := hσ0.isHermitian
      have h1 : blochStateZ 0 = (((1 / 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [blochStateZ]
      have heig : ∀ i : Fin 2, hH.eigenvalues i = 1 / 2 := fun i => by
        let v := fun j => (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) j i
        have hvn := eigenvec_norm_one hH i
        have hq := eigenvec_mulVec hH i
        have h1v : (blochStateZ 0).mulVec v = ((1 / 2 : ℝ) : ℂ) • v := by
          rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec]
        have hdot := congrArg (fun u => star v ⬝ᵥ u) (hq.symm.trans h1v)
        rw [dotProduct_smul, dotProduct_smul, hvn, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hdot
        exact Complex.ofReal_injective hdot
      rw [matLogNat, matFunc_eq_of_isHermitian _ hH]
      have hD : Matrix.diagonal (fun i : Fin 2 => ((if 0 < hH.eigenvalues i then Real.log (hH.eigenvalues i) else 0 : ℝ) : ℂ)) =
          ((Real.log (1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [heig]
      rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, eigenvectorUnitary_mul_right hH]
    have hlog_ρ0 : ρ 0 * matLogNat (ρ 0) = 0 := by
      have hH := (hρ 0).1.isHermitian
      have hspec := spectral_decomp_mat hH
      have hdiag : ∀ i : Fin 2, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i => by
        let v := fun j => (hH.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) j i
        have hvn := eigenvec_norm_one hH i
        have hq := eigenvec_mulVec hH i
        have hsq : ρ 0 * ρ 0 = ρ 0 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [ρ, Matrix.mul_apply, Fin.sum_univ_two]
        have h2 : (ρ 0).mulVec ((ρ 0).mulVec v) = (ρ 0).mulVec v := by
          rw [Matrix.mulVec_mulVec, hsq]
        rw [hq, Matrix.mulVec_smul, hq, smul_smul] at h2
        have hdot := congrArg (fun u => star v ⬝ᵥ u) h2
        rw [dotProduct_smul, dotProduct_smul, hvn, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hdot
        have hr : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by
          exact_mod_cast hdot
        rcases mul_eq_zero.mp (by linarith : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0) with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      rw [matLogNat, matFunc_eq_of_isHermitian _ hH]
      have hD0 : Matrix.diagonal (fun i : Fin 2 => ((if 0 < hH.eigenvalues i then Real.log (hH.eigenvalues i) else 0 : ℝ) : ℂ)) = 0 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp only [Matrix.diagonal_apply, Matrix.zero_apply]
        · rcases hdiag 0 with h | h <;> simp [h]
        · simp
        · simp
        · rcases hdiag 1 with h | h <;> simp [h]
      rw [hD0, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero]
    have hD0 : relEntNat (ρ 0) (blochStateZ 0) = Real.log 2 := by
      rw [relEntNat_eq_trace_log (hρ 0).1 hσ0.posSemidef (suppIncluded_of_isStrictlyPos _ hσ0),
        Matrix.mul_sub, hlog_ρ0, zero_sub, hlog_σ0, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_neg, Matrix.trace_smul, (hρ 0).2, smul_eq_mul, mul_one,
        Complex.neg_re, Complex.ofReal_re, Real.log_div one_ne_zero two_ne_zero, Real.log_one,
        zero_sub, neg_neg]
    have hD1 : 0 ≤ relEntNat (ρ 1) (blochStateZ 0) :=
      mul_nonneg (Real.log_pos one_lt_two).le
        (qRelEnt_nonneg (hρ 1).1 hσ0.posSemidef (suppIncluded_of_isStrictlyPos _ hσ0)
          (by rw [(hρ 1).2]; simp [blochStateZ, Matrix.trace, Matrix.diag]; norm_num))
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  linarith

/-- Explicit 7-Kraus degrading map `Φ : M_4(ℂ) → M_2(ℂ)` realizing `D_1 = Φ ∘ D_1^c`. -/
private def degrad1Kraus : Fin 7 → Matrix (Fin 2) (Fin 4) ℂ
  | 0 => Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  | 1 => ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • Matrix.vecMulVec ![1, -1] (star ![0, 0, 1, Complex.I])
  | 2 => ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • Matrix.vecMulVec ![1, 1] (star ![0, 0, 1, -Complex.I])
  | 3 => ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • Matrix.vecMulVec ![1, -Complex.I] (star ![0, 1, 0, -Complex.I])
  | 4 => ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • Matrix.vecMulVec ![1, Complex.I] (star ![0, 1, 0, Complex.I])
  | 5 => ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec ![0, 1] (star ![0, 1, Complex.I, 0])
  | 6 => ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec ![1, 0] (star ![0, 1, -Complex.I, 0])

private lemma degrad1Kraus_tp :
    ∑ m : Fin 7, (degrad1Kraus m)ᴴ * degrad1Kraus m = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext i j
  simp only [Matrix.sum_apply, Fin.sum_univ_seven, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, degrad1Kraus, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, Pi.star_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Complex.conj_ofReal] <;> ring_nf <;> simp [Complex.I_sq, hsq] <;> norm_num

private lemma degrad1Kraus_apply_depolComp1 (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ m : Fin 7, degrad1Kraus m * depolCompApply 1 ρ * (degrad1Kraus m)ᴴ = depolApply 1 ρ := by
  have hsq : Real.sqrt ((1 / 3 : ℝ) * (1 / 3)) = 1 / 3 := Real.sqrt_mul_self (by norm_num)
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext a b
  simp only [Matrix.sum_apply, Fin.sum_univ_seven, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_four, degrad1Kraus, depolCompApply, depolApply, depolWeight, depolA, depolB,
    pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul, Pi.star_apply, Matrix.trace, Matrix.diag,
    Fin.sum_univ_two, hsq]
  fin_cases a <;> fin_cases b <;>
    simp [Complex.conj_ofReal] <;> ring_nf <;> simp [Complex.I_sq, hsq2] <;> ring

private lemma suppIncluded_of_posSemidef_quad_zero {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℂ} (hA : A.PosSemidef) {v : I → ℂ}
    (hq0 : (star v ⬝ᵥ A.mulVec v).re = 0) : A.mulVec v = 0 := by
  have hH := hA.1
  have hspec := spectral_decomp_mat hH
  generalize (hH.eigenvectorUnitary : Matrix I I ℂ) = U at hspec
  let w : I → ℂ := Uᴴ.mulVec v
  have hqsum : (star v ⬝ᵥ A.mulVec v).re = ∑ k : I, hH.eigenvalues k * ‖w k‖ ^ 2 := by
    conv_lhs => rw [hspec]
    have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ).mulVec v =
        ∑ k : I, ((hH.eigenvalues k * ‖w k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hsw : star v ᵥ* U = star w := by
        ext k; simp only [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsw]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (starRingEnd ℂ) (w k) * ((hH.eigenvalues k : ℂ) * w k) =
        (hH.eigenvalues k : ℂ) * ((‖w k‖ ^ 2 : ℝ) : ℂ)
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj (w k)]; ring
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
  rw [hqsum] at hq0
  have hterm0 : ∀ k : I, hH.eigenvalues k * ‖w k‖ ^ 2 = 0 := fun k => by
    have hle : hH.eigenvalues k * ‖w k‖ ^ 2 ≤ 0 := by
      rw [← hq0]
      exact Finset.single_le_sum (fun j _ => mul_nonneg (hA.eigenvalues_nonneg j) (sq_nonneg _)) (Finset.mem_univ k)
    exact le_antisymm hle (mul_nonneg (hA.eigenvalues_nonneg k) (sq_nonneg _))
  have hDw : (Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ))).mulVec w = 0 := by
    ext k
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.mp (hterm0 k) with hl | hw
    · simp [hl]
    · have hw0 : w k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw)
      simp [hw0]
  rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change U.mulVec ((Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ))).mulVec w) = 0
  rw [hDw, Matrix.mulVec_zero]

/-- Boundary case `p = 1`: `D_1^c` is unassisted less noisy than `D_1` (via explicit antidegradability). -/
theorem thm_unassisted_ln_one : IsLessNoisyRaw (depolApply 1) (depolCompApply 1) := by
  intro m p ρ hp hsum hρ
  simp only [holevoNat, relEntNat]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.log_pos one_lt_two).le) (hp x)
    have hρE : ∀ y : Fin m, (depolCompApply 1 (ρ y)).PosSemidef := fun y =>
      depolCompApply_posSemidef zero_le_one le_rfl (hρ y).1
    have havgE_psd : (∑ y : Fin m, (p y : ℂ) • depolCompApply 1 (ρ y)).PosSemidef := by
      have hsub : ∀ s : Finset (Fin m), (∑ y ∈ s, (p y : ℂ) • depolCompApply 1 (ρ y)).PosSemidef := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp [Matrix.PosSemidef.zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact ((hρE a).smul (Complex.le_def.mpr ⟨by simpa using hp a, by simp⟩)).add ih
      exact hsub Finset.univ
    have hsupp : suppIncluded (depolCompApply 1 (ρ x)) (∑ y : Fin m, (p y : ℂ) • depolCompApply 1 (ρ y)) := by
      intro v hv
      have hzero : (star v ⬝ᵥ (∑ y : Fin m, (p y : ℂ) • depolCompApply 1 (ρ y)).mulVec v).re = 0 := by
        rw [hv, dotProduct_zero, Complex.zero_re]
      have hmul : (∑ y : Fin m, (p y : ℂ) • depolCompApply 1 (ρ y)).mulVec v =
          ∑ y : Fin m, (p y : ℂ) • (depolCompApply 1 (ρ y)).mulVec v := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring
      have hsum_re : (star v ⬝ᵥ (∑ y : Fin m, (p y : ℂ) • depolCompApply 1 (ρ y)).mulVec v).re =
          ∑ y : Fin m, p y * (star v ⬝ᵥ (depolCompApply 1 (ρ y)).mulVec v).re := by
        rw [hmul, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => by
          rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [hsum_re] at hzero
      have hle : p x * (star v ⬝ᵥ (depolCompApply 1 (ρ x)).mulVec v).re ≤ 0 := by
        rw [← hzero]
        exact Finset.single_le_sum (fun y _ => mul_nonneg (hp y) ((hρE y).re_dotProduct_nonneg v)) (Finset.mem_univ x)
      have hq0 : (star v ⬝ᵥ (depolCompApply 1 (ρ x)).mulVec v).re = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hle hpx_pos) ((hρE x).re_dotProduct_nonneg v)
      exact suppIncluded_of_posSemidef_quad_zero (hρE x) hq0
    have hdpi := qRelEnt_kraus_le (by norm_num : 0 < 7) degrad1Kraus degrad1Kraus_tp
      (hρE x) havgE_psd hsupp
    have havg_eq : ∑ k : Fin 7, degrad1Kraus k * (∑ y : Fin m, (p y : ℂ) • depolCompApply 1 (ρ y)) * (degrad1Kraus k)ᴴ =
        ∑ y : Fin m, (p y : ℂ) • depolApply 1 (ρ y) := by
      calc ∑ k : Fin 7, degrad1Kraus k * (∑ y : Fin m, (p y : ℂ) • depolCompApply 1 (ρ y)) * (degrad1Kraus k)ᴴ
          = ∑ k : Fin 7, ∑ y : Fin m, (p y : ℂ) • (degrad1Kraus k * depolCompApply 1 (ρ y) * (degrad1Kraus k)ᴴ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Matrix.mul_sum, Matrix.sum_mul]
              refine Finset.sum_congr rfl fun y _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = ∑ y : Fin m, (p y : ℂ) • (∑ k : Fin 7, degrad1Kraus k * depolCompApply 1 (ρ y) * (degrad1Kraus k)ᴴ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => by rw [Finset.smul_sum]
        _ = ∑ y : Fin m, (p y : ℂ) • depolApply 1 (ρ y) := by
              refine Finset.sum_congr rfl fun y _ => by rw [degrad1Kraus_apply_depolComp1]
    rwa [degrad1Kraus_apply_depolComp1, havg_eq] at hdpi

/-- **Theorem 1 (`thm:unassisted-ln`) — Complete Statement**:
For all `p ∈ [0, 1]`:
1. `D_p^c` is unassisted less noisy than `D_p` if and only if `p ∈ [pLn, 1]`.
2. In particular, `P^{(1)}(D_p) = 0` for every `p ∈ [pLn, 1]`. -/
theorem thm_unassisted_ln {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (IsLessNoisyRaw (depolApply p) (depolCompApply p) ↔ pLn ≤ p) ∧
    (pLn ≤ p → singleLetterPrivateInfo (depolApply p) (depolCompApply p) = 0) := by
  have hiff : IsLessNoisyRaw (depolApply p) (depolCompApply p) ↔ pLn ≤ p := by
    rcases eq_or_lt_of_le hp0 with rfl | hp0'
    · constructor
      · intro h; exact absurd h thm_unassisted_ln_zero
      · intro h; linarith [pLn_bracket.1, show (0 : ℝ) < pLnLo by unfold pLnLo; norm_num]
    · rcases eq_or_lt_of_le hp1 with rfl | hp1'
      · exact ⟨fun _ => le_trans pLn_bracket.2 (by unfold pLnHi; norm_num), fun _ => thm_unassisted_ln_one⟩
      · exact thm_unassisted_ln_order hp0' hp1'
  refine ⟨hiff, fun hge => ?_⟩
  refine singleLetterPrivateInfo_eq_zero_of_isLessNoisyRaw (hiff.mpr hge) ?_ ?_
  · intro ρ hρ; exact ⟨depolApply_posSemidef hp0 hp1 hρ.1, (depolApply_trace p ρ).trans hρ.2⟩
  · intro ρ hρ; exact ⟨depolCompApply_posSemidef hp0 hp1 hρ.1, (depolCompApply_trace hp0 hp1 ρ).trans hρ.2⟩

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
