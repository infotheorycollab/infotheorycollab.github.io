import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.BinaryReduction

/-!
# Local BKM Representation for Binary Mixtures of Quantum States (Lemma 2)

This module proves **Lemma 2** of the manuscript for arbitrary finite-dimensional quantum states
`A, B : DensityMatrix d` (possibly rank-deficient):
1. Isometric co-restriction `pairSuppRank`, `pairSuppIso`, `pairCorestrictA`, `pairCorestrictB`
   onto the common support `supp(A) + supp(B) = supp((A + B)/2)`, on which every interior mixture
   `S_r(q) = q A_r + (1 - q) B_r` (`q ∈ (0, 1)`) is strictly positive definite and satisfies
   `D(S(p) ‖ S(q)) = D(S_r(p) ‖ S_r(q))`.
2. `binaryMixG A B q hq0 hq1 u`: the non-Hermitian `M_u⁻¹` quadratic form `⟨H(q), M_u⁻¹(H(q))⟩`
   on `supp(S(q))`.
3. `binaryMixLocalBkm A B q hq0 hq1`: the local BKM ratio `a(q) = ‖H(q)‖²_{BKM, S(q)}`.
4. **Lemma 2(1)** (`lemma2_localBkm_eq_integral` and `lemma2_negEntropy_second_deriv`):
   `a(q) = q(1 - q) Φ''(q) = ∫_0^1 g(u) du` for every `q ∈ (0, 1)`.
5. **Lemma 2(2)** (`lemma2_sup_div_eq_sup_localBkm`):
   `sup_{p, q ∈ (0, 1), p ≠ q} D(S(p) ‖ S(q)) / D(Bern(p) ‖ Bern(q)) = sup_{q ∈ (0, 1)} a(q)`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### 1. Isometry Invariance of Umegaki Relative Entropy -/

/-- Any isometry `V : Fin d × Fin r` (`Vᴴ * V = 1_r`) preserves `umegakiD` under `X ↦ V X Vᴴ`. -/
lemma umegakiD_isometry_eq {r d : ℕ} (V : Matrix (Fin d) (Fin r) ℂ) (hV : Vᴴ * V = 1)
    (ρ σ : DensityMatrix r) (ρ' σ' : DensityMatrix d)
    (hρ' : ρ'.mat = V * ρ.mat * Vᴴ) (hσ' : σ'.mat = V * σ.mat * Vᴴ) :
    umegakiD ρ' σ' = umegakiD ρ σ := by
  by_cases hr : r = 0
  · subst hr
    have ht := ρ.trace_one
    simp [Matrix.trace] at ht
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
  let Φ : QuantumChannel r d :=
    { numKraus := 1
      kraus := fun _ => V
      tracePreserving := by simp [hV] }
  let Pperp := 1 - V * Vᴴ
  have hPperp_herm : Pperp.IsHermitian := by
    dsimp only [Pperp]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPperp_sq : Pperpᴴ * Pperp = Pperp := by
    rw [hPperp_herm.eq]
    dsimp only [Pperp]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    have h4 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
      calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
    rw [h4]; abel
  let r0 : Fin r := ⟨0, hr_pos⟩
  let rowP (i : Fin d) : Matrix (Fin r) (Fin d) ℂ :=
    Matrix.of fun a c => if a = r0 then Pperp i c else 0
  let Ψ : QuantumChannel d r :=
    { numKraus := d + 1
      kraus := Fin.cases Vᴴ rowP
      tracePreserving := by
        change ∑ idx : Fin (d + 1), (Fin.cases Vᴴ rowP idx)ᴴ * Fin.cases Vᴴ rowP idx = 1
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, Matrix.conjTranspose_conjTranspose]
        have htail : ∑ i : Fin d, (rowP i)ᴴ * rowP i = Pperp := by
          ext a c
          rw [Matrix.sum_apply, ← hPperp_sq, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_apply, Finset.sum_eq_single r0]
          · simp [rowP, Matrix.conjTranspose_apply]
          · intro b _ hbr0; simp [rowP, Matrix.conjTranspose_apply, hbr0]
          · intro h; exact absurd (Finset.mem_univ r0) h
        rw [htail]; dsimp only [Pperp]; abel }
  have hΦ_apply : ∀ X : Matrix (Fin r) (Fin r) ℂ, Φ.applyMat X = V * X * Vᴴ := fun X => by
    simp [Φ, QuantumChannel.applyMat]
  have hΨ_apply : ∀ X : Matrix (Fin r) (Fin r) ℂ, Ψ.applyMat (V * X * Vᴴ) = X := fun X => by
    unfold QuantumChannel.applyMat Ψ
    dsimp only
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Matrix.conjTranspose_conjTranspose]
    have h1 : Vᴴ * (V * X * Vᴴ) * V = X := by
      calc Vᴴ * (V * X * Vᴴ) * V = (Vᴴ * V) * X * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    have hPV : Pperp * V = 0 := by
      dsimp only [Pperp]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
    have h2 : ∑ i : Fin d, rowP i * (V * X * Vᴴ) * (rowP i)ᴴ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hleft : rowP i * V = 0 := by
        ext a b
        simp only [rowP, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
        by_cases ha : a = r0
        · subst ha
          have := congrFun (congrFun hPV i) b
          simpa [Matrix.mul_apply] using this
        · simp [ha]
      calc rowP i * (V * X * Vᴴ) * (rowP i)ᴴ
          = ((rowP i * V) * X) * Vᴴ * (rowP i)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hleft, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, h2, add_zero]
  have hρ_eq : applyDensity Φ ρ = ρ' := densityMatrix_ext (by rw [hρ']; exact hΦ_apply ρ.mat)
  have hσ_eq : applyDensity Φ σ = σ' := densityMatrix_ext (by rw [hσ']; exact hΦ_apply σ.mat)
  have hρ_back : applyDensity Ψ ρ' = ρ := densityMatrix_ext (by change Ψ.applyMat ρ'.mat = ρ.mat; rw [hρ']; exact hΨ_apply ρ.mat)
  have hσ_back : applyDensity Ψ σ' = σ := densityMatrix_ext (by change Ψ.applyMat σ'.mat = σ.mat; rw [hσ']; exact hΨ_apply σ.mat)
  exact le_antisymm
    (by rw [← hρ_eq, ← hσ_eq]; exact umegakiD_dpi Φ ρ σ)
    (by rw [← hρ_back, ← hσ_back]; exact umegakiD_dpi Ψ ρ' σ')

/-! ### 2. Support Co-Restriction of a Pair of States `(A, B)` -/

/-- Support index set of `(A + B)/2`. -/
def pairSuppFinset {d : ℕ} (A B : DensityMatrix d) : Finset (Fin d) :=
  let S := mixDensity (1 / 2) (by norm_num) (by norm_num) A B
  Finset.univ.filter (fun i : Fin d => 0 < S.posSemidef.isHermitian.eigenvalues i)

/-- Dimension `r = dim(supp(A) + supp(B))` of the common support of `A` and `B`. -/
def pairSuppRank {d : ℕ} (A B : DensityMatrix d) : ℕ :=
  (pairSuppFinset A B).card

/-- Canonical equivalence between `Fin (pairSuppRank A B)` and `pairSuppFinset A B`. -/
def pairSuppEquiv {d : ℕ} (A B : DensityMatrix d) :
    Fin (pairSuppRank A B) ≃ { i : Fin d // i ∈ pairSuppFinset A B } :=
  (pairSuppFinset A B).equivFin.symm

/-- Isometric inclusion `V : Fin d × Fin r` of `supp(A) + supp(B)` into `ℂ^d`. -/
def pairSuppIso {d : ℕ} (A B : DensityMatrix d) : Matrix (Fin d) (Fin (pairSuppRank A B)) ℂ :=
  let S := mixDensity (1 / 2) (by norm_num) (by norm_num) A B
  let U := hermEigUnitary S.posSemidef.isHermitian
  Matrix.of fun i j => U i (pairSuppEquiv A B j).1

lemma pairSuppIso_apply {d : ℕ} (A B : DensityMatrix d) (i : Fin d) (j : Fin (pairSuppRank A B)) :
    pairSuppIso A B i j =
      hermEigUnitary (mixDensity (1 / 2) (by norm_num) (by norm_num) A B).posSemidef.isHermitian
        i (pairSuppEquiv A B j).1 := rfl

lemma pairSuppIso_mul_self {d : ℕ} (A B : DensityMatrix d) :
    (pairSuppIso A B)ᴴ * pairSuppIso A B = 1 := by
  let S := mixDensity (1 / 2) (by norm_num) (by norm_num) A B
  let hH := S.posSemidef.isHermitian
  let U := hermEigUnitary hH
  let e := pairSuppEquiv A B
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hU := congrFun (congrFun (hermEigUnitary_mul_self hH) (e j).1) (e k).1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hU
  have hiff : (e j).1 = (e k).1 ↔ j = k := by
    constructor
    · intro h; exact e.injective (Subtype.ext h)
    · intro h; subst h; rfl
  change ∑ x : Fin d, star (U x (e j).1) * U x (e k).1 = if j = k then 1 else 0
  rw [hU]
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos (hiff.mpr hjk)]
  · rw [if_neg hjk, if_neg (mt hiff.mp hjk)]

/-- `V Vᴴ A V Vᴴ = A` and `V Vᴴ B V Vᴴ = B` for the common support isometry `V = pairSuppIso A B`. -/
lemma pairSuppIso_proj_eq {d : ℕ} (A B : DensityMatrix d) :
    let V := pairSuppIso A B
    (V * Vᴴ) * A.mat * (V * Vᴴ) = A.mat ∧ (V * Vᴴ) * B.mat * (V * Vᴴ) = B.mat := by
  let S := mixDensity (1 / 2) (by norm_num) (by norm_num) A B
  let hH := S.posSemidef.isHermitian
  let U := hermEigUnitary hH
  let V := pairSuppIso A B
  let e := pairSuppEquiv A B
  -- `1 - V Vᴴ` maps every vector into `ker(S) ⊆ ker(A) ∩ ker(B)`.
  have hPV : ∀ (M : Matrix (Fin d) (Fin d) ℂ), M.PosSemidef → KernelSub M S.mat →
      (V * Vᴴ) * M * (V * Vᴴ) = M := by
    intro M hM hker
    have hP_M : (1 - V * Vᴴ) * M = 0 := by
      -- Show `((1 - V Vᴴ)ᴴ * v)` is in `ker(S)` for every `v`, hence `M * (1 - V Vᴴ) = 0`.
      have hM_P : M * (1 - V * Vᴴ) = 0 := by
        ext r c
        have hcol : (M * (1 - V * Vᴴ)).mulVec (Pi.single c 1) r = 0 := by
          rw [← Matrix.mulVec_mulVec]
          have hv : S.mat.mulVec ((1 - V * Vᴴ).mulVec (Pi.single c 1)) = 0 := by
            let w := (1 - V * Vᴴ).mulVec (Pi.single c 1)
            -- Show `Uᴴ * w` vanishes on `pairSuppFinset A B`.
            have hUw : ∀ i : Fin d, i ∈ pairSuppFinset A B → (Uᴴ.mulVec w) i = 0 := by
              intro i hi
              dsimp only [w]
              rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one]
              -- `Uᴴ * V * Vᴴ` on row `i ∈ pairSuppFinset` equals row `i` of `Uᴴ`.
              have hrow : ∀ j : Fin d, (Uᴴ * (V * Vᴴ)) i j = Uᴴ i j := fun j => by
                rw [← Matrix.mul_assoc, Matrix.mul_apply]
                have hUV : ∀ k : Fin (pairSuppRank A B), (Uᴴ * V) i k = if (e k).1 = i then 1 else 0 := fun k => by
                  have hU := congrFun (congrFun (hermEigUnitary_mul_self hH) i) (e k).1
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hU
                  rw [Matrix.mul_apply]
                  simp only [Matrix.conjTranspose_apply, V, pairSuppIso_apply]
                  rw [show (∑ x : Fin d, star (U x i) *
                      hermEigUnitary (mixDensity (1 / 2) (by norm_num) (by norm_num) A B).posSemidef.isHermitian x (pairSuppEquiv A B k).1) =
                      if i = (e k).1 then 1 else 0 from hU]
                  by_cases heq : i = (e k).1
                  · rw [if_pos heq, if_pos heq.symm]
                  · rw [if_neg heq, if_neg (Ne.symm heq)]
                simp_rw [hUV]
                rw [Finset.sum_eq_single (e.symm ⟨i, hi⟩)]
                · have he_eq : (e (e.symm ⟨i, hi⟩)).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
                  rw [if_pos he_eq, one_mul]
                  simp only [Matrix.conjTranspose_apply, V, pairSuppIso_apply]
                  change star (U j (e (e.symm ⟨i, hi⟩)).1) = star (U j i)
                  rw [he_eq]
                · intro k _ hkne
                  have : (e k).1 ≠ i := fun h => hkne (by apply e.injective; exact Subtype.ext (by simpa using h))
                  rw [if_neg this, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
              simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
              refine Finset.sum_eq_zero fun j _ => ?_
              rw [hrow j, sub_self, zero_mul]
            rw [hermEig_spectral hH, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            have hDw : (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).mulVec (Uᴴ.mulVec w) = 0 := by
              ext i
              simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
              by_cases hi : 0 < hH.eigenvalues i
              · have hmem : i ∈ pairSuppFinset A B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
                rw [hUw i hmem, mul_zero]
              · have h0 : hH.eigenvalues i = 0 := le_antisymm (not_lt.mp hi) (S.posSemidef.eigenvalues_nonneg i)
                simp [h0]
            rw [hDw, Matrix.mulVec_zero]
          have hMv := hker _ hv
          exact congrFun hMv r
        simpa [Matrix.mulVec_single] using hcol
      have h := congrArg Matrix.conjTranspose hM_P
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hM.isHermitian.eq,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] at h
      exact h
    have hM_P : M * (1 - V * Vᴴ) = 0 := by
      have h := congrArg Matrix.conjTranspose hP_M
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hM.isHermitian.eq,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] at h
      exact h
    have h1 : (V * Vᴴ) * M = M := by
      have := hP_M; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this; exact this.symm
    have h2 : M * (V * Vᴴ) = M := by
      have := hM_P; rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this; exact this.symm
    rw [h1, h2]
  have hkerA : KernelSub A.mat S.mat := by
    intro v hv
    have hvS : star v ⬝ᵥ S.mat.mulVec v = 0 := by rw [hv, dotProduct_zero]
    have hA_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp A.posSemidef).2 v
    have hB_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp B.posSemidef).2 v
    have hlin : star v ⬝ᵥ S.mat.mulVec v =
        ((1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ A.mat.mulVec v) + ((1 - 1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ B.mat.mulVec v) := by
      simp [S, mixDensity, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [hlin] at hvS
    have hre := congrArg Complex.re hvS
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at hre
    have hAre := (Complex.nonneg_iff.mp hA_nn).1
    have hBre := (Complex.nonneg_iff.mp hB_nn).1
    exact posSemidef_mulVec_eq_zero_of_quad_eq_zero A.posSemidef
      (Complex.ext (by rw [Complex.zero_re]; linarith) (Complex.nonneg_iff.mp hA_nn).2.symm)
  have hkerB : KernelSub B.mat S.mat := by
    intro v hv
    have hvS : star v ⬝ᵥ S.mat.mulVec v = 0 := by rw [hv, dotProduct_zero]
    have hA_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp A.posSemidef).2 v
    have hB_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp B.posSemidef).2 v
    have hlin : star v ⬝ᵥ S.mat.mulVec v =
        ((1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ A.mat.mulVec v) + ((1 - 1 / 2 : ℝ) : ℂ) * (star v ⬝ᵥ B.mat.mulVec v) := by
      simp [S, mixDensity, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [hlin] at hvS
    have hre := congrArg Complex.re hvS
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.zero_re] at hre
    have hAre := (Complex.nonneg_iff.mp hA_nn).1
    have hBre := (Complex.nonneg_iff.mp hB_nn).1
    exact posSemidef_mulVec_eq_zero_of_quad_eq_zero B.posSemidef
      (Complex.ext (by rw [Complex.zero_re]; linarith) (Complex.nonneg_iff.mp hB_nn).2.symm)
  exact ⟨hPV A.mat A.posSemidef hkerA, hPV B.mat B.posSemidef hkerB⟩

/-- Co-restriction of `A` onto `supp(A) + supp(B)`. -/
def pairCorestrictA {d : ℕ} (A B : DensityMatrix d) : DensityMatrix (pairSuppRank A B) where
  mat := (pairSuppIso A B)ᴴ * A.mat * pairSuppIso A B
  posSemidef := posSemidef_conj A.posSemidef (pairSuppIso A B)
  trace_one := by
    have hproj := (pairSuppIso_proj_eq A B).1
    have h1 : A.mat.trace = ((pairSuppIso A B)ᴴ * A.mat * pairSuppIso A B).trace := by
      conv_lhs => rw [← hproj]
      calc (pairSuppIso A B * (pairSuppIso A B)ᴴ * A.mat * (pairSuppIso A B * (pairSuppIso A B)ᴴ)).trace
          = ((pairSuppIso A B)ᴴ * (pairSuppIso A B * (pairSuppIso A B)ᴴ * A.mat * pairSuppIso A B)).trace := by
              rw [← Matrix.mul_assoc _ (pairSuppIso A B), Matrix.trace_mul_comm _ (pairSuppIso A B)ᴴ]
        _ = (((pairSuppIso A B)ᴴ * pairSuppIso A B) * (pairSuppIso A B)ᴴ * A.mat * pairSuppIso A B).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((pairSuppIso A B)ᴴ * A.mat * pairSuppIso A B).trace := by
              rw [pairSuppIso_mul_self, Matrix.one_mul]
    rw [← h1, A.trace_one]

/-- Co-restriction of `B` onto `supp(A) + supp(B)`. -/
def pairCorestrictB {d : ℕ} (A B : DensityMatrix d) : DensityMatrix (pairSuppRank A B) where
  mat := (pairSuppIso A B)ᴴ * B.mat * pairSuppIso A B
  posSemidef := posSemidef_conj B.posSemidef (pairSuppIso A B)
  trace_one := by
    have hproj := (pairSuppIso_proj_eq A B).2
    have h1 : B.mat.trace = ((pairSuppIso A B)ᴴ * B.mat * pairSuppIso A B).trace := by
      conv_lhs => rw [← hproj]
      calc (pairSuppIso A B * (pairSuppIso A B)ᴴ * B.mat * (pairSuppIso A B * (pairSuppIso A B)ᴴ)).trace
          = ((pairSuppIso A B)ᴴ * (pairSuppIso A B * (pairSuppIso A B)ᴴ * B.mat * pairSuppIso A B)).trace := by
              rw [← Matrix.mul_assoc _ (pairSuppIso A B), Matrix.trace_mul_comm _ (pairSuppIso A B)ᴴ]
        _ = (((pairSuppIso A B)ᴴ * pairSuppIso A B) * (pairSuppIso A B)ᴴ * B.mat * pairSuppIso A B).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((pairSuppIso A B)ᴴ * B.mat * pairSuppIso A B).trace := by
              rw [pairSuppIso_mul_self, Matrix.one_mul]
    rw [← h1, B.trace_one]

/-- Every interior mixture `S_r(q) = q A_r + (1 - q) B_r` (`q ∈ (0, 1)`) is strictly positive definite. -/
lemma pairCorestrictMix_posDef {d : ℕ} (A B : DensityMatrix d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat.PosDef := by
  let S := mixDensity (1 / 2) (by norm_num) (by norm_num) A B
  let hH := S.posSemidef.isHermitian
  let V := pairSuppIso A B
  let Sq := mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)
  have hSq_eq : Sq.mat = Vᴴ * (mixDensity q hq0.le hq1.le A B).mat * V := by
    simp [Sq, mixDensity, pairCorestrictA, pairCorestrictB, V, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Sq.posSemidef.isHermitian, fun w hw => ?_⟩
  rw [hSq_eq]
  have hquad_eq : star w ⬝ᵥ (Vᴴ * (mixDensity q hq0.le hq1.le A B).mat * V).mulVec w =
      star (V.mulVec w) ⬝ᵥ (mixDensity q hq0.le hq1.le A B).mat.mulVec (V.mulVec w) := by
    have hst : star (V.mulVec w) = star w ᵥ* Vᴴ := by rw [Matrix.star_mulVec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hst]
  rw [hquad_eq]
  -- Compare with `2 * min q (1 - q) * (star (V *ᵥ w) ⬝ᵥ S.mat *ᵥ (V *ᵥ w)) > 0`.
  have hA_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp A.posSemidef).2 (V.mulVec w)
  have hB_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp B.posSemidef).2 (V.mulVec w)
  have hSq_re : (star (V.mulVec w) ⬝ᵥ (mixDensity q hq0.le hq1.le A B).mat.mulVec (V.mulVec w)).re =
      q * (star (V.mulVec w) ⬝ᵥ A.mat.mulVec (V.mulVec w)).re +
      (1 - q) * (star (V.mulVec w) ⬝ᵥ B.mat.mulVec (V.mulVec w)).re := by
    have h1 : star (V.mulVec w) ⬝ᵥ (mixDensity q hq0.le hq1.le A B).mat.mulVec (V.mulVec w) =
        (q : ℂ) * (star (V.mulVec w) ⬝ᵥ A.mat.mulVec (V.mulVec w)) +
        ((1 - q : ℝ) : ℂ) * (star (V.mulVec w) ⬝ᵥ B.mat.mulVec (V.mulVec w)) := by
      simp only [mixDensity, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [h1, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hS_re : (star (V.mulVec w) ⬝ᵥ S.mat.mulVec (V.mulVec w)).re =
      (1 / 2) * (star (V.mulVec w) ⬝ᵥ A.mat.mulVec (V.mulVec w)).re +
      (1 / 2) * (star (V.mulVec w) ⬝ᵥ B.mat.mulVec (V.mulVec w)).re := by
    have h1 : star (V.mulVec w) ⬝ᵥ S.mat.mulVec (V.mulVec w) =
        ((1 / 2 : ℝ) : ℂ) * (star (V.mulVec w) ⬝ᵥ A.mat.mulVec (V.mulVec w)) +
        ((1 - 1 / 2 : ℝ) : ℂ) * (star (V.mulVec w) ⬝ᵥ B.mat.mulVec (V.mulVec w)) := by
      simp only [S, mixDensity, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [h1, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hS_pos : 0 < (star (V.mulVec w) ⬝ᵥ S.mat.mulVec (V.mulVec w)).re := by
    let e := pairSuppEquiv A B
    have hVSV : Vᴴ * S.mat * V = Matrix.diagonal (fun j => (hH.eigenvalues (e j).1 : ℂ)) := by
      have hUV : (hermEigUnitary hH)ᴴ * V = Matrix.of fun i j => if i = (e j).1 then 1 else 0 := by
        ext i j
        have hU := congrFun (congrFun (hermEigUnitary_mul_self hH) i) (e j).1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hU
        rw [Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply, V, pairSuppIso_apply, Matrix.of_apply]
        exact hU
      have hVU : Vᴴ * hermEigUnitary hH = Matrix.of fun j i => if (e j).1 = i then 1 else 0 := by
        ext j i
        have hU := congrFun (congrFun (hermEigUnitary_mul_self hH) (e j).1) i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hU
        rw [Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply, V, pairSuppIso_apply, Matrix.of_apply]
        exact hU
      have hspec : S.mat = hermEigUnitary hH * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (hermEigUnitary hH)ᴴ :=
        hermEig_spectral hH
      calc Vᴴ * S.mat * V
          = Vᴴ * (hermEigUnitary hH * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (hermEigUnitary hH)ᴴ) * V := by
            rw [← hspec]
        _ = (Vᴴ * hermEigUnitary hH) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * ((hermEigUnitary hH)ᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (hH.eigenvalues (e j).1 : ℂ)) := by
            rw [hVU, hUV]
            ext j k
            simp only [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.of_apply, Matrix.diagonal_apply]
            rw [Finset.sum_eq_single (e k).1]
            · simp only [↓reduceIte, mul_one]
              rw [Finset.sum_eq_single (e j).1]
              · by_cases hjk : j = k
                · subst hjk; simp
                · have hne : (e j).1 ≠ (e k).1 := fun h => hjk (e.injective (Subtype.ext h))
                  simp [hjk, hne]
              · intro i _ hij; simp [Ne.symm hij]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro i _ hik; simp [hik]
            · intro h; exact absurd (Finset.mem_univ _) h
    have hqS : star (V.mulVec w) ⬝ᵥ S.mat.mulVec (V.mulVec w) =
        ∑ j : Fin (pairSuppRank A B), ((hH.eigenvalues (e j).1 * ‖w j‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star (V.mulVec w) ⬝ᵥ S.mat.mulVec (V.mulVec w) =
          star w ⬝ᵥ (Vᴴ * S.mat * V).mulVec w := by
        have hst : star (V.mulVec w) = star w ᵥ* Vᴴ := by rw [Matrix.star_mulVec]
        rw [hst, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hVSV]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_mul, ← star_mul_eq_norm_sq (w j)]; ring
    rw [hqS, Complex.re_sum]
    simp only [Complex.ofReal_re]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, w j₀ ≠ 0 := Function.ne_iff.mp hw
    have hlam_pos : 0 < hH.eigenvalues (e j₀).1 := (Finset.mem_filter.mp (e j₀).2).2
    have hterm_pos : 0 < hH.eigenvalues (e j₀).1 * ‖w j₀‖ ^ 2 :=
      mul_pos hlam_pos (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun j _ => mul_nonneg (S.posSemidef.eigenvalues_nonneg _) (sq_nonneg _))
        (Finset.mem_univ j₀))
  have hpos_re : 0 < (star (V.mulVec w) ⬝ᵥ (mixDensity q hq0.le hq1.le A B).mat.mulVec (V.mulVec w)).re := by
    rw [hSq_re]
    have hAre := (Complex.nonneg_iff.mp hA_nn).1
    have hBre := (Complex.nonneg_iff.mp hB_nn).1
    have hmin : 0 < min q (1 - q) := lt_min hq0 (sub_pos.mpr hq1)
    nlinarith [hS_re, hS_pos, min_le_left q (1 - q), min_le_right q (1 - q)]
  have him0 : (star (V.mulVec w) ⬝ᵥ (mixDensity q hq0.le hq1.le A B).mat.mulVec (V.mulVec w)).im = 0 := by
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (mixDensity q hq0.le hq1.le A B).posSemidef).2 (V.mulVec w)
    exact (Complex.nonneg_iff.mp hnn).2.symm
  exact Complex.pos_iff.mpr ⟨hpos_re, him0.symm⟩

/-- `D(S(p) ‖ S(q)) = D(S_r(p) ‖ S_r(q))` for all `p, q ∈ [0, 1]`. -/
lemma umegakiD_pairCorestrict_eq {d : ℕ} (A B : DensityMatrix d)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    umegakiD (mixDensity p hp0 hp1 A B) (mixDensity q hq0 hq1 A B) =
    umegakiD (mixDensity p hp0 hp1 (pairCorestrictA A B) (pairCorestrictB A B))
      (mixDensity q hq0 hq1 (pairCorestrictA A B) (pairCorestrictB A B)) := by
  have hproj := pairSuppIso_proj_eq A B
  refine umegakiD_isometry_eq (pairSuppIso A B) (pairSuppIso_mul_self A B) _ _ _ _ ?_ ?_
  · simp only [mixDensity, pairCorestrictA, pairCorestrictB, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    have hA : pairSuppIso A B * ((pairSuppIso A B)ᴴ * A.mat * pairSuppIso A B) * (pairSuppIso A B)ᴴ = A.mat := by
      simpa only [Matrix.mul_assoc] using hproj.1
    have hB : pairSuppIso A B * ((pairSuppIso A B)ᴴ * B.mat * pairSuppIso A B) * (pairSuppIso A B)ᴴ = B.mat := by
      simpa only [Matrix.mul_assoc] using hproj.2
    rw [hA, hB]
  · simp only [mixDensity, pairCorestrictA, pairCorestrictB, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    have hA : pairSuppIso A B * ((pairSuppIso A B)ᴴ * A.mat * pairSuppIso A B) * (pairSuppIso A B)ᴴ = A.mat := by
      simpa only [Matrix.mul_assoc] using hproj.1
    have hB : pairSuppIso A B * ((pairSuppIso A B)ᴴ * B.mat * pairSuppIso A B) * (pairSuppIso A B)ᴴ = B.mat := by
      simpa only [Matrix.mul_assoc] using hproj.2
    rw [hA, hB]

/-! ### 3. Definitions of `g(u)`, `a(q)`, and `Φ(q)` (Lemma 2) -/

/-- The `M_u⁻¹` quadratic form `g(u) = ⟨H(q), M_u⁻¹(H(q))⟩` on `supp(S(q))` (Lemma 2). -/
def binaryMixG {d : ℕ} (A B : DensityMatrix d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (u : ℝ) : ℝ :=
  let Sr := (mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat
  let hSr := pairCorestrictMix_posDef A B hq0 hq1
  let U := hermEigUnitary hSr.isHermitian
  let lam := hSr.isHermitian.eigenvalues
  let Hr : Matrix (Fin (pairSuppRank A B)) (Fin (pairSuppRank A B)) ℂ :=
    (Real.sqrt (q * (1 - q)) : ℂ) • ((pairCorestrictA A B).mat - (pairCorestrictB A B).mat)
  let Heig := Uᴴ * Hr * U
  ∑ i : Fin (pairSuppRank A B), ∑ j : Fin (pairSuppRank A B),
    Complex.normSq (Heig i j) * (2 / ((1 + u) * lam i + (1 - u) * lam j))

/-- The local BKM ratio `a(q) = ‖H(q)‖²_{BKM, S(q)}` on `supp(S(q))` (Lemma 2). -/
def binaryMixLocalBkm {d : ℕ} (A B : DensityMatrix d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ℝ :=
  let Sr := (mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat
  let hSr := pairCorestrictMix_posDef A B hq0 hq1
  let Hr : Matrix (Fin (pairSuppRank A B)) (Fin (pairSuppRank A B)) ℂ :=
    (Real.sqrt (q * (1 - q)) : ℂ) • ((pairCorestrictA A B).mat - (pairCorestrictB A B).mat)
  petzPrimalNormSq bkmMean Sr hSr Hr

/-- Negative von Neumann entropy `Φ(q) = Tr[S(q) log S(q)]` on `(0, 1)` (Lemma 2). -/
def binaryMixNegEntropy {d : ℕ} (A B : DensityMatrix d) (q : ℝ) : ℝ :=
  if h : 0 < q ∧ q < 1 then
    let Sr := (mixDensity q h.1.le h.2.le (pairCorestrictA A B) (pairCorestrictB A B)).mat
    (Sr * matLog Sr (pairCorestrictMix_posDef A B h.1 h.2)).trace.re
  else 0

/-! ### 4. Lemma 2(1): `a(q) = ∫_0^1 g(u) du` and `a(q) = q(1 - q) Φ''(q)` -/

private lemma integral_finset_sum_unit {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ x ∈ s, IntervalIntegrable (f x) volume 0 1) :
    ∫ u in (0 : ℝ)..1, ∑ x ∈ s, f x u = ∑ x ∈ s, ∫ u in (0 : ℝ)..1, f x u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_int : IntervalIntegrable (fun u => ∑ x ∈ s, f x u) volume 0 1 := by
      rw [show (fun u => ∑ x ∈ s, f x u) = ∑ i ∈ s, f i from
        funext fun u => (Finset.sum_apply u s f).symm]
      exact IntervalIntegrable.sum s fun x hx => hf x (Finset.mem_insert_of_mem hx)
    simp_rw [Finset.sum_insert ha]
    exact (intervalIntegral.integral_add (hf a (Finset.mem_insert_self _ _)) hsum_int).trans
      (congrArg _ (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma integral_double_sum_bkm {r : ℕ} (lam : Fin r → ℝ) (hpos : ∀ i, 0 < lam i)
    (w : Fin r → Fin r → ℝ) :
    ∑ i : Fin r, ∑ j : Fin r, (logMean (lam i) (lam j))⁻¹ * w i j =
      ∫ u in (0 : ℝ)..1, ∑ i : Fin r, ∑ j : Fin r,
        (w i j / 2) *
          (2 / ((1 + u) * lam i + (1 - u) * lam j) + 2 / ((1 + u) * lam j + (1 - u) * lam i)) := by
  have hint_pair : ∀ i j : Fin r,
      IntervalIntegrable (fun u : ℝ => (w i j / 2) *
        (2 / ((1 + u) * lam i + (1 - u) * lam j) + 2 / ((1 + u) * lam j + (1 - u) * lam i)))
        volume 0 1 := by
    intro i j
    refine ContinuousOn.intervalIntegrable ?_
    have hc1 : ContinuousOn (fun u : ℝ => (1 + u) * lam i + (1 - u) * lam j) (uIcc 0 1) :=
      ((continuousOn_const.add continuousOn_id).mul continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
    have hc2 : ContinuousOn (fun u : ℝ => (1 + u) * lam j + (1 - u) * lam i) (uIcc 0 1) :=
      ((continuousOn_const.add continuousOn_id).mul continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
    refine continuousOn_const.mul ((continuousOn_const.div hc1 ?_).add (continuousOn_const.div hc2 ?_))
    · intro u hu; rw [uIcc_of_le zero_le_one] at hu
      have h1 : 0 < (1 + u) * lam i := mul_pos (by linarith [hu.1]) (hpos i)
      have h2 : 0 ≤ (1 - u) * lam j := mul_nonneg (by linarith [hu.2]) (hpos j).le
      exact (by linarith : 0 < (1 + u) * lam i + (1 - u) * lam j).ne'
    · intro u hu; rw [uIcc_of_le zero_le_one] at hu
      have h1 : 0 < (1 + u) * lam j := mul_pos (by linarith [hu.1]) (hpos j)
      have h2 : 0 ≤ (1 - u) * lam i := mul_nonneg (by linarith [hu.2]) (hpos i).le
      exact (by linarith : 0 < (1 + u) * lam j + (1 - u) * lam i).ne'
  have hinner_int : ∀ i : Fin r,
      IntervalIntegrable (fun u : ℝ => ∑ j : Fin r,
        (w i j / 2) *
          (2 / ((1 + u) * lam i + (1 - u) * lam j) + 2 / ((1 + u) * lam j + (1 - u) * lam i)))
        volume 0 1 := fun i => by
    rw [show (fun u : ℝ => ∑ j : Fin r, (w i j / 2) *
        (2 / ((1 + u) * lam i + (1 - u) * lam j) + 2 / ((1 + u) * lam j + (1 - u) * lam i))) =
        ∑ j : Fin r, fun u : ℝ => (w i j / 2) *
          (2 / ((1 + u) * lam i + (1 - u) * lam j) + 2 / ((1 + u) * lam j + (1 - u) * lam i))
      from funext fun u => by simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum Finset.univ fun j _ => hint_pair i j
  rw [integral_finset_sum_unit Finset.univ _ fun i _ => hinner_int i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum_unit Finset.univ _ fun j _ => hint_pair i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, bkm_pair_integral (hpos i) (hpos j)]
  ring

/-- **Lemma 2(1), Part A:** For every `q ∈ (0, 1)`, `a(q) = ∫_0^1 g(u) du`. -/
theorem lemma2_localBkm_eq_integral {d : ℕ} (A B : DensityMatrix d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    binaryMixLocalBkm A B hq0 hq1 = ∫ u in (0 : ℝ)..1, binaryMixG A B hq0 hq1 u := by
  let Sr := (mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat
  let hSr := pairCorestrictMix_posDef A B hq0 hq1
  let U := hermEigUnitary hSr.isHermitian
  let lam := hSr.isHermitian.eigenvalues
  let Hr : Matrix (Fin (pairSuppRank A B)) (Fin (pairSuppRank A B)) ℂ :=
    (Real.sqrt (q * (1 - q)) : ℂ) • ((pairCorestrictA A B).mat - (pairCorestrictB A B).mat)
  let Heig := Uᴴ * Hr * U
  have hHr_herm : Hr.IsHermitian := by
    have hdiff : ((pairCorestrictA A B).mat - (pairCorestrictB A B).mat).IsHermitian :=
      (pairCorestrictA A B).posSemidef.isHermitian.sub (pairCorestrictB A B).posSemidef.isHermitian
    ext i j
    simp only [Hr, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have := congrFun (congrFun hdiff.eq i) j
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      congrArg ((Real.sqrt (q * (1 - q)) : ℂ) * ·) this
  have hHeig_herm : Heig.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hHr_herm.eq, ← Matrix.mul_assoc]
  have hsymm_nsq : ∀ i j, Complex.normSq (Heig j i) = Complex.normSq (Heig i j) := fun i j => by
    have h := congrFun (congrFun hHeig_herm.eq i) j
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    rw [← h, Complex.normSq_conj]
  -- Symmetrize `binaryMixG` by averaging `(i, j)` and `(j, i)`.
  have hG_symm : ∀ u : ℝ, binaryMixG A B hq0 hq1 u =
      ∑ i : Fin (pairSuppRank A B), ∑ j : Fin (pairSuppRank A B),
        (Complex.normSq (Heig i j) / 2) *
          (2 / ((1 + u) * lam i + (1 - u) * lam j) + 2 / ((1 + u) * lam j + (1 - u) * lam i)) := fun u => by
    have hswap : ∑ i : Fin (pairSuppRank A B), ∑ j : Fin (pairSuppRank A B),
          Complex.normSq (Heig i j) * (2 / ((1 + u) * lam j + (1 - u) * lam i)) =
        ∑ i : Fin (pairSuppRank A B), ∑ j : Fin (pairSuppRank A B),
          Complex.normSq (Heig i j) * (2 / ((1 + u) * lam i + (1 - u) * lam j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm_nsq j i]
    have hsum : (∑ i, ∑ j, (Complex.normSq (Heig i j) / 2) *
          (2 / ((1 + u) * lam i + (1 - u) * lam j) + 2 / ((1 + u) * lam j + (1 - u) * lam i))) =
        (1 / 2) * (∑ i, ∑ j, Complex.normSq (Heig i j) * (2 / ((1 + u) * lam i + (1 - u) * lam j))) +
        (1 / 2) * (∑ i, ∑ j, Complex.normSq (Heig i j) * (2 / ((1 + u) * lam j + (1 - u) * lam i))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hswap]
    change ∑ i, ∑ j, Complex.normSq (Heig i j) * (2 / ((1 + u) * lam i + (1 - u) * lam j)) = _
    ring
  simp_rw [hG_symm]
  unfold binaryMixLocalBkm petzPrimalNormSq weightedMatrixForm bkmMean
  dsimp only
  exact integral_double_sum_bkm lam hSr.eigenvalues_pos (fun i j => Complex.normSq (Heig i j))

/-- **Lemma 2(1), Part B & Lemma 2(2):**
For any `A, B : DensityMatrix d`:
1. `Φ(q) = Tr[S(q) log S(q)]` has first derivative `Φ'(q) = Tr[(A_r - B_r) log S_r(q)].re` and
   second derivative `Φ''(q) = ‖A_r - B_r‖²_{BKM, S_r(q)}`, so `q(1 - q) Φ''(q) = a(q)`.
2. `sup_{p, q ∈ (0, 1), p ≠ q} D(S(p) ‖ S(q)) / D(Bern(p) ‖ Bern(q)) = sup_{q ∈ (0, 1)} a(q)`. -/
theorem lemma2_negEntropy_second_deriv {d : ℕ} (A B : DensityMatrix d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let Φ' : ℝ → ℝ := fun t =>
      if h : 0 < t ∧ t < 1 then
        (((pairCorestrictA A B).mat - (pairCorestrictB A B).mat) *
          matLog (mixDensity t h.1.le h.2.le (pairCorestrictA A B) (pairCorestrictB A B)).mat
            (pairCorestrictMix_posDef A B h.1 h.2)).trace.re
      else 0
    HasDerivAt (binaryMixNegEntropy A B) (Φ' q) q ∧
    HasDerivAt Φ' (binaryMixLocalBkm A B hq0 hq1 / (q * (1 - q))) q := by
  intro Φ'
  let Ar := pairCorestrictA A B
  let Br := pairCorestrictB A B
  let X := Ar.mat - Br.mat
  have hX_H : X.IsHermitian := Ar.posSemidef.isHermitian.sub Br.posSemidef.isHermitian
  have hX_tr : X.trace = 0 := by rw [Matrix.trace_sub, Ar.trace_one, Br.trace_one, sub_self]
  let S (t : ℝ) : Matrix (Fin (pairSuppRank A B)) (Fin (pairSuppRank A B)) ℂ :=
    (t : ℂ) • Ar.mat + ((1 - t : ℝ) : ℂ) • Br.mat
  have hS_step : ∀ t : ℝ, S t = S q + ((t - q : ℝ) : ℂ) • X := fun t => by
    dsimp only [S, X]
    ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
  have hSr_pos : ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1), (S t).PosDef :=
    fun t ht0 ht1 => pairCorestrictMix_posDef A B ht0 ht1
  have hBrem : ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
      binaryMixNegEntropy A B t - binaryMixNegEntropy A B q - Φ' q * (t - q) =
        umegakiPosDef (S t) (S q) (hSr_pos t ht0 ht1) (hSr_pos q hq0 hq1) := by
    intro t ht0 ht1
    simp only [binaryMixNegEntropy, Φ', ht0, ht1, hq0, hq1, and_self, ↓reduceDIte]
    unfold umegakiPosDef
    have hdiff : S t - S q = ((t - q : ℝ) : ℂ) • X := by
      rw [hS_step t, add_sub_cancel_left]
    have hmul : S t * (matLog (S t) (hSr_pos t ht0 ht1) - matLog (S q) (hSr_pos q hq0 hq1)) =
        S t * matLog (S t) (hSr_pos t ht0 ht1) - S q * matLog (S q) (hSr_pos q hq0 hq1) -
        ((t - q : ℝ) : ℂ) • (X * matLog (S q) (hSr_pos q hq0 hq1)) := by
      rw [Matrix.mul_sub, ← Matrix.smul_mul, ← hdiff, Matrix.sub_mul]; abel
    have hre_eq : (S t * (matLog (S t) (hSr_pos t ht0 ht1) - matLog (S q) (hSr_pos q hq0 hq1))).trace.re =
        (S t * matLog (S t) (hSr_pos t ht0 ht1)).trace.re -
        (S q * matLog (S q) (hSr_pos q hq0 hq1)).trace.re -
        (t - q) * (X * matLog (S q) (hSr_pos q hq0 hq1)).trace.re := by
      rw [hmul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre_eq]
    change (S t * matLog (S t) (hSr_pos t ht0 ht1)).trace.re -
        (S q * matLog (S q) (hSr_pos q hq0 hq1)).trace.re -
        (X * matLog (S q) (hSr_pos q hq0 hq1)).trace.re * (t - q) = _
    ring
  -- Part 1: `HasDerivAt (binaryMixNegEntropy A B) (Φ' q) q`.
  have hderiv1 : HasDerivAt (binaryMixNegEntropy A B) (Φ' q) q := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    let δ := min q (1 - q) / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ1 : δ ≤ q / 2 := by dsimp [δ]; linarith [min_le_left q (1 - q)]
    have hδ2 : δ ≤ (1 - q) / 2 := by dsimp [δ]; linarith [min_le_right q (1 - q)]
    have hpos_seg : ∀ t ∈ Icc (q - δ) (q + δ), (S t).PosDef := fun t ht =>
      hSr_pos t (by linarith [ht.1]) (by linarith [ht.2])
    have hpos_w : ∀ w : ℝ, 0 ≤ w → w ≤ 2 * δ → (S (q - δ) + (w : ℂ) • X).PosDef := fun w hw0 hw2 => by
      have hmat : S (q - δ) + (w : ℂ) • X = S (q - δ + w) := by
        ext i j; simp [S, X, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
      rw [hmat]; exact hpos_seg (q - δ + w) ⟨by linarith, by linarith⟩
    have hcont := bkmNormSq_line_continuousOn hX_H hpos_w
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, by linarith⟩)
    -- For `0 < |h| ≤ δ`, `|slope| ≤ |h| * M / 2 → 0`.
    have hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        ‖h⁻¹ • (binaryMixNegEntropy A B (q + h) - binaryMixNegEntropy A B q) - Φ' q‖ ≤ M * |h| := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with h hh_ne hh_ball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh_ball
      have hqh0 : 0 < q + h := by linarith [(abs_lt.mp hh_ball).1, min_le_left q (1 - q)]
      have hqh1 : q + h < 1 := by linarith [(abs_lt.mp hh_ball).2, min_le_right q (1 - q)]
      have hslope : h⁻¹ • (binaryMixNegEntropy A B (q + h) - binaryMixNegEntropy A B q) - Φ' q =
          (binaryMixNegEntropy A B (q + h) - binaryMixNegEntropy A B q - Φ' q * ((q + h) - q)) / h := by
        have hne : h ≠ 0 := hh_ne
        rw [smul_eq_mul]; field_simp [hne]; ring
      rw [hslope, hBrem (q + h) hqh0 hqh1]
      have htr : (S (q + h)).trace = (S q).trace := by
        have h1 : (S (q + h)).trace = 1 := (mixDensity (q + h) hqh0.le hqh1.le Ar Br).trace_one
        have h2 : (S q).trace = 1 := (mixDensity q hq0.le hq1.le Ar Br).trace_one
        exact h1.trans h2.symm
      rw [umegakiPosDef_eq_bkm_integral (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) htr]
      have hdiff_h : S (q + h) - S q = (h : ℂ) • X := by rw [hS_step (q + h)]; simp
      have hint_le : ‖∫ u in (0 : ℝ)..1, (1 - u) *
          (if hu : u ∈ Icc (0 : ℝ) 1 then
            petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • S q + (u : ℂ) • S (q + h))
              (line_posDef (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) hu.1 hu.2) (S (q + h) - S q)
          else 0)‖ ≤ M * h ^ 2 := by
        have hpt : ∀ u ∈ Ioc (0 : ℝ) 1,
            ‖(1 - u) * (if hu : u ∈ Icc (0 : ℝ) 1 then
              petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • S q + (u : ℂ) • S (q + h))
                (line_posDef (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) hu.1 hu.2) (S (q + h) - S q)
            else 0)‖ ≤ M * h ^ 2 := fun u hu => by
          have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
          simp only [hu', ↓reduceDIte, hdiff_h, petzPrimalNormSq_real_smul]
          have hnn : 0 ≤ petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • S q + (u : ℂ) • S (q + h))
              (line_posDef (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) hu.1.le hu.2) X :=
            petzPrimalNormSq_nonneg bkmMean _ _
          have ht_mem : u * h + δ ∈ Icc (0 : ℝ) (2 * δ) := by
            have h1 : |u * h| ≤ δ := by
              rw [abs_mul, abs_of_pos hu.1]
              exact (mul_le_of_le_one_left (abs_nonneg h) hu.2).trans hh_ball.le
            exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
          have hnorm_le : petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • S q + (u : ℂ) • S (q + h))
              (line_posDef (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) hu.1.le hu.2) X ≤ M := by
            have hM' := hM (u * h + δ) ht_mem
            have ht_mem' : 0 ≤ u * h + δ ∧ u * h + δ ≤ 2 * δ := ht_mem
            simp only [ht_mem', and_self, ↓reduceDIte] at hM'
            have heq_m : ((1 - u : ℝ) : ℂ) • S q + (u : ℂ) • S (q + h) =
                S (q - δ) + ((u * h + δ : ℝ) : ℂ) • X := by
              ext i j; simp [S, X, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
            have h1 : petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • S q + (u : ℂ) • S (q + h))
                (line_posDef (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) hu.1.le hu.2) X =
                petzPrimalNormSq bkmMean (S (q - δ) + ((u * h + δ : ℝ) : ℂ) • X)
                  (hpos_w (u * h + δ) ht_mem.1 ht_mem.2) X := by
              congr 1
            rw [h1]
            exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM')
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (mul_nonneg (sq_nonneg h) hnn))]
          have h1mu : 1 - u ≤ 1 := by linarith [hu.1]
          calc (1 - u) * (h ^ 2 * petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • S q + (u : ℂ) • S (q + h))
                (line_posDef (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) hu.1.le hu.2) X)
              ≤ 1 * (h ^ 2 * M) :=
                mul_le_mul h1mu (mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg h))
                  (mul_nonneg (sq_nonneg h) hnn) zero_le_one
            _ = M * h ^ 2 := by ring
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := M * h ^ 2) (fun u hu => by rw [uIoc_of_le zero_le_one] at hu; exact hpt u hu)
        have h1 : M * h ^ 2 * |(1 : ℝ) - 0| = M * h ^ 2 := by norm_num
        linarith
      rw [norm_div, Real.norm_eq_abs h]
      have hne : h ≠ 0 := hh_ne
      have habs : 0 < |h| := abs_pos.mpr hne
      rw [div_le_iff₀ habs]
      have hsq : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
      nlinarith [hint_le, hsq]
    have hlim0 : Tendsto (fun h : ℝ => M * |h|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ => M * |h|) := continuous_const.mul continuous_abs
      have h1 := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      rwa [show M * |(0 : ℝ)| = 0 by simp] at h1
    exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound hlim0)
  -- Part 2: `HasDerivAt Φ' (petzPrimalNormSq bkmMean (S q) _ X) q`.
  have hderiv2 : HasDerivAt Φ' (petzPrimalNormSq bkmMean (S q) (hSr_pos q hq0 hq1) X) q := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    let δ := min q (1 - q) / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ1 : δ ≤ q / 2 := by dsimp [δ]; linarith [min_le_left q (1 - q)]
    have hδ2 : δ ≤ (1 - q) / 2 := by dsimp [δ]; linarith [min_le_right q (1 - q)]
    -- Use `matLog_line_eq_integral`: `Φ'(q + h) - Φ'(q) = h * ∫_0^1 petzPrimalNormSq bkmMean (S(q + uh)) X du`.
    have hpos_seg : ∀ t ∈ Icc (q - δ) (q + δ), (S t).PosDef := fun t ht =>
      hSr_pos t (by linarith [ht.1]) (by linarith [ht.2])
    have hpos_w : ∀ w : ℝ, 0 ≤ w → w ≤ 2 * δ → (S (q - δ) + (w : ℂ) • X).PosDef := fun w hw0 hw2 => by
      have hmat : S (q - δ) + (w : ℂ) • X = S (q - δ + w) := by
        ext i j; simp [S, X, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
      rw [hmat]; exact hpos_seg (q - δ + w) ⟨by linarith, by linarith⟩
    let ψ : ℝ → ℝ := fun t =>
      if ht : t ∈ Icc (q - δ) (q + δ) then
        petzPrimalNormSq bkmMean (S t) (hpos_seg t ht) X
      else 0
    have hψ_cont : ContinuousOn ψ (Icc (q - δ) (q + δ)) := by
      have hcont := bkmNormSq_line_continuousOn hX_H hpos_w
      have hmap : ContinuousOn (fun t : ℝ => t - (q - δ)) (Icc (q - δ) (q + δ)) :=
        continuousOn_id.sub continuousOn_const
      have hmaps : MapsTo (fun t : ℝ => t - (q - δ)) (Icc (q - δ) (q + δ)) (Icc 0 (2 * δ)) :=
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine (hcont.comp hmap hmaps).congr fun t ht => ?_
      have hu : 0 ≤ t - (q - δ) ∧ t - (q - δ) ≤ 2 * δ := hmaps ht
      simp only [ψ, ht, ↓reduceDIte, Function.comp_apply, hu, and_self]
      have hmat : S t = S (q - δ) + ((t - (q - δ) : ℝ) : ℂ) • X := by
        ext i j; simp [S, X, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
      congr 1
    have hψ_q : ψ q = petzPrimalNormSq bkmMean (S q) (hSr_pos q hq0 hq1) X := by
      have hq_mem : q ∈ Icc (q - δ) (q + δ) := ⟨by linarith, by linarith⟩
      simp only [ψ, hq_mem, ↓reduceDIte]
    -- Show `slope = ∫_0^1 ψ (q + u * h) du` for `0 < |h| < δ`.
    have hslope_eq : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        h⁻¹ • (Φ' (q + h) - Φ' q) = ∫ u in (0 : ℝ)..1, ψ (q + u * h) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with h hh_ne hh_ball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh_ball
      have hqh0 : 0 < q + h := by linarith [(abs_lt.mp hh_ball).1, min_le_left q (1 - q)]
      have hqh1 : q + h < 1 := by linarith [(abs_lt.mp hh_ball).2, min_le_right q (1 - q)]
      -- Symmetric divergence identity: `(Φ'(q+h) - Φ'(q)) * h = D(S(q+h) ‖ S(q)) + D(S(q) ‖ S(q+h))`.
      have hsymm : (Φ' (q + h) - Φ' q) * h =
          umegakiPosDef (S (q + h)) (S q) (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) +
          umegakiPosDef (S q) (S (q + h)) (hSr_pos q hq0 hq1) (hSr_pos (q + h) hqh0 hqh1) := by
        simp only [Φ', hqh0, hqh1, hq0, hq1, and_self, ↓reduceDIte]
        unfold umegakiPosDef
        have hdiff : S (q + h) - S q = (h : ℂ) • X := by rw [hS_step (q + h)]; simp
        have hadd : (S (q + h) * (matLog (S (q + h)) (hSr_pos (q + h) hqh0 hqh1) - matLog (S q) (hSr_pos q hq0 hq1))).trace +
            (S q * (matLog (S q) (hSr_pos q hq0 hq1) - matLog (S (q + h)) (hSr_pos (q + h) hqh0 hqh1))).trace =
            (h : ℂ) * (X * (matLog (S (q + h)) (hSr_pos (q + h) hqh0 hqh1) - matLog (S q) (hSr_pos q hq0 hq1))).trace := by
          rw [← Matrix.trace_add]
          conv_rhs => rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, ← hdiff]
          congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        have hre := congrArg Complex.re hadd
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero] at hre
        rw [mul_comm]
        change h * ((X * matLog (S (q + h)) (hSr_pos (q + h) hqh0 hqh1)).trace.re -
            (X * matLog (S q) (hSr_pos q hq0 hq1)).trace.re) = _
        rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, ← hre]
      have htr : (S (q + h)).trace = (S q).trace :=
        (mixDensity (q + h) hqh0.le hqh1.le Ar Br).trace_one.trans
          (mixDensity q hq0.le hq1.le Ar Br).trace_one.symm
      have hI1 := umegakiPosDef_eq_bkm_integral (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) htr
      have hI2 := umegakiPosDef_eq_bkm_integral (hSr_pos q hq0 hq1) (hSr_pos (q + h) hqh0 hqh1) htr.symm
      have hdiff1 : S (q + h) - S q = (h : ℂ) • X := by rw [hS_step (q + h)]; simp
      have hdiff2 : S q - S (q + h) = (-h : ℂ) • X := by
        rw [hS_step (q + h)]; ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
      have hmem_uh : ∀ u ∈ Icc (0 : ℝ) 1, q + u * h ∈ Icc (q - δ) (q + δ) := fun u hu => by
        have h1 : |u * h| ≤ δ := by
          rw [abs_mul, abs_of_nonneg hu.1]
          exact (mul_le_of_le_one_left (abs_nonneg h) hu.2).trans hh_ball.le
        exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      have hI1' : umegakiPosDef (S (q + h)) (S q) (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) =
          h ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * ψ (q + u * h) := by
        rw [hI1, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le zero_le_one] at hu
        have hmu := hmem_uh u hu
        simp only [hu, ↓reduceDIte, hdiff1, petzPrimalNormSq_real_smul, ψ, hmu]
        have hmat : ((1 - u : ℝ) : ℂ) • S q + (u : ℂ) • S (q + h) = S (q + u * h) := by
          ext i j; simp [S, Matrix.add_apply, Matrix.smul_apply]; ring
        have hpeq : petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • S q + (u : ℂ) • S (q + h))
            (line_posDef (hSr_pos (q + h) hqh0 hqh1) (hSr_pos q hq0 hq1) hu.1 hu.2) X =
            petzPrimalNormSq bkmMean (S (q + u * h)) (hpos_seg (q + u * h) hmu) X := by congr 1
        rw [hpeq]; ring
      have hI2' : umegakiPosDef (S q) (S (q + h)) (hSr_pos q hq0 hq1) (hSr_pos (q + h) hqh0 hqh1) =
          h ^ 2 * ∫ u in (0 : ℝ)..1, u * ψ (q + u * h) := by
        have hsub : ∫ u in (0 : ℝ)..1, u * ψ (q + u * h) =
            ∫ u in (0 : ℝ)..1, (1 - u) * ψ (q + (1 - u) * h) := by
          simpa using (intervalIntegral.integral_comp_sub_left (fun u => u * ψ (q + u * h)) (1 : ℝ) (a := 0) (b := 1)).symm
        rw [hI2, hsub, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le zero_le_one] at hu
        have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
        have hmu := hmem_uh (1 - u) h1u
        simp only [hu, ↓reduceDIte, hdiff2, ψ, hmu]
        rw [show -(h : ℂ) • X = ((-h : ℝ) : ℂ) • X by simp, petzPrimalNormSq_real_smul]
        have hmat : ((1 - u : ℝ) : ℂ) • S (q + h) + (u : ℂ) • S q = S (q + (1 - u) * h) := by
          ext i j; simp [S, Matrix.add_apply, Matrix.smul_apply]; ring
        have hpeq : petzPrimalNormSq bkmMean (((1 - u : ℝ) : ℂ) • S (q + h) + (u : ℂ) • S q)
            (line_posDef (hSr_pos q hq0 hq1) (hSr_pos (q + h) hqh0 hqh1) hu.1 hu.2) X =
            petzPrimalNormSq bkmMean (S (q + (1 - u) * h)) (hpos_seg (q + (1 - u) * h) hmu) X := by congr 1
        rw [hpeq]; ring
      have hint_ψ : ContinuousOn (fun u : ℝ => ψ (q + u * h)) (Icc 0 1) :=
        hψ_cont.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) hmem_uh
      have hint1 : IntervalIntegrable (fun u : ℝ => (1 - u) * ψ (q + u * h)) volume 0 1 :=
        ((continuousOn_const.sub continuousOn_id).mul hint_ψ).intervalIntegrable_of_Icc zero_le_one
      have hint2 : IntervalIntegrable (fun u : ℝ => u * ψ (q + u * h)) volume 0 1 :=
        (continuousOn_id.mul hint_ψ).intervalIntegrable_of_Icc zero_le_one
      have hsum_int : (∫ u in (0 : ℝ)..1, (1 - u) * ψ (q + u * h)) +
          (∫ u in (0 : ℝ)..1, u * ψ (q + u * h)) = ∫ u in (0 : ℝ)..1, ψ (q + u * h) := by
        rw [← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [hI1', hI2', ← mul_add, hsum_int] at hsymm
      rw [smul_eq_mul]
      have hne : h ≠ 0 := hh_ne
      have hdiv := congrArg (· / h ^ 2) hsymm
      field_simp [hne] at hdiv ⊢
      linarith
    -- Finally, `∫_0^1 ψ (q + u * h) du → ψ q` as `h → 0` by continuity of `ψ` at `q`.
    refine Filter.Tendsto.congr' (hslope_eq.mono fun _ h => h.symm) ?_
    rw [← hψ_q, Metric.tendsto_nhds]
    intro ε hε
    have hcont_at : ContinuousAt ψ q :=
      hψ_cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨η, hη, hη_bound⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hη hδ))] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hmem_uh : ∀ u ∈ Icc (0 : ℝ) 1, q + u * h ∈ Icc (q - δ) (q + δ) := fun u hu => by
      have h1 : |u * h| ≤ δ := by
        rw [abs_mul, abs_of_nonneg hu.1]
        exact (mul_le_of_le_one_left (abs_nonneg h) hu.2).trans (lt_of_lt_of_le hh (min_le_right _ _)).le
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
    have hint_ψ : IntervalIntegrable (fun u : ℝ => ψ (q + u * h)) volume 0 1 :=
      (hψ_cont.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) hmem_uh).intervalIntegrable_of_Icc zero_le_one
    rw [Real.dist_eq, show (∫ u in (0 : ℝ)..1, ψ (q + u * h)) - ψ q =
        ∫ u in (0 : ℝ)..1, (ψ (q + u * h) - ψ q) by
      rw [intervalIntegral.integral_sub hint_ψ intervalIntegrable_const, intervalIntegral.integral_const]; simp]
    have hpt : ∀ u ∈ uIoc (0 : ℝ) 1, ‖ψ (q + u * h) - ψ q‖ ≤ ε / 2 := fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      have hd : dist (q + u * h) q < η := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hu.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg h) hu.2) (lt_of_lt_of_le hh (min_le_left _ _))
      exact (by simpa [Real.dist_eq] using hη_bound hd : |ψ (q + u * h) - ψ q| < ε / 2).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hle
    have h1 : (ε / 2) * |(1 : ℝ) - 0| = ε / 2 := by norm_num
    linarith
  have hnorm_eq : binaryMixLocalBkm A B hq0 hq1 / (q * (1 - q)) =
      petzPrimalNormSq bkmMean (S q) (hSr_pos q hq0 hq1) X := by
    have hq_pos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
    unfold binaryMixLocalBkm
    rw [petzPrimalNormSq_real_smul, Real.sq_sqrt hq_pos.le]
    have hcongr : petzPrimalNormSq bkmMean (mixDensity q hq0.le hq1.le Ar Br).mat
        (pairCorestrictMix_posDef A B hq0 hq1) X =
        petzPrimalNormSq bkmMean (S q) (hSr_pos q hq0 hq1) X := rfl
    rw [hcongr]
    field_simp [hq_pos.ne']
  rw [hnorm_eq]
  exact ⟨hderiv1, hderiv2⟩

/-- `binaryMixLocalBkm A B hq0 hq1 ≤ 1` for all `q ∈ (0, 1)` (by BKM–Umegaki domination on `Bern`). -/
lemma binaryMixLocalBkm_le_one {d : ℕ} (A B : DensityMatrix d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    binaryMixLocalBkm A B hq0 hq1 ≤ 1 := by
  let Ar := pairCorestrictA A B
  let Br := pairCorestrictB A B
  let X := Ar.mat - Br.mat
  have hX_H : X.IsHermitian := Ar.posSemidef.isHermitian.sub Br.posSemidef.isHermitian
  have hX_tr : X.trace = 0 := by rw [Matrix.trace_sub, Ar.trace_one, Br.trace_one, sub_self]
  let Sq := mixDensity q hq0.le hq1.le Ar Br
  have hSq := pairCorestrictMix_posDef A B hq0 hq1
  let δ := min q (1 - q) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ2 : δ ≤ (1 - q) / 2 := by dsimp [δ]; linarith [min_le_right q (1 - q)]
  have hpos_t : ∀ t, 0 ≤ t → t ≤ δ → (Sq.mat + (t : ℂ) • X).PosDef := fun t ht0 htδ => by
    have hmat : Sq.mat + (t : ℂ) • X = (mixDensity (q + t) (by linarith) (by linarith) Ar Br).mat := by
      ext i j; simp [Sq, mixDensity, X, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
    rw [hmat]
    exact pairCorestrictMix_posDef A B (by linarith) (by linarith)
  have hlim_num := umegaki_bkm_local_limit Sq hSq X hX_H hX_tr hδ hpos_t
  -- Compare with `bernKL (q + t) q`: `2 * bernKL (q + t) q / t^2 → 1 / (q * (1 - q))`.
  have hlim_den : Tendsto (fun t : ℝ => 2 * bernKl (q + t) q / t ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / (q * (1 - q)))) := by
    let σ2 : DensityMatrix 2 :=
      { mat := diagProbMat ![q, 1 - q]
        posSemidef := Matrix.PosSemidef.diagonal fun i => by
          fin_cases i
          · exact Complex.zero_le_real.mpr hq0.le
          · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hq1.le)
        trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
    have hσ2 : σ2.mat.PosDef := Matrix.PosDef.diagonal fun i => by
      fin_cases i
      · exact Complex.zero_lt_real.mpr hq0
      · exact Complex.zero_lt_real.mpr (sub_pos.mpr hq1)
    let X2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    have hX2_H : X2.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [X2]
    have hX2_tr : X2.trace = 0 := by simp [X2, Matrix.trace_diagonal, Fin.sum_univ_two]
    have hpos2 : ∀ t, 0 ≤ t → t ≤ δ → (σ2.mat + (t : ℂ) • X2).PosDef := fun t ht0 htδ => by
      have hmat : σ2.mat + (t : ℂ) • X2 = diagProbMat ![q + t, 1 - (q + t)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σ2, X2, diagProbMat] <;> ring
      rw [hmat]
      exact Matrix.PosDef.diagonal fun i => by
        fin_cases i
        · exact Complex.zero_lt_real.mpr (by simp; linarith)
        · exact Complex.zero_lt_real.mpr (by simp; linarith)
    have hlim2 := umegaki_bkm_local_limit σ2 hσ2 X2 hX2_H hX2_tr hδ hpos2
    have hnorm2 : petzPrimalNormSq bkmMean σ2.mat hσ2 X2 = 1 / (q * (1 - q)) := by
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * σ2.mat * 1 =
          Matrix.diagonal (fun i : Fin 2 => (![q, 1 - q] i : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σ2, diagProbMat]
      unfold petzPrimalNormSq
      rw [weightedMatrixForm_unitary_diag (fun a b => (bkmMean.m a b)⁻¹) hσ2.isHermitian
        (by simp : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1) (by simp) ![q, 1 - q] h1 X2]
      unfold weightedMatrixForm
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, Fin.sum_univ_two,
        X2, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.normSq_one, Complex.normSq_neg, mul_one, bkmMean, logMean_self]
      have h01 : Matrix.diagonal (![1, -1] : Fin 2 → ℂ) 0 1 = 0 := by simp
      have h10 : Matrix.diagonal (![1, -1] : Fin 2 → ℂ) 1 0 = 0 := by simp
      rw [h01, h10]; simp only [map_zero, mul_zero, add_zero, zero_add]
      field_simp [hq0.ne', (sub_pos.mpr hq1).ne']; ring
    rw [hnorm2] at hlim2
    refine hlim2.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht0 htδ
    have ht0' : 0 < t := ht0
    have htδ' : t < δ := htδ
    have ht_mem : 0 < t ∧ t ≤ δ := ⟨ht0', htδ'.le⟩
    simp only [ht_mem, and_self, ↓reduceDIte]
    have hmat : σ2.mat + (t : ℂ) • X2 = diagProbMat ![q + t, 1 - (q + t)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σ2, X2, diagProbMat] <;> ring
    have hD2 : umegakiRelEntropy.D ⟨σ2.mat + (t : ℂ) • X2, (hpos2 t ht0'.le htδ'.le).posSemidef, by
        rw [Matrix.trace_add, Matrix.trace_smul, σ2.trace_one, hX2_tr, smul_zero, add_zero]⟩ σ2 =
        klDivENN ![q + t, 1 - (q + t)] ![q, 1 - q] :=
      umegakiRelEntropy.diag_eq_kl _ _ _ _ hmat rfl
    rw [hD2]
    unfold klDivENN bernKl
    have hno : ¬ ∃ b : Fin 2, 0 < ![q + t, 1 - (q + t)] b ∧ ![q, 1 - q] b ≤ 0 := by
      rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
    rw [if_neg hno, Fin.sum_univ_two]
    have hbk_nn : 0 ≤ (if 0 < q + t then (q + t) * Real.log ((q + t) / q) else 0) +
        (if 0 < 1 - (q + t) then (1 - (q + t)) * Real.log ((1 - (q + t)) / (1 - q)) else 0) :=
      (bernKl_pos (by linarith) (by linarith) hq0 hq1 (by linarith)).le
    change 2 * (ENNReal.ofReal ((if 0 < q + t then (q + t) * Real.log ((q + t) / q) else 0) +
        (if 0 < 1 - (q + t) then (1 - (q + t)) * Real.log ((1 - (q + t)) / (1 - q)) else 0))).toReal / t ^ 2 = _
    rw [ENNReal.toReal_ofReal hbk_nn]
  have hq_pos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
  have hratio_lim : Tendsto
      (fun t : ℝ => (if ht : 0 < t ∧ t ≤ δ then
        2 * (umegakiRelEntropy.D ⟨Sq.mat + (t : ℂ) • X, (hpos_t t ht.1.le ht.2).posSemidef, by
          rw [Matrix.trace_add, Matrix.trace_smul, Sq.trace_one, hX_tr, smul_zero, add_zero]⟩ Sq).toReal / t ^ 2
        else 0) / (2 * bernKl (q + t) q / t ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (petzPrimalNormSq bkmMean Sq.mat hSq X / (1 / (q * (1 - q))))) :=
    hlim_num.div hlim_den (one_div_pos.mpr hq_pos).ne'
  have hval_eq : petzPrimalNormSq bkmMean Sq.mat hSq X / (1 / (q * (1 - q))) =
      binaryMixLocalBkm A B hq0 hq1 := by
    unfold binaryMixLocalBkm
    rw [petzPrimalNormSq_real_smul, Real.sq_sqrt hq_pos.le]
    have hcongr : petzPrimalNormSq bkmMean Sq.mat hSq X =
        petzPrimalNormSq bkmMean (mixDensity q hq0.le hq1.le Ar Br).mat (pairCorestrictMix_posDef A B hq0 hq1) X := rfl
    rw [hcongr]
    field_simp [hq_pos.ne']
  rw [hval_eq] at hratio_lim
  refine le_of_tendsto hratio_lim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht0 htδ
  have ht0' : 0 < t := ht0
  have htδ' : t < δ := htδ
  have ht_mem : 0 < t ∧ t ≤ δ := ⟨ht0', htδ'.le⟩
  simp only [ht_mem, and_self, ↓reduceDIte]
  have hqt0 : 0 < q + t := by linarith
  have hqt1 : q + t < 1 := by linarith
  have hmat : (⟨Sq.mat + (t : ℂ) • X, (hpos_t t ht0'.le htδ'.le).posSemidef, by
      rw [Matrix.trace_add, Matrix.trace_smul, Sq.trace_one, hX_tr, smul_zero, add_zero]⟩ : DensityMatrix _) =
      mixDensity (q + t) hqt0.le hqt1.le Ar Br := by
    refine densityMatrix_ext ?_
    ext i j; simp [Sq, mixDensity, X, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
  rw [hmat]
  have hbk_pos : 0 < bernKl (q + t) q := bernKl_pos hqt0.le hqt1.le hq0 hq1 (by linarith)
  have hdiv_simp : (2 * (umegakiRelEntropy.D (mixDensity (q + t) hqt0.le hqt1.le Ar Br) Sq).toReal / t ^ 2) /
      (2 * bernKl (q + t) q / t ^ 2) =
      (umegakiRelEntropy.D (mixDensity (q + t) hqt0.le hqt1.le Ar Br) Sq).toReal / bernKl (q + t) q := by
    field_simp [ht0'.ne', hbk_pos.ne']
  rw [hdiv_simp, div_le_one hbk_pos]
  let M_cq : QuantumChannel 2 (pairSuppRank A B) := cqChannel (fun b => if b = 0 then Ar else Br)
  let dP : DensityMatrix 2 :=
    { mat := diagProbMat ![q + t, 1 - (q + t)]
      posSemidef := Matrix.PosSemidef.diagonal fun i => by
        fin_cases i
        · exact Complex.zero_le_real.mpr hqt0.le
        · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hqt1.le)
      trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
  let dQ : DensityMatrix 2 :=
    { mat := diagProbMat ![q, 1 - q]
      posSemidef := Matrix.PosSemidef.diagonal fun i => by
        fin_cases i
        · exact Complex.zero_le_real.mpr hq0.le
        · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hq1.le)
      trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
  have hM_P : applyDensity M_cq dP = mixDensity (q + t) hqt0.le hqt1.le Ar Br := by
    refine densityMatrix_ext ?_
    change M_cq.applyMat dP.mat = _
    rw [cqChannel_applyMat, Fin.sum_univ_two]
    simp [dP, diagProbMat, mixDensity]
  have hM_Q : applyDensity M_cq dQ = Sq := by
    refine densityMatrix_ext ?_
    change M_cq.applyMat dQ.mat = _
    rw [cqChannel_applyMat, Fin.sum_univ_two]
    simp [dQ, Sq, diagProbMat, mixDensity]
  have hdpi := umegakiRelEntropy.dpi M_cq dP dQ
  rw [hM_P, hM_Q, umegakiRelEntropy.diag_eq_kl _ _ dP dQ rfl rfl] at hdpi
  have hno : ¬ ∃ b : Fin 2, 0 < ![q + t, 1 - (q + t)] b ∧ ![q, 1 - q] b ≤ 0 := by
    rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
  have hkl_eq : klDivENN ![q + t, 1 - (q + t)] ![q, 1 - q] = ENNReal.ofReal (bernKl (q + t) q) := by
    unfold klDivENN bernKl; rw [if_neg hno, Fin.sum_univ_two]; rfl
  rw [hkl_eq] at hdpi
  have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdpi
  rwa [ENNReal.toReal_ofReal hbk_pos.le] at hle'

/-- **Lemma 2(2):**
`sup_{p, q ∈ (0, 1), p ≠ q} D(S(p) ‖ S(q)) / D(Bern(p) ‖ Bern(q)) = sup_{q ∈ (0, 1)} a(q)`. -/
theorem lemma2_sup_div_eq_sup_localBkm {d : ℕ} (A B : DensityMatrix d) :
    sSup { r : ℝ | ∃ (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1),
      p ≠ q ∧
      r = (umegakiD (mixDensity p hp0.le hp1.le A B) (mixDensity q hq0.le hq1.le A B)).toReal /
          bernKl p q } =
    sSup { r : ℝ | ∃ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1),
      r = binaryMixLocalBkm A B hq0 hq1 } := by
  set S_div := { r : ℝ | ∃ (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1),
      p ≠ q ∧
      r = (umegakiD (mixDensity p hp0.le hp1.le A B) (mixDensity q hq0.le hq1.le A B)).toReal /
          bernKl p q }
  set S_loc := { r : ℝ | ∃ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1),
      r = binaryMixLocalBkm A B hq0 hq1 }
  have hdiv_ne : S_div.Nonempty :=
    ⟨_, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  have hloc_ne : S_loc.Nonempty := ⟨_, 1 / 2, by norm_num, by norm_num, rfl⟩
  have hloc_bdd : BddAbove S_loc := by
    refine ⟨1, ?_⟩
    rintro r ⟨q, hq0, hq1, rfl⟩
    exact binaryMixLocalBkm_le_one A B hq0 hq1
  -- `≤` via `bregman_le_sup_second_deriv`.
  have hle : sSup S_div ≤ sSup S_loc := by
    refine csSup_le hdiv_ne ?_
    rintro r ⟨p, q, hp0, hp1, hq0, hq1, hne, rfl⟩
    let Φ := binaryMixNegEntropy A B
    let Φ' : ℝ → ℝ := fun t =>
      if h : 0 < t ∧ t < 1 then
        (((pairCorestrictA A B).mat - (pairCorestrictB A B).mat) *
          matLog (mixDensity t h.1.le h.2.le (pairCorestrictA A B) (pairCorestrictB A B)).mat
            (pairCorestrictMix_posDef A B h.1 h.2)).trace.re
      else 0
    let Φ'' : ℝ → ℝ := fun t =>
      if h : 0 < t ∧ t < 1 then binaryMixLocalBkm A B h.1 h.2 / (t * (1 - t)) else 0
    have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t :=
      fun t ht => (lemma2_negEntropy_second_deriv A B ht.1 ht.2).1
    have hΦ'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ' (Φ'' t) t := fun t ht => by
      have h := (lemma2_negEntropy_second_deriv A B ht.1 ht.2).2
      simpa only [Φ'', ht.1, ht.2, and_self, ↓reduceDIte] using h
    have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, t * (1 - t) * Φ'' t ≤ sSup S_loc := fun t ht => by
      simp only [Φ'', ht.1, ht.2, and_self, ↓reduceDIte]
      have ht_pos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
      rw [mul_div_cancel₀ _ ht_pos.ne']
      exact le_csSup hloc_bdd ⟨t, ht.1, ht.2, rfl⟩
    have hbreg := bregman_le_sup_second_deriv hΦ_deriv hΦ'_deriv hbound ⟨hp0, hp1⟩ ⟨hq0, hq1⟩
    have hD_eq : (umegakiD (mixDensity p hp0.le hp1.le A B) (mixDensity q hq0.le hq1.le A B)).toReal =
        Φ p - Φ q - Φ' q * (p - q) := by
      rw [umegakiD_pairCorestrict_eq A B hp0.le hp1.le hq0.le hq1.le,
        umegakiD_eq_ofReal_umegakiPosDef _ _
          (pairCorestrictMix_posDef A B hp0 hp1) (pairCorestrictMix_posDef A B hq0 hq1)]
      have hnn : 0 ≤ umegakiPosDef
          (mixDensity p hp0.le hp1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat
          (mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat
          (pairCorestrictMix_posDef A B hp0 hp1) (pairCorestrictMix_posDef A B hq0 hq1) := by
        rw [umegakiPosDef_eq_bkm_integral _ _
          ((mixDensity p hp0.le hp1.le (pairCorestrictA A B) (pairCorestrictB A B)).trace_one.trans
            (mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)).trace_one.symm)]
        refine intervalIntegral.integral_nonneg zero_le_one fun u hu => ?_
        have hu' : u ∈ Icc (0 : ℝ) 1 := hu
        simp only [hu', ↓reduceDIte]
        exact mul_nonneg (sub_nonneg.mpr hu.2) (petzPrimalNormSq_nonneg bkmMean _ _)
      rw [ENNReal.toReal_ofReal hnn]
      simp only [Φ, Φ', binaryMixNegEntropy, hp0, hp1, hq0, hq1, and_self, ↓reduceDIte]
      unfold umegakiPosDef
      have hdiff : (mixDensity p hp0.le hp1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat -
          (mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat =
          ((p - q : ℝ) : ℂ) • ((pairCorestrictA A B).mat - (pairCorestrictB A B).mat) := by
        ext i j; simp [mixDensity, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
      have hmul : (mixDensity p hp0.le hp1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat *
            (matLog _ (pairCorestrictMix_posDef A B hp0 hp1) - matLog _ (pairCorestrictMix_posDef A B hq0 hq1)) =
          (mixDensity p hp0.le hp1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat *
            matLog _ (pairCorestrictMix_posDef A B hp0 hp1) -
          (mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat *
            matLog _ (pairCorestrictMix_posDef A B hq0 hq1) -
          ((p - q : ℝ) : ℂ) • (((pairCorestrictA A B).mat - (pairCorestrictB A B).mat) *
            matLog _ (pairCorestrictMix_posDef A B hq0 hq1)) := by
        rw [Matrix.mul_sub, ← Matrix.smul_mul, ← hdiff, Matrix.sub_mul]; abel
      rw [hmul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        Complex.sub_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hbk_eq : bernKL p q = bernKl p q := by
      unfold bernKL bernKl
      rw [if_pos hp0, if_pos (sub_pos.mpr hp1)]
    rw [hD_eq, div_le_iff₀ (bernKl_pos hp0.le hp1.le hq0 hq1 hne), ← hbk_eq]
    exact hbreg
  -- `≥` via `umegaki_bkm_local_limit`.
  have hge : sSup S_loc ≤ sSup S_div := by
    have hdiv_bdd : BddAbove S_div := by
      refine ⟨sSup S_loc, fun r hr => ?_⟩
      -- Every element of `S_div` is `≤ sSup S_loc` (already proved in `hle`!)
      -- Actually prove directly `≤ 1` via `hle`? No, just use `bregman_le_sup_second_deriv` directly:
      exact le_trans (le_csSup ⟨1, by
        rintro s ⟨p, q, hp0, hp1, hq0, hq1, hne, rfl⟩
        -- Bound by 1 via `cqChannel` DPI:
        let M_cq : QuantumChannel 2 d := cqChannel (fun b => if b = 0 then A else B)
        let dP : DensityMatrix 2 :=
          { mat := diagProbMat ![p, 1 - p]
            posSemidef := Matrix.PosSemidef.diagonal fun i => by
              fin_cases i
              · exact Complex.zero_le_real.mpr hp0.le
              · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hp1.le)
            trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
        let dQ : DensityMatrix 2 :=
          { mat := diagProbMat ![q, 1 - q]
            posSemidef := Matrix.PosSemidef.diagonal fun i => by
              fin_cases i
              · exact Complex.zero_le_real.mpr hq0.le
              · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hq1.le)
            trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
        have hM_P : applyDensity M_cq dP = mixDensity p hp0.le hp1.le A B := by
          refine densityMatrix_ext ?_; change M_cq.applyMat dP.mat = _
          rw [cqChannel_applyMat, Fin.sum_univ_two]; simp [dP, diagProbMat, mixDensity]
        have hM_Q : applyDensity M_cq dQ = mixDensity q hq0.le hq1.le A B := by
          refine densityMatrix_ext ?_; change M_cq.applyMat dQ.mat = _
          rw [cqChannel_applyMat, Fin.sum_univ_two]; simp [dQ, diagProbMat, mixDensity]
        have hdpi := umegakiRelEntropy.dpi M_cq dP dQ
        rw [hM_P, hM_Q, umegakiRelEntropy.diag_eq_kl _ _ dP dQ rfl rfl] at hdpi
        have hno : ¬ ∃ b : Fin 2, 0 < ![p, 1 - p] b ∧ ![q, 1 - q] b ≤ 0 := by
          rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
        have hkl_eq : klDivENN ![p, 1 - p] ![q, 1 - q] = ENNReal.ofReal (bernKl p q) := by
          unfold klDivENN bernKl; rw [if_neg hno, Fin.sum_univ_two]; rfl
        rw [hkl_eq] at hdpi
        have hbk_pos := bernKl_pos hp0.le hp1.le hq0 hq1 hne
        rw [div_le_one hbk_pos]
        have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdpi
        rwa [ENNReal.toReal_ofReal hbk_pos.le] at hle'⟩ hr) hle
    refine csSup_le hloc_ne ?_
    rintro r ⟨q, hq0, hq1, rfl⟩
    let Ar := pairCorestrictA A B
    let Br := pairCorestrictB A B
    let X := Ar.mat - Br.mat
    have hX_H : X.IsHermitian := Ar.posSemidef.isHermitian.sub Br.posSemidef.isHermitian
    have hX_tr : X.trace = 0 := by rw [Matrix.trace_sub, Ar.trace_one, Br.trace_one, sub_self]
    let Sq := mixDensity q hq0.le hq1.le Ar Br
    have hSq := pairCorestrictMix_posDef A B hq0 hq1
    let δ := min q (1 - q) / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ2 : δ ≤ (1 - q) / 2 := by dsimp [δ]; linarith [min_le_right q (1 - q)]
    have hpos_t : ∀ t, 0 ≤ t → t ≤ δ → (Sq.mat + (t : ℂ) • X).PosDef := fun t ht0 htδ => by
      have hmat : Sq.mat + (t : ℂ) • X = (mixDensity (q + t) (by linarith) (by linarith) Ar Br).mat := by
        ext i j; simp [Sq, mixDensity, X, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
      rw [hmat]; exact pairCorestrictMix_posDef A B (by linarith) (by linarith)
    have hlim_num := umegaki_bkm_local_limit Sq hSq X hX_H hX_tr hδ hpos_t
    have hlim_den : Tendsto (fun t : ℝ => 2 * bernKl (q + t) q / t ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (1 / (q * (1 - q)))) := by
      let σ2 : DensityMatrix 2 :=
        { mat := diagProbMat ![q, 1 - q]
          posSemidef := Matrix.PosSemidef.diagonal fun i => by
            fin_cases i
            · exact Complex.zero_le_real.mpr hq0.le
            · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hq1.le)
          trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
      have hσ2 : σ2.mat.PosDef := Matrix.PosDef.diagonal fun i => by
        fin_cases i
        · exact Complex.zero_lt_real.mpr hq0
        · exact Complex.zero_lt_real.mpr (sub_pos.mpr hq1)
      let X2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
      have hX2_H : X2.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [X2]
      have hX2_tr : X2.trace = 0 := by simp [X2, Matrix.trace_diagonal, Fin.sum_univ_two]
      have hpos2 : ∀ t, 0 ≤ t → t ≤ δ → (σ2.mat + (t : ℂ) • X2).PosDef := fun t ht0 htδ => by
        have hmat : σ2.mat + (t : ℂ) • X2 = diagProbMat ![q + t, 1 - (q + t)] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [σ2, X2, diagProbMat] <;> ring
        rw [hmat]
        exact Matrix.PosDef.diagonal fun i => by
          fin_cases i
          · exact Complex.zero_lt_real.mpr (by simp; linarith)
          · exact Complex.zero_lt_real.mpr (by simp; linarith)
      have hlim2 := umegaki_bkm_local_limit σ2 hσ2 X2 hX2_H hX2_tr hδ hpos2
      have hnorm2 : petzPrimalNormSq bkmMean σ2.mat hσ2 X2 = 1 / (q * (1 - q)) := by
        have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * σ2.mat * 1 =
            Matrix.diagonal (fun i : Fin 2 => (![q, 1 - q] i : ℂ)) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [σ2, diagProbMat]
        unfold petzPrimalNormSq
        rw [weightedMatrixForm_unitary_diag (fun a b => (bkmMean.m a b)⁻¹) hσ2.isHermitian
          (by simp : (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 = 1) (by simp) ![q, 1 - q] h1 X2]
        unfold weightedMatrixForm
        simp only [Matrix.conjTranspose_one, Matrix.one_mul, Fin.sum_univ_two,
          X2, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.normSq_one, Complex.normSq_neg, mul_one, bkmMean, logMean_self]
        have h01 : Matrix.diagonal (![1, -1] : Fin 2 → ℂ) 0 1 = 0 := by simp
        have h10 : Matrix.diagonal (![1, -1] : Fin 2 → ℂ) 1 0 = 0 := by simp
        rw [h01, h10]; simp only [map_zero, mul_zero, add_zero, zero_add]
        field_simp [hq0.ne', (sub_pos.mpr hq1).ne']; ring
      rw [hnorm2] at hlim2
      refine hlim2.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht0 htδ
      have ht0' : 0 < t := ht0
      have htδ' : t < δ := htδ
      have ht_mem : 0 < t ∧ t ≤ δ := ⟨ht0', htδ'.le⟩
      simp only [ht_mem, and_self, ↓reduceDIte]
      have hmat : σ2.mat + (t : ℂ) • X2 = diagProbMat ![q + t, 1 - (q + t)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σ2, X2, diagProbMat] <;> ring
      have hD2 : umegakiRelEntropy.D ⟨σ2.mat + (t : ℂ) • X2, (hpos2 t ht0'.le htδ'.le).posSemidef, by
          rw [Matrix.trace_add, Matrix.trace_smul, σ2.trace_one, hX2_tr, smul_zero, add_zero]⟩ σ2 =
          klDivENN ![q + t, 1 - (q + t)] ![q, 1 - q] :=
        umegakiRelEntropy.diag_eq_kl _ _ _ _ hmat rfl
      rw [hD2]
      unfold klDivENN bernKl
      have hno : ¬ ∃ b : Fin 2, 0 < ![q + t, 1 - (q + t)] b ∧ ![q, 1 - q] b ≤ 0 := by
        rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
      rw [if_neg hno, Fin.sum_univ_two]
      have hbk_nn : 0 ≤ (if 0 < q + t then (q + t) * Real.log ((q + t) / q) else 0) +
          (if 0 < 1 - (q + t) then (1 - (q + t)) * Real.log ((1 - (q + t)) / (1 - q)) else 0) :=
        (bernKl_pos (by linarith) (by linarith) hq0 hq1 (by linarith)).le
      change 2 * (ENNReal.ofReal ((if 0 < q + t then (q + t) * Real.log ((q + t) / q) else 0) +
          (if 0 < 1 - (q + t) then (1 - (q + t)) * Real.log ((1 - (q + t)) / (1 - q)) else 0))).toReal / t ^ 2 = _
      rw [ENNReal.toReal_ofReal hbk_nn]
    have hq_pos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
    have hratio_lim : Tendsto
        (fun t : ℝ => (if ht : 0 < t ∧ t ≤ δ then
          2 * (umegakiRelEntropy.D ⟨Sq.mat + (t : ℂ) • X, (hpos_t t ht.1.le ht.2).posSemidef, by
            rw [Matrix.trace_add, Matrix.trace_smul, Sq.trace_one, hX_tr, smul_zero, add_zero]⟩ Sq).toReal / t ^ 2
          else 0) / (2 * bernKl (q + t) q / t ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (binaryMixLocalBkm A B hq0 hq1)) := by
      have hval_eq : petzPrimalNormSq bkmMean Sq.mat hSq X / (1 / (q * (1 - q))) =
          binaryMixLocalBkm A B hq0 hq1 := by
        unfold binaryMixLocalBkm
        rw [petzPrimalNormSq_real_smul, Real.sq_sqrt hq_pos.le]
        have hcongr : petzPrimalNormSq bkmMean Sq.mat hSq X =
            petzPrimalNormSq bkmMean (mixDensity q hq0.le hq1.le Ar Br).mat (pairCorestrictMix_posDef A B hq0 hq1) X := rfl
        rw [hcongr]
        field_simp [hq_pos.ne']
      rw [← hval_eq]
      exact hlim_num.div hlim_den (one_div_pos.mpr hq_pos).ne'
    refine le_of_tendsto hratio_lim ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht0 htδ
    have ht0' : 0 < t := ht0
    have htδ' : t < δ := htδ
    have ht_mem : 0 < t ∧ t ≤ δ := ⟨ht0', htδ'.le⟩
    simp only [ht_mem, and_self, ↓reduceDIte]
    have hqt0 : 0 < q + t := by linarith
    have hqt1 : q + t < 1 := by linarith
    have hmat : (⟨Sq.mat + (t : ℂ) • X, (hpos_t t ht0'.le htδ'.le).posSemidef, by
        rw [Matrix.trace_add, Matrix.trace_smul, Sq.trace_one, hX_tr, smul_zero, add_zero]⟩ : DensityMatrix _) =
        mixDensity (q + t) hqt0.le hqt1.le Ar Br := by
      refine densityMatrix_ext ?_
      ext i j; simp [Sq, mixDensity, X, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
    rw [hmat]
    have hbk_pos : 0 < bernKl (q + t) q := bernKl_pos hqt0.le hqt1.le hq0 hq1 (by linarith)
    have hdiv_simp : (2 * (umegakiRelEntropy.D (mixDensity (q + t) hqt0.le hqt1.le Ar Br) Sq).toReal / t ^ 2) /
        (2 * bernKl (q + t) q / t ^ 2) =
        (umegakiD (mixDensity (q + t) hqt0.le hqt1.le A B) (mixDensity q hq0.le hq1.le A B)).toReal /
          bernKl (q + t) q := by
      rw [umegakiD_pairCorestrict_eq A B hqt0.le hqt1.le hq0.le hq1.le]
      change (2 * (umegakiD _ _).toReal / t ^ 2) / (2 * bernKl (q + t) q / t ^ 2) = _
      field_simp [ht0'.ne', hbk_pos.ne']
      rfl
    rw [hdiv_simp]
    exact le_csSup hdiv_bdd ⟨q + t, q, hqt0, hqt1, hq0, hq1, by linarith, rfl⟩
  exact le_antisymm hle hge

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
