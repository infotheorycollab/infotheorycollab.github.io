import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.AsymPositivity
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.EntropyTools
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderLimit
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ObservableShadowing
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedOrder

/-!
# Constant-Dimension Symmetric-Side-Channel Positivity (Complete Theorem 3)

Completes Theorem 3 (`thm:asym-pos`) of `paper/depolarizing-side-channel-positivity/main.tex`:

1. **Tensor channel `A_sym ⊗ D_p` and its exact complement `A_sym ⊗ D_p^c`**:
   Defined via the Stinespring isometry `V_asymDepol p : ((Fin 2 × Fin 2) × (Fin 2 × Fin 4)) × (Fin 3 × Fin 2)`.
   Proves `V_asymDepol_isometry`, `asymDepolApply_kronecker`, and `asymDepolCompApply_kronecker`.
2. **Binary ensemble lift & `P^{(1)}(A_sym ⊗ D_p) > 0` (`thm_asym_pos_P1`, `thm_asym_pos_P1_pStarLo`)**:
   From `thm_fourth_order_pos` + `depolR_relEnt_mono` + `AsymApply_surjective_rank_le_two`,
   constructs explicit rank-`≤ 4` density operators `ρ̃^{(0)}, ρ̃^{(1)}` on `Fin 3 × Fin 2` with
   `0 < χ_B - χ_E`, hence `0 < singleLetterPrivateInfo (asymDepolApply p) (asymDepolCompApply p)`.
3. **Smith–Yard `E_{1/2, 8}` erasure channel & `Q^{(1)}(E_{1/2, 8} ⊗ A_sym ⊗ D_p) > 0`
   (`thm_asym_pos_Q1`, `thm_asym_pos_Q1_pStarLo`)**:
   Purifies `ρ̃^{(0)}, ρ̃^{(1)}` to `|φ_0⟩, |φ_1⟩` on `Fin 4 × (Fin 3 × Fin 2)`, forms the flag state
   `Ω = ½ ∑_r |r⟩⟨r| ⊗ |φ_r⟩⟨φ_r|` on `(Fin 2 × Fin 4) × (Fin 3 × Fin 2)`, derives the exact
   receiver and environment output von Neumann entropies via `EntropyTools` (`vnEntropyNat_fromBlocks_diag`,
   `vnEntropyNat_smul`, `vnEntropyNat_mul_conjTranspose_eq`, `holevoNat_eq_vnEntropyNat`), and
   concludes `I_c(Ω, E_{1/2, 8} ⊗ A_sym ⊗ D_p) = ½ (χ_B - χ_E) > 0`, hence `Q^{(1)} > 0`.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

private lemma posSemidef_mul_conjTranspose {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) : (A * Aᴴ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose],
    fun v => ?_⟩
  have h1 : star v ⬝ᵥ (A * Aᴴ).mulVec v = star (Aᴴ.mulVec v) ⬝ᵥ (Aᴴ.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [h1, dotProduct]
  refine Finset.sum_nonneg fun j _ => ?_
  have : star (Aᴴ.mulVec v j) * Aᴴ.mulVec v j = ((‖Aᴴ.mulVec v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; norm_cast
  rw [Pi.star_apply, this]
  exact Complex.le_def.mpr ⟨sq_nonneg _, (Complex.ofReal_im _).symm⟩

private lemma posSemidef_conjTranspose_mul {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) : (Aᴴ * A).PosSemidef := by
  simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_mul_conjTranspose Aᴴ

private lemma posSemidef_transpose {I : Type*} [Fintype I] {M : Matrix I I ℂ}
    (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by ext i j; have := congrFun (congrFun hM.1.eq j) i; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this,
    fun v => ?_⟩
  have h : star v ⬝ᵥ Mᵀ.mulVec v = star (star v) ⬝ᵥ M.mulVec (star v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  exact hM.2 (star v)

private lemma matrix_map_star_mul {I J K : Type*} [Fintype J]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) = (A * B).map (starRingEnd ℂ) := by
  ext i k; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_star_conjTranspose {I J : Type*} (A : Matrix I J ℂ) :
    (A.map (starRingEnd ℂ))ᴴ = (Aᴴ).map (starRingEnd ℂ) := by
  ext j i; simp [Matrix.conjTranspose_apply, Complex.star_def]

private lemma vnEntropyNat_transpose {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.IsHermitian) : vnEntropyNat Mᵀ = vnEntropyNat M := by
  have hU1 : (hM.eigenvectorUnitary : Matrix I I ℂ)ᴴ * (hM.eigenvectorUnitary : Matrix I I ℂ) = 1 :=
    hM.eigenvectorUnitary.2.1
  have hU2 : (hM.eigenvectorUnitary : Matrix I I ℂ) * (hM.eigenvectorUnitary : Matrix I I ℂ)ᴴ = 1 :=
    hM.eigenvectorUnitary.2.2
  have hsp := spectral_decomp_mat hM
  generalize (hM.eigenvectorUnitary : Matrix I I ℂ) = U at hU1 hU2 hsp
  have h1map : (1 : Matrix I I ℂ).map (starRingEnd ℂ) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hU'1 : (U.map (starRingEnd ℂ))ᴴ * U.map (starRingEnd ℂ) = 1 := by
    rw [matrix_map_star_conjTranspose, matrix_map_star_mul, hU1, h1map]
  have hU'2 : U.map (starRingEnd ℂ) * (U.map (starRingEnd ℂ))ᴴ = 1 := by
    rw [matrix_map_star_conjTranspose, matrix_map_star_mul, hU2, h1map]
  have hdiag : Uᴴ * M * U = Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by
    calc Uᴴ * M * U = Uᴴ * (U * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Uᴴ) * U := by
          rw [← hsp]
      _ = (Uᴴ * U) * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have hMmap : M.map (starRingEnd ℂ) = Mᵀ := by
    ext i j; have := congrFun (congrFun hM.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def] using this
  have hDmap : (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).map (starRingEnd ℂ) =
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag' : (U.map (starRingEnd ℂ))ᴴ * Mᵀ * U.map (starRingEnd ℂ) =
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by
    rw [← hMmap, matrix_map_star_conjTranspose, matrix_map_star_mul, matrix_map_star_mul, hdiag, hDmap]
  have hM' : Mᵀ.IsHermitian := by
    ext i j; have := congrFun (congrFun hM.eq j) i; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  have hstep1 : vnEntropyNat ((U.map (starRingEnd ℂ))ᴴ * Mᵀ * ((U.map (starRingEnd ℂ))ᴴ)ᴴ) = vnEntropyNat Mᵀ :=
    vnEntropyNat_unitary_conj hM' (by simpa [Matrix.conjTranspose_conjTranspose] using hU'1)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU'2)
  have hstep2 : vnEntropyNat (Uᴴ * M * (Uᴴ)ᴴ) = vnEntropyNat M :=
    vnEntropyNat_unitary_conj hM (by simpa [Matrix.conjTranspose_conjTranspose] using hU1)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hU2)
  rw [Matrix.conjTranspose_conjTranspose] at hstep1 hstep2
  rw [← hstep1, hdiag', ← hdiag, hstep2]

/-! ### Section 1: Stinespring Isometry and Channel Action of `A_sym ⊗ D_p` -/

/-- Stinespring isometry of `A_sym ⊗ D_p`:
maps `Fin 3 × Fin 2` into `(Fin 2 × Fin 2)_B × (Fin 2 × Fin 4)_E`. -/
def V_asymDepol (p : ℝ) : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 4)) (Fin 3 × Fin 2) ℂ :=
  Matrix.of fun ⟨⟨bk, bb⟩, ⟨ek, ee⟩⟩ ⟨ak, aa⟩ =>
    V_sym (bk, ek) ak * V_depol p (bb, ee) aa

private lemma sum4_factor {α1 α2 β1 β2 : Type*} [Fintype α1] [Fintype α2] [Fintype β1] [Fintype β2]
    (f : α1 → α2 → ℂ) (g : β1 → β2 → ℂ) :
    (∑ a1, ∑ b1, ∑ a2, ∑ b2, f a1 a2 * g b1 b2) =
    (∑ a1, ∑ a2, f a1 a2) * (∑ b1, ∑ b2, g b1 b2) := by
  have hinner : ∀ a1 b1, (∑ a2, ∑ b2, f a1 a2 * g b1 b2) = (∑ a2, f a1 a2) * (∑ b2, g b1 b2) := fun a1 b1 => by
    simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
  simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]

lemma V_asymDepol_isometry {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (V_asymDepol p)ᴴ * V_asymDepol p = 1 := by
  have h1 := V_sym_isometry
  have h2 := V_depol_isometry hp0 hp1
  ext ⟨ak1, aa1⟩ ⟨ak2, aa2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V_asymDepol, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, star_mul']
  have hfac :
      ∑ bk : Fin 2, ∑ bb : Fin 2, ∑ ek : Fin 2, ∑ ee : Fin 4,
        (star (V_sym (bk, ek) ak1) * star (V_depol p (bb, ee) aa1)) *
          (V_sym (bk, ek) ak2 * V_depol p (bb, ee) aa2) =
      (∑ bk : Fin 2, ∑ ek : Fin 2, star (V_sym (bk, ek) ak1) * V_sym (bk, ek) ak2) *
      (∑ bb : Fin 2, ∑ ee : Fin 4, star (V_depol p (bb, ee) aa1) * V_depol p (bb, ee) aa2) := by
    rw [← sum4_factor (fun bk ek => star (V_sym (bk, ek) ak1) * V_sym (bk, ek) ak2)
      (fun bb ee => star (V_depol p (bb, ee) aa1) * V_depol p (bb, ee) aa2)]
    refine Finset.sum_congr rfl fun bk _ => Finset.sum_congr rfl fun bb _ =>
      Finset.sum_congr rfl fun ek _ => Finset.sum_congr rfl fun ee _ => by ring
  have hsym_eq : ∑ bk : Fin 2, ∑ ek : Fin 2, star (V_sym (bk, ek) ak1) * V_sym (bk, ek) ak2 =
      if ak1 = ak2 then 1 else 0 := by
    have := congrFun (congrFun h1 ak1) ak2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
  have hdep_eq : ∑ bb : Fin 2, ∑ ee : Fin 4, star (V_depol p (bb, ee) aa1) * V_depol p (bb, ee) aa2 =
      if aa1 = aa2 then 1 else 0 := by
    have := congrFun (congrFun h2 aa1) aa2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using this
  rw [hfac, hsym_eq, hdep_eq]
  by_cases h1' : ak1 = ak2 <;> by_cases h2' : aa1 = aa2 <;> simp [h1', h2']

/-- Generic Stinespring channel `M(ρ) = Tr_E(V ρ Vᴴ)` and complement `M^c(ρ) = Tr_B(V ρ Vᴴ)`. -/
def stinespringOut {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    (V : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : Matrix B B ℂ :=
  partialTraceRight (V * ρ * Vᴴ)

def stinespringEnv {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    (V : Matrix (B × E) A ℂ) (ρ : Matrix A A ℂ) : Matrix E E ℂ :=
  Matrix.of fun e1 e2 => ∑ b : B, (V * ρ * Vᴴ) (b, e1) (b, e2)

/-- Receiver channel `(A_sym ⊗ D_p)(ρ)` on `Fin 3 × Fin 2 → Fin 2 × Fin 2`. -/
def asymDepolApply (p : ℝ) (ρ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  stinespringOut (V_asymDepol p) ρ

/-- Complementary channel `(A_sym ⊗ D_p)^c(ρ) = (A_sym ⊗ D_p^c)(ρ)` on `Fin 3 × Fin 2 → Fin 2 × Fin 4`. -/
def asymDepolCompApply (p : ℝ) (ρ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  stinespringEnv (V_asymDepol p) ρ

lemma asymDepolApply_add (p : ℝ) (ρ1 ρ2 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
    asymDepolApply p (ρ1 + ρ2) = asymDepolApply p ρ1 + asymDepolApply p ρ2 := by
  ext b1 b2; simp [asymDepolApply, stinespringOut, partialTraceRight, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma asymDepolApply_smul (p : ℝ) (c : ℂ) (ρ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
    asymDepolApply p (c • ρ) = c • asymDepolApply p ρ := by
  ext b1 b2; simp [asymDepolApply, stinespringOut, partialTraceRight, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]

lemma asymDepolCompApply_add (p : ℝ) (ρ1 ρ2 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
    asymDepolCompApply p (ρ1 + ρ2) = asymDepolCompApply p ρ1 + asymDepolCompApply p ρ2 := by
  ext e1 e2; simp [asymDepolCompApply, stinespringEnv, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma asymDepolCompApply_smul (p : ℝ) (c : ℂ) (ρ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
    asymDepolCompApply p (c • ρ) = c • asymDepolCompApply p ρ := by
  ext e1 e2; simp [asymDepolCompApply, stinespringEnv, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]

private lemma V_depol_eq_pauli (p : ℝ) (b a : Fin 2) (e : Fin 4) :
    V_depol p (b, e) a = (Real.sqrt (depolWeight p e) : ℂ) * pauliMat e b a := by
  fin_cases e <;> rfl

private lemma depolApply_eq_stinespring {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (τ : Matrix (Fin 2) (Fin 2) ℂ) (bb1 bb2 : Fin 2) :
    depolApply p τ bb1 bb2 = ∑ ee : Fin 4, (V_depol p * τ * (V_depol p)ᴴ) (bb1, ee) (bb2, ee) := by
  have hsqA : (Real.sqrt (depolA p) : ℂ) * (Real.sqrt (depolA p) : ℂ) = (depolA p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by unfold depolA; linarith)]
  have hsqB : (Real.sqrt (depolB p) : ℂ) * (Real.sqrt (depolB p) : ℂ) = (depolB p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by unfold depolB; linarith)]
  have hI : pauliI = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliI]
  have hterm : ∀ e : Fin 4,
      (V_depol p * τ * (V_depol p)ᴴ) (bb1, e) (bb2, e) =
      ((Real.sqrt (depolWeight p e) : ℂ) * (Real.sqrt (depolWeight p e) : ℂ)) *
        (pauliMat e * τ * pauliMat e) bb1 bb2 := fun e => by
    have hH := pauliMat_isHermitian e
    have hstar : ∀ a, star (pauliMat e bb2 a) = pauliMat e a bb2 := fun a => by
      have := congrFun (congrFun hH.eq a) bb2
      simpa [Matrix.conjTranspose_apply] using this
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V_depol_eq_pauli, star_mul',
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ => ?_
    rw [← Complex.star_def, hstar a2]; ring
  simp only [Fin.sum_univ_four, hterm, depolWeight, pauliMat, hI, Matrix.one_mul, Matrix.mul_one,
    hsqA, hsqB, depolApply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma depolCompApply_eq_stinespring {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (τ : Matrix (Fin 2) (Fin 2) ℂ) (ee1 ee2 : Fin 4) :
    depolCompApply p τ ee1 ee2 = ∑ bb : Fin 2, (V_depol p * τ * (V_depol p)ᴴ) (bb, ee1) (bb, ee2) := by
  have hw : ∀ e : Fin 4, 0 ≤ depolWeight p e := fun e => by
    fin_cases e <;> simp [depolWeight, depolA, depolB] <;> linarith
  have hH := pauliMat_isHermitian ee2
  have hstar : ∀ b a, star (pauliMat ee2 b a) = pauliMat ee2 a b := fun b a => by
    have := congrFun (congrFun hH.eq a) b
    simpa [Matrix.conjTranspose_apply] using this
  simp only [depolCompApply, Matrix.of_apply, Real.sqrt_mul (hw ee1), Complex.ofReal_mul,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, V_depol_eq_pauli,
    star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun bb _ => Finset.sum_congr rfl fun a2 _ =>
    Finset.sum_congr rfl fun a1 _ => ?_
  rw [← Complex.star_def, hstar bb a2]; ring

private lemma mul6_rearrange (a b c d e f : ℂ) :
    (a * b) * (c * d) * (e * f) = (a * c * e) * (b * d * f) := by ring

private lemma stinespringOut_tensor {A1 A2 B1 B2 E1 E2 : Type*}
    [Fintype A1] [Fintype A2] [Fintype B1] [Fintype B2] [Fintype E1] [Fintype E2]
    (V1 : Matrix (B1 × E1) A1 ℂ) (V2 : Matrix (B2 × E2) A2 ℂ)
    (ω : Matrix A1 A1 ℂ) (τ : Matrix A2 A2 ℂ) :
    stinespringOut (Matrix.of fun (be : (B1 × B2) × (E1 × E2)) (a : A1 × A2) =>
      V1 (be.1.1, be.2.1) a.1 * V2 (be.1.2, be.2.2) a.2) (ω ⊗ₖ τ) =
    stinespringOut V1 ω ⊗ₖ stinespringOut V2 τ := by
  ext ⟨b1, b2⟩ ⟨b1', b2'⟩
  simp only [stinespringOut, partialTraceRight, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, star_mul']
  rw [← sum4_factor
    (fun e1 a1' => (∑ a1, V1 (b1, e1) a1 * ω a1 a1') * star (V1 (b1', e1) a1'))
    (fun e2 a2' => (∑ a2, V2 (b2, e2) a2 * τ a2 a2') * star (V2 (b2', e2) a2'))]
  refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ =>
    Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun a2' _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ =>
    mul6_rearrange _ _ _ _ _ _

private lemma stinespringEnv_tensor {A1 A2 B1 B2 E1 E2 : Type*}
    [Fintype A1] [Fintype A2] [Fintype B1] [Fintype B2] [Fintype E1] [Fintype E2]
    (V1 : Matrix (B1 × E1) A1 ℂ) (V2 : Matrix (B2 × E2) A2 ℂ)
    (ω : Matrix A1 A1 ℂ) (τ : Matrix A2 A2 ℂ) :
    stinespringEnv (Matrix.of fun (be : (B1 × B2) × (E1 × E2)) (a : A1 × A2) =>
      V1 (be.1.1, be.2.1) a.1 * V2 (be.1.2, be.2.2) a.2) (ω ⊗ₖ τ) =
    stinespringEnv V1 ω ⊗ₖ stinespringEnv V2 τ := by
  ext ⟨e1, e2⟩ ⟨e1', e2'⟩
  simp only [stinespringEnv, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, star_mul']
  rw [← sum4_factor
    (fun b1 a1' => (∑ a1, V1 (b1, e1) a1 * ω a1 a1') * star (V1 (b1, e1') a1'))
    (fun b2 a2' => (∑ a2, V2 (b2, e2) a2 * τ a2 a2') * star (V2 (b2, e2') a2'))]
  refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
    Finset.sum_congr rfl fun a1' _ => Finset.sum_congr rfl fun a2' _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ =>
    mul6_rearrange _ _ _ _ _ _

/-- Product-state action of `asymDepolApply p` and `asymDepolCompApply p`:
`(A_sym ⊗ D_p)(ω ⊗ τ) = A_sym(ω) ⊗ D_p(τ)` and `(A_sym ⊗ D_p)^c(ω ⊗ τ) = A_sym(ω) ⊗ D_p^c(τ)`. -/
lemma asymDepolApply_kronecker {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : Matrix (Fin 3) (Fin 3) ℂ) (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    asymDepolApply p (ω ⊗ₖ τ) = AsymApply ω ⊗ₖ depolApply p τ := by
  have h1 : asymDepolApply p (ω ⊗ₖ τ) = stinespringOut V_sym ω ⊗ₖ stinespringOut (V_depol p) τ :=
    stinespringOut_tensor V_sym (V_depol p) ω τ
  rw [h1]
  congr 1
  ext b1 b2; exact (depolApply_eq_stinespring hp0 hp1 τ b1 b2).symm

lemma asymDepolCompApply_kronecker {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : Matrix (Fin 3) (Fin 3) ℂ) (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    asymDepolCompApply p (ω ⊗ₖ τ) = AsymApply ω ⊗ₖ depolCompApply p τ := by
  have h1 : asymDepolCompApply p (ω ⊗ₖ τ) = stinespringEnv V_sym ω ⊗ₖ stinespringEnv (V_depol p) τ :=
    stinespringEnv_tensor V_sym (V_depol p) ω τ
  rw [h1, ← AsymCompApply_eq_AsymApply]
  congr 1
  ext e1 e2; exact (depolCompApply_eq_stinespring hp0 hp1 τ e1 e2).symm

/-! ### Section 2: Smith–Yard `E_{1/2, 8}` Erasure Channel & Coherent Information -/

/-- `50%` quantum erasure channel `E_{1/2, 8}` on `D := Fin 2 × Fin 4` (dimension 8) to
`Option (Fin 2 × Fin 4)` (dimension 9 = 8 + 1 erasure flag):
`E_{1/2, 8}(τ) = (1/2) • τ ⊕ (1/2) • Tr(τ) |e⟩⟨e|`.
Note `E_{1/2, 8}^c = E_{1/2, 8}` (symmetric). -/
def erasureHalf8Apply {D : Type*} [Fintype D] [DecidableEq D]
    (τ : Matrix D D ℂ) : Matrix (Option D) (Option D) ℂ :=
  Matrix.of fun o1 o2 =>
    match o1, o2 with
    | some d1, some d2 => ((1 / 2 : ℝ) : ℂ) * τ d1 d2
    | none, none => ((1 / 2 : ℝ) : ℂ) * τ.trace
    | _, _ => 0

/-- Tensor channel `(E_{1/2, 8} ⊗ M)` acting on `D × A → Option D × B` for any Stinespring isometry
`V : (B × E) × A`, and its complementary channel `(E_{1/2, 8} ⊗ M^c)` acting on `D × A → Option D × E`. -/
def erasureTensorOut {D A B E : Type*} [Fintype D] [DecidableEq D] [Fintype A] [Fintype B] [Fintype E]
    (V : Matrix (B × E) A ℂ) (Ω : Matrix (D × A) (D × A) ℂ) :
    Matrix (Option D × B) (Option D × B) ℂ :=
  Matrix.of fun ⟨o1, b1⟩ ⟨o2, b2⟩ =>
    match o1, o2 with
    | some d1, some d2 =>
        ((1 / 2 : ℝ) : ℂ) * stinespringOut V (Matrix.of fun a1 a2 => Ω (d1, a1) (d2, a2)) b1 b2
    | none, none =>
        ((1 / 2 : ℝ) : ℂ) * stinespringOut V (Matrix.of fun a1 a2 => ∑ d : D, Ω (d, a1) (d, a2)) b1 b2
    | _, _ => 0

def erasureTensorEnv {D A B E : Type*} [Fintype D] [DecidableEq D] [Fintype A] [Fintype B] [Fintype E]
    (V : Matrix (B × E) A ℂ) (Ω : Matrix (D × A) (D × A) ℂ) :
    Matrix (Option D × E) (Option D × E) ℂ :=
  Matrix.of fun ⟨o1, e1⟩ ⟨o2, e2⟩ =>
    match o1, o2 with
    | some d1, some d2 =>
        ((1 / 2 : ℝ) : ℂ) * stinespringEnv V (Matrix.of fun a1 a2 => Ω (d1, a1) (d2, a2)) e1 e2
    | none, none =>
        ((1 / 2 : ℝ) : ℂ) * stinespringEnv V (Matrix.of fun a1 a2 => ∑ d : D, Ω (d, a1) (d, a2)) e1 e2
    | _, _ => 0

/-- Single-letter coherent information `I_c(Ω, M) = S(M(Ω)) - S(M^c(Ω))` (in nats). -/
def coherentInfoNat {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (M : Matrix A A ℂ → Matrix B B ℂ) (Mc : Matrix A A ℂ → Matrix E E ℂ)
    (Ω : Matrix A A ℂ) : ℝ :=
  vnEntropyNat (M Ω) - vnEntropyNat (Mc Ω)

/-- Single-letter quantum capacity `Q^{(1)}(M) = sup_{Ω ∈ D(A)} I_c(Ω, M)` (in nats). -/
def singleLetterCoherentInfo {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (M : Matrix A A ℂ → Matrix B B ℂ) (Mc : Matrix A A ℂ → Matrix E E ℂ) : ℝ :=
  sSup { r : ℝ | ∃ Ω : Matrix A A ℂ, IsDensityMatrix Ω ∧ coherentInfoNat M Mc Ω = r }

/-- **Smith–Yard `E_{1/2, 8}` exact coherent-information identity** (Theorem 3, Step 3):
Given any Stinespring isometry `V : (B × E) × A` (`Vᴴ * V = 1`) and any two rank-`≤ 4` density
matrices `ρ0, ρ1 ∈ D(A)` purified by unit vectors `φ0, φ1 : Fin 4 × A → ℂ`, the flag state
`Ω := (1/2) • (|0⟩⟨0| ⊗ |φ0⟩⟨φ0| + |1⟩⟨1| ⊗ |φ1⟩⟨φ1|)` on `(Fin 2 × Fin 4) × A` is a density
matrix whose coherent information through `E_{1/2, 8} ⊗ M` equals `(1/2) * (χ_B - χ_E)`. -/
theorem smith_yard_erasure8_exact {A B E : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {V : Matrix (B × E) A ℂ} (hV : Vᴴ * V = 1)
    {φ : Fin 2 → Fin 4 × A → ℂ} (hφ : ∀ r : Fin 2, star (φ r) ⬝ᵥ φ r = 1) :
    let ρ : Fin 2 → Matrix A A ℂ := fun r =>
      Matrix.of fun a1 a2 => ∑ s : Fin 4, φ r (s, a1) * star (φ r (s, a2))
    let Ω : Matrix ((Fin 2 × Fin 4) × A) ((Fin 2 × Fin 4) × A) ℂ :=
      Matrix.of fun ⟨⟨r1, s1⟩, a1⟩ ⟨⟨r2, s2⟩, a2⟩ =>
        if r1 = r2 then ((1 / 2 : ℝ) : ℂ) * (φ r1 (s1, a1) * star (φ r1 (s2, a2))) else 0
    IsDensityMatrix Ω ∧
    coherentInfoNat (erasureTensorOut V) (erasureTensorEnv V) Ω =
      (1 / 2 : ℝ) * (holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun r => stinespringOut V (ρ r)) -
                     holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun r => stinespringEnv V (ρ r))) := by
  intro ρ Ω
  -- 1. `Ω` is a density matrix (block-diagonal sum of two rank-1 projectors scaled by `1/2`).
  have hΩ_dm : IsDensityMatrix Ω := by
    have hΩ_eq : Ω = ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec (fun p : (Fin 2 × Fin 4) × A => if p.1.1 = 0 then φ 0 (p.1.2, p.2) else 0)
          (star fun p : (Fin 2 × Fin 4) × A => if p.1.1 = 0 then φ 0 (p.1.2, p.2) else 0) +
        ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec (fun p : (Fin 2 × Fin 4) × A => if p.1.1 = 1 then φ 1 (p.1.2, p.2) else 0)
          (star fun p : (Fin 2 × Fin 4) × A => if p.1.1 = 1 then φ 1 (p.1.2, p.2) else 0) := by
      ext ⟨⟨r1, s1⟩, a1⟩ ⟨⟨r2, s2⟩, a2⟩
      fin_cases r1 <;> fin_cases r2 <;> simp [Ω, Matrix.vecMulVec_apply]
    have hc : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.le_def.mpr ⟨by norm_num, by simp⟩
    refine ⟨by rw [hΩ_eq]; exact ((vecMulVec_posSemidef _).smul hc).add ((vecMulVec_posSemidef _).smul hc), ?_⟩
    simp only [Matrix.trace, Matrix.diag, Ω, Matrix.of_apply, ↓reduceIte, Fintype.sum_prod_type,
      Fin.sum_univ_two, ← Finset.mul_sum]
    have htr : ∀ r : Fin 2, ∑ s : Fin 4, ∑ a : A, φ r (s, a) * star (φ r (s, a)) = 1 := fun r => by
      have h := hφ r
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply] at h
      rw [← h]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [htr 0, htr 1]; norm_num
  -- 2. For each `r`, define the bipartite matrix `A_r : Matrix (Fin 4 × B) E ℂ` of `(1_4 ⊗ V) φ_r`:
  --    Then `A_r * A_rᴴ = (id_4 ⊗ M)(|φ_r⟩⟨φ_r|)` and `A_rᴴ * A_r = M^c(ρ_r)`!
  --    By `vnEntropyNat_mul_conjTranspose_eq`, `S((id_4 ⊗ M)(|φ_r⟩⟨φ_r|)) = S(M^c(ρ_r))`!
  let Ar : Fin 2 → Matrix (Fin 4 × B) E ℂ := fun r =>
    Matrix.of fun ⟨s, b⟩ e => ∑ a : A, V (b, e) a * φ r (s, a)
  let Br : Fin 2 → Matrix (Fin 4 × E) B ℂ := fun r =>
    Matrix.of fun ⟨s, e⟩ b => ∑ a : A, V (b, e) a * φ r (s, a)
  have hAr_env : ∀ r : Fin 2, (Ar r)ᴴ * Ar r = (stinespringEnv V (ρ r))ᵀ := fun r => by
    ext e1 e2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Ar, stinespringEnv, ρ,
      Matrix.of_apply, Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a1; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  have hBr_out : ∀ r : Fin 2, (Br r)ᴴ * Br r = (stinespringOut V (ρ r))ᵀ := fun r => by
    ext b1 b2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Br, stinespringOut,
      partialTraceRight, ρ, Matrix.of_apply, Fintype.sum_prod_type, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a1; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    refine Finset.sum_congr rfl fun a1 _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  have hAr_tr : ∀ r : Fin 2, (Ar r * (Ar r)ᴴ).trace = 1 := fun r => by
    rw [Matrix.trace_mul_comm, hAr_env r, Matrix.trace_transpose]
    have htr_env : (stinespringEnv V (ρ r)).trace = (Vᴴ * V * ρ r).trace := by
      simp only [stinespringEnv, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      calc ∑ e : E, ∑ b : B, ∑ a2 : A, ∑ a1 : A, V (b, e) a1 * ρ r a1 a2 * star (V (b, e) a2)
          = ∑ a2 : A, ∑ a1 : A, ∑ b : B, ∑ e : E, V (b, e) a1 * ρ r a1 a2 * star (V (b, e) a2) := by
            rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => ?_
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ a1 : A, ∑ a2 : A, ∑ b : B, ∑ e : E, star (V (b, e) a1) * V (b, e) a2 * ρ r a2 a1 := by
            refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
    rw [htr_env, hV, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, ρ, Matrix.of_apply]
    rw [Finset.sum_comm]
    have h := hφ r; simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply] at h
    rw [← h]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hBr_tr : ∀ r : Fin 2, (Br r * (Br r)ᴴ).trace = 1 := fun r => by
    rw [Matrix.trace_mul_comm, hBr_out r, Matrix.trace_transpose]
    have htr_out : (stinespringOut V (ρ r)).trace = (Vᴴ * V * ρ r).trace := by
      simp only [stinespringOut, partialTraceRight, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      calc ∑ b : B, ∑ e : E, ∑ a2 : A, ∑ a1 : A, V (b, e) a1 * ρ r a1 a2 * star (V (b, e) a2)
          = ∑ a2 : A, ∑ a1 : A, ∑ b : B, ∑ e : E, V (b, e) a1 * ρ r a1 a2 * star (V (b, e) a2) := by
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a2 _ => ?_
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ a1 : A, ∑ a2 : A, ∑ b : B, ∑ e : E, star (V (b, e) a1) * V (b, e) a2 * ρ r a2 a1 := by
            refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
    rw [htr_out, hV, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, ρ, Matrix.of_apply]
    rw [Finset.sum_comm]
    have h := hφ r; simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply] at h
    rw [← h]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  -- 3. Block-diagonalize `erasureTensorOut V Ω` into `((1/4) • A0 A0ᴴ) ⊕ ((1/4) • A1 A1ᴴ) ⊕ ((1/2) • M(ρ̄))`!
  set ρbar : Matrix A A ℂ := ((1 / 2 : ℝ) : ℂ) • ρ 0 + ((1 / 2 : ℝ) : ℂ) • ρ 1
  have hρbar_eq : (Matrix.of fun a1 a2 => ∑ d : Fin 2 × Fin 4, Ω (d, a1) (d, a2)) = ρbar := by
    ext a1 a2
    simp only [ρbar, ρ, Ω, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, Finset.mul_sum]
  let eOut : ((Fin 4 × B) ⊕ (Fin 4 × B)) ⊕ B ≃ Option (Fin 2 × Fin 4) × B :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl (s, b)) => (some (0, s), b)
        | Sum.inl (Sum.inr (s, b)) => (some (1, s), b)
        | Sum.inr b => (none, b)
      invFun := fun ⟨o, b⟩ => match o with
        | some (r, s) => if r = 0 then Sum.inl (Sum.inl (s, b)) else Sum.inl (Sum.inr (s, b))
        | none => Sum.inr b
      left_inv := fun x => by rcases x with (⟨s, b⟩ | ⟨s, b⟩) | b <;> rfl
      right_inv := fun ⟨o, b⟩ => by
        rcases o with _ | ⟨r, s⟩
        · rfl
        · fin_cases r <;> rfl }
  have hOut_sub : (erasureTensorOut V Ω).submatrix eOut eOut =
      Matrix.fromBlocks
        (Matrix.fromBlocks (((1 / 4 : ℝ) : ℂ) • (Ar 0 * (Ar 0)ᴴ)) 0 0 (((1 / 4 : ℝ) : ℂ) • (Ar 1 * (Ar 1)ᴴ)))
        0 0 (((1 / 2 : ℝ) : ℂ) • stinespringOut V ρbar) := by
    have hblk : ∀ r : Fin 2, ∀ s1 s2 b1 b2,
        ((1 / 2 : ℝ) : ℂ) * stinespringOut V (Matrix.of fun a1 a2 => Ω ((r, s1), a1) ((r, s2), a2)) b1 b2 =
          ((1 / 4 : ℝ) : ℂ) * (Ar r * (Ar r)ᴴ) (s1, b1) (s2, b2) := fun r s1 s2 b1 b2 => by
      simp only [stinespringOut, partialTraceRight, Ω, Ar, Matrix.of_apply, ↓reduceIte,
        Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      have h14 : ((1 / 4 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h14]
      refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun a2 _ => ?_
      refine Finset.sum_congr rfl fun a1 _ => by ring
    ext x y
    rcases x with (⟨s1, b1⟩ | ⟨s1, b1⟩) | b1 <;> rcases y with (⟨s2, b2⟩ | ⟨s2, b2⟩) | b2
    · simpa [eOut, erasureTensorOut, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul] using hblk 0 s1 s2 b1 b2
    · simp [eOut, erasureTensorOut, stinespringOut, partialTraceRight, Ω, Matrix.mul_apply]
    · simp [eOut, erasureTensorOut]
    · simp [eOut, erasureTensorOut, stinespringOut, partialTraceRight, Ω, Matrix.mul_apply]
    · simpa [eOut, erasureTensorOut, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul] using hblk 1 s1 s2 b1 b2
    · simp [eOut, erasureTensorOut]
    · simp [eOut, erasureTensorOut]
    · simp [eOut, erasureTensorOut]
    · simp [eOut, erasureTensorOut, hρbar_eq]
  have hOut_psd_r : ∀ r : Fin 2, (stinespringOut V (ρ r)).PosSemidef := fun r => by
    have h := posSemidef_transpose (posSemidef_conjTranspose_mul (Br r))
    simpa [hBr_out r, Matrix.transpose_transpose] using h
  have hEnv_psd_r : ∀ r : Fin 2, (stinespringEnv V (ρ r)).PosSemidef := fun r => by
    have h := posSemidef_transpose (posSemidef_conjTranspose_mul (Ar r))
    simpa [hAr_env r, Matrix.transpose_transpose] using h
  have hMbar_psd : (stinespringOut V ρbar).PosSemidef := by
    have hlin : stinespringOut V ρbar = ((1 / 2 : ℝ) : ℂ) • stinespringOut V (ρ 0) + ((1 / 2 : ℝ) : ℂ) • stinespringOut V (ρ 1) := by
      ext b1 b2; simp [stinespringOut, partialTraceRight, ρbar, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.mul_sum]
    have hc : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.le_def.mpr ⟨by norm_num, by simp⟩
    rw [hlin]
    exact ((hOut_psd_r 0).smul hc).add ((hOut_psd_r 1).smul hc)
  have hOut_H : (erasureTensorOut V Ω).IsHermitian := by
    have hblkH : ((erasureTensorOut V Ω).submatrix eOut eOut).IsHermitian := by
      rw [hOut_sub]
      have hA0 := (posSemidef_mul_conjTranspose (Ar 0)).1
      have hA1 := (posSemidef_mul_conjTranspose (Ar 1)).1
      simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA0.eq, hA1.eq, hMbar_psd.1.eq]
    ext p q
    have h := congrFun (congrFun hblkH.eq (eOut.symm p)) (eOut.symm q)
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h
  have hMbar_tr : (stinespringOut V ρbar).trace = 1 := by
    have hlin : stinespringOut V ρbar = ((1 / 2 : ℝ) : ℂ) • stinespringOut V (ρ 0) + ((1 / 2 : ℝ) : ℂ) • stinespringOut V (ρ 1) := by
      ext b1 b2; simp [stinespringOut, partialTraceRight, ρbar, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.mul_sum]
    have htrB : ∀ r : Fin 2, (stinespringOut V (ρ r)).trace = 1 := fun r => by
      rw [← Matrix.trace_transpose, ← hBr_out r, Matrix.trace_mul_comm, hBr_tr r]
    rw [hlin, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrB 0, htrB 1]; norm_num
  have hS_out : vnEntropyNat (erasureTensorOut V Ω) =
      Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 + (1 / 2 : ℝ) * (vnEntropyNat (stinespringEnv V (ρ 0)) + vnEntropyNat (stinespringEnv V (ρ 1)))) +
      (1 / 2 : ℝ) * vnEntropyNat (stinespringOut V ρbar) := by
    rw [← vnEntropyNat_reindex eOut hOut_H, hOut_sub]
    have hA0 := posSemidef_mul_conjTranspose (Ar 0)
    have hA1 := posSemidef_mul_conjTranspose (Ar 1)
    have h14H : ∀ r : Fin 2, (((1 / 4 : ℝ) : ℂ) • (Ar r * (Ar r)ᴴ)).IsHermitian := fun r => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (posSemidef_mul_conjTranspose (Ar r)).1.eq]
    have h12H : (((1 / 2 : ℝ) : ℂ) • stinespringOut V ρbar).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hMbar_psd.1.eq]
    rw [vnEntropyNat_fromBlocks_diag (by simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
          Matrix.conjTranspose_zero, (h14H 0).eq, (h14H 1).eq]) h12H,
        vnEntropyNat_fromBlocks_diag (h14H 0) (h14H 1),
        vnEntropyNat_smul (by norm_num : (0 : ℝ) < 1 / 4) hA0 (hAr_tr 0),
        vnEntropyNat_smul (by norm_num : (0 : ℝ) < 1 / 4) hA1 (hAr_tr 1),
        vnEntropyNat_smul (by norm_num : (0 : ℝ) < 1 / 2) hMbar_psd hMbar_tr,
        vnEntropyNat_mul_conjTranspose_eq (Ar 0), vnEntropyNat_mul_conjTranspose_eq (Ar 1),
        hAr_env 0, hAr_env 1, vnEntropyNat_transpose (hEnv_psd_r 0).1, vnEntropyNat_transpose (hEnv_psd_r 1).1]
    have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hlog14, hlog12]; ring
  -- 4. Symmetrically compute `vnEntropyNat (erasureTensorEnv V Ω)`:
  let eEnv : ((Fin 4 × E) ⊕ (Fin 4 × E)) ⊕ E ≃ Option (Fin 2 × Fin 4) × E :=
    { toFun := fun x => match x with
        | Sum.inl (Sum.inl (s, e)) => (some (0, s), e)
        | Sum.inl (Sum.inr (s, e)) => (some (1, s), e)
        | Sum.inr e => (none, e)
      invFun := fun ⟨o, e⟩ => match o with
        | some (r, s) => if r = 0 then Sum.inl (Sum.inl (s, e)) else Sum.inl (Sum.inr (s, e))
        | none => Sum.inr e
      left_inv := fun x => by rcases x with (⟨s, e⟩ | ⟨s, e⟩) | e <;> rfl
      right_inv := fun ⟨o, e⟩ => by
        rcases o with _ | ⟨r, s⟩
        · rfl
        · fin_cases r <;> rfl }
  have hEnv_sub : (erasureTensorEnv V Ω).submatrix eEnv eEnv =
      Matrix.fromBlocks
        (Matrix.fromBlocks (((1 / 4 : ℝ) : ℂ) • (Br 0 * (Br 0)ᴴ)) 0 0 (((1 / 4 : ℝ) : ℂ) • (Br 1 * (Br 1)ᴴ)))
        0 0 (((1 / 2 : ℝ) : ℂ) • stinespringEnv V ρbar) := by
    have hblk : ∀ r : Fin 2, ∀ s1 s2 e1 e2,
        ((1 / 2 : ℝ) : ℂ) * stinespringEnv V (Matrix.of fun a1 a2 => Ω ((r, s1), a1) ((r, s2), a2)) e1 e2 =
          ((1 / 4 : ℝ) : ℂ) * (Br r * (Br r)ᴴ) (s1, e1) (s2, e2) := fun r s1 s2 e1 e2 => by
      simp only [stinespringEnv, Ω, Br, Matrix.of_apply, ↓reduceIte,
        Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      have h14 : ((1 / 4 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h14]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun a2 _ => ?_
      refine Finset.sum_congr rfl fun a1 _ => by ring
    ext x y
    rcases x with (⟨s1, e1⟩ | ⟨s1, e1⟩) | e1 <;> rcases y with (⟨s2, e2⟩ | ⟨s2, e2⟩) | e2
    · simpa [eEnv, erasureTensorEnv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul] using hblk 0 s1 s2 e1 e2
    · simp [eEnv, erasureTensorEnv, stinespringEnv, Ω, Matrix.mul_apply]
    · simp [eEnv, erasureTensorEnv]
    · simp [eEnv, erasureTensorEnv, stinespringEnv, Ω, Matrix.mul_apply]
    · simpa [eEnv, erasureTensorEnv, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul] using hblk 1 s1 s2 e1 e2
    · simp [eEnv, erasureTensorEnv]
    · simp [eEnv, erasureTensorEnv]
    · simp [eEnv, erasureTensorEnv]
    · simp [eEnv, erasureTensorEnv, hρbar_eq]
  have hEbar_psd : (stinespringEnv V ρbar).PosSemidef := by
    have hlin : stinespringEnv V ρbar = ((1 / 2 : ℝ) : ℂ) • stinespringEnv V (ρ 0) + ((1 / 2 : ℝ) : ℂ) • stinespringEnv V (ρ 1) := by
      ext e1 e2; simp [stinespringEnv, ρbar, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.mul_sum]
    have hc : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.le_def.mpr ⟨by norm_num, by simp⟩
    rw [hlin]
    exact ((hEnv_psd_r 0).smul hc).add ((hEnv_psd_r 1).smul hc)
  have hEbar_tr : (stinespringEnv V ρbar).trace = 1 := by
    have hlin : stinespringEnv V ρbar = ((1 / 2 : ℝ) : ℂ) • stinespringEnv V (ρ 0) + ((1 / 2 : ℝ) : ℂ) • stinespringEnv V (ρ 1) := by
      ext e1 e2; simp [stinespringEnv, ρbar, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.mul_sum]
    have htrA : ∀ r : Fin 2, (stinespringEnv V (ρ r)).trace = 1 := fun r => by
      rw [← Matrix.trace_transpose, ← hAr_env r, Matrix.trace_mul_comm, hAr_tr r]
    rw [hlin, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrA 0, htrA 1]; norm_num
  have hEnv_H : (erasureTensorEnv V Ω).IsHermitian := by
    have hblkH : ((erasureTensorEnv V Ω).submatrix eEnv eEnv).IsHermitian := by
      rw [hEnv_sub]
      have hB0 := (posSemidef_mul_conjTranspose (Br 0)).1
      have hB1 := (posSemidef_mul_conjTranspose (Br 1)).1
      simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hB0.eq, hB1.eq, hEbar_psd.1.eq]
    ext p q
    have h := congrFun (congrFun hblkH.eq (eEnv.symm p)) (eEnv.symm q)
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using h
  have hS_env : vnEntropyNat (erasureTensorEnv V Ω) =
      Real.log 2 + (1 / 2 : ℝ) * (Real.log 2 + (1 / 2 : ℝ) * (vnEntropyNat (stinespringOut V (ρ 0)) + vnEntropyNat (stinespringOut V (ρ 1)))) +
      (1 / 2 : ℝ) * vnEntropyNat (stinespringEnv V ρbar) := by
    rw [← vnEntropyNat_reindex eEnv hEnv_H, hEnv_sub]
    have hB0 := posSemidef_mul_conjTranspose (Br 0)
    have hB1 := posSemidef_mul_conjTranspose (Br 1)
    have h14H : ∀ r : Fin 2, (((1 / 4 : ℝ) : ℂ) • (Br r * (Br r)ᴴ)).IsHermitian := fun r => by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (posSemidef_mul_conjTranspose (Br r)).1.eq]
    have h12H : (((1 / 2 : ℝ) : ℂ) • stinespringEnv V ρbar).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hEbar_psd.1.eq]
    rw [vnEntropyNat_fromBlocks_diag (by simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
          Matrix.conjTranspose_zero, (h14H 0).eq, (h14H 1).eq]) h12H,
        vnEntropyNat_fromBlocks_diag (h14H 0) (h14H 1),
        vnEntropyNat_smul (by norm_num : (0 : ℝ) < 1 / 4) hB0 (hBr_tr 0),
        vnEntropyNat_smul (by norm_num : (0 : ℝ) < 1 / 4) hB1 (hBr_tr 1),
        vnEntropyNat_smul (by norm_num : (0 : ℝ) < 1 / 2) hEbar_psd hEbar_tr,
        vnEntropyNat_mul_conjTranspose_eq (Br 0), vnEntropyNat_mul_conjTranspose_eq (Br 1),
        hBr_out 0, hBr_out 1, vnEntropyNat_transpose (hOut_psd_r 0).1, vnEntropyNat_transpose (hOut_psd_r 1).1]
    have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hlog14, hlog12]; ring
  -- 5. Combine with `holevoNat_eq_vnEntropyNat` and `smith_yard_erasure_half_ic`!
  refine ⟨hΩ_dm, ?_⟩
  have hholB := holevoNat_eq_vnEntropyNat (p := fun _ : Fin 2 => (1 / 2 : ℝ))
    (ρ := fun r => stinespringOut V (ρ r)) (fun _ => by norm_num) hOut_psd_r
  have hholE := holevoNat_eq_vnEntropyNat (p := fun _ : Fin 2 => (1 / 2 : ℝ))
    (ρ := fun r => stinespringEnv V (ρ r)) (fun _ => by norm_num) hEnv_psd_r
  have hbarB : (∑ r : Fin 2, ((1 / 2 : ℝ) : ℂ) • stinespringOut V (ρ r)) = stinespringOut V ρbar := by
    ext b1 b2; simp [Fin.sum_univ_two, stinespringOut, partialTraceRight, ρbar,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hbarE : (∑ r : Fin 2, ((1 / 2 : ℝ) : ℂ) • stinespringEnv V (ρ r)) = stinespringEnv V ρbar := by
    ext e1 e2; simp [Fin.sum_univ_two, stinespringEnv, ρbar,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hbarB, Fin.sum_univ_two] at hholB
  rw [hbarE, Fin.sum_univ_two] at hholE
  unfold coherentInfoNat
  rw [hS_out, hS_env, hholB, hholE]
  ring

/-! ### Section 3: Theorem 3 — Strict Positivity of `P^{(1)}(A_sym ⊗ D_p)` and `Q^{(1)}(E_{1/2, 8} ⊗ A_sym ⊗ D_p)` -/

private lemma depolCompRApply_kronecker {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    depolCompRApply p (A ⊗ₖ B) = A ⊗ₖ depolCompApply p B := by
  have hw : ∀ e : Fin 4, 0 ≤ depolWeight p e := fun e => by
    fin_cases e <;> simp [depolWeight, depolA, depolB] <;> linarith
  have hK : ∀ e : Fin 4, depolKraus p e = (Real.sqrt (depolWeight p e) : ℂ) • pauliMat e := fun e => by
    fin_cases e <;> rfl
  ext ⟨r1, e1⟩ ⟨r2, e2⟩
  have hH := pauliMat_isHermitian e2
  have hstar : ∀ b a, star (pauliMat e2 b a) = pauliMat e2 a b := fun b a => by
    have := congrFun (congrFun hH.eq a) b
    simpa [Matrix.conjTranspose_apply] using this
  simp only [depolCompRApply, depolCompApply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    hK, Real.sqrt_mul (hw e1), Complex.ofReal_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hstar a b]; ring

private lemma isHermitian_trace_eq_re {I : Type*} [Fintype I] {M : Matrix I I ℂ} (hM : M.IsHermitian) :
    M.trace = (M.trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im, Matrix.trace, Matrix.diag, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrFun (congrFun hM.eq i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith

private lemma norm_sq_kron_term {K A : Type*} [Fintype K] [Fintype A]
    (c : ℝ) (hc : 0 ≤ c) (u : K → ℂ) (hu : star u ⬝ᵥ u = 1)
    (ket : A → ℂ) (hket : star ket ⬝ᵥ ket = 1) :
    ∑ k : K, ∑ a : A,
      star (((Real.sqrt c : ℝ) : ℂ) * u k * ket a) * (((Real.sqrt c : ℝ) : ℂ) * u k * ket a) = (c : ℂ) := by
  have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  have hcs : star ((Real.sqrt c : ℝ) : ℂ) = ((Real.sqrt c : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  calc ∑ k : K, ∑ a : A,
        star (((Real.sqrt c : ℝ) : ℂ) * u k * ket a) * (((Real.sqrt c : ℝ) : ℂ) * u k * ket a)
      = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) * (star u ⬝ᵥ u) * (star ket ⬝ᵥ ket) := by
        simp only [dotProduct, Pi.star_apply, star_mul', hcs, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    _ = (c : ℂ) := by rw [hsq, hu, hket, mul_one, mul_one]

private lemma lift_cq_blocks {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ketP ketM : Fin 2 → ℂ} (hketP : star ketP ⬝ᵥ ketP = 1) (hketM : star ketM ⬝ᵥ ketM = 1)
    {blkP blkM : Matrix (Fin 2) (Fin 2) ℂ}
    (hblkP_psd : blkP.PosSemidef) (hblkM_psd : blkM.PosSemidef)
    (hwP : 0 < blkP.trace.re) (hwM : 0 < blkM.trace.re)
    (hwsum : blkP.trace.re + blkM.trace.re = 1) :
    ∃ φ : Fin 4 × (Fin 3 × Fin 2) → ℂ,
      star φ ⬝ᵥ φ = 1 ∧
      let ρt : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
        Matrix.of fun a1 a2 => ∑ s : Fin 4, φ (s, a1) * star (φ (s, a2))
      asymDepolApply p ρt = depolRApply p (blkP ⊗ₖ Matrix.vecMulVec ketP (star ketP) +
        blkM ⊗ₖ Matrix.vecMulVec ketM (star ketM)) ∧
      asymDepolCompApply p ρt = depolCompRApply p (blkP ⊗ₖ Matrix.vecMulVec ketP (star ketP) +
        blkM ⊗ₖ Matrix.vecMulVec ketM (star ketM)) := by
  set wP := blkP.trace.re
  set wM := blkM.trace.re
  have htrP : blkP.trace = (wP : ℂ) := isHermitian_trace_eq_re hblkP_psd.1
  have htrM : blkM.trace = (wM : ℂ) := isHermitian_trace_eq_re hblkM_psd.1
  set τP := ((wP⁻¹ : ℝ) : ℂ) • blkP
  set τM := ((wM⁻¹ : ℝ) : ℂ) • blkM
  have hτP_psd : τP.PosSemidef := hblkP_psd.smul (Complex.le_def.mpr ⟨inv_nonneg.mpr hwP.le, by simp⟩)
  have hτM_psd : τM.PosSemidef := hblkM_psd.smul (Complex.le_def.mpr ⟨inv_nonneg.mpr hwM.le, by simp⟩)
  have hτP_tr : τP.trace = 1 := by
    simp only [τP, Matrix.trace_smul, smul_eq_mul, htrP]; exact_mod_cast inv_mul_cancel₀ hwP.ne'
  have hτM_tr : τM.trace = 1 := by
    simp only [τM, Matrix.trace_smul, smul_eq_mul, htrM]; exact_mod_cast inv_mul_cancel₀ hwM.ne'
  obtain ⟨p0, p1, u0, u1, hp0', hp1', hpsum, hu0, hu1, _, _, hAP⟩ := AsymApply_surjective_rank_le_two hτP_psd hτP_tr
  obtain ⟨m0, m1, v0, v1, hm0', hm1', hmsum, hv0, hv1, _, _, hAM⟩ := AsymApply_surjective_rank_le_two hτM_psd hτM_tr
  let φ : Fin 4 × (Fin 3 × Fin 2) → ℂ := fun ⟨s, ⟨k, a⟩⟩ =>
    match s with
    | 0 => ((Real.sqrt (wP * p0) : ℝ) : ℂ) * u0 k * ketP a
    | 1 => ((Real.sqrt (wP * p1) : ℝ) : ℂ) * u1 k * ketP a
    | 2 => ((Real.sqrt (wM * m0) : ℝ) : ℂ) * v0 k * ketM a
    | 3 => ((Real.sqrt (wM * m1) : ℝ) : ℂ) * v1 k * ketM a
  have hφ_norm : star φ ⬝ᵥ φ = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, Pi.star_apply, φ]
    rw [norm_sq_kron_term (wP * p0) (mul_nonneg hwP.le hp0') u0 hu0 ketP hketP,
        norm_sq_kron_term (wP * p1) (mul_nonneg hwP.le hp1') u1 hu1 ketP hketP,
        norm_sq_kron_term (wM * m0) (mul_nonneg hwM.le hm0') v0 hv0 ketM hketM,
        norm_sq_kron_term (wM * m1) (mul_nonneg hwM.le hm1') v1 hv1 ketM hketM]
    have : wP * p0 + wP * p1 + wM * m0 + wM * m1 = 1 := by
      calc wP * p0 + wP * p1 + wM * m0 + wM * m1 = wP * (p0 + p1) + wM * (m0 + m1) := by ring
        _ = 1 := by rw [hpsum, hmsum, mul_one, mul_one, hwsum]
    exact_mod_cast this
  set ωP := (p0 : ℂ) • Matrix.vecMulVec u0 (star u0) + (p1 : ℂ) • Matrix.vecMulVec u1 (star u1)
  set ωM := (m0 : ℂ) • Matrix.vecMulVec v0 (star v0) + (m1 : ℂ) • Matrix.vecMulVec v1 (star v1)
  have hρt_eq : (Matrix.of fun a1 a2 : Fin 3 × Fin 2 => ∑ s : Fin 4, φ (s, a1) * star (φ (s, a2))) =
      ((wP : ℂ) • ωP) ⊗ₖ Matrix.vecMulVec ketP (star ketP) +
      ((wM : ℂ) • ωM) ⊗ₖ Matrix.vecMulVec ketM (star ketM) := by
    have hs0 : (Real.sqrt (wP * p0) : ℂ) * (Real.sqrt (wP * p0) : ℂ) = ((wP * p0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hwP.le hp0')]
    have hs1 : (Real.sqrt (wP * p1) : ℂ) * (Real.sqrt (wP * p1) : ℂ) = ((wP * p1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hwP.le hp1')]
    have hs2 : (Real.sqrt (wM * m0) : ℂ) * (Real.sqrt (wM * m0) : ℂ) = ((wM * m0 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hwM.le hm0')]
    have hs3 : (Real.sqrt (wM * m1) : ℂ) * (Real.sqrt (wM * m1) : ℂ) = ((wM * m1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg hwM.le hm1')]
    have hcs : ∀ x : ℝ, star ((Real.sqrt x : ℝ) : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := fun _ => by
      rw [Complex.star_def, Complex.conj_ofReal]
    ext ⟨k1, a1⟩ ⟨k2, a2⟩
    simp only [Matrix.of_apply, Fin.sum_univ_four, φ, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul, ωP, ωM, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', hcs]
    push_cast at hs0 hs1 hs2 hs3 ⊢
    linear_combination (u0 k1 * star (u0 k2) * (ketP a1 * star (ketP a2))) * hs0 +
      (u1 k1 * star (u1 k2) * (ketP a1 * star (ketP a2))) * hs1 +
      (v0 k1 * star (v0 k2) * (ketM a1 * star (ketM a2))) * hs2 +
      (v1 k1 * star (v1 k2) * (ketM a1 * star (ketM a2))) * hs3
  have hAsym_wP : AsymApply ((wP : ℂ) • ωP) = blkP := by
    rw [AsymApply_smul, hAP]; simp only [τP, smul_smul]; rw [← Complex.ofReal_mul, mul_inv_cancel₀ hwP.ne', Complex.ofReal_one, one_smul]
  have hAsym_wM : AsymApply ((wM : ℂ) • ωM) = blkM := by
    rw [AsymApply_smul, hAM]; simp only [τM, smul_smul]; rw [← Complex.ofReal_mul, mul_inv_cancel₀ hwM.ne', Complex.ofReal_one, one_smul]
  refine ⟨φ, hφ_norm, ?_, ?_⟩
  · rw [hρt_eq, asymDepolApply_add, asymDepolApply_kronecker hp0 hp1,
      asymDepolApply_kronecker hp0 hp1, hAsym_wP, hAsym_wM, depolRApply_add,
      depolRApply_kronecker, depolRApply_kronecker]
  · rw [hρt_eq, asymDepolCompApply_add, asymDepolCompApply_kronecker hp0 hp1,
      asymDepolCompApply_kronecker hp0 hp1, hAsym_wP, hAsym_wM, depolCompRApply_add,
      depolCompRApply_kronecker hp0 hp1, depolCompRApply_kronecker hp0 hp1]

set_option maxHeartbeats 600000 in
/-- **Theorem 3 (Full Channel Positivity on `[0, q]` whenever `Q_2(q) < 0` and `g(q) < 0`)**:
For every `0 ≤ p ≤ q < 3/4` with `q > 0`, `Q_2(q) < 0`, and `discriminantG q < 0`:
1. There exists a rank-`≤ 4` binary equiprobable ensemble `(ρ̃_0, ρ̃_1)` on `Fin 3 × Fin 2` with
   strictly positive Holevo separation `χ_B - χ_E > 0` for `A_sym ⊗ D_p`, hence
   `0 < singleLetterPrivateInfo (asymDepolApply p) (asymDepolCompApply p)`.
2. There exists a density matrix `Ω` on `(Fin 2 × Fin 4) × (Fin 3 × Fin 2)` with
   `0 < coherentInfoNat (erasureTensorOut (V_asymDepol p)) (erasureTensorEnv (V_asymDepol p)) Ω`,
   hence `0 < singleLetterCoherentInfo (erasureTensorOut (V_asymDepol p)) (erasureTensorEnv (V_asymDepol p))`. -/
theorem thm_asym_pos_full {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq0 : 0 < q) (hq34 : q < 3 / 4)
    (hQ2 : Q2 q < 0) (hg : discriminantG q < 0) :
    (∃ ρt : Fin 2 → Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ,
      (∀ r, IsDensityMatrix (ρt r)) ∧
      0 < holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun r => asymDepolApply p (ρt r)) -
          holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun r => asymDepolCompApply p (ρt r))) ∧
    (∃ Ω : Matrix ((Fin 2 × Fin 4) × (Fin 3 × Fin 2)) ((Fin 2 × Fin 4) × (Fin 3 × Fin 2)) ℂ,
      IsDensityMatrix Ω ∧
      0 < coherentInfoNat (erasureTensorOut (V_asymDepol p)) (erasureTensorEnv (V_asymDepol p)) Ω) := by
  -- Step 1: Obtain `(β, ε)` with `deltaJ q ε ε β > 0`, and small `t > 0` such that
  -- `ρ_0 = σ + t X` and `ρ_1 = σ - t X` are strictly positive density matrices with
  -- `0 < (1/2) ∑_r (D(B_q(ρ_r) ‖ B_q(σ)) - D(E_q(ρ_r) ‖ E_q(σ)))`.
  obtain ⟨β, ε, hε0, hε1, hΔpos⟩ := thm_fourth_order_pos hq0 hq34 hQ2 hg
  set σ := sigmaEps ε ε
  set X := X_Eps ε ε β
  have hσ_pos : IsStrictlyPos σ := isStrictlyPos_sigmaEps hε0 hε1
  have hX_H : X.IsHermitian := X_Eps_isHermitian ε ε β
  have hX_tr : X.trace = 0 := X_Eps_trace ε ε β
  have hσ_tr : σ.trace = 1 := sigmaEps_trace ε ε
  have hBσ : IsStrictlyPos (depolRApply q σ) := depolRApply_isStrictlyPos hq0.le hq34 hσ_pos
  have hEσ : IsStrictlyPos (depolCompRApply q σ) := depolCompRApply_isStrictlyPos_sigmaEps hq0 hq34 hε0 hε1
  have hBσ_tr : (depolRApply q σ).trace = 1 := (depolRApply_trace hq0.le (by linarith) σ).trans hσ_tr
  have hEσ_tr : (depolCompRApply q σ).trace = 1 := (depolCompRApply_trace hq0.le (by linarith) σ).trans hσ_tr
  have hBX_H : (depolRApply q X).IsHermitian := depolRApply_isHermitian q hX_H
  have hEX_H : (depolCompRApply q X).IsHermitian := depolCompRApply_isHermitian q hX_H
  have hBX_tr : (depolRApply q X).trace = 0 := (depolRApply_trace hq0.le (by linarith) X).trans hX_tr
  have hEX_tr : (depolCompRApply q X).trace = 0 := (depolCompRApply_trace hq0.le (by linarith) X).trans hX_tr
  have hB_pos_lim := tendsto_qRelEnt_div_sq hBσ hBσ_tr hBX_H hBX_tr
  have hE_pos_lim := tendsto_qRelEnt_div_sq hEσ hEσ_tr hEX_H hEX_tr
  have hB_neg_lim : Tendsto (fun t : ℝ => qRelEnt (depolRApply q σ - (t : ℂ) • depolRApply q X) (depolRApply q σ) / t ^ 2)
      (𝓝[>] 0) (𝓝 (1 / (2 * Real.log 2) * bkmMetric (depolRApply q X) (depolRApply q σ))) := by
    have h := tendsto_qRelEnt_div_sq hBσ hBσ_tr (by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hBX_H.eq])
      (by simp [Matrix.trace_neg, hBX_tr])
    have hneg : bkmMetric (-depolRApply q X) (depolRApply q σ) = bkmMetric (depolRApply q X) (depolRApply q σ) := by
      simpa using bkmMetric_smul_left (-1 : ℝ) (depolRApply q X) (depolRApply q σ)
    rw [hneg] at h
    refine h.congr fun t => ?_
    have hsub : depolRApply q σ + (t : ℂ) • (-depolRApply q X) = depolRApply q σ - (t : ℂ) • depolRApply q X := by
      rw [smul_neg, sub_eq_add_neg]
    rw [hsub]
  have hE_neg_lim : Tendsto (fun t : ℝ => qRelEnt (depolCompRApply q σ - (t : ℂ) • depolCompRApply q X) (depolCompRApply q σ) / t ^ 2)
      (𝓝[>] 0) (𝓝 (1 / (2 * Real.log 2) * bkmMetric (depolCompRApply q X) (depolCompRApply q σ))) := by
    have h := tendsto_qRelEnt_div_sq hEσ hEσ_tr (by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hEX_H.eq])
      (by simp [Matrix.trace_neg, hEX_tr])
    have hneg : bkmMetric (-depolCompRApply q X) (depolCompRApply q σ) = bkmMetric (depolCompRApply q X) (depolCompRApply q σ) := by
      simpa using bkmMetric_smul_left (-1 : ℝ) (depolCompRApply q X) (depolCompRApply q σ)
    rw [hneg] at h
    refine h.congr fun t => ?_
    have hsub : depolCompRApply q σ + (t : ℂ) • (-depolCompRApply q X) = depolCompRApply q σ - (t : ℂ) • depolCompRApply q X := by
      rw [smul_neg, sub_eq_add_neg]
    rw [hsub]
  have hsum_lim : Tendsto (fun t : ℝ =>
      ((qRelEnt (depolRApply q σ + (t : ℂ) • depolRApply q X) (depolRApply q σ) -
        qRelEnt (depolCompRApply q σ + (t : ℂ) • depolCompRApply q X) (depolCompRApply q σ)) +
       (qRelEnt (depolRApply q σ - (t : ℂ) • depolRApply q X) (depolRApply q σ) -
        qRelEnt (depolCompRApply q σ - (t : ℂ) • depolCompRApply q X) (depolCompRApply q σ))) / t ^ 2)
      (𝓝[>] 0) (𝓝 (deltaJ q ε ε β / Real.log 2)) := by
    have h := (hB_pos_lim.sub hE_pos_lim).add (hB_neg_lim.sub hE_neg_lim)
    have hrhs : 1 / (2 * Real.log 2) * bkmMetric (depolRApply q X) (depolRApply q σ) -
        1 / (2 * Real.log 2) * bkmMetric (depolCompRApply q X) (depolCompRApply q σ) +
        (1 / (2 * Real.log 2) * bkmMetric (depolRApply q X) (depolRApply q σ) -
         1 / (2 * Real.log 2) * bkmMetric (depolCompRApply q X) (depolCompRApply q σ)) =
        deltaJ q ε ε β / Real.log 2 := by
      unfold deltaJ; ring
    rw [hrhs] at h
    have halg : ∀ a b c d x : ℝ, (a / x - b / x) + (c / x - d / x) = ((a - b) + (c - d)) / x := fun _ _ _ _ _ => by ring
    exact h.congr fun t => halg _ _ _ _ _
  have hev_pos := hsum_lim.eventually (Ioi_mem_nhds (div_pos hΔpos (Real.log_pos (by norm_num))))
  have hev_p : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), IsStrictlyPos (σ + (t : ℂ) • X) :=
    (eventually_isStrictlyPos_add_smul hσ_pos hX_H).filter_mono nhdsWithin_le_nhds
  have hev_m : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), IsStrictlyPos (σ - (t : ℂ) • X) := by
    have h : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), IsStrictlyPos (σ + (t : ℂ) • (-X)) :=
      (eventually_isStrictlyPos_add_smul hσ_pos (by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hX_H.eq] : (-X).IsHermitian)).filter_mono nhdsWithin_le_nhds
    exact h.mono fun t ht => by simpa [sub_eq_add_neg] using ht
  rcases (hev_pos.and (hev_p.and (hev_m.and self_mem_nhdsWithin))).exists with ⟨t, hdiv, hρ0_pos, hρ1_pos, ht0⟩
  set ρKA : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    fun r => if r = 0 then σ + (t : ℂ) • X else σ - (t : ℂ) • X
  have hρKA_pos : ∀ r : Fin 2, IsStrictlyPos (ρKA r) := fun r => by fin_cases r <;> simpa [ρKA]
  -- By `depolR_relEnt_mono`, the binary Holevo difference is strictly positive at `p`!
  have hBp_pos : IsStrictlyPos (depolRApply p σ) := depolRApply_isStrictlyPos hp0 (by linarith) hσ_pos
  have hdiff_p : 0 < (1 / 2 : ℝ) * ∑ r : Fin 2,
      (relEntNat (depolRApply p (ρKA r)) (depolRApply p σ) -
       relEntNat (depolCompRApply p (ρKA r)) (depolCompRApply p σ)) := by
    have hq_pos : 0 < (qRelEnt (depolRApply q (ρKA 0)) (depolRApply q σ) -
        qRelEnt (depolCompRApply q (ρKA 0)) (depolCompRApply q σ)) +
       (qRelEnt (depolRApply q (ρKA 1)) (depolRApply q σ) -
        qRelEnt (depolCompRApply q (ρKA 1)) (depolCompRApply q σ)) := by
      have h0B : depolRApply q (ρKA 0) = depolRApply q σ + (t : ℂ) • depolRApply q X := by
        show depolRApply q (σ + (t : ℂ) • X) = _
        rw [depolRApply_add, depolRApply_smul]
      have h0E : depolCompRApply q (ρKA 0) = depolCompRApply q σ + (t : ℂ) • depolCompRApply q X := by
        show depolCompRApply q (σ + (t : ℂ) • X) = _
        rw [depolCompRApply_add, depolCompRApply_smul]
      have h1B : depolRApply q (ρKA 1) = depolRApply q σ - (t : ℂ) • depolRApply q X := by
        show depolRApply q (σ - (t : ℂ) • X) = _
        rw [sub_eq_add_neg, show -((t : ℂ) • X) = (-t : ℂ) • X by rw [neg_smul],
          depolRApply_add, depolRApply_smul, neg_smul, ← sub_eq_add_neg]
      have h1E : depolCompRApply q (ρKA 1) = depolCompRApply q σ - (t : ℂ) • depolCompRApply q X := by
        show depolCompRApply q (σ - (t : ℂ) • X) = _
        rw [sub_eq_add_neg, show -((t : ℂ) • X) = (-t : ℂ) • X by rw [neg_smul],
          depolCompRApply_add, depolCompRApply_smul, neg_smul, ← sub_eq_add_neg]
      rw [h0B, h0E, h1B, h1E]
      exact (div_pos_iff_of_pos_right (pow_pos ht0 2)).mp hdiv
    have hm0 := depolR_relEnt_mono hp0 hpq hq34 (hρKA_pos 0).posSemidef hσ_pos.posSemidef
      (isStrictlyPos_suppIncluded hBp_pos _) (isStrictlyPos_suppIncluded hEσ _)
    have hm1 := depolR_relEnt_mono hp0 hpq hq34 (hρKA_pos 1).posSemidef hσ_pos.posSemidef
      (isStrictlyPos_suppIncluded hBp_pos _) (isStrictlyPos_suppIncluded hEσ _)
    simp only [Fin.sum_univ_two, relEntNat, ← mul_sub, ← mul_add]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  -- Step 2: Decompose `ρKA r` in `{|+⟩, |-⟩}_A` and lift each qubit block via `AsymApply_surjective_rank_le_two`!
  let ketP : Fin 2 → ℂ := fun i => ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let ketM : Fin 2 → ℂ := fun i => if i = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else -((1 / Real.sqrt 2 : ℝ) : ℂ)
  let projP : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ketP (star ketP)
  let projM : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ketM (star ketM)
  have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, this]; push_cast; rfl
  have hketP_norm : star ketP ⬝ᵥ ketP = 1 := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, ketP, Complex.star_def, Complex.conj_ofReal]
    rw [hsq2]; norm_num
  have hketM_norm : star ketM ⬝ᵥ ketM = 1 := by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, ketM, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
    rw [hsq2]; norm_num
  have hprojP : ∀ a1 a2 : Fin 2, projP a1 a2 = (1 / 2 : ℂ) := fun a1 a2 => by
    simp only [projP, Matrix.vecMulVec_apply, Pi.star_apply, ketP, Complex.star_def, Complex.conj_ofReal]
    exact hsq2
  have hprojM : ∀ a1 a2 : Fin 2, projM a1 a2 = if a1 = a2 then (1 / 2 : ℂ) else -(1 / 2 : ℂ) := fun a1 a2 => by
    have hsq2_inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      simpa [one_div] using hsq2
    fin_cases a1 <;> fin_cases a2 <;>
      simp [projM, Matrix.vecMulVec_apply, Pi.star_apply, ketM, hsq2_inv]
  -- Define the unnormalized 2×2 blocks `B_±(r)` of `ρKA r` on `|+⟩` and `|-⟩`:
  let blkP : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun r =>
    let sgn : ℝ := if r = 0 then 1 else -1
    (((1 / 2 : ℝ) : ℂ) • ((((1 / 2 : ℝ) + sgn * t * ε : ℝ) : ℂ) • pauliI +
      (((ε / 2 + sgn * t * β * ε ^ 2 : ℝ) : ℂ) • pauliZ) +
      (((ε / 2 + sgn * t : ℝ) : ℂ) • pauliX)))
  let blkM : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun r =>
    let sgn : ℝ := if r = 0 then 1 else -1
    (((1 / 2 : ℝ) : ℂ) • ((((1 / 2 : ℝ) - sgn * t * ε : ℝ) : ℂ) • pauliI +
      (((ε / 2 - sgn * t * β * ε ^ 2 : ℝ) : ℂ) • pauliZ) +
      (((-(ε / 2) + sgn * t : ℝ) : ℂ) • pauliX)))
  have hcq : ∀ r : Fin 2, ρKA r = blkP r ⊗ₖ projP + blkM r ⊗ₖ projM := fun r => by
    ext ⟨r1, a1⟩ ⟨r2, a2⟩
    fin_cases r <;> fin_cases r1 <;> fin_cases a1 <;> fin_cases r2 <;> fin_cases a2 <;>
      simp [ρKA, σ, X, sigmaEps, X_Eps, blkP, blkM, hprojP, hprojM,
        Matrix.kroneckerMap_apply, pauliI, pauliZ, pauliX] <;>
      (push_cast; ring)
  have hblk_psd : ∀ r : Fin 2, (blkP r).PosSemidef ∧ (blkM r).PosSemidef := fun r => by
    -- Extract `blkP r` by sandwiching `ρKA r` with `I_2 ⊗ ⟨+|` and `blkM r` with `I_2 ⊗ ⟨-|`!
    have hc_star : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hP : ∀ v : Fin 2 → ℂ, star v ⬝ᵥ (blkP r).mulVec v =
        star (fun p : Fin 2 × Fin 2 => v p.1 * ketP p.2) ⬝ᵥ (ρKA r).mulVec (fun p => v p.1 * ketP p.2) := fun v => by
      rw [hcq r]
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.kroneckerMap_apply,
        hprojP, hprojM, Fintype.sum_prod_type, Pi.star_apply, star_mul',
        Fin.sum_univ_two, ketP, Fin.isValue, Fin.reduceEq, ↓reduceIte, hc_star]
      linear_combination -(2 * (star (v 0) * blkP r 0 0 * v 0 + star (v 0) * blkP r 0 1 * v 1 +
        star (v 1) * blkP r 1 0 * v 0 + star (v 1) * blkP r 1 1 * v 1)) * hsq2
    have hM : ∀ v : Fin 2 → ℂ, star v ⬝ᵥ (blkM r).mulVec v =
        star (fun p : Fin 2 × Fin 2 => v p.1 * ketM p.2) ⬝ᵥ (ρKA r).mulVec (fun p => v p.1 * ketM p.2) := fun v => by
      rw [hcq r]
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.kroneckerMap_apply,
        hprojP, hprojM, Fintype.sum_prod_type, Pi.star_apply, star_mul', star_neg,
        Fin.sum_univ_two, ketM, Fin.isValue, Fin.reduceEq, ↓reduceIte, hc_star]
      linear_combination -(2 * (star (v 0) * blkM r 0 0 * v 0 + star (v 0) * blkM r 0 1 * v 1 +
        star (v 1) * blkM r 1 0 * v 0 + star (v 1) * blkM r 1 1 * v 1)) * hsq2
    have hpauli_comb_H : ∀ (a b c : ℝ), (((1 / 2 : ℝ) : ℂ) • ((a : ℂ) • pauliI + (b : ℂ) • pauliZ + (c : ℂ) • pauliX)).IsHermitian := fun a b c => by
      have hI : pauliIᴴ = pauliI := (pauliMat_isHermitian 0).eq
      have hX : pauliXᴴ = pauliX := (pauliMat_isHermitian 1).eq
      have hZ : pauliZᴴ = pauliZ := (pauliMat_isHermitian 3).eq
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
        hI, hZ, hX]
    constructor
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hpauli_comb_H _ _ _,
        fun v => by rw [hP v]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hρKA_pos r).posSemidef).2 _⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hpauli_comb_H _ _ _,
        fun v => by rw [hM v]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hρKA_pos r).posSemidef).2 _⟩
  -- Traces `wP r = (1/2 + sgn * t * ε)`, `wM r = (1/2 - sgn * t * ε)` are strictly positive!
  have hw_pos : ∀ r : Fin 2, 0 < (blkP r).trace.re ∧ 0 < (blkM r).trace.re ∧
      (blkP r).trace.re + (blkM r).trace.re = 1 := fun r => by
    have hP_pos : 0 < (blkP r).trace.re := by
      have hne : (fun p : Fin 2 × Fin 2 => (if p.1 = 0 then (1 : ℂ) else 0) * ketP p.2) ≠ 0 := by
        intro h0; have := congrFun h0 (0, 0); simp [ketP] at this
      have hq0 := isStrictlyPos_quad_pos (hρKA_pos r) hne
      have htr : (blkP r).trace.re = ((blkP r) 0 0).re + ((blkP r) 1 1).re := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      have h1 : 0 ≤ ((blkP r) 1 1).re := by
        have := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hblk_psd r).1).2 (fun i => if i = 1 then 1 else 0))).1
        simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
      have h0 : 0 < ((blkP r) 0 0).re := by
        have hq_eq : (star (fun p : Fin 2 × Fin 2 => (if p.1 = 0 then (1 : ℂ) else 0) * ketP p.2) ⬝ᵥ
            (ρKA r).mulVec (fun p => (if p.1 = 0 then (1 : ℂ) else 0) * ketP p.2)).re = ((blkP r) 0 0).re := by
          have hc_star : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          have hC : star (fun p : Fin 2 × Fin 2 => (if p.1 = 0 then (1 : ℂ) else 0) * ketP p.2) ⬝ᵥ
              (ρKA r).mulVec (fun p => (if p.1 = 0 then (1 : ℂ) else 0) * ketP p.2) = blkP r 0 0 := by
            rw [hcq r]
            simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.kroneckerMap_apply,
              hprojP, hprojM, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, star_mul',
              star_one, star_zero, ketP, Fin.isValue, Fin.reduceEq, ↓reduceIte, hc_star]
            linear_combination (2 * blkP r 0 0) * hsq2
          rw [hC]
        linarith
      linarith
    have hM_pos : 0 < (blkM r).trace.re := by
      have hne : (fun p : Fin 2 × Fin 2 => (if p.1 = 0 then (1 : ℂ) else 0) * ketM p.2) ≠ 0 := by
        intro h0; have := congrFun h0 (0, 0); simp [ketM] at this
      have hq0 := isStrictlyPos_quad_pos (hρKA_pos r) hne
      have htr : (blkM r).trace.re = ((blkM r) 0 0).re + ((blkM r) 1 1).re := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      have h1 : 0 ≤ ((blkM r) 1 1).re := by
        have := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hblk_psd r).2).2 (fun i => if i = 1 then 1 else 0))).1
        simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
      have h0 : 0 < ((blkM r) 0 0).re := by
        have hq_eq : (star (fun p : Fin 2 × Fin 2 => (if p.1 = 0 then (1 : ℂ) else 0) * ketM p.2) ⬝ᵥ
            (ρKA r).mulVec (fun p => (if p.1 = 0 then (1 : ℂ) else 0) * ketM p.2)).re = ((blkM r) 0 0).re := by
          have hc_star : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          have hC : star (fun p : Fin 2 × Fin 2 => (if p.1 = 0 then (1 : ℂ) else 0) * ketM p.2) ⬝ᵥ
              (ρKA r).mulVec (fun p => (if p.1 = 0 then (1 : ℂ) else 0) * ketM p.2) = blkM r 0 0 := by
            rw [hcq r]
            simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.kroneckerMap_apply,
              hprojP, hprojM, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, star_mul', star_neg,
              star_one, star_zero, ketM, Fin.isValue, Fin.reduceEq, ↓reduceIte, hc_star]
            linear_combination (2 * blkM r 0 0) * hsq2
          rw [hC]
        linarith
      linarith
    have hsum : (blkP r).trace.re + (blkM r).trace.re = 1 := by
      fin_cases r <;> simp [blkP, blkM, Matrix.trace, Matrix.diag, Fin.sum_univ_two, pauliI, pauliZ, pauliX] <;> ring
    exact ⟨hP_pos, hM_pos, hsum⟩
  -- Lift each normalized block via `lift_cq_blocks`!
  have hlift : ∀ r : Fin 2, ∃ φ_r : Fin 4 × (Fin 3 × Fin 2) → ℂ,
      star φ_r ⬝ᵥ φ_r = 1 ∧
      let ρt_r : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
        Matrix.of fun a1 a2 => ∑ s : Fin 4, φ_r (s, a1) * star (φ_r (s, a2))
      asymDepolApply p ρt_r = depolRApply p (ρKA r) ∧
      asymDepolCompApply p ρt_r = depolCompRApply p (ρKA r) := fun r => by
    rw [hcq r]
    exact lift_cq_blocks hp0 (by linarith) hketP_norm hketM_norm
      (hblk_psd r).1 (hblk_psd r).2 (hw_pos r).1 (hw_pos r).2.1 (hw_pos r).2.2
  -- Choose `φ : Fin 2 → Fin 4 × (Fin 3 × Fin 2) → ℂ` for `r = 0, 1`!
  choose φ hφ_norm hB_match hE_match using hlift
  let ρt : Fin 2 → Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ := fun r =>
    Matrix.of fun a1 a2 => ∑ s : Fin 4, φ r (s, a1) * star (φ r (s, a2))
  have hρt_dm : ∀ r : Fin 2, IsDensityMatrix (ρt r) := fun r => by
    let M : Matrix (Fin 3 × Fin 2) (Fin 4) ℂ := Matrix.of fun a s => φ r (s, a)
    have hM : ρt r = M * Mᴴ := by ext a1 a2; simp [ρt, M, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine ⟨by rw [hM]; exact posSemidef_mul_conjTranspose M, ?_⟩
    simp only [Matrix.trace, Matrix.diag, ρt, Matrix.of_apply]; rw [Finset.sum_comm]
    have h := hφ_norm r
    simp only [dotProduct, Pi.star_apply] at h
    rw [Fintype.sum_prod_type] at h
    rw [← h]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hB_eq : ∀ r : Fin 2, asymDepolApply p (ρt r) = depolRApply p (ρKA r) := fun r => hB_match r
  have hE_eq : ∀ r : Fin 2, asymDepolCompApply p (ρt r) = depolCompRApply p (ρKA r) := fun r => hE_match r
  have havg_ρKA : ((1 / 2 : ℝ) : ℂ) • ρKA 0 + ((1 / 2 : ℝ) : ℂ) • ρKA 1 = σ := by
    have h0 : ρKA 0 = σ + (t : ℂ) • X := rfl
    have h1 : ρKA 1 = σ - (t : ℂ) • X := by simp [ρKA]
    rw [h0, h1, smul_add, smul_sub]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hbar_B : (∑ r : Fin 2, ((1 / 2 : ℝ) : ℂ) • asymDepolApply p (ρt r)) = depolRApply p σ := by
    rw [Fin.sum_univ_two, hB_eq 0, hB_eq 1, ← depolRApply_smul, ← depolRApply_smul, ← depolRApply_add, havg_ρKA]
  have hbar_E : (∑ r : Fin 2, ((1 / 2 : ℝ) : ℂ) • asymDepolCompApply p (ρt r)) = depolCompRApply p σ := by
    rw [Fin.sum_univ_two, hE_eq 0, hE_eq 1, ← depolCompRApply_smul, ← depolCompRApply_smul, ← depolCompRApply_add, havg_ρKA]
  have hχ_pos : 0 < holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun r => asymDepolApply p (ρt r)) -
      holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun r => asymDepolCompApply p (ρt r)) := by
    unfold holevoNat
    rw [hbar_B, hbar_E, ← Finset.sum_sub_distrib]
    have hrew : ∑ r : Fin 2, ((1 / 2 : ℝ) * relEntNat (asymDepolApply p (ρt r)) (depolRApply p σ) -
        (1 / 2 : ℝ) * relEntNat (asymDepolCompApply p (ρt r)) (depolCompRApply p σ)) =
        (1 / 2 : ℝ) * ∑ r : Fin 2, (relEntNat (depolRApply p (ρKA r)) (depolRApply p σ) -
          relEntNat (depolCompRApply p (ρKA r)) (depolCompRApply p σ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [hB_eq r, hE_eq r]; ring
    rw [hrew]; exact hdiff_p
  -- Apply `smith_yard_erasure8_exact` to obtain `Ω` with `I_c(Ω) = (1/2) * (χ_B - χ_E) > 0`!
  obtain ⟨hΩ_dm, hΩ_ic⟩ := smith_yard_erasure8_exact (V_asymDepol_isometry hp0 (by linarith)) hφ_norm
  refine ⟨⟨ρt, hρt_dm, hχ_pos⟩, ⟨_, hΩ_dm, ?_⟩⟩
  rw [hΩ_ic]
  exact mul_pos (by norm_num) hχ_pos

/-- Certified specialization of Theorem 3 to the certified interval `[0, pStarLo]`:
for every `p ∈ [0, 0.2355448120816156]`, both `P^{(1)}(A_sym ⊗ D_p) > 0` and
`Q^{(1)}(E_{1/2, 8} ⊗ A_sym ⊗ D_p) > 0`. -/
theorem thm_asym_pos_pStarLo {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ pStarLo) :
    (∃ ρt : Fin 2 → Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ,
      (∀ r, IsDensityMatrix (ρt r)) ∧
      0 < holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun r => asymDepolApply p (ρt r)) -
          holevoNat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun r => asymDepolCompApply p (ρt r))) ∧
    (∃ Ω : Matrix ((Fin 2 × Fin 4) × (Fin 3 × Fin 2)) ((Fin 2 × Fin 4) × (Fin 3 × Fin 2)) ℂ,
      IsDensityMatrix Ω ∧
      0 < coherentInfoNat (erasureTensorOut (V_asymDepol p)) (erasureTensorEnv (V_asymDepol p)) Ω) := by
  have hpLn_lt : pLn < pStarLo := by
    have hhi_mem : pLnHi ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨by unfold pLnHi; norm_num, by unfold pLnHi; norm_num⟩
    have hlt_hi : pLn < pLnHi := by
      by_contra hge
      push_neg at hge
      rcases hge.eq_or_lt with heq | hgt
      · have h1 := unassistedF_pLn
        rw [← heq] at h1
        linarith [unassistedF_pLnHi_neg]
      · have := unassistedF_strictAntiOn hhi_mem pLn_mem hgt
        linarith [unassistedF_pLn, unassistedF_pLnHi_neg]
    have h2 : pLnHi < pStarLo := by unfold pLnHi pStarLo; norm_num
    exact lt_trans hlt_hi h2
  exact thm_asym_pos_full hp0 hp (by unfold pStarLo; norm_num) (by unfold pStarLo; norm_num)
    (Q2_neg_of_gt_pLn hpLn_lt (by unfold pStarLo; norm_num))
    discriminantG_pStarLo_neg

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
