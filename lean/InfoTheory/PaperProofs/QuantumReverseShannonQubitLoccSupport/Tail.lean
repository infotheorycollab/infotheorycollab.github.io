import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Defs
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Norms of coefficient matrices, isometric freedom, and monotonicity of the largest Schmidt weight
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

variable {A B C D n : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype n]

/-- Squared Euclidean norm of a vector. -/
noncomputable def hv {A : Type} [Fintype A] (x : A → ℂ) : ℝ := ∑ a, ‖x a‖ ^ 2

theorem hv_nonneg (x : A → ℂ) : 0 ≤ hv x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hs_nonneg (M : Matrix A B ℂ) : 0 ≤ hs M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hv_eq_zero {x : A → ℂ} (h : hv x = 0) : x = 0 := by
  funext a
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h a (Finset.mem_univ _)
  simpa using this

theorem hv_smul (c : ℂ) (x : A → ℂ) : hv (c • x) = ‖c‖ ^ 2 * hv x := by
  simp [hv, mul_pow, Finset.mul_sum]

theorem hs_smul (c : ℂ) (M : Matrix A B ℂ) : hs (c • M) = ‖c‖ ^ 2 * hs M := by
  simp [hs, mul_pow, Finset.mul_sum]

theorem hs_eq_hv (M : Matrix A B ℂ) : hs M = hv (fun p : A × B => M p.1 p.2) := by
  simp [hs, hv, Fintype.sum_prod_type]

theorem hs_eq_sum_col (M : Matrix A B ℂ) : hs M = ∑ b, hv (fun a => M a b) := by
  unfold hs hv; rw [Finset.sum_comm]

theorem hs_eq_sum_row (M : Matrix A B ℂ) : hs M = ∑ a, hv (M a) := rfl

theorem hs_transpose (M : Matrix A B ℂ) : hs Mᵀ = hs M := by
  unfold hs; rw [Finset.sum_comm]; rfl

theorem hs_conjTranspose (M : Matrix A B ℂ) : hs Mᴴ = hs M := by
  unfold hs; rw [Finset.sum_comm]; simp [Matrix.conjTranspose_apply]

theorem star_dot_self (x : A → ℂ) : star x ⬝ᵥ x = (hv x : ℂ) := by
  simp only [dotProduct, hv, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun a _ => Complex.conj_mul' (x a)

theorem hv_mulVec (M : Matrix A B ℂ) (x : B → ℂ) :
    (hv (M *ᵥ x) : ℂ) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
  rw [← star_dot_self, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem trace_mul_conjTranspose (M : Matrix A B ℂ) : (M * Mᴴ).trace = (hs M : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hs,
    Complex.ofReal_sum, Complex.ofReal_pow, RCLike.star_def]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Complex.mul_conj' _

theorem trace_conjTranspose_mul (M : Matrix A B ℂ) : (Mᴴ * M).trace = (hs M : ℂ) := by
  rw [Matrix.trace_mul_comm, trace_mul_conjTranspose]

/-- A complete Kraus family preserves the total squared norm. -/
theorem sum_hs_mul [DecidableEq A] {m : Type} [Fintype m] {X : m → Type} [∀ k, Fintype (X k)]
    (K : ∀ k, Matrix (X k) A ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) (M : Matrix A B ℂ) :
    ∑ k, hs (K k * M) = hs M := by
  have h : ((∑ k, hs (K k * M) : ℝ) : ℂ) = hs M := by
    push_cast
    simp_rw [← trace_conjTranspose_mul, Matrix.conjTranspose_mul]
    rw [← Matrix.trace_sum]
    congr 1
    calc ∑ k, Mᴴ * (K k)ᴴ * (K k * M) = Mᴴ * (∑ k, (K k)ᴴ * K k) * M := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = Mᴴ * M := by rw [hK, Matrix.mul_one]
  exact_mod_cast h

theorem sum_hv_mulVec [DecidableEq A] {m : Type} [Fintype m] {X : m → Type} [∀ k, Fintype (X k)]
    (K : ∀ k, Matrix (X k) A ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) (x : A → ℂ) :
    ∑ k, hv (K k *ᵥ x) = hv x := by
  have h := sum_hs_mul K hK (Matrix.replicateCol Unit x)
  simpa [hs, hv, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- The entrywise conjugates of a complete family are complete. -/
theorem conj_complete [DecidableEq A] {m : Type} [Fintype m] {X : m → Type} [∀ k, Fintype (X k)]
    (K : ∀ k, Matrix (X k) A ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k, ((K k).map star)ᴴ * (K k).map star = 1 := by
  have h := congrArg (fun Z : Matrix A A ℂ => Z.map star) hK
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Matrix.one_apply] at this ⊢
  rw [this]; split <;> simp

/-! ### The largest squared singular value -/

section norm
open scoped Matrix.Norms.L2Operator
variable [DecidableEq A] [DecidableEq B]

theorem hv_eq_norm_sq (x : A → ℂ) : hv x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ A)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

theorem lamMax_nonneg (M : Matrix A B ℂ) : 0 ≤ lamMax M := sq_nonneg _

theorem hv_mulVec_le (M : Matrix A B ℂ) (x : B → ℂ) : hv (M *ᵥ x) ≤ lamMax M * hv x := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)
  rw [hv_eq_norm_sq, hv_eq_norm_sq, lamMax, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem lamMax_le {M : Matrix A B ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, hv (M *ᵥ x) ≤ c * hv x) : lamMax M ≤ c := by
  have : ‖M‖ ≤ Real.sqrt c := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hx := h x.ofLp
    rw [hv_eq_norm_sq, hv_eq_norm_sq] at hx
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hc]
    exact hx
  calc lamMax M ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = c := Real.sq_sqrt hc

theorem lamMax_conjTranspose (M : Matrix A B ℂ) : lamMax Mᴴ = lamMax M := by
  rw [lamMax, lamMax, Matrix.l2_opNorm_conjTranspose]

theorem continuous_lamMax : Continuous fun M : Matrix A B ℂ => lamMax M := by
  unfold lamMax; exact continuous_norm.pow 2

end norm

variable [DecidableEq A] [DecidableEq B]

theorem lamMax_map_star (M : Matrix A B ℂ) : lamMax (M.map star) = lamMax M := by
  have key : ∀ M : Matrix A B ℂ, lamMax (M.map star) ≤ lamMax M := fun M => by
    refine lamMax_le (lamMax_nonneg _) fun x => ?_
    have h := hv_mulVec_le M (star x)
    have e : M.map star *ᵥ x = star (M *ᵥ star x) := by
      funext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    have s : ∀ {A : Type} [Fintype A] (y : A → ℂ), hv (star y) = hv y := fun y => by simp [hv]
    rwa [e, s, ← s x]
  refine le_antisymm (key M) ?_
  have := key (M.map star)
  simpa [Matrix.map_map, Function.comp_def] using this

theorem lamMax_transpose (M : Matrix A B ℂ) : lamMax Mᵀ = lamMax M := by
  rw [← lamMax_conjTranspose M, ← lamMax_map_star Mᵀ]; rfl

theorem lamMax_smul (c : ℂ) (M : Matrix A B ℂ) : lamMax (c • M) = ‖c‖ ^ 2 * lamMax M := by
  have key : ∀ (c : ℂ) (M : Matrix A B ℂ), lamMax (c • M) ≤ ‖c‖ ^ 2 * lamMax M := fun c M => by
    refine lamMax_le (mul_nonneg (sq_nonneg _) (lamMax_nonneg _)) fun x => ?_
    rw [Matrix.smul_mulVec, hv_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv_mulVec_le M x) (sq_nonneg _)
  by_cases hc : c = 0
  · subst hc
    refine le_antisymm (by simpa using key 0 M) (by simpa using lamMax_nonneg ((0:ℂ) • M))
  refine le_antisymm (key c M) ?_
  have h := key c⁻¹ (c • M)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv, inv_pow] at h
  have hp : 0 < ‖c‖ ^ 2 := by positivity
  calc ‖c‖ ^ 2 * lamMax M ≤ ‖c‖ ^ 2 * ((‖c‖ ^ 2)⁻¹ * lamMax (c • M)) :=
        mul_le_mul_of_nonneg_left h hp.le
    _ = _ := by field_simp

/-- A row functional bounds the largest squared singular value from below. -/
theorem hv_vecMul_le (M : Matrix A B ℂ) (y : A → ℂ) : hv (star y ᵥ* M) ≤ lamMax M * hv y := by
  have h := hv_mulVec_le Mᴴ y
  rw [lamMax_conjTranspose] at h
  have e : Mᴴ *ᵥ y = star (star y ᵥ* M) := by
    rw [Matrix.star_vecMul, star_star]
  have s : ∀ {A : Type} [Fintype A] (y : A → ℂ), hv (star y) = hv y := fun y => by simp [hv]
  rwa [e, s] at h

theorem lamMax_le_hs (M : Matrix A B ℂ) : lamMax M ≤ hs M := by
  refine lamMax_le (hs_nonneg _) fun x => ?_
  have : ∀ a, ‖(M *ᵥ x) a‖ ^ 2 ≤ (∑ b, ‖M a b‖ ^ 2) * hv x := fun a => by
    have h1 : ‖(M *ᵥ x) a‖ ≤ ∑ b, ‖M a b‖ * ‖x b‖ := by
      simpa [Matrix.mulVec, dotProduct] using
        norm_sum_le Finset.univ (fun b => M a b * x b)
    calc ‖(M *ᵥ x) a‖ ^ 2 ≤ (∑ b, ‖M a b‖ * ‖x b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc hv (M *ᵥ x) ≤ ∑ a, (∑ b, ‖M a b‖ ^ 2) * hv x := Finset.sum_le_sum fun a _ => this a
    _ = hs M * hv x := by rw [← Finset.sum_mul]; rfl

/-- **Largest Schmidt weight under a local measurement on the row system.** -/
theorem lamMax_le_sum_left {m : Type} [Fintype m] {X : m → Type} [∀ k, Fintype (X k)]
    [∀ k, DecidableEq (X k)] (K : ∀ k, Matrix (X k) A ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
    (M : Matrix A B ℂ) : lamMax M ≤ ∑ k, lamMax (K k * M) := by
  refine lamMax_le (Finset.sum_nonneg fun _ _ => lamMax_nonneg _) fun x => ?_
  rw [← sum_hv_mulVec K hK (M *ᵥ x), Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => by
    rw [Matrix.mulVec_mulVec]; exact hv_mulVec_le _ _

/-- The same for the column system. -/
theorem lamMax_le_sum_right {m : Type} [Fintype m] {X : m → Type} [∀ k, Fintype (X k)]
    [∀ k, DecidableEq (X k)] (K : ∀ k, Matrix (X k) B ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
    (M : Matrix A B ℂ) : lamMax M ≤ ∑ k, lamMax (M * (K k)ᵀ) := by
  rw [← lamMax_transpose M]
  refine (lamMax_le_sum_left K hK Mᵀ).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← lamMax_transpose (M * (K k)ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]

theorem sum_hs_mul_right {m : Type} [Fintype m] {X : m → Type} [∀ k, Fintype (X k)]
    (K : ∀ k, Matrix (X k) B ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) (M : Matrix A B ℂ) :
    ∑ k, hs (M * (K k)ᵀ) = hs M := by
  rw [← hs_transpose M, ← sum_hs_mul K hK Mᵀ]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← hs_transpose (M * (K k)ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]

/-! ### Isometric freedom -/

/-- Two matrices with the same Gram matrix differ by a unitary on the left. -/
theorem gram_freedom (A₁ B₁ : Matrix A n ℂ) [DecidableEq n] (h : A₁ᴴ * A₁ = B₁ᴴ * B₁) :
    ∃ W : Matrix A A ℂ, Wᴴ * W = 1 ∧ A₁ = W * B₁ := by
  classical
  let LA := Matrix.toEuclideanLin A₁
  let LB := Matrix.toEuclideanLin B₁
  have hn : ∀ x, ‖LA x‖ = ‖LB x‖ := fun x => by
    have h1 : hv (A₁ *ᵥ x.ofLp) = hv (B₁ *ᵥ x.ofLp) := by
      have := hv_mulVec A₁ x.ofLp
      rw [h, ← hv_mulVec] at this
      exact_mod_cast this
    rw [hv_eq_norm_sq, hv_eq_norm_sq] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  obtain ⟨g, hg⟩ := LB.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 LB.surjective_rangeRestrict)
  have hg' : ∀ y : LinearMap.range LB, LB (g y) = y := fun y => by
    have := LinearMap.congr_fun hg y
    exact congrArg Subtype.val this
  let f : LinearMap.range LB →ₗᵢ[ℂ] EuclideanSpace ℂ A :=
    { toLinearMap := LA.comp g
      norm_map' := fun y => by
        change ‖LA (g y)‖ = _
        rw [hn, hg']; rfl }
  have hf : ∀ x, f ⟨LB x, LinearMap.mem_range_self _ x⟩ = LA x := fun x => by
    change LA (g _) = LA x
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, hn, map_sub, hg', sub_self, norm_zero]
  let F := f.extend
  let W : Matrix A A ℂ := Matrix.toEuclideanLin.symm F.toLinearMap
  have hW : ∀ x : EuclideanSpace ℂ A, WithLp.toLp 2 (W *ᵥ x.ofLp) = F x := fun x => by
    have : Matrix.toEuclideanLin W = F.toLinearMap := LinearEquiv.apply_symm_apply _ _
    exact LinearMap.congr_fun this x
  refine ⟨W, ?_, ?_⟩
  · have hh : ∀ x y : A → ℂ, star x ⬝ᵥ ((Wᴴ * W) *ᵥ y) = star x ⬝ᵥ y := fun x y => by
      have h1 := F.inner_map_map (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      rw [← hW, ← hW, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp] at h1
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        dotProduct_comm, h1, dotProduct_comm]
    ext i j
    have := hh (Pi.single i 1) (Pi.single j 1)
    simpa [Pi.single_apply, dotProduct, Matrix.mulVec, Matrix.one_apply, eq_comm,
      apply_ite] using this
  · apply Matrix.toEuclideanLin.injective
    ext1 x
    have h1 : F (LB x) = LA x := by
      rw [← hf x]; exact f.extend_apply ⟨LB x, LinearMap.mem_range_self _ x⟩
    change LA x = _
    rw [← h1, ← hW]
    change _ = WithLp.toLp 2 ((W * B₁) *ᵥ x.ofLp)
    rw [← Matrix.mulVec_mulVec]; rfl

/-- Two factorizations `V Vᴴ = W Wᴴ` with the same number of columns differ by a unitary. -/
theorem factor_freedom [DecidableEq n] (V W : Matrix n A ℂ) (h : V * Vᴴ = W * Wᴴ) :
    ∃ U : Matrix A A ℂ, U * Uᴴ = 1 ∧ V = W * U := by
  obtain ⟨U, hU, h1⟩ := gram_freedom Vᴴ Wᴴ (by simpa using h)
  refine ⟨Uᴴ, by simpa using hU, ?_⟩
  have := congrArg Matrix.conjTranspose h1
  simpa using this

theorem ortho_symm {a b : A → ℂ} (h : star a ⬝ᵥ b = 0) : star b ⬝ᵥ a = 0 := by
  rw [Matrix.star_dotProduct, h, star_zero]

/-- Spectral decomposition of `M Mᴴ`, written on the coefficient matrix. -/
theorem exists_spectral [DecidableEq A] (M : Matrix A B ℂ) (hH : (M * Mᴴ).IsHermitian) :
    ∃ E : Matrix A A ℂ, Eᴴ * E = 1 ∧ E * Eᴴ = 1 ∧
      (Eᴴ * M) * (Eᴴ * M)ᴴ = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) ∧
      (∀ i, hv ((Eᴴ * M) i) = hH.eigenvalues i) ∧ ∀ i, hv (fun x => E x i) = 1 := by
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = hH.eigenvalues := ⟨_, rfl⟩
  let E : Matrix A A ℂ := hH.eigenvectorUnitary
  have hEE : Eᴴ * E = 1 := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  have hEE' : E * Eᴴ = 1 := mul_eq_one_comm.1 hEE
  have hsp : M * Mᴴ = E * Matrix.diagonal (fun j => (lam j : ℂ)) * Eᴴ := by
    have h := hH.spectral_theorem
    rw [hlam]
    simpa [E, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  rw [← hlam]
  have hYY : (Eᴴ * M) * (Eᴴ * M)ᴴ = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    calc (Eᴴ * M) * (Eᴴ * M)ᴴ = Eᴴ * (M * Mᴴ) * E := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = (Eᴴ * E) * Matrix.diagonal (fun j => (lam j : ℂ)) * (Eᴴ * E) := by
          rw [hsp]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hEE, Matrix.one_mul, Matrix.mul_one]
  refine ⟨E, hEE, hEE', hYY, fun i => ?_, fun i => ?_⟩
  · have := congrFun (congrFun hYY i) i
    rw [Matrix.diagonal_apply_eq, Matrix.mul_apply] at this
    have h2 : (hv ((Eᴴ * M) i) : ℂ) = ∑ j, (Eᴴ * M) i j * (Eᴴ * M)ᴴ j i := by
      rw [← star_dot_self, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Pi.star_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [← h2] at this; exact_mod_cast this
  · have := congrFun (congrFun hEE i) i
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at this
    have h2 : (hv (fun x => E x i) : ℂ) = ∑ j, Eᴴ i j * E j i := by
      rw [← star_dot_self, dotProduct]; rfl
    rw [← h2] at this; exact_mod_cast this

end InfoTheory.PaperProofs.QubitLocc
