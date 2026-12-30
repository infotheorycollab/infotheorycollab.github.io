import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Basic
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Duality
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Schmidt
import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.TwoSpike
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Off-Diagonal Block Trace-Norm Lemma, CAS Corollary, POVM-Matrix Reduction, and Hollow Bound

This file proves:
1. Simultaneous diagonalization of commuting Hermitian matrices (and unitary diagonalization).
2. Polar decomposition, variational trace norm, triangle inequality, and Schatten Hölder.
3. **Lemma 1 (`lem:offdiag`)**: Off-diagonal block trace-norm inequality for `W ∈ W_{m,n}`.
4. **Corollary 1 (`cor:cas`)**: `‖W‖₁ ≤ m Tr(W)`, `Tr(W_-) ≤ ((m-1)/2) Tr(W)`, and CAS ratio.
5. **Theorem 1 (`thm:povm`)**: Universal POVM-matrix reduction.
6. **Lemma 2 (`lem:hollow`)**: Zero-trace real symmetric bound `λ_max(B) ≤ √((m-1)/m) ‖B‖_F`.
-/

namespace InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds

open scoped Matrix ComplexOrder BigOperators
open Matrix

section Helpers

lemma posSemidef_trace_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  rw [trace_re_eq_sum_eigenvalues hA.isHermitian]
  exact Finset.sum_nonneg fun k _ => hA.eigenvalues_nonneg k

lemma posSemidef_mul_conjTranspose_self {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : Matrix ι κ ℂ) : (C * Cᴴ).PosSemidef := by
  simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Cᴴ

lemma unitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : U * Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hU

lemma unitary_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hU

lemma toEuclideanLin_isSymmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (Matrix.toEuclideanLin A).IsSymmetric := by
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ i : ι, y.ofLp i * star ((A.mulVec x.ofLp) i) =
      ∑ i : ι, (A.mulVec y.ofLp) i * star (x.ofLp i)
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hH := congr_fun (congr_fun hA.eq j) i
  simp only [Matrix.conjTranspose_apply] at hH
  rw [← hH, star_star]; ring

lemma dotProduct_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (x y : β → ℂ) :
    star (A.mulVec x) ⬝ᵥ A.mulVec y = star x ⬝ᵥ (Aᴴ * A).mulVec y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

lemma dotProduct_mul_conjTranspose_self {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (x y : α → ℂ) :
    star (Aᴴ.mulVec x) ⬝ᵥ Aᴴ.mulVec y = star x ⬝ᵥ (A * Aᴴ).mulVec y := by
  simpa [Matrix.conjTranspose_conjTranspose] using dotProduct_conjTranspose_mul_self Aᴴ x y

lemma sum_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ∑ p : ι, ‖v p‖ ^ 2 = (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma lambdaMax_congr {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    lambdaMax hA = lambdaMax hB := by
  subst h; rfl

end Helpers

section SimultaneousDiagonalization

private lemma exists_simultaneous_orthonormal_aux :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] (_hd : Module.finrank ℂ E = d)
      (T₁ T₂ : E →ₗ[ℂ] E),
      T₁.IsSymmetric → T₂.IsSymmetric → T₁.comp T₂ = T₂.comp T₁ →
      ∃ (v : Fin d → E) (a b : Fin d → ℝ),
        Orthonormal ℂ v ∧
        (∀ i, T₁ (v i) = (a i : ℂ) • v i) ∧
        (∀ i, T₂ (v i) = (b i : ℂ) • v i)
  | 0, E, _, _, _, _, _, _, _, _, _ =>
      ⟨Fin.elim0, Fin.elim0, Fin.elim0,
        ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | d + 1, E, _, _, _, hd, T₁, T₂, h₁, h₂, hcomm => by
      let e0 : E := h₁.eigenvectorBasis hd ⟨0, Nat.zero_lt_succ d⟩
      let α : ℝ := h₁.eigenvalues hd ⟨0, Nat.zero_lt_succ d⟩
      have he0_eig : T₁ e0 = (α : ℂ) • e0 := h₁.apply_eigenvectorBasis hd ⟨0, Nat.zero_lt_succ d⟩
      have he0_ne : e0 ≠ 0 := (h₁.eigenvectorBasis hd).orthonormal.ne_zero ⟨0, Nat.zero_lt_succ d⟩
      let W : Submodule ℂ E := LinearMap.ker (T₁ - (α : ℂ) • LinearMap.id)
      have he0_mem : e0 ∈ W := by
        simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero]
        exact he0_eig
      have hW_pos : 0 < Module.finrank ℂ W := by
        rw [Module.finrank_pos_iff]
        exact ⟨⟨⟨e0, he0_mem⟩, 0, fun h => he0_ne (congrArg Subtype.val h)⟩⟩
      have hW_inv : ∀ x ∈ W, T₂ x ∈ W := by
        intro x hx
        simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero] at hx ⊢
        have h1 : T₁ (T₂ x) = T₂ (T₁ x) := congrArg (fun f : E →ₗ[ℂ] E => f x) hcomm
        rw [h1, hx, map_smul]
      let T₂W : W →ₗ[ℂ] W := T₂.restrict hW_inv
      have hT₂W : T₂W.IsSymmetric := by
        intro x y
        exact h₂ x.1 y.1
      let v0 : W := hT₂W.eigenvectorBasis rfl ⟨0, hW_pos⟩
      let β : ℝ := hT₂W.eigenvalues rfl ⟨0, hW_pos⟩
      have hv0_norm : ‖(v0 : E)‖ = 1 := (hT₂W.eigenvectorBasis rfl).orthonormal.1 ⟨0, hW_pos⟩
      have hv0_T1 : T₁ (v0 : E) = (α : ℂ) • (v0 : E) := by
        have hm := v0.2
        simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero] at hm
        exact hm
      have hv0_T2 : T₂ (v0 : E) = (β : ℂ) • (v0 : E) :=
        congrArg Subtype.val (hT₂W.apply_eigenvectorBasis rfl ⟨0, hW_pos⟩)
      let u0 : E := v0.1
      have hu0_ne : u0 ≠ 0 := by
        intro h
        have h1 : ‖u0‖ = 1 := hv0_norm
        rw [h, norm_zero] at h1; norm_num at h1
      let U : Submodule ℂ E := (Submodule.span ℂ {u0})ᗮ
      have hU_dim : Module.finrank ℂ U = d := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {u0})
        have hspan : Module.finrank ℂ (Submodule.span ℂ {u0}) = 1 :=
          finrank_span_singleton hu0_ne
        change Module.finrank ℂ (Submodule.span ℂ {u0})ᗮ = d
        omega
      have hU_inv1 : ∀ x ∈ U, T₁ x ∈ U := by
        intro x hx
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
        rw [h₁ x u0, hv0_T1, inner_smul_right, hx, mul_zero]
      have hU_inv2 : ∀ x ∈ U, T₂ x ∈ U := by
        intro x hx
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
        rw [h₂ x u0, hv0_T2, inner_smul_right, hx, mul_zero]
      have hcommU : (T₁.restrict hU_inv1).comp (T₂.restrict hU_inv2) =
          (T₂.restrict hU_inv2).comp (T₁.restrict hU_inv1) := by
        ext ⟨x, hx⟩
        exact congrArg (fun f : E →ₗ[ℂ] E => f x) hcomm
      obtain ⟨vU, aU, bU, hvU_on, hvU_T1, hvU_T2⟩ :=
        exists_simultaneous_orthonormal_aux d hU_dim (T₁.restrict hU_inv1) (T₂.restrict hU_inv2)
          (fun x y => h₁ x.1 y.1) (fun x y => h₂ x.1 y.1) hcommU
      let v : Fin (d + 1) → E := Fin.cons u0 (fun i => (vU i : E))
      let a : Fin (d + 1) → ℝ := Fin.cons α aU
      let b : Fin (d + 1) → ℝ := Fin.cons β bU
      refine ⟨v, a, b, ?_, ?_, ?_⟩
      · constructor
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact hv0_norm
          · intro j; simpa [v] using hvU_on.1 j
        · intro i j hij
          refine Fin.cases (motive := fun i => ∀ j, i ≠ j → inner ℂ (v i) (v j) = 0) ?_ ?_ i j hij
          · intro j hj
            refine Fin.cases (motive := fun j => (0 : Fin (d + 1)) ≠ j → inner ℂ (v 0) (v j) = 0)
              (fun h => absurd rfl h) (fun k _ => ?_) j hj
            have hk : (vU k : E) ∈ U := (vU k).2
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hk
            exact hk
          · intro k j hj
            refine Fin.cases (motive := fun j => k.succ ≠ j → inner ℂ (v k.succ) (v j) = 0)
              (fun _ => ?_) (fun l hkl => ?_) j hj
            · have hk : (vU k : E) ∈ U := (vU k).2
              rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hk
              exact hk
            · have hne : k ≠ l := fun h => hkl (congrArg Fin.succ h)
              exact hvU_on.2 hne
      · intro i
        refine Fin.cases hv0_T1 (fun k => ?_) i
        simpa [v, a] using congrArg Subtype.val (hvU_T1 k)
      · intro i
        refine Fin.cases hv0_T2 (fun k => ?_) i
        simpa [v, b] using congrArg Subtype.val (hvU_T2 k)

/-- **Simultaneous Diagonalization of Commuting Hermitian Matrices:**
    If `A, B : Matrix ι ι ℂ` are Hermitian and `A * B = B * A`, then there exists a unitary
    `V ∈ U(ι)` and real vectors `a, b : ι → ℝ` such that `A = V * diag(a) * Vᴴ` and
    `B = V * diag(b) * Vᴴ`. -/
theorem exists_simultaneous_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A * B = B * A) :
    ∃ (V : Matrix ι ι ℂ) (a b : ι → ℝ),
      V ∈ Matrix.unitaryGroup ι ℂ ∧
      A = V * Matrix.diagonal (fun k => (a k : ℂ)) * Vᴴ ∧
      B = V * Matrix.diagonal (fun k => (b k : ℂ)) * Vᴴ := by
  let E := EuclideanSpace ℂ ι
  let TA : E →ₗ[ℂ] E := Matrix.toEuclideanLin A
  let TB : E →ₗ[ℂ] E := Matrix.toEuclideanLin B
  have hTA : TA.IsSymmetric := toEuclideanLin_isSymmetric hA
  have hTB : TB.IsSymmetric := toEuclideanLin_isSymmetric hB
  have hcomm : TA.comp TB = TB.comp TA := by
    ext x i
    change (A.mulVec (B.mulVec x.ofLp)) i = (B.mulVec (A.mulVec x.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB]
  have hdim : Module.finrank ℂ E = Fintype.card ι := finrank_euclideanSpace
  obtain ⟨v, a₀, b₀, hv_on, hv_A, hv_B⟩ :=
    exists_simultaneous_orthonormal_aux (Fintype.card ι) hdim TA TB hTA hTB hcomm
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let V : Matrix ι ι ℂ := Matrix.of fun p q => (v (e q)).ofLp p
  let a : ι → ℝ := fun q => a₀ (e q)
  let b : ι → ℝ := fun q => b₀ (e q)
  have hV_unit : Vᴴ * V = 1 := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ p : ι, star ((v (e q₁)).ofLp p) * (v (e q₂)).ofLp p =
        inner ℂ (v (e q₁)) (v (e q₂)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hinner]
    by_cases hq : q₁ = q₂
    · subst hq
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hv_on.1 (e q₁)]; norm_num
    · rw [if_neg hq, hv_on.2 (fun h => hq (e.injective h))]
  have hV_mem : V ∈ Matrix.unitaryGroup ι ℂ := Matrix.mem_unitaryGroup_iff'.mpr hV_unit
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV_mem
  have hAV : A * V = V * Matrix.diagonal (fun k => (a k : ℂ)) := by
    ext p q
    have h1 : (A * V) p q = (A.mulVec (v (e q)).ofLp) p := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, V]
    have h2 : (A.mulVec (v (e q)).ofLp) p = ((a q : ℂ) • (v (e q))).ofLp p := by
      exact congrArg (fun z : E => z.ofLp p) (hv_A (e q))
    rw [h1, h2]
    change (a q : ℂ) * (v (e q)).ofLp p = _
    simp [Matrix.mul_apply, Matrix.diagonal_apply, V, mul_comm]
  have hBV : B * V = V * Matrix.diagonal (fun k => (b k : ℂ)) := by
    ext p q
    have h1 : (B * V) p q = (B.mulVec (v (e q)).ofLp) p := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, V]
    have h2 : (B.mulVec (v (e q)).ofLp) p = ((b q : ℂ) • (v (e q))).ofLp p := by
      exact congrArg (fun z : E => z.ofLp p) (hv_B (e q))
    rw [h1, h2]
    change (b q : ℂ) * (v (e q)).ofLp p = _
    simp [Matrix.mul_apply, Matrix.diagonal_apply, V, mul_comm]
  refine ⟨V, a, b, hV_mem, ?_, ?_⟩
  · calc A = A * (V * Vᴴ) := by rw [hVV, Matrix.mul_one]
      _ = (A * V) * Vᴴ := by rw [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun k => (a k : ℂ)) * Vᴴ := by rw [hAV]
  · calc B = B * (V * Vᴴ) := by rw [hVV, Matrix.mul_one]
      _ = (B * V) * Vᴴ := by rw [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun k => (b k : ℂ)) * Vᴴ := by rw [hBV]

/-- **Unitary Diagonalization:** Every unitary matrix `U ∈ U(ι)` is unitarily diagonalizable
    with unit-modulus eigenvalues `‖μ k‖ = 1`. -/
theorem unitary_diagonalization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ∃ (V : Matrix ι ι ℂ) (μ : ι → ℂ),
      V ∈ Matrix.unitaryGroup ι ℂ ∧
      (∀ k, ‖μ k‖ = 1) ∧
      U = V * Matrix.diagonal μ * Vᴴ := by
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  let H : Matrix ι ι ℂ := (1 / 2 : ℂ) • (U + Uᴴ)
  let K : Matrix ι ι ℂ := (-(Complex.I / 2)) • (U - Uᴴ)
  have hH : H.IsHermitian := by
    ext i j
    simp only [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul, star_add, star_div₀, star_one, star_ofNat, star_star]
    ring
  have hK : K.IsHermitian := by
    ext i j
    simp only [K, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul, star_sub, star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat,
      Complex.conj_conj]
    ring
  have hHK : H * K = K * H := by
    have h1 : (U + Uᴴ) * (U - Uᴴ) = (U - Uᴴ) * (U + Uᴴ) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.mul_add, hU1, hU2]
      abel
    simp only [H, K, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1]
    rw [mul_comm]
  have hU_eq : U = H + Complex.I • K := by
    ext i j
    simp only [H, K, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.conjTranspose_apply]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 2 : ℂ) * (U i j - star (U j i)) * hI
  obtain ⟨V, a, b, hV, hH_spec, hK_spec⟩ := exists_simultaneous_eigenbasis hH hK hHK
  let μ : ι → ℂ := fun k => (a k : ℂ) + Complex.I * (b k : ℂ)
  have hU_spec : U = V * Matrix.diagonal μ * Vᴴ := by
    rw [hU_eq, hH_spec, hK_spec]
    have hsmul : Complex.I • (V * Matrix.diagonal (fun k => (b k : ℂ)) * Vᴴ) =
        V * Matrix.diagonal (fun k => Complex.I * (b k : ℂ)) * Vᴴ := by
      have hd : Complex.I • Matrix.diagonal (fun k => (b k : ℂ)) =
          Matrix.diagonal (fun k => Complex.I * (b k : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hd]
    rw [hsmul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
  have hμ_norm : ∀ k, ‖μ k‖ = 1 := by
    intro k
    have hV1 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    have hdiag : Matrix.diagonal (fun j => star (μ j) * μ j) = (1 : Matrix ι ι ℂ) := by
      have h1 : (V * Matrix.diagonal μ * Vᴴ)ᴴ * (V * Matrix.diagonal μ * Vᴴ) = 1 := by
        rw [← hU_spec]; exact hU2
      have h2 : (V * Matrix.diagonal μ * Vᴴ)ᴴ = V * Matrix.diagonal (fun j => star (μ j)) * Vᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        rfl
      rw [h2] at h1
      have h3 : Vᴴ * ((V * Matrix.diagonal (fun j => star (μ j)) * Vᴴ) *
          (V * Matrix.diagonal μ * Vᴴ)) * V = 1 := by
        rw [h1, Matrix.mul_one, hV1]
      have h4 : Vᴴ * ((V * Matrix.diagonal (fun j => star (μ j)) * Vᴴ) *
          (V * Matrix.diagonal μ * Vᴴ)) * V =
          Matrix.diagonal (fun j => star (μ j)) * Matrix.diagonal μ := by
        calc Vᴴ * ((V * Matrix.diagonal (fun j => star (μ j)) * Vᴴ) *
              (V * Matrix.diagonal μ * Vᴴ)) * V
            = (Vᴴ * V) * Matrix.diagonal (fun j => star (μ j)) * (Vᴴ * V) *
                Matrix.diagonal μ * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun j => star (μ j)) * Matrix.diagonal μ := by
                rw [hV1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      rw [h4, Matrix.diagonal_mul_diagonal] at h3
      exact h3
    have hk := congr_fun (congr_fun hdiag k) k
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.star_def] at hk
    have hnormSq : Complex.normSq (μ k) = 1 := by
      have hre := congrArg Complex.re hk
      have hmul : (starRingEnd ℂ) (μ k) * μ k = (Complex.normSq (μ k) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [hmul, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    rw [Complex.norm_def, hnormSq, Real.sqrt_one]
  exact ⟨V, μ, hV, hμ_norm, hU_spec⟩

end SimultaneousDiagonalization

section PolarAndTraceNorm

private lemma exists_polar_left_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A W : Matrix ι ι ℂ) (lam : ι → ℝ)
    (hW_mem : W ∈ Matrix.unitaryGroup ι ℂ)
    (hlam0 : ∀ k, 0 ≤ lam k)
    (hW_cols_eig : ∀ k, (Aᴴ * A).mulVec (fun p => W p k) = (lam k : ℂ) • (fun p => W p k)) :
    ∃ UL : Matrix ι ι ℂ, UL ∈ Matrix.unitaryGroup ι ℂ ∧
      A * W = UL * Matrix.diagonal (fun k => (Real.sqrt (lam k) : ℂ)) := by
  let σ : ι → ℝ := fun k => Real.sqrt (lam k)
  have hσ0 : ∀ k, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
  have hσ_sq : ∀ k, σ k ^ 2 = lam k := fun k => Real.sq_sqrt (hlam0 k)
  let s_set : Set ι := {k | 0 < σ k}
  let u_raw : s_set → EuclideanSpace ℂ ι := fun ⟨k, _⟩ =>
    WithLp.toLp 2 (fun p => ((σ k)⁻¹ : ℂ) * (A.mulVec (fun q => W q k)) p)
  have hu_on : Orthonormal ℂ u_raw := by
    rw [orthonormal_iff_ite]
    intro ⟨k, hk⟩ ⟨l, hl⟩
    have hk_pos : 0 < σ k := hk
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hinner : ∑ p : ι, (u_raw ⟨l, hl⟩).ofLp p * star ((u_raw ⟨k, hk⟩).ofLp p) =
        (((σ k)⁻¹ * (σ l)⁻¹ : ℝ) : ℂ) *
          (star (fun q => W q k) ⬝ᵥ (Aᴴ * A).mulVec (fun q => W q l)) := by
      have h1 : ∀ p : ι, (u_raw ⟨l, hl⟩).ofLp p * star ((u_raw ⟨k, hk⟩).ofLp p) =
          (((σ k)⁻¹ * (σ l)⁻¹ : ℝ) : ℂ) *
            (star (A.mulVec (fun q => W q k) p) * A.mulVec (fun q => W q l) p) := by
        intro p
        simp only [u_raw, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_mul, Complex.ofReal_inv]
        ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      exact dotProduct_conjTranspose_mul_self A (fun q => W q k) (fun q => W q l)
    change ∑ p : ι, (u_raw ⟨l, hl⟩).ofLp p * star ((u_raw ⟨k, hk⟩).ofLp p) = _
    rw [hinner, hW_cols_eig l]
    have hdot : star (fun q => W q k) ⬝ᵥ ((lam l : ℂ) • (fun q => W q l)) =
        (lam l : ℂ) * (if k = l then 1 else 0) := by
      have hW1 := congr_fun (congr_fun (unitary_conjTranspose_mul hW_mem) k) l
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hW1
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ q : ι, star (W q k) * ((lam l : ℂ) * W q l)
          = (lam l : ℂ) * ∑ q : ι, star (W q k) * W q l := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        _ = (lam l : ℂ) * (if k = l then 1 else 0) := by rw [hW1]
    rw [hdot]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, mul_one]
      have hcalc : ((σ k)⁻¹ * (σ k)⁻¹ : ℝ) * lam k = 1 := by
        rw [← hσ_sq k]; field_simp [hk_pos.ne']
      exact_mod_cast hcalc
    · have hne : (⟨k, hk⟩ : s_set) ≠ ⟨l, hl⟩ := fun h => hkl (congrArg Subtype.val h)
      simp [hkl, hne]
  classical
  let K : Submodule ℂ (EuclideanSpace ℂ ι) := (Submodule.span ℂ (Set.range u_raw))ᗮ
  have hfin_span : Module.finrank ℂ (Submodule.span ℂ (Set.range u_raw)) = Fintype.card s_set :=
    finrank_span_eq_card hu_on.linearIndependent
  have hfin_add : Module.finrank ℂ (Submodule.span ℂ (Set.range u_raw)) + Module.finrank ℂ K =
      Fintype.card ι := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace]
  have hcard_compl : Fintype.card {k : ι // ¬ (0 < σ k)} + Fintype.card s_set = Fintype.card ι := by
    change Fintype.card {k : ι // ¬ (0 < σ k)} + Fintype.card {k : ι // 0 < σ k} = Fintype.card ι
    rw [Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
  have hcardK : Fintype.card {k : ι // ¬ (0 < σ k)} = Module.finrank ℂ K := by omega
  let bK : OrthonormalBasis {k : ι // ¬ (0 < σ k)} ℂ K :=
    (stdOrthonormalBasis ℂ K).reindex (Fintype.equivFinOfCardEq hcardK).symm
  let b : ι → EuclideanSpace ℂ ι := fun k =>
    if hk : 0 < σ k then u_raw ⟨k, hk⟩ else (bK ⟨k, hk⟩ : EuclideanSpace ℂ ι)
  have hb_on : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro k l
    by_cases hk : 0 < σ k <;> by_cases hl : 0 < σ l
    · simp only [b, dif_pos hk, dif_pos hl]
      have h1 := (orthonormal_iff_ite.mp hu_on) ⟨k, hk⟩ ⟨l, hl⟩
      by_cases hkl : k = l
      · subst hkl; simpa using h1
      · have hne : (⟨k, hk⟩ : s_set) ≠ ⟨l, hl⟩ := fun h => hkl (congrArg Subtype.val h)
        simpa [hkl, hne] using h1
    · have hkl : k ≠ l := fun h => hl (h ▸ hk)
      simp only [b, dif_pos hk, dif_neg hl, hkl, ↓reduceIte]
      have hmem : u_raw ⟨k, hk⟩ ∈ Submodule.span ℂ (Set.range u_raw) :=
        Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      have horth := (Submodule.mem_orthogonal _ _).mp (bK ⟨l, hl⟩).2 _ hmem
      exact horth
    · have hkl : k ≠ l := fun h => hk (h ▸ hl)
      simp only [b, dif_neg hk, dif_pos hl, hkl, ↓reduceIte]
      have hmem : u_raw ⟨l, hl⟩ ∈ Submodule.span ℂ (Set.range u_raw) :=
        Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
      have horth := (Submodule.mem_orthogonal _ _).mp (bK ⟨k, hk⟩).2 _ hmem
      rw [← inner_conj_symm, horth, map_zero]
    · simp only [b, dif_neg hk, dif_neg hl]
      have h1 := (orthonormal_iff_ite.mp bK.orthonormal) ⟨k, hk⟩ ⟨l, hl⟩
      change inner ℂ (bK ⟨k, hk⟩) (bK ⟨l, hl⟩) = _
      by_cases hkl : k = l
      · subst hkl; simpa using h1
      · have hne : (⟨k, hk⟩ : {x : ι // ¬ (0 < σ x)}) ≠ ⟨l, hl⟩ :=
          fun h => hkl (congrArg Subtype.val h)
        simpa [hkl, hne] using h1
  obtain ⟨UL, hUL_def⟩ : ∃ UL : Matrix ι ι ℂ, UL = Matrix.of (fun p k => (b k).ofLp p) := ⟨_, rfl⟩
  have hUL_unit : ULᴴ * UL = 1 := by
    ext k l
    rw [hUL_def]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ p : ι, star ((b k).ofLp p) * (b l).ofLp p = inner ℂ (b k) (b l) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hinner]
    exact (orthonormal_iff_ite.mp hb_on) k l
  refine ⟨UL, Matrix.mem_unitaryGroup_iff'.mpr hUL_unit, ?_⟩
  ext p k
  have hL : (A * W) p k = A.mulVec (fun q => W q k) p := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hR : (UL * Matrix.diagonal (fun j => (σ j : ℂ))) p k = (b k).ofLp p * (σ k : ℂ) := by
    rw [hUL_def]; simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hL, hR]
  by_cases hk : 0 < σ k
  · have hbk : b k = u_raw ⟨k, hk⟩ := dif_pos hk
    rw [hbk]
    simp only [u_raw, WithLp.ofLp_toLp]
    have hne : (σ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    field_simp [hne]
  · have hσ0' : σ k = 0 := le_antisymm (not_lt.mp hk) (hσ0 k)
    have hlam0' : lam k = 0 := by rw [← hσ_sq k, hσ0']; ring
    have hnorm0 : ∑ r : ι, ‖A.mulVec (fun q => W q k) r‖ ^ 2 = 0 := by
      rw [sum_norm_sq_eq_dotProduct, dotProduct_conjTranspose_mul_self, hW_cols_eig k, hlam0']
      simp
    have hp0 : ‖A.mulVec (fun q => W q k) p‖ ^ 2 = 0 :=
      le_antisymm (hnorm0 ▸ Finset.single_le_sum (f := fun r => ‖A.mulVec (fun q => W q k) r‖ ^ 2)
        (fun r _ => sq_nonneg _) (Finset.mem_univ p)) (sq_nonneg _)
    have hzero : A.mulVec (fun q => W q k) p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)
    rw [hzero, hσ0']; simp

/-- **Polar Decomposition:** For any square matrix `A : Matrix ι ι ℂ`, there exists a unitary
    `U ∈ U(ι)` such that `Uᴴ * A = posSqrt (Aᴴ * A)` and `(Uᴴ * A).trace.re = traceNorm A`. -/
theorem exists_polar_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ∃ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ ∧
      Uᴴ * A = posSqrt (Matrix.posSemidef_conjTranspose_mul_self A) ∧
      (Uᴴ * A).trace.re = traceNorm A := by
  have hAHA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH : (Aᴴ * A).IsHermitian := hAHA.isHermitian
  obtain ⟨W, hW_mem, hW_eq⟩ : ∃ W : Matrix ι ι ℂ, W ∈ Matrix.unitaryGroup ι ℂ ∧
      W = (hH.eigenvectorUnitary : Matrix ι ι ℂ) :=
    ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, rfl⟩
  have hspec : Aᴴ * A = W * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Wᴴ := by
    rw [hW_eq]
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  have hW_cols_eig : ∀ k, (Aᴴ * A).mulVec (fun p => W p k) =
      (hH.eigenvalues k : ℂ) • (fun p => W p k) := by
    intro k
    have hmul : (Aᴴ * A) * W = W * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by
      calc (Aᴴ * A) * W = W * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * (Wᴴ * W) := by
              conv_lhs => rw [hspec]
              rw [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) := by
              rw [unitary_conjTranspose_mul hW_mem, Matrix.mul_one]
    ext p
    have hp := congr_fun (congr_fun hmul p) k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hp
  obtain ⟨UL, hUL_mem, hAW⟩ := exists_polar_left_unitary A W hH.eigenvalues hW_mem
    hAHA.eigenvalues_nonneg hW_cols_eig
  obtain ⟨U, hU_def⟩ : ∃ U : Matrix ι ι ℂ, U = UL * Wᴴ := ⟨_, rfl⟩
  have hW_star_mem : Wᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact unitary_conjTranspose_mul hW_mem
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := hU_def ▸ Submonoid.mul_mem _ hUL_mem hW_star_mem
  have hUA : Uᴴ * A = posSqrt hAHA := by
    have h1 : Uᴴ * A = W * Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ := by
      have hWW : W * Wᴴ = 1 := unitary_mul_conjTranspose hW_mem
      have hUL_unit : ULᴴ * UL = 1 := unitary_conjTranspose_mul hUL_mem
      calc Uᴴ * A = (W * ULᴴ) * (A * (W * Wᴴ)) := by
              rw [hU_def]
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                hWW, Matrix.mul_one]
        _ = W * (ULᴴ * (A * W)) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (ULᴴ * (UL * Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)))) * Wᴴ := by
              rw [hAW]
        _ = W * ((ULᴴ * UL) * Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ))) * Wᴴ := by
              simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ := by
              rw [hUL_unit, Matrix.one_mul]
    rw [h1, posSqrt, ← hW_eq]
  refine ⟨U, hU_mem, hUA, ?_⟩
  rw [hUA, posSqrt_trace_re hAHA]
  rfl

/-- **Variational Trace-Norm Upper Bound:** For any unitary `V ∈ U(ι)` and any matrix `A`,
    `Re Tr(Vᴴ A) ≤ traceNorm A`. -/
lemma trace_unitary_mul_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    (Vᴴ * A).trace.re ≤ traceNorm A := by
  obtain ⟨U, hU_mem, hUA, _⟩ := exists_polar_unitary A
  have hAHA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH : (Aᴴ * A).IsHermitian := hAHA.isHermitian
  obtain ⟨W, hW_mem, hW_eq⟩ : ∃ W : Matrix ι ι ℂ, W ∈ Matrix.unitaryGroup ι ℂ ∧
      W = (hH.eigenvectorUnitary : Matrix ι ι ℂ) :=
    ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, rfl⟩
  have hA_eq : A = U * (W * Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ) := by
    have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hU_mem
    calc A = (U * Uᴴ) * A := by rw [hUU, Matrix.one_mul]
      _ = U * (Uᴴ * A) := by rw [Matrix.mul_assoc]
      _ = U * posSqrt hAHA := by rw [hUA]
      _ = U * (W * Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ) := by
            rw [posSqrt, ← hW_eq]
  obtain ⟨Q, hQ_mem, hQ_eq⟩ : ∃ Q : Matrix ι ι ℂ, Q ∈ Matrix.unitaryGroup ι ℂ ∧
      Q = Wᴴ * Vᴴ * U * W := by
    have hW' : Wᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact unitary_conjTranspose_mul hW_mem
    have hV' : Vᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact unitary_conjTranspose_mul hV
    exact ⟨Wᴴ * Vᴴ * U * W,
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hW' hV') hU_mem) hW_mem, rfl⟩
  have htr : (Vᴴ * A).trace =
      ∑ k : ι, (Real.sqrt (hH.eigenvalues k) : ℂ) * Q k k := by
    have h1 : (Vᴴ * A).trace =
        (Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Q).trace := by
      rw [hQ_eq]
      calc (Vᴴ * A).trace
          = (Vᴴ * (U * (W * Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ))).trace :=
              congrArg Matrix.trace (congrArg (Vᴴ * ·) hA_eq)
        _ = ((Vᴴ * U * W) * (Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ * (Vᴴ * U * W)).trace := by
              rw [Matrix.trace_mul_comm]
        _ = (Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * (Wᴴ * Vᴴ * U * W)).trace := by
              simp only [Matrix.mul_assoc]
    rw [h1]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr, Complex.re_sum, traceNorm]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hQkk : (Q k k).re ≤ 1 := by
    have hcol : ∑ r : ι, ‖Q r k‖ ^ 2 = 1 := by
      have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hQ_mem) k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hre := congrArg Complex.re h1
      rw [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hle1 : ‖Q k k‖ ^ 2 ≤ 1 :=
      hcol ▸ Finset.single_le_sum (f := fun r => ‖Q r k‖ ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ k)
    have hnorm1 : ‖Q k k‖ ≤ 1 := by nlinarith [norm_nonneg (Q k k)]
    exact le_trans (Complex.re_le_norm _) hnorm1
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hQkk

/-- **Triangle Inequality for Trace Norm:** `‖A + B‖₁ ≤ ‖A‖₁ + ‖B‖₁`. -/
lemma traceNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨U, hU_mem, _, htr⟩ := exists_polar_unitary (A + B)
  rw [← htr, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (trace_unitary_mul_le_traceNorm A hU_mem)
    (trace_unitary_mul_le_traceNorm B hU_mem)

lemma traceNorm_sum_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    traceNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, traceNorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : traceNorm (0 : Matrix ι ι ℂ) = 0 := by
        obtain ⟨U, _, _, htr⟩ := exists_polar_unitary (0 : Matrix ι ι ℂ)
        rw [← htr, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
      rw [h0]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (traceNorm_add_le _ _) (add_le_add le_rfl ih)

/-- For a Hermitian matrix `W`, `traceNorm W = ∑ k, |hW.eigenvalues k|`. -/
lemma traceNorm_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W.IsHermitian) :
    traceNorm W = ∑ k : ι, |hW.eigenvalues k| := by
  have hWW : (Wᴴ * W).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self W).isHermitian
  obtain ⟨U, hU_mem, hU_eq⟩ : ∃ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ ∧
      U = (hW.eigenvectorUnitary : Matrix ι ι ℂ) :=
    ⟨hW.eigenvectorUnitary, hW.eigenvectorUnitary.2, rfl⟩
  have hspecW : W = U * Matrix.diagonal (fun k => (hW.eigenvalues k : ℂ)) * Uᴴ := by
    rw [hU_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hW.spectral_theorem
  have hspecWW : Wᴴ * W = U * Matrix.diagonal (fun k => ((hW.eigenvalues k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hW.eq]
    have hUU : Uᴴ * U = 1 := unitary_conjTranspose_mul hU_mem
    calc W * W = (U * Matrix.diagonal (fun k => (hW.eigenvalues k : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun k => (hW.eigenvalues k : ℂ)) * Uᴴ) := by rw [← hspecW]
      _ = U * Matrix.diagonal (fun k => (hW.eigenvalues k : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun k => (hW.eigenvalues k : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (hW.eigenvalues k : ℂ)) *
            Matrix.diagonal (fun k => (hW.eigenvalues k : ℂ))) * Uᴴ := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => ((hW.eigenvalues k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext k; push_cast; ring
  have hsort := eigAsc_eq_sort_of_unitary_diag hWW hU_mem (fun k => hW.eigenvalues k ^ 2) hspecWW
  let e := Fintype.equivFin ι
  have h1 : traceNorm W = ∑ r : Fin (Fintype.card ι), Real.sqrt (eigAsc hWW r) := by
    unfold traceNorm
    let σ := (Tuple.sort (hWW.eigenvalues ∘ e.symm)).trans e.symm
    exact (Equiv.sum_comp σ (fun k => Real.sqrt (hWW.eigenvalues k))).symm
  rw [h1, hsort]
  let τ := (Tuple.sort ((fun k => hW.eigenvalues k ^ 2) ∘ e.symm)).trans e.symm
  calc ∑ r : Fin (Fintype.card ι), Real.sqrt (((fun k => hW.eigenvalues k ^ 2) ∘ e.symm)
          (Tuple.sort ((fun k => hW.eigenvalues k ^ 2) ∘ e.symm) r))
      = ∑ r : Fin (Fintype.card ι), Real.sqrt (hW.eigenvalues (τ r) ^ 2) := rfl
    _ = ∑ k : ι, Real.sqrt (hW.eigenvalues k ^ 2) :=
          Equiv.sum_comp τ (fun k => Real.sqrt (hW.eigenvalues k ^ 2))
    _ = ∑ k : ι, |hW.eigenvalues k| := by
          refine Finset.sum_congr rfl fun k _ => Real.sqrt_sq_eq_abs _

/-- For a Hermitian matrix `W`, `traceNorm W = W.trace.re + 2 * negPartTrace hW`. -/
lemma traceNorm_eq_trace_add_two_negPartTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W.IsHermitian) :
    traceNorm W = W.trace.re + 2 * negPartTrace hW := by
  rw [traceNorm_isHermitian hW, trace_re_eq_sum_eigenvalues hW, negPartTrace, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : 0 ≤ hW.eigenvalues k
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]; ring
  · rw [abs_of_neg (not_le.mp h), max_eq_right (by linarith)]; ring

/-- For a PSD matrix `A`, `traceNorm A = A.trace.re`. -/
lemma traceNorm_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    traceNorm A = A.trace.re := by
  rw [traceNorm_isHermitian hA.isHermitian, trace_re_eq_sum_eigenvalues hA.isHermitian]
  refine Finset.sum_congr rfl fun k _ => abs_of_nonneg (hA.eigenvalues_nonneg k)

/-- **Schatten Hölder (General rectangular/square version):**
    For any `A, B : Matrix ι ι ℂ` (`Nonempty ι`),
    `|(A * B).trace.re| ≤ traceNorm A * Real.sqrt (lambdaMax (Bᴴ * B).isHermitian)`. -/
lemma abs_trace_mul_le_traceNorm_mul_sqrt_lambdaMax {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A B : Matrix ι ι ℂ) :
    |(A * B).trace.re| ≤
      traceNorm A * Real.sqrt (lambdaMax (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian) := by
  obtain ⟨U, hU_mem, hUA, _⟩ := exists_polar_unitary A
  have hAHA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hH : (Aᴴ * A).IsHermitian := hAHA.isHermitian
  obtain ⟨W, hW_mem, hW_eq⟩ : ∃ W : Matrix ι ι ℂ, W ∈ Matrix.unitaryGroup ι ℂ ∧
      W = (hH.eigenvectorUnitary : Matrix ι ι ℂ) :=
    ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, rfl⟩
  have hA_eq : A = U * (W * Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ) := by
    have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hU_mem
    calc A = (U * Uᴴ) * A := by rw [hUU, Matrix.one_mul]
      _ = U * (Uᴴ * A) := by rw [Matrix.mul_assoc]
      _ = U * posSqrt hAHA := by rw [hUA]
      _ = U * (W * Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ) := by
            rw [posSqrt, ← hW_eq]
  have htr : (A * B).trace =
      ∑ k : ι, (Real.sqrt (hH.eigenvalues k) : ℂ) * (Wᴴ * B * U * W) k k := by
    have h1 : (A * B).trace =
        (Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * (Wᴴ * B * U * W)).trace := by
      calc (A * B).trace
          = (U * (W * Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ) * B).trace :=
              congrArg Matrix.trace (congrArg (· * B) hA_eq)
        _ = ((U * W) * (Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ * B)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * Wᴴ * B * (U * W)).trace := by
              rw [Matrix.trace_mul_comm]
        _ = (Matrix.diagonal (fun k => (Real.sqrt (hH.eigenvalues k) : ℂ)) * (Wᴴ * B * U * W)).trace := by
              simp only [Matrix.mul_assoc]
    rw [h1]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr, Complex.re_sum, traceNorm, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  let wk : ι → ℂ := fun p => W p k
  let uk : ι → ℂ := U.mulVec wk
  have hwk_norm : ∑ p : ι, ‖wk p‖ ^ 2 = 1 := by
    have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hW_mem) k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have huk_norm : ∑ p : ι, ‖uk p‖ ^ 2 = 1 := by
    rw [sum_norm_sq_eq_dotProduct, dotProduct_conjTranspose_mul_self U wk wk,
      unitary_conjTranspose_mul hU_mem, Matrix.one_mulVec, ← sum_norm_sq_eq_dotProduct]
    exact hwk_norm
  have hentry : (Wᴴ * B * U * W) k k = star wk ⬝ᵥ B.mulVec uk := by
    have h1 : (Wᴴ * (B * U * W)) k k = star wk ⬝ᵥ (B * U * W).mulVec (fun r => if r = k then 1 else 0) := by
      simp [wk, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec]
    have h2 : (Wᴴ * B * U * W) k k = (Wᴴ * (B * U * W)) k k := by simp only [Matrix.mul_assoc]
    rw [h2, h1]
    congr 1
    ext p
    simp only [uk, wk, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
  rw [hentry]
  have hcs : |(star wk ⬝ᵥ B.mulVec uk).re| ≤
      Real.sqrt (∑ p : ι, ‖wk p‖ ^ 2) * Real.sqrt (∑ p : ι, ‖B.mulVec uk p‖ ^ 2) := by
    refine le_trans (Complex.abs_re_le_norm _) ?_
    have hnorm : ‖star wk ⬝ᵥ B.mulVec uk‖ ≤ ∑ p : ι, ‖wk p‖ * ‖B.mulVec uk p‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p _ => ?_)
      simp
    exact le_trans hnorm (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _)
  rw [hwk_norm, Real.sqrt_one, one_mul] at hcs
  refine le_trans hcs (Real.sqrt_le_sqrt ?_)
  rw [sum_norm_sq_eq_dotProduct, dotProduct_conjTranspose_mul_self B uk uk]
  have hray := rayleigh_le_lambdaMax (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian uk
  rwa [huk_norm, mul_one] at hray

/-- **Schatten Hölder (Operator-norm form):** `|Re Tr(W Y)| ≤ traceNorm W * opNorm Y`. -/
lemma abs_trace_mul_le_traceNorm_mul_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (W Y : Matrix ι ι ℂ) :
    |(W * Y).trace.re| ≤ traceNorm W * opNorm Y :=
  abs_trace_mul_le_traceNorm_mul_sqrt_lambdaMax W Y

private lemma lambdaMax_mul_conjTranspose_le {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β] (M : Matrix α β ℂ) :
    lambdaMax (posSemidef_mul_conjTranspose_self M).isHermitian ≤
    lambdaMax (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian := by
  have hMM : (M * Mᴴ).PosSemidef := posSemidef_mul_conjTranspose_self M
  have hM'M : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  unfold lambdaMax
  rw [Finset.sup'_le_iff]
  intro i _
  obtain ⟨U, hU_mem, hU_eq⟩ : ∃ U : Matrix α α ℂ, U ∈ Matrix.unitaryGroup α ℂ ∧
      U = (hMM.isHermitian.eigenvectorUnitary : Matrix α α ℂ) :=
    ⟨hMM.isHermitian.eigenvectorUnitary, hMM.isHermitian.eigenvectorUnitary.2, rfl⟩
  let v : α → ℂ := fun p => U p i
  have hv_norm : ∑ p : α, ‖v p‖ ^ 2 = 1 := by
    have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hU_mem) i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have heig : hMM.isHermitian.eigenvalues i = (star v ⬝ᵥ (M * Mᴴ).mulVec v).re := by
    have hspec : M * Mᴴ = U * Matrix.diagonal (fun j => (hMM.isHermitian.eigenvalues j : ℂ)) * Uᴴ := by
      rw [hU_eq]
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hMM.isHermitian.spectral_theorem
    have h1 : (M * Mᴴ) * U = U * Matrix.diagonal (fun j => (hMM.isHermitian.eigenvalues j : ℂ)) := by
      calc (M * Mᴴ) * U
          = (U * Matrix.diagonal (fun j => (hMM.isHermitian.eigenvalues j : ℂ)) * Uᴴ) * U :=
              congrArg (· * U) hspec
        _ = U * Matrix.diagonal (fun j => (hMM.isHermitian.eigenvalues j : ℂ)) * (Uᴴ * U) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [unitary_conjTranspose_mul hU_mem, Matrix.mul_one]
    have hmv : (M * Mᴴ).mulVec v = (hMM.isHermitian.eigenvalues i : ℂ) • v := by
      ext p
      have hp := congr_fun (congr_fun h1 p) i
      simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using hp
    rw [hmv]
    have hdot : star v ⬝ᵥ ((hMM.isHermitian.eigenvalues i : ℂ) • v) =
        (hMM.isHermitian.eigenvalues i : ℂ) * (∑ p : α, ‖v p‖ ^ 2 : ℝ) := by
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]; ring
    rw [hdot, hv_norm]; simp
  let w : β → ℂ := Mᴴ.mulVec v
  have hwnorm : ∑ q : β, ‖w q‖ ^ 2 = (star v ⬝ᵥ (M * Mᴴ).mulVec v).re := by
    rw [sum_norm_sq_eq_dotProduct, dotProduct_mul_conjTranspose_self M v v]
  rw [heig, ← hwnorm]
  by_cases hw0 : ∑ q : β, ‖w q‖ ^ 2 = 0
  · rw [hw0]
    obtain ⟨q0⟩ := ‹Nonempty β›
    exact le_trans (hM'M.eigenvalues_nonneg q0)
      (Finset.le_sup' (fun j : β => hM'M.isHermitian.eigenvalues j) (Finset.mem_univ q0))
  · have hw_pos : 0 < ∑ q : β, ‖w q‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun q _ => sq_nonneg _) (Ne.symm hw0)
    have hinner : star v ⬝ᵥ M.mulVec w = ((∑ q : β, ‖w q‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star v ⬝ᵥ M.mulVec w = star w ⬝ᵥ w := by
        have h2 : M.mulVec w = (M * Mᴴ).mulVec v := Matrix.mulVec_mulVec v M Mᴴ
        rw [h2, ← dotProduct_mul_conjTranspose_self M v v]
      rw [h1, Complex.ofReal_sum]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcs : (∑ q : β, ‖w q‖ ^ 2) ≤
        Real.sqrt (∑ p : α, ‖v p‖ ^ 2) * Real.sqrt (∑ p : α, ‖M.mulVec w p‖ ^ 2) := by
      have hre : ∑ q : β, ‖w q‖ ^ 2 = ‖star v ⬝ᵥ M.mulVec w‖ := by
        rw [hinner, Complex.norm_of_nonneg (Finset.sum_nonneg fun q _ => sq_nonneg _)]
      rw [hre]
      refine le_trans (norm_sum_le _ _) ?_
      have hle' : ∑ p : α, ‖star v p * M.mulVec w p‖ ≤ ∑ p : α, ‖v p‖ * ‖M.mulVec w p‖ := by
        refine Finset.sum_le_sum fun p _ => by simp
      exact le_trans hle' (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _)
    rw [hv_norm, Real.sqrt_one, one_mul] at hcs
    have hsq : (∑ q : β, ‖w q‖ ^ 2) ^ 2 ≤ ∑ p : α, ‖M.mulVec w p‖ ^ 2 := by
      have := Real.sq_sqrt (Finset.sum_nonneg (s := (Finset.univ : Finset α)) fun p _ => sq_nonneg ‖M.mulVec w p‖)
      nlinarith [Real.sqrt_nonneg (∑ p : α, ‖M.mulVec w p‖ ^ 2)]
    have hMw : ∑ p : α, ‖M.mulVec w p‖ ^ 2 = (star w ⬝ᵥ (Mᴴ * M).mulVec w).re := by
      rw [sum_norm_sq_eq_dotProduct, dotProduct_conjTranspose_mul_self M w w]
    rw [hMw] at hsq
    have hray := rayleigh_le_lambdaMax hM'M.isHermitian w
    have hcomb : (∑ q : β, ‖w q‖ ^ 2) ^ 2 ≤
        lambdaMax hM'M.isHermitian * ∑ q : β, ‖w q‖ ^ 2 := le_trans hsq hray
    change ∑ q : β, ‖w q‖ ^ 2 ≤ lambdaMax hM'M.isHermitian
    nlinarith

/-- For any rectangular matrix `C : Matrix ι κ ℂ` (`Nonempty ι`, `Nonempty κ`),
    `lambdaMax (C * Cᴴ) = lambdaMax (Cᴴ * C)`. -/
lemma lambdaMax_mul_conjTranspose_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (C : Matrix ι κ ℂ) :
    lambdaMax (posSemidef_mul_conjTranspose_self C).isHermitian =
    lambdaMax (Matrix.posSemidef_conjTranspose_mul_self C).isHermitian := by
  refine le_antisymm (lambdaMax_mul_conjTranspose_le C) ?_
  have h2 := lambdaMax_mul_conjTranspose_le Cᴴ
  have h1 : lambdaMax (posSemidef_mul_conjTranspose_self Cᴴ).isHermitian =
      lambdaMax (Matrix.posSemidef_conjTranspose_mul_self C).isHermitian :=
    lambdaMax_congr _ _ (by simp [Matrix.conjTranspose_conjTranspose])
  have h3 : lambdaMax (Matrix.posSemidef_conjTranspose_mul_self Cᴴ).isHermitian =
      lambdaMax (posSemidef_mul_conjTranspose_self C).isHermitian :=
    lambdaMax_congr _ _ (by simp [Matrix.conjTranspose_conjTranspose])
  linarith

end PolarAndTraceNorm

section Lemma1AndCorollary1

/-- **Lemma 1 (`lem:offdiag`), Part 1:** Every diagonal block `W_{ii}` of a block-positive
    operator `W ∈ W_{m,n}` is positive semidefinite. -/
theorem blockPositive_diag_posSemidef {m n : ℕ}
    {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hW : IsBlockPositive W) (i : Fin m) :
    (block W i i).PosSemidef := by
  have hH : (block W i i).IsHermitian := by
    ext a b
    simp only [block, Matrix.conjTranspose_apply, Matrix.of_apply]
    have := congr_fun (congr_fun hW.1.eq (i, a)) (i, b)
    simpa [Matrix.conjTranspose_apply] using this
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun y => ?_⟩
  have hbp := hW.2 (stdBasis i) y
  have hquad : star (tensorVec (stdBasis i) y) ⬝ᵥ W.mulVec (tensorVec (stdBasis i) y) =
      star y ⬝ᵥ (block W i i).mulVec y := by
    simp only [dotProduct, Matrix.mulVec, tensorVec, stdBasis, block, Matrix.of_apply,
      Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul, star_one]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hquad]
  exact Complex.le_def.mpr ⟨hbp, (isHermitian_quad_im_zero hW.1 _).symm⟩

/-- **Lemma 1 (`lem:offdiag`), Part 2 (Off-Diagonal Block Trace-Norm Inequality):**
    For `W ∈ W_{m,n}` and any `i, j : Fin m`,
    `‖W_{ij}‖₁ ≤ √(Tr(W_{ii}) Tr(W_{jj}))`. -/
theorem blockPositive_offdiag_traceNorm_le {m n : ℕ}
    {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hW : IsBlockPositive W) (i j : Fin m) :
    traceNorm (block W i j) ≤ Real.sqrt ((block W i i).trace.re * (block W j j).trace.re) := by
  by_cases hij : i = j
  · subst hij
    have hpsd := blockPositive_diag_posSemidef hW i
    rw [traceNorm_posSemidef hpsd, Real.sqrt_mul_self (posSemidef_trace_re_nonneg hpsd)]
  · obtain ⟨U, hU_mem, _, htr⟩ := exists_polar_unitary (block W i j)
    obtain ⟨V, μ, hV_mem, hμ_norm, hU_spec⟩ := unitary_diagonalization hU_mem
    have htr_sum : (Uᴴ * block W i j).trace.re =
        ∑ k : Fin n, (star (μ k) * (star (fun a => V a k) ⬝ᵥ (block W i j).mulVec (fun a => V a k))).re := by
      have h1 : Uᴴ = V * Matrix.diagonal (fun k => star (μ k)) * Vᴴ := by
        rw [hU_spec]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        rfl
      have h2 : (Uᴴ * block W i j).trace =
          (Matrix.diagonal (fun k => star (μ k)) * (Vᴴ * block W i j * V)).trace := by
        rw [h1]
        calc (V * Matrix.diagonal (fun k => star (μ k)) * Vᴴ * block W i j).trace
            = (V * (Matrix.diagonal (fun k => star (μ k)) * Vᴴ * block W i j)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun k => star (μ k)) * Vᴴ * block W i j * V).trace := by
                rw [Matrix.trace_mul_comm]
          _ = (Matrix.diagonal (fun k => star (μ k)) * (Vᴴ * block W i j * V)).trace := by
                simp only [Matrix.mul_assoc]
      rw [h2]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    -- For each vector `v`, `|⟨v | W_{ij} | v⟩| ≤ √(⟨v | W_{ii} | v⟩ ⟨v | W_{jj} | v⟩)`
    have h2x2 : ∀ v : Fin n → ℂ,
        ‖star v ⬝ᵥ (block W i j).mulVec v‖ ≤
          Real.sqrt ((star v ⬝ᵥ (block W i i).mulVec v).re) *
          Real.sqrt ((star v ⬝ᵥ (block W j j).mulVec v).re) := by
      intro v
      let a : ℝ := (star v ⬝ᵥ (block W i i).mulVec v).re
      let b : ℝ := (star v ⬝ᵥ (block W j j).mulVec v).re
      let c : ℂ := star v ⬝ᵥ (block W i j).mulVec v
      have ha0 : 0 ≤ a := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (blockPositive_diag_posSemidef hW i)).2 v
        exact (Complex.le_def.mp h).1
      have hb0 : 0 ≤ b := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (blockPositive_diag_posSemidef hW j)).2 v
        exact (Complex.le_def.mp h).1
      have hquad_ab : ∀ α β : ℂ,
          0 ≤ ‖α‖ ^ 2 * a + ‖β‖ ^ 2 * b + 2 * (star α * β * c).re := by
        intro α β
        let x : Fin m → ℂ := fun k => α * stdBasis i k + β * stdBasis j k
        have hbp : 0 ≤ (star (tensorVec x v) ⬝ᵥ W.mulVec (tensorVec x v)).re := hW.2 x v
        have hexp : (star (tensorVec x v) ⬝ᵥ W.mulVec (tensorVec x v)).re =
            ‖α‖ ^ 2 * a + ‖β‖ ^ 2 * b + 2 * (star α * β * c).re := by
          have hWji : star v ⬝ᵥ (block W j i).mulVec v = star c := by
            simp only [c, block, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
              star_sum, star_mul, star_star, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            have hH := congr_fun (congr_fun hW.1.eq (j, q)) (i, p)
            simp only [Matrix.conjTranspose_apply] at hH
            rw [← hH]; ring
          have hsum_x : star (tensorVec x v) ⬝ᵥ W.mulVec (tensorVec x v) =
              (star α * α) * (star v ⬝ᵥ (block W i i).mulVec v) +
              (star β * β) * (star v ⬝ᵥ (block W j j).mulVec v) +
              (star α * β) * c + (star β * α) * star c := by
            have h1 : star (tensorVec x v) ⬝ᵥ W.mulVec (tensorVec x v) =
                ∑ k : Fin m, ∑ l : Fin m, star (x k) * x l * (star v ⬝ᵥ (block W k l).mulVec v) := by
              simp only [dotProduct, Matrix.mulVec, tensorVec, block, Matrix.of_apply,
                Pi.star_apply, star_mul, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
            rw [h1]
            have hsupp : ∀ k l : Fin m, k ∉ ({i, j} : Finset (Fin m)) ∨ l ∉ ({i, j} : Finset (Fin m)) →
                star (x k) * x l * (star v ⬝ᵥ (block W k l).mulVec v) = 0 := by
              intro k l hkl
              rcases hkl with hk | hl
              · have hki : k ≠ i := fun h => hk (by simp [h])
                have hkj : k ≠ j := fun h => hk (by simp [h])
                simp [x, stdBasis, hki, hkj]
              · have hli : l ≠ i := fun h => hl (by simp [h])
                have hlj : l ≠ j := fun h => hl (by simp [h])
                simp [x, stdBasis, hli, hlj]
            rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _) (fun k _ hk => by
              refine Finset.sum_eq_zero fun l _ => hsupp k l (Or.inl hk))]
            rw [Finset.sum_pair hij]
            have hinner_pair : ∀ k : Fin m,
                ∑ l : Fin m, star (x k) * x l * (star v ⬝ᵥ (block W k l).mulVec v) =
                star (x k) * x i * (star v ⬝ᵥ (block W k i).mulVec v) +
                star (x k) * x j * (star v ⬝ᵥ (block W k j).mulVec v) := by
              intro k
              rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)
                (fun l _ hl => hsupp k l (Or.inr hl)), Finset.sum_pair hij]
            rw [hinner_pair i, hinner_pair j, hWji]
            have hxi : x i = α := by simp [x, stdBasis, hij]
            have hxj : x j = β := by simp [x, stdBasis, Ne.symm hij]
            rw [hxi, hxj]
            ring
          rw [hsum_x]
          have h1 : (star α * α * (star v ⬝ᵥ (block W i i).mulVec v)).re = ‖α‖ ^ 2 * a := by
            have hα : star α * α = (‖α‖ ^ 2 : ℝ) := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hα, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have h2 : (star β * β * (star v ⬝ᵥ (block W j j).mulVec v)).re = ‖β‖ ^ 2 * b := by
            have hβ : star β * β = (‖β‖ ^ 2 : ℝ) := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hβ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have h3 : (star β * α * star c).re = (star α * β * c).re := by
            have : star β * α * star c = star (star α * β * c) := by simp [mul_comm, mul_left_comm]
            rw [this, Complex.star_def, Complex.conj_re]
          simp only [Complex.add_re, h1, h2, h3]
          ring
        linarith
      -- Choose `α = t`, `β = -star c / ‖c‖` (when `c ≠ 0`) to get `‖c‖^2 ≤ a * b`
      have hsq : ‖c‖ ^ 2 ≤ a * b := by
        by_cases hc0 : c = 0
        · rw [hc0, norm_zero, zero_pow two_ne_zero]; exact mul_nonneg ha0 hb0
        · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
          let u : ℂ := -(star c) / (‖c‖ : ℂ)
          have hu_norm : ‖u‖ = 1 := by
            simp [u, norm_div, Complex.norm_of_nonneg hc_pos.le, div_self hc_pos.ne']
          have huc : (u * c).re = -‖c‖ := by
            have : u * c = -(‖c‖ : ℂ) := by
              have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
                rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              simp only [u, div_mul_eq_mul_div, neg_mul, hcc]
              have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
              push_cast; field_simp [hne]
            rw [this, Complex.neg_re, Complex.ofReal_re]
          have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * a + b - 2 * t * ‖c‖ := by
            intro t
            have hq := hquad_ab (t : ℂ) u
            have ht_norm : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
            have hre_term : (star (t : ℂ) * u * c).re = -(t * ‖c‖) := by
              rw [Complex.star_def, Complex.conj_ofReal, mul_assoc, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, huc]; ring
            rw [ht_norm, hu_norm, one_pow, one_mul, hre_term] at hq
            linarith
          by_cases ha_eq : a = 0
          · have h1 := hdisc (b / (2 * ‖c‖) + 1)
            rw [ha_eq] at h1
            have : 0 ≤ b - 2 * (b / (2 * ‖c‖) + 1) * ‖c‖ := by linarith
            have : 2 * (b / (2 * ‖c‖) + 1) * ‖c‖ = b + 2 * ‖c‖ := by field_simp [hc_pos.ne']
            linarith
          · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
            have h1 := hdisc (‖c‖ / a)
            have hcalc : (‖c‖ / a) ^ 2 * a + b - 2 * (‖c‖ / a) * ‖c‖ = (a * b - ‖c‖ ^ 2) / a := by
              field_simp [ha_pos.ne']; ring
            rw [hcalc] at h1
            have h2 := mul_nonneg h1 ha_pos.le
            rw [div_mul_cancel₀ _ ha_pos.ne'] at h2
            linarith
      rw [← Real.sqrt_mul ha0]
      exact Real.le_sqrt_of_sq_le hsq
    rw [← htr, htr_sum]
    have hstep1 : ∑ k : Fin n,
        (star (μ k) * (star (fun a => V a k) ⬝ᵥ (block W i j).mulVec (fun a => V a k))).re ≤
        ∑ k : Fin n,
          Real.sqrt ((star (fun a => V a k) ⬝ᵥ (block W i i).mulVec (fun a => V a k)).re) *
          Real.sqrt ((star (fun a => V a k) ⬝ᵥ (block W j j).mulVec (fun a => V a k)).re) := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine le_trans (Complex.re_le_norm _) ?_
      rw [norm_mul, norm_star, hμ_norm k, one_mul]
      exact h2x2 (fun a => V a k)
    refine le_trans hstep1 ?_
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun k => Real.sqrt ((star (fun a => V a k) ⬝ᵥ (block W i i).mulVec (fun a => V a k)).re))
      (fun k => Real.sqrt ((star (fun a => V a k) ⬝ᵥ (block W j j).mulVec (fun a => V a k)).re))
    refine le_trans hcs ?_
    have hsum_tr : ∀ l : Fin m,
        ∑ k : Fin n, Real.sqrt ((star (fun a => V a k) ⬝ᵥ (block W l l).mulVec (fun a => V a k)).re) ^ 2 =
        (block W l l).trace.re := by
      intro l
      have hpsd := blockPositive_diag_posSemidef hW l
      have hsq : ∀ k : Fin n,
          Real.sqrt ((star (fun a => V a k) ⬝ᵥ (block W l l).mulVec (fun a => V a k)).re) ^ 2 =
          ((Vᴴ * block W l l * V) k k).re := by
        intro k
        have hnn : 0 ≤ (star (fun a => V a k) ⬝ᵥ (block W l l).mulVec (fun a => V a k)).re :=
          (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 _)).1
        rw [Real.sq_sqrt hnn]
        congr 1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
          Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hsq, ← Complex.re_sum]
      change (Vᴴ * block W l l * V).trace.re = (block W l l).trace.re
      congr 1
      rw [Matrix.trace_mul_comm (Vᴴ * block W l l) V, ← Matrix.mul_assoc,
        unitary_mul_conjTranspose hV_mem, Matrix.one_mul]
    rw [hsum_tr i, hsum_tr j, ← Real.sqrt_mul (posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i))]

/-- Auxiliary: embedding a single `n × n` block `A` at block position `(i, j)` in `M_{mn}` has
    the same trace norm as `A`. -/
private def embedBlock {m n : ℕ} (i j : Fin m) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.of fun p q => if p.1 = i ∧ q.1 = j then A p.2 q.2 else 0

private lemma traceNorm_embedBlock {m n : ℕ} (i j : Fin m) (A : Matrix (Fin n) (Fin n) ℂ) :
    traceNorm (embedBlock i j A) = traceNorm A := by
  have hle1 : traceNorm (embedBlock i j A) ≤ traceNorm A := by
    obtain ⟨U, hU_mem, _, htr⟩ := exists_polar_unitary (embedBlock i j A)
    rw [← htr]
    -- `Re Tr(Uᴴ embedBlock i j A) = Re Tr((block U i j)ᴴ * A)`
    have htr_eq : (Uᴴ * embedBlock i j A).trace = ((block U i j)ᴴ * A).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        embedBlock, block, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l _ hl
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun a _ => by simp [hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr_eq]
    -- `|(Bᴴ * A).trace.re| ≤ traceNorm A * √(lambdaMax (B * Bᴴ))` where `B = block U i j` has `B * Bᴴ ≤ I`
    by_cases hn : n = 0
    · subst hn; simp [traceNorm]
    · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      have hcomm : ((block U i j)ᴴ * A).trace = (A * (block U i j)ᴴ).trace :=
        Matrix.trace_mul_comm _ _
      rw [hcomm]
      have h1 := le_trans (le_abs_self _)
        (abs_trace_mul_le_traceNorm_mul_sqrt_lambdaMax A (block U i j)ᴴ)
      refine le_trans h1 ?_
      have hlam_le : lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (block U i j)ᴴ).isHermitian ≤ 1 := by
        unfold lambdaMax
        rw [Finset.sup'_le_iff]
        intro k _
        let B := block U i j
        have hBB : (Bᴴᴴ * Bᴴ).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self Bᴴ).isHermitian
        obtain ⟨Q, hQ_mem, hQ_eq⟩ : ∃ Q : Matrix (Fin n) (Fin n) ℂ, Q ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
            Q = (hBB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) :=
          ⟨hBB.eigenvectorUnitary, hBB.eigenvectorUnitary.2, rfl⟩
        let v : Fin n → ℂ := fun a => Q a k
        have hv_norm : ∑ a : Fin n, ‖v a‖ ^ 2 = 1 := by
          have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hQ_mem) k) k
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
          have hre := congrArg Complex.re h1
          rw [Complex.re_sum, Complex.one_re] at hre
          rw [← hre]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have heig : hBB.eigenvalues k = (star v ⬝ᵥ (B * Bᴴ).mulVec v).re := by
          have hspec : Bᴴᴴ * Bᴴ = Q * Matrix.diagonal (fun r => (hBB.eigenvalues r : ℂ)) * Qᴴ := by
            rw [hQ_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hBB.spectral_theorem
          have hmul : (Bᴴᴴ * Bᴴ) * Q = Q * Matrix.diagonal (fun r => (hBB.eigenvalues r : ℂ)) := by
            calc (Bᴴᴴ * Bᴴ) * Q = (Q * Matrix.diagonal (fun r => (hBB.eigenvalues r : ℂ)) * Qᴴ) * Q :=
                    congrArg (· * Q) hspec
              _ = Q * Matrix.diagonal (fun r => (hBB.eigenvalues r : ℂ)) * (Qᴴ * Q) := by
                    simp only [Matrix.mul_assoc]
              _ = _ := by rw [unitary_conjTranspose_mul hQ_mem, Matrix.mul_one]
          have hmv : (B * Bᴴ).mulVec v = (hBB.eigenvalues k : ℂ) • v := by
            ext a
            have ha := congr_fun (congr_fun hmul a) k
            simpa [v, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply, Matrix.mulVec,
              dotProduct, Matrix.diagonal_apply, mul_comm] using ha
          rw [hmv]
          have hdot : star v ⬝ᵥ ((hBB.eigenvalues k : ℂ) • v) =
              (hBB.eigenvalues k : ℂ) * (∑ a : Fin n, ‖v a‖ ^ 2 : ℝ) := by
            simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]; ring
          rw [hdot, hv_norm]; simp
        rw [heig]
        let w : Fin m × Fin n → ℂ := tensorVec (stdBasis i) v
        have hle_sum : (star v ⬝ᵥ (B * Bᴴ).mulVec v).re ≤ ∑ p : Fin m × Fin n, ‖Uᴴ.mulVec w p‖ ^ 2 := by
          have hL : (star v ⬝ᵥ (B * Bᴴ).mulVec v).re = ∑ b : Fin n, ‖Uᴴ.mulVec w (j, b)‖ ^ 2 := by
            rw [← dotProduct_mul_conjTranspose_self B v v, ← sum_norm_sq_eq_dotProduct]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hjb : Bᴴ.mulVec v b = Uᴴ.mulVec w (j, b) := by
              simp only [B, w, block, tensorVec, stdBasis, Matrix.mulVec, dotProduct,
                Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single i]
              · simp
              · intro l _ hl; simp [hl]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hjb]
          rw [hL, Fintype.sum_prod_type]
          exact Finset.single_le_sum (f := fun l => ∑ b : Fin n, ‖Uᴴ.mulVec w (l, b)‖ ^ 2)
            (fun l _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ j)
        have hUw_norm : ∑ p : Fin m × Fin n, ‖Uᴴ.mulVec w p‖ ^ 2 = 1 := by
          rw [sum_norm_sq_eq_dotProduct, dotProduct_mul_conjTranspose_self U w w,
            unitary_mul_conjTranspose hU_mem, Matrix.one_mulVec, ← hv_norm]
          simp only [w, tensorVec, stdBasis, dotProduct, Pi.star_apply, Fintype.sum_prod_type,
            Complex.re_sum]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, one_mul, star_one]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      have hsqrt_le : Real.sqrt (lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (block U i j)ᴴ).isHermitian) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlam_le
      have htn0 : 0 ≤ traceNorm A := Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
      exact mul_le_of_le_one_right htn0 hsqrt_le
  have hle2 : traceNorm A ≤ traceNorm (embedBlock i j A) := by
    obtain ⟨U, hU_mem, _, htr⟩ := exists_polar_unitary A
    -- Construct a unitary `V` on `Fin m × Fin n` with `block V i j = U` (using swap `i ↔ j`)
    let σ : Equiv.Perm (Fin m) := Equiv.swap i j
    let V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
      Matrix.of fun p q => if p.1 = σ q.1 then U p.2 q.2 else 0
    have hV_mem : V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext ⟨k, a⟩ ⟨l, b⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
        Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (σ.symm k)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        by_cases hkl : k = l
        · subst hkl
          simp only [Equiv.apply_symm_apply, ↓reduceIte, Prod.mk.injEq, true_and]
          have hU1 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hU_mem) a) b
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hU1
        · have hne : l ≠ k := Ne.symm hkl
          simp [hkl, hne]
      · intro r _ hr
        have hne : k ≠ σ r := fun h => hr ((Equiv.symm_apply_eq σ).mpr h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htr_V : (Vᴴ * embedBlock i j A).trace = (Uᴴ * A).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        V, embedBlock, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single i]
        · have hσ : i = σ j := by simp [σ]
          simp [hσ]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l _ hl
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ =>
          Finset.sum_eq_zero fun a _ => by simp [hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← htr, ← htr_V]
    exact trace_unitary_mul_le_traceNorm (embedBlock i j A) hV_mem
  exact le_antisymm hle1 hle2

/-- **Corollary 1 (`cor:cas`), Part 1:** For any `W ∈ W_{m,n}`, `‖W‖₁ ≤ m Tr(W)`. -/
theorem blockPositive_traceNorm_le {m n : ℕ}
    {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hW : IsBlockPositive W) :
    traceNorm W ≤ (m : ℝ) * W.trace.re := by
  have hW_decomp : W = ∑ p : Fin m × Fin m, embedBlock p.1 p.2 (block W p.1 p.2) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.sum_apply, embedBlock, block, Matrix.of_apply]
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro ⟨k, l⟩ _ hkl
      have : ¬(i = k ∧ j = l) := fun ⟨h1, h2⟩ => hkl (Prod.ext h1.symm h2.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hW_decomp]
  refine le_trans (traceNorm_sum_le _ _) ?_
  simp_rw [traceNorm_embedBlock]
  have hle1 : ∑ p : Fin m × Fin m, traceNorm (block W p.1 p.2) ≤
      ∑ p : Fin m × Fin m, Real.sqrt ((block W p.1 p.1).trace.re * (block W p.2 p.2).trace.re) :=
    Finset.sum_le_sum fun p _ => blockPositive_offdiag_traceNorm_le hW p.1 p.2
  refine le_trans hle1 ?_
  have hsq : ∑ p : Fin m × Fin m, Real.sqrt ((block W p.1 p.1).trace.re * (block W p.2 p.2).trace.re) =
      (∑ i : Fin m, Real.sqrt ((block W i i).trace.re)) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Real.sqrt_mul (posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i)) _
  rw [hsq]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
    (fun _ => (1 : ℝ)) (fun i => Real.sqrt ((block W i i).trace.re))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have htr_sum : ∑ i : Fin m, Real.sqrt ((block W i i).trace.re) ^ 2 = W.trace.re := by
    have h1 : ∀ i : Fin m, Real.sqrt ((block W i i).trace.re) ^ 2 = (block W i i).trace.re :=
      fun i => Real.sq_sqrt (posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i))
    simp_rw [h1]
    simp [Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
  rw [htr_sum] at hcs
  have hWtr0 : 0 ≤ W.trace.re := by
    rw [← htr_sum]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq_le : (∑ i : Fin m, Real.sqrt ((block W i i).trace.re)) ^ 2 ≤
      (Real.sqrt m * Real.sqrt W.trace.re) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin m, Real.sqrt ((block W i i).trace.re) :=
      Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    nlinarith [Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg W.trace.re]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hWtr0] at hsq_le
  exact hsq_le

/-- **Corollary 1 (`cor:cas`), Part 2:** For any `W ∈ W_{m,n}`,
    `Tr(W_-) ≤ ((m - 1) / 2) Tr(W)`. -/
theorem blockPositive_negPartTrace_le {m n : ℕ}
    {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hW : IsBlockPositive W) :
    negPartTrace hW.1 ≤ ((m : ℝ) - 1) / 2 * W.trace.re := by
  have h1 := blockPositive_traceNorm_le hW
  rw [traceNorm_eq_trace_add_two_negPartTrace hW.1] at h1
  linarith

/-- **Corollary 1 (`cor:cas`), Part 3 (CAS Eigenvalue-Ratio Bound):**
    For `2 ≤ m ≤ n`, every density matrix `ρ ∈ D_{m,n}` with
    `λ_1(ρ) ≤ ((m + 1) / (m - 1)) λ_D(ρ)` belongs to `AS_{m,n}`. -/
theorem cas_ratio_isAbsSeparable {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : IsDensityMatrix ρ)
    (hratio : eigDesc hρ.1.isHermitian ⟨0, by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith⟩ ≤
      ((m : ℝ) + 1) / ((m : ℝ) - 1) *
        eigDesc hρ.1.isHermitian ⟨Fintype.card (Fin m × Fin n) - 1, by
          simp only [Fintype.card_prod, Fintype.card_fin]; exact Nat.sub_lt (by nlinarith) Nat.one_pos⟩) :
    IsAbsSeparable ρ := by
  have hD_pos : 0 < Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  haveI : Nonempty (Fin m × Fin n) := Fintype.card_pos_iff.mp hD_pos
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let lmax := eigDesc hρ.1.isHermitian ⟨0, hD_pos⟩
  let lmin := eigDesc hρ.1.isHermitian ⟨Fintype.card (Fin m × Fin n) - 1, Nat.sub_lt hD_pos Nat.one_pos⟩
  have hlmin0 : 0 ≤ lmin := hρ.1.eigenvalues_nonneg _
  have hlmax_ge : lmin ≤ lmax := eigDesc_antitone hρ.1.isHermitian (Nat.zero_le _)
  have hlmax_pos : 0 < lmax := by
    by_contra hle
    have h0 : lmax = 0 := le_antisymm (not_lt.mp hle) (le_trans hlmin0 hlmax_ge)
    have hall : ∀ r, eigDesc hρ.1.isHermitian r = 0 := fun r =>
      le_antisymm (h0 ▸ eigDesc_antitone hρ.1.isHermitian (Nat.zero_le r.1))
        (hρ.1.eigenvalues_nonneg _)
    have hsum : ∑ r, eigDesc hρ.1.isHermitian r = 0 := Finset.sum_eq_zero fun r _ => hall r
    have htr1 : ∑ r, eigDesc hρ.1.isHermitian r = 1 := by
      have h1 : ∑ r, eigDesc hρ.1.isHermitian r = ∑ r, eigAsc hρ.1.isHermitian r :=
        Equiv.sum_comp Fin.revPerm (eigAsc hρ.1.isHermitian)
      rw [h1, sum_eigAsc_eq_sum_eigenvalues, ← trace_re_eq_sum_eigenvalues, hρ.2, Complex.one_re]
    linarith
  let c : ℝ := (lmax + lmin) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let Y : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    (c⁻¹ : ℂ) • (ρ - (c : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ))
  have hY : Y.IsHermitian := by
    ext p q
    simp only [Y, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul, star_mul, star_sub, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
    have hρH := congr_fun (congr_fun hρ.1.isHermitian.eq p) q
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hρH
    rw [hρH]
    by_cases hpq : p = q <;> simp [hpq, Ne.symm, mul_comm]
  have hopY : ∀ U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ →
      opNorm (U * Y * Uᴴ) ≤ 1 / (m : ℝ) := by
    intro U hU
    unfold opNorm
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    obtain ⟨V, hV_mem, hV_eq⟩ : ∃ V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
        V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ ∧
        V = (hρ.1.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) :=
      ⟨hρ.1.isHermitian.eigenvectorUnitary, hρ.1.isHermitian.eigenvectorUnitary.2, rfl⟩
    have hspecY : Y = V * Matrix.diagonal (fun p => ((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c) : ℝ) : ℂ)) * Vᴴ := by
      have hVV : V * Vᴴ = 1 := unitary_mul_conjTranspose hV_mem
      have hρs : ρ = V * Matrix.diagonal (fun p => (hρ.1.isHermitian.eigenvalues p : ℂ)) * Vᴴ := by
        rw [hV_eq]; simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hρ.1.isHermitian.spectral_theorem
      have h1_eq : (c : ℂ) • (1 : Matrix _ _ ℂ) = V * Matrix.diagonal (fun _ => (c : ℂ)) * Vᴴ := by
        have : Matrix.diagonal (fun _ : Fin m × Fin n => (c : ℂ)) = (c : ℂ) • 1 := by
          ext p q; by_cases h : p = q <;> simp [h]
        rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
      calc Y = (c⁻¹ : ℂ) • (ρ - (c : ℂ) • 1) := rfl
        _ = (c⁻¹ : ℂ) • (V * (Matrix.diagonal (fun p => (hρ.1.isHermitian.eigenvalues p : ℂ)) -
              Matrix.diagonal (fun _ => (c : ℂ))) * Vᴴ) := by
              conv_lhs => rw [hρs, h1_eq]
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = V * Matrix.diagonal (fun p => ((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c) : ℝ) : ℂ)) * Vᴴ := by
              have hsmul : (c⁻¹ : ℂ) • (Matrix.diagonal (fun p => (hρ.1.isHermitian.eigenvalues p : ℂ)) -
                  Matrix.diagonal (fun _ => (c : ℂ))) =
                  Matrix.diagonal (fun p => ((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c) : ℝ) : ℂ)) := by
                ext p q; by_cases h : p = q <;>
                  simp [h, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv]
              rw [← Matrix.smul_mul, ← Matrix.mul_smul, hsmul]
    let Q := U * V
    have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := Submonoid.mul_mem _ hU hV_mem
    have hspecSQ : (U * Y * Uᴴ)ᴴ * (U * Y * Uᴴ) =
        Q * Matrix.diagonal (fun p => (((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c)) ^ 2 : ℝ) : ℂ)) * Qᴴ := by
      have hUY : U * Y * Uᴴ = Q * Matrix.diagonal (fun p => ((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c) : ℝ) : ℂ)) * Qᴴ := by
        rw [hspecY]; simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hUY_H : (U * Y * Uᴴ)ᴴ = U * Y * Uᴴ := by
        simp [Matrix.conjTranspose_mul, hY.eq, Matrix.mul_assoc]
      rw [hUY_H, hUY]
      have hQQ : Qᴴ * Q = 1 := unitary_conjTranspose_mul hQ_mem
      calc Q * Matrix.diagonal (fun p => ((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c) : ℝ) : ℂ)) * Qᴴ *
            (Q * Matrix.diagonal (fun p => ((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c) : ℝ) : ℂ)) * Qᴴ)
          = Q * Matrix.diagonal (fun p => ((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c) : ℝ) : ℂ)) *
              (Qᴴ * Q) * Matrix.diagonal (fun p => ((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c) : ℝ) : ℂ)) * Qᴴ := by
              simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal (fun p => ((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c) : ℝ) : ℂ)) *
              Matrix.diagonal (fun p => ((c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c) : ℝ) : ℂ))) * Qᴴ := by
              rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext p; push_cast; ring
    have hsort := eigAsc_eq_sort_of_unitary_diag
      (Matrix.posSemidef_conjTranspose_mul_self (U * Y * Uᴴ)).isHermitian hQ_mem
      (fun p => (c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c)) ^ 2) hspecSQ
    unfold lambdaMax
    rw [Finset.sup'_le_iff]
    intro k _
    let e := Fintype.equivFin (Fin m × Fin n)
    let r := (Tuple.sort ((Matrix.posSemidef_conjTranspose_mul_self (U * Y * Uᴴ)).isHermitian.eigenvalues ∘ e.symm)).symm (e k)
    have hr_eq : (Matrix.posSemidef_conjTranspose_mul_self (U * Y * Uᴴ)).isHermitian.eigenvalues k =
        eigAsc (Matrix.posSemidef_conjTranspose_mul_self (U * Y * Uᴴ)).isHermitian r := by
      simp [eigAsc, e, r]
    rw [hr_eq, hsort]
    let p := e.symm (Tuple.sort ((fun p => (c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c)) ^ 2) ∘ e.symm) r)
    change (c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c)) ^ 2 ≤ (1 / (m : ℝ)) ^ 2
    have hbounds : lmin ≤ hρ.1.isHermitian.eigenvalues p ∧ hρ.1.isHermitian.eigenvalues p ≤ lmax := by
      let r' := (Tuple.sort (hρ.1.isHermitian.eigenvalues ∘ e.symm)).symm (e p)
      have hp_eq : hρ.1.isHermitian.eigenvalues p = eigDesc hρ.1.isHermitian r'.rev := by
        simp [eigDesc, eigAsc, e, r']
      rw [hp_eq]
      exact ⟨eigDesc_antitone hρ.1.isHermitian (Nat.le_sub_one_of_lt r'.rev.2),
        eigDesc_antitone hρ.1.isHermitian (Nat.zero_le _)⟩
    have hratio' : (m : ℝ) * (lmax - lmin) ≤ lmax + lmin := by
      have h1 := (le_div_iff₀ hm1_pos).mp (by
        have : lmax ≤ ((m : ℝ) + 1) * lmin / ((m : ℝ) - 1) := by
          simpa [lmax, lmin, div_mul_eq_mul_div] using hratio
        exact this)
      linarith
    have habs : |hρ.1.isHermitian.eigenvalues p - c| ≤ (lmax - lmin) / 2 := by
      rw [abs_le]; dsimp [c]; constructor <;> linarith
    have habs_le : |c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c)| ≤ 1 / (m : ℝ) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      have h1 : c⁻¹ * |hρ.1.isHermitian.eigenvalues p - c| ≤ c⁻¹ * ((lmax - lmin) / 2) :=
        mul_le_mul_of_nonneg_left habs (inv_pos.mpr hc_pos).le
      refine le_trans h1 ?_
      have h2 : c⁻¹ * ((lmax - lmin) / 2) = (lmax - lmin) / (lmax + lmin) := by
        dsimp [c]; field_simp [hc_pos.ne']
      rw [h2, div_le_div_iff₀ (by linarith) hm_pos]
      linarith
    rw [← sq_abs]
    nlinarith [abs_nonneg (c⁻¹ * (hρ.1.isHermitian.eigenvalues p - c))]
  -- Now prove `∀ U ∈ U(D), U ρ Uᴴ ∈ SEP_{m,n}` via Hahn-Banach duality
  intro U hU
  have hUρH : (U * ρ * Uᴴ).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hρ.1.isHermitian.eq, Matrix.mul_assoc]
  rw [isSeparable_iff_blockPositive_dual hUρH]
  intro W hW
  have hU_rho : U * ρ * Uᴴ = (c : ℂ) • (1 + U * Y * Uᴴ) := by
    have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
    have hρ_eq : ρ = (c : ℂ) • (1 + Y) := by
      ext p q
      simp only [Y, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      field_simp [hc0]; ring
    rw [hρ_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hUU]
  rw [hU_rho, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg hc_pos.le ?_
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, Complex.add_re]
  have hsh := abs_trace_mul_le_traceNorm_mul_opNorm W (U * Y * Uᴴ)
  have htn := blockPositive_traceNorm_le hW
  have hWtr0 : 0 ≤ W.trace.re := by
    have h1 : W.trace.re = ∑ i : Fin m, (block W i i).trace.re := by
      simp [Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
    rw [h1]
    exact Finset.sum_nonneg fun i _ => posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW i)
  have hbound : |(W * (U * Y * Uᴴ)).trace.re| ≤ W.trace.re := by
    calc |(W * (U * Y * Uᴴ)).trace.re| ≤ traceNorm W * opNorm (U * Y * Uᴴ) := hsh
      _ ≤ ((m : ℝ) * W.trace.re) * (1 / (m : ℝ)) :=
          mul_le_mul htn (hopY U hU) (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg m) hWtr0)
      _ = W.trace.re := by field_simp [hm_pos.ne']
  linarith [(abs_le.mp hbound).1]

end Lemma1AndCorollary1

section Theorem1AndLemma2

/-- The `k × k` POVM element `M_i` of Theorem 1:
    `(M_i)_{rs} = √(w_r w_s) ⟨ψ_r | (U_Aᴴ |i⟩⟨i| U_A ⊗ I_n) | ψ_s⟩`. -/
noncomputable def povmElem {m n k : ℕ} (w : Fin k → ℝ)
    (ψ : Fin k → Fin m × Fin n → ℂ) (UA : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun r s =>
    ((Real.sqrt (w r) * Real.sqrt (w s) : ℝ) : ℂ) *
      ∑ a : Fin n,
        star (∑ l : Fin m, UA i l * ψ r (l, a)) *
        (∑ l : Fin m, UA i l * ψ s (l, a))

/-- The `n × k` Gram factor `G_i` with `(G_i)_{a, r} = √(w_r) ((U_A ⊗ I_n) ψ_r)_{i, a}`. -/
noncomputable def povmGramFactor {m n k : ℕ} (w : Fin k → ℝ)
    (ψ : Fin k → Fin m × Fin n → ℂ) (UA : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    Matrix (Fin n) (Fin k) ℂ :=
  Matrix.of fun a r => ((Real.sqrt (w r) : ℝ) : ℂ) * ∑ l : Fin m, UA i l * ψ r (l, a)

lemma povmElem_eq_conjTranspose_mul {m n k : ℕ} (w : Fin k → ℝ)
    (ψ : Fin k → Fin m × Fin n → ℂ) (UA : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    povmElem w ψ UA i = (povmGramFactor w ψ UA i)ᴴ * povmGramFactor w ψ UA i := by
  ext r s
  simp only [povmElem, povmGramFactor, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Complex.star_def, Complex.ofReal_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, Complex.conj_ofReal]; ring

/-- **Theorem 1 (`thm:povm`), Part 1:** Each `M_i` is positive semidefinite. -/
theorem povmElem_posSemidef {m n k : ℕ} (w : Fin k → ℝ)
    (ψ : Fin k → Fin m × Fin n → ℂ) (UA : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    (povmElem w ψ UA i).PosSemidef := by
  rw [povmElem_eq_conjTranspose_mul]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Theorem 1 (`thm:povm`), Part 2:** `∑_i M_i = diag(w_1, ..., w_k)` whenever `w_r ≥ 0` and
    `{ψ_r}` is orthonormal. -/
theorem povmElem_sum_eq_diag {m n k : ℕ} (w : Fin k → ℝ) (hw : ∀ r, 0 ≤ w r)
    (ψ : Fin k → Fin m × Fin n → ℂ)
    (hψ : ∀ r s, star (ψ r) ⬝ᵥ ψ s = if r = s then 1 else 0)
    (UA : Matrix (Fin m) (Fin m) ℂ) (hUA : UA ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    ∑ i : Fin m, povmElem w ψ UA i = Matrix.diagonal (fun r => (w r : ℂ)) := by
  ext r s
  simp only [Matrix.sum_apply, povmElem, Matrix.of_apply, Matrix.diagonal_apply]
  rw [← Finset.mul_sum]
  have hsum_i : ∑ i : Fin m, ∑ a : Fin n,
      star (∑ l : Fin m, UA i l * ψ r (l, a)) * (∑ l : Fin m, UA i l * ψ s (l, a)) =
      star (ψ r) ⬝ᵥ ψ s := by
    rw [Finset.sum_comm]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm : ∑ l₂ : Fin m, ∑ i : Fin m, ∑ l₁ : Fin m,
            star (ψ r (l₁, a)) * star (UA i l₁) * (UA i l₂ * ψ s (l₂, a)) =
        ∑ l₁ : Fin m, ∑ l₂ : Fin m,
            (∑ i : Fin m, star (UA i l₁) * UA i l₂) * (star (ψ r (l₁, a)) * ψ s (l₂, a)) := by
      have h1 : ∀ l₂ : Fin m, ∑ i : Fin m, ∑ l₁ : Fin m,
            star (ψ r (l₁, a)) * star (UA i l₁) * (UA i l₂ * ψ s (l₂, a)) =
          ∑ l₁ : Fin m, (∑ i : Fin m, star (UA i l₁) * UA i l₂) * (star (ψ r (l₁, a)) * ψ s (l₂, a)) := by
        intro l₂
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_eq_single l₁]
    · have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hUA) l₁) l₁
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      rw [h1, one_mul]
    · intro l₂ _ hl₂
      have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hUA) l₁) l₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Ne.symm hl₂, ↓reduceIte] at h1
      rw [h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_i, hψ r s]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, mul_one]
    exact_mod_cast Real.mul_self_sqrt (hw r)
  · simp [hrs]

/-- The `m × m` hollow real symmetric matrix `B(M_1, ..., M_m)` with `B_{ii} = 0` and
    `B_{ij} = √(λ_max(M_j^{1/2} M_i M_j^{1/2}))` for `i ≠ j`. -/
noncomputable def povmBMatrix {m k : ℕ} [Nonempty (Fin k)]
    {M : Fin m → Matrix (Fin k) (Fin k) ℂ} (hM : ∀ i, (M i).PosSemidef) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if i = j then 0
    else Real.sqrt (lambdaMax
      (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hM i) * posSqrt (hM j))).isHermitian)

lemma povmBMatrix_isHermitian {m k : ℕ} [Nonempty (Fin k)]
    {M : Fin m → Matrix (Fin k) (Fin k) ℂ} (hM : ∀ i, (M i).PosSemidef) :
    (povmBMatrix hM).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, povmBMatrix, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    apply congrArg Real.sqrt
    let C := posSqrt (hM j) * posSqrt (hM i)
    have h1 := lambdaMax_mul_conjTranspose_eq C
    have hC1 : C * Cᴴ = (posSqrt (hM i) * posSqrt (hM j))ᴴ * (posSqrt (hM i) * posSqrt (hM j)) := by
      simp only [C, Matrix.conjTranspose_mul, (posSqrt_posSemidef (hM i)).isHermitian.eq,
        (posSqrt_posSemidef (hM j)).isHermitian.eq, Matrix.mul_assoc]
    have hlam_eq : lambdaMax (posSemidef_mul_conjTranspose_self C).isHermitian =
        lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hM i) * posSqrt (hM j))).isHermitian :=
      lambdaMax_congr _ _ hC1
    exact h1.symm.trans hlam_eq

lemma povmBMatrix_trace {m k : ℕ} [Nonempty (Fin k)]
    {M : Fin m → Matrix (Fin k) (Fin k) ℂ} (hM : ∀ i, (M i).PosSemidef) :
    (povmBMatrix hM).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, povmBMatrix]

/-- **Theorem 1 (`thm:povm`), Part 3 (Universal POVM-Matrix Reduction):**
    For `2 ≤ m ≤ n`, `k ≥ 1`, `W ∈ W_{m,n}`, `X = ∑_r w_r |ψ_r⟩⟨ψ_r|` with `w_r ≥ 0` and
    orthonormal `{ψ_r}`, and any `U_A ∈ U(m)`:
    `-Re Tr(W X) ≤ λ_max(B(M_1, ..., M_m)) Tr(W)`. -/
theorem povm_matrix_reduction {m n k : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hW : IsBlockPositive W)
    (w : Fin k → ℝ) (hw : ∀ r, 0 ≤ w r)
    (ψ : Fin k → Fin m × Fin n → ℂ)
    (UA : Matrix (Fin m) (Fin m) ℂ) (hUA : UA ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩;
    haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩;
    -(W * ∑ r : Fin k, (w r : ℂ) • ketbra (ψ r)).trace.re ≤
      realLambdaMax (povmBMatrix_isHermitian (povmElem_posSemidef w ψ UA)) * W.trace.re := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let X : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := ∑ r : Fin k, (w r : ℂ) • ketbra (ψ r)
  change -(W * X).trace.re ≤ _
  let M := povmElem w ψ UA
  let hM := povmElem_posSemidef w ψ UA
  let Uloc : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := kronProd UA 1
  have hUloc : Uloc ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ :=
    kronProd_mem_unitaryGroup hUA (Submonoid.one_mem _)
  let W' : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := Uloc * W * Ulocᴴ
  have hW' : IsBlockPositive W' := by
    refine ⟨by simp [Matrix.IsHermitian, W', Matrix.conjTranspose_mul, hW.1.eq, Matrix.mul_assoc],
      fun x y => ?_⟩
    have h1 : star (tensorVec x y) ⬝ᵥ W'.mulVec (tensorVec x y) =
        star (tensorVec (UAᴴ.mulVec x) y) ⬝ᵥ W.mulVec (tensorVec (UAᴴ.mulVec x) y) := by
      have hv : Ulocᴴ.mulVec (tensorVec x y) = tensorVec (UAᴴ.mulVec x) y := by
        simp [Uloc, kronProd_conjTranspose, kronProd_mulVec_tensorVec]
      rw [← hv]
      have hadj : ∀ (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (u w : Fin m × Fin n → ℂ),
          star u ⬝ᵥ A.mulVec w = star (Aᴴ.mulVec u) ⬝ᵥ w := by
        intro A u w
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      dsimp [W']
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hadj]
    rw [h1]; exact hW.2 _ _
  have hW'_tr : W'.trace.re = W.trace.re := by
    congr 1
    rw [Matrix.trace_mul_comm (Uloc * W) Ulocᴴ, ← Matrix.mul_assoc,
      unitary_conjTranspose_mul hUloc, Matrix.one_mul]
  let X' : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := Uloc * X * Ulocᴴ
  have htr_eq : (W * X).trace = (W' * X').trace := by
    have h1 : Ulocᴴ * Uloc = 1 := unitary_conjTranspose_mul hUloc
    calc (W * X).trace = (Ulocᴴ * (Uloc * (W * X))).trace := by
            rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = (Uloc * (W * X) * Ulocᴴ).trace := Matrix.trace_mul_comm Ulocᴴ _
      _ = (Uloc * W * (Ulocᴴ * Uloc) * X * Ulocᴴ).trace := by
            rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (W' * X').trace := by simp only [W', X', Matrix.mul_assoc]
  -- Block of `X'` at `(i, j)` is `G_i * G_jᴴ`
  let G := povmGramFactor w ψ UA
  have hX'_block : ∀ i j : Fin m, block X' i j = G i * (G j)ᴴ := by
    intro i j
    have hX'_sum : X' = ∑ r : Fin k, (w r : ℂ) • ketbra (Uloc.mulVec (ψ r)) := by
      simp only [X', X, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [ketbra_conj_unitary]
    have hUloc_ψ : ∀ (r : Fin k) (l : Fin m) (a : Fin n),
        Uloc.mulVec (ψ r) (l, a) = ∑ l' : Fin m, UA l l' * ψ r (l', a) := by
      intro r l a
      simp only [Uloc, kronProd, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext a b
    rw [hX'_sum]
    simp only [block, G, povmGramFactor, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, ketbra, vecOuter, Matrix.mul_apply, Matrix.conjTranspose_apply, hUloc_ψ]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hwr : (Real.sqrt (w r) : ℂ) * star (Real.sqrt (w r) : ℂ) = (w r : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt (hw r)
    rw [star_mul, ← hwr]; ring
  -- Block trace expansion: `Re Tr(W' X') = ∑_i Re Tr(W'_{ii} G_i G_iᴴ) + ∑_{i≠j} Re Tr(W'_{ij} G_j G_iᴴ)`
  have htr_blocks : (W' * X').trace.re =
      ∑ i : Fin m, ∑ j : Fin m, (block W' i j * (G j * (G i)ᴴ)).trace.re := by
    have h1 : (W' * X').trace = ∑ i : Fin m, ∑ j : Fin m, (block W' i j * block X' j i).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, block, Matrix.of_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hX'_block j i]
  -- Diagonal terms are nonnegative
  have hdiag_nn : ∀ i : Fin m, 0 ≤ (block W' i i * (G i * (G i)ᴴ)).trace.re := by
    intro i
    have hpsd1 := blockPositive_diag_posSemidef hW' i
    have h1 : (block W' i i * (G i * (G i)ᴴ)).trace =
        ((G i)ᴴ * block W' i i * G i).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (block W' i i * G i) (G i)ᴴ, Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_nonneg fun r _ => ?_
    have hcol : (((G i)ᴴ * block W' i i * G i) r r).re =
        (star (fun a => G i a r) ⬝ᵥ (block W' i i).mulVec (fun a => G i a r)).re := by
      congr 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hcol]
    exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd1).2 _)).1
  -- Off-diagonal bound: `-Re Tr(W'_{ij} G_j G_iᴴ) ≤ √t_i √t_j B_{ij}`
  let t : Fin m → ℝ := fun i => (block W' i i).trace.re
  have ht0 : ∀ i, 0 ≤ t i := fun i => posSemidef_trace_re_nonneg (blockPositive_diag_posSemidef hW' i)
  have ht_sum : ∑ i : Fin m, t i = W.trace.re := by
    rw [← hW'_tr]
    simp [t, Matrix.trace, Matrix.diag, block, Fintype.sum_prod_type, Complex.re_sum]
  have hoff_bound : ∀ i j : Fin m, i ≠ j →
      -(block W' i j * (G j * (G i)ᴴ)).trace.re ≤
      Real.sqrt (t i) * Real.sqrt (t j) * povmBMatrix hM i j := by
    intro i j hij
    have h1 := le_trans (neg_le_abs _)
      (abs_trace_mul_le_traceNorm_mul_sqrt_lambdaMax (block W' i j) (G j * (G i)ᴴ))
    have htn := blockPositive_offdiag_traceNorm_le hW' i j
    rw [Real.sqrt_mul (ht0 i)] at htn
    have hlam_eq : lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (G j * (G i)ᴴ)).isHermitian =
        lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hM i) * posSqrt (hM j))).isHermitian := by
      have hMj : (G j)ᴴ * G j = M j := (povmElem_eq_conjTranspose_mul w ψ UA j).symm
      have hMi : (G i)ᴴ * G i = M i := (povmElem_eq_conjTranspose_mul w ψ UA i).symm
      have hsqMj : posSqrt (hM j) * posSqrt (hM j) = M j := posSqrt_mul_self (hM j)
      have hsqMi : posSqrt (hM i) * posSqrt (hM i) = M i := posSqrt_mul_self (hM i)
      have hH_Mj : (posSqrt (hM j)).IsHermitian := (posSqrt_posSemidef (hM j)).isHermitian
      have hH_Mi : (posSqrt (hM i)).IsHermitian := (posSqrt_posSemidef (hM i)).isHermitian
      have hmat1 : (G j * (G i)ᴴ)ᴴ * (G j * (G i)ᴴ) =
          (G i * posSqrt (hM j)) * (G i * posSqrt (hM j))ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH_Mj.eq,
          Matrix.mul_assoc]
        calc G i * ((G j)ᴴ * (G j * (G i)ᴴ)) = G i * (((G j)ᴴ * G j) * (G i)ᴴ) := by rw [Matrix.mul_assoc]
          _ = G i * (M j * (G i)ᴴ) := by rw [hMj]
          _ = G i * (posSqrt (hM j) * (posSqrt (hM j) * (G i)ᴴ)) := by rw [← hsqMj, Matrix.mul_assoc]
      have hmat2 : (G i * posSqrt (hM j))ᴴ * (G i * posSqrt (hM j)) =
          (posSqrt (hM i) * posSqrt (hM j))ᴴ * (posSqrt (hM i) * posSqrt (hM j)) := by
        simp only [Matrix.conjTranspose_mul, hH_Mj.eq, hH_Mi.eq, Matrix.mul_assoc]
        calc posSqrt (hM j) * ((G i)ᴴ * (G i * posSqrt (hM j)))
            = posSqrt (hM j) * (((G i)ᴴ * G i) * posSqrt (hM j)) := by rw [Matrix.mul_assoc]
          _ = posSqrt (hM j) * (M i * posSqrt (hM j)) := by rw [hMi]
          _ = posSqrt (hM j) * (posSqrt (hM i) * (posSqrt (hM i) * posSqrt (hM j))) := by
                rw [← hsqMi, Matrix.mul_assoc]
      calc lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (G j * (G i)ᴴ)).isHermitian
          = lambdaMax (posSemidef_mul_conjTranspose_self (G i * posSqrt (hM j))).isHermitian :=
              lambdaMax_congr _ _ hmat1
        _ = lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (G i * posSqrt (hM j))).isHermitian :=
              lambdaMax_mul_conjTranspose_eq (G i * posSqrt (hM j))
        _ = lambdaMax (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hM i) * posSqrt (hM j))).isHermitian :=
              lambdaMax_congr _ _ hmat2
    rw [hlam_eq] at h1
    have hBij : povmBMatrix hM i j = Real.sqrt (lambdaMax
        (Matrix.posSemidef_conjTranspose_mul_self (posSqrt (hM i) * posSqrt (hM j))).isHermitian) := by
      simp [povmBMatrix, hij]
    rw [hBij]
    exact le_trans h1 (mul_le_mul_of_nonneg_right htn (Real.sqrt_nonneg _))
  -- Combine diagonal and off-diagonal terms and apply Rayleigh quotient for `B`
  rw [htr_eq, htr_blocks, ← Finset.sum_neg_distrib]
  have hterm : ∀ i : Fin m,
      -(∑ j : Fin m, (block W' i j * (G j * (G i)ᴴ)).trace.re) ≤
      ∑ j : Fin m, Real.sqrt (t i) * Real.sqrt (t j) * povmBMatrix hM i j := by
    intro i
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [povmBMatrix, Matrix.of_apply, ↓reduceIte, mul_zero]
      linarith [hdiag_nn i]
    · exact hoff_bound i j hij
  refine le_trans (Finset.sum_le_sum fun i _ => hterm i) ?_
  let v : Fin m → ℝ := fun i => Real.sqrt (t i)
  have hquad : ∑ i : Fin m, ∑ j : Fin m, Real.sqrt (t i) * Real.sqrt (t j) * povmBMatrix hM i j =
      v ⬝ᵥ (povmBMatrix hM).mulVec v := by
    simp only [v, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hquad]
  have hray := real_rayleigh_le_lambdaMax (povmBMatrix_isHermitian hM) v
  have hv_sq : v ⬝ᵥ v = W.trace.re := by
    rw [← ht_sum]
    simp only [dotProduct, v]
    refine Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (ht0 i)
  rwa [hv_sq] at hray

/-- **Lemma 2 (`lem:hollow`, Zero-Trace Real Symmetric Bound):**
    For `m ≥ 2` and any real symmetric `m × m` matrix `B` with `Tr(B) = 0`,
    `λ_max(B) ≤ √((m - 1) / m) ‖B‖_F`. -/
theorem hollow_symmetric_lambdaMax_le {m : ℕ} (hm : 2 ≤ m)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsHermitian) (htr : B.trace = 0) :
    haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩;
    realLambdaMax hB ≤ Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * Real.sqrt (realFrobNormSq B) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin m)) hB.eigenvalues
  have hlam : realLambdaMax hB = hB.eigenvalues i0 := hi0
  have hsum_eig : ∑ i : Fin m, hB.eigenvalues i = 0 := by
    have h1 := hB.trace_eq_sum_eigenvalues
    simpa [htr] using h1.symm
  have hsum_sq : ∑ i : Fin m, hB.eigenvalues i ^ 2 = realFrobNormSq B := by
    obtain ⟨U, hU_mem, hU_eq⟩ : ∃ U : Matrix (Fin m) (Fin m) ℝ, U ∈ Matrix.unitaryGroup (Fin m) ℝ ∧
        U = (hB.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) :=
      ⟨hB.eigenvectorUnitary, hB.eigenvectorUnitary.2, rfl⟩
    have hspec : B = U * Matrix.diagonal hB.eigenvalues * Uᴴ := by
      rw [hU_eq]; simpa [Matrix.star_eq_conjTranspose] using hB.spectral_theorem
    have hUU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    have hB2 : (B * B).trace = ∑ i : Fin m, hB.eigenvalues i ^ 2 := by
      have h1 : B * B = U * Matrix.diagonal (fun i => hB.eigenvalues i ^ 2) * Uᴴ := by
        calc B * B = (U * Matrix.diagonal hB.eigenvalues * Uᴴ) *
              (U * Matrix.diagonal hB.eigenvalues * Uᴴ) := by rw [← hspec]
          _ = U * Matrix.diagonal hB.eigenvalues * (Uᴴ * U) *
              Matrix.diagonal hB.eigenvalues * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal hB.eigenvalues * Matrix.diagonal hB.eigenvalues) * Uᴴ := by
                rw [hUU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => hB.eigenvalues i ^ 2) * Uᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext i; ring
      rw [h1, Matrix.trace_mul_comm (U * _), ← Matrix.mul_assoc, hUU1, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag]
    rw [← hB2, realFrobNormSq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsym : B j i = B i j := by
      have := congr_fun (congr_fun hB.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hsym, sq]
  let S := Finset.univ.erase i0
  have hS_card : (S.card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    have hm1 : 1 ≤ m := by omega
    rw [Nat.cast_sub hm1, Nat.cast_one]
  have hlam_eq : hB.eigenvalues i0 = - ∑ i ∈ S, hB.eigenvalues i := by
    have hadd := Finset.add_sum_erase Finset.univ hB.eigenvalues (Finset.mem_univ i0)
    linarith
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) (fun i => |hB.eigenvalues i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hcs_sq : (∑ i ∈ S, hB.eigenvalues i) ^ 2 ≤ ((m : ℝ) - 1) * ∑ i ∈ S, hB.eigenvalues i ^ 2 := by
    have habs : |∑ i ∈ S, hB.eigenvalues i| ≤ ∑ i ∈ S, |hB.eigenvalues i| :=
      Finset.abs_sum_le_sum_abs _ _
    have hle : |∑ i ∈ S, hB.eigenvalues i| ≤
        Real.sqrt ((m : ℝ) - 1) * Real.sqrt (∑ i ∈ S, hB.eigenvalues i ^ 2) := by
      rw [← hS_card]; exact le_trans habs hcs
    have h1 : (∑ i ∈ S, hB.eigenvalues i) ^ 2 ≤
        (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (∑ i ∈ S, hB.eigenvalues i ^ 2)) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (∑ i ∈ S, hB.eigenvalues i),
        Real.sqrt_nonneg ((m : ℝ) - 1), Real.sqrt_nonneg (∑ i ∈ S, hB.eigenvalues i ^ 2)]
    rw [mul_pow, Real.sq_sqrt hm1_nn,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1
    exact h1
  have htot_sq : hB.eigenvalues i0 ^ 2 + ∑ i ∈ S, hB.eigenvalues i ^ 2 = realFrobNormSq B := by
    rw [← hsum_sq]
    exact Finset.add_sum_erase Finset.univ (fun i => hB.eigenvalues i ^ 2) (Finset.mem_univ i0)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfinal_sq : hB.eigenvalues i0 ^ 2 ≤ (((m : ℝ) - 1) / (m : ℝ)) * realFrobNormSq B := by
    have hsq_eq : hB.eigenvalues i0 ^ 2 = (∑ i ∈ S, hB.eigenvalues i) ^ 2 := by rw [hlam_eq, neg_sq]
    have hrem : ∑ i ∈ S, hB.eigenvalues i ^ 2 = realFrobNormSq B - hB.eigenvalues i0 ^ 2 := by linarith
    have h1 : hB.eigenvalues i0 ^ 2 ≤ ((m : ℝ) - 1) * (realFrobNormSq B - hB.eigenvalues i0 ^ 2) := by
      rw [← hrem, hsq_eq]; exact hcs_sq
    have h2 : (m : ℝ) * hB.eigenvalues i0 ^ 2 ≤ ((m : ℝ) - 1) * realFrobNormSq B := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    linarith
  rw [hlam, ← Real.sqrt_mul (div_nonneg hm1_nn hm_pos.le)]
  exact Real.le_sqrt_of_sq_le hfinal_sq

end Theorem1AndLemma2

end InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds
