import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrder
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.UnassistedOrder

/-!
# Theorem 2 Block Decomposition: Identifying `J_B_closed`, `J_Eorth_closed`, and `S_blk / X_blk`

Connects the matrix-level BKM metric `deltaJ p ε ε β` in `FourthOrder.lean` directly to:
1. `J_B_closed p ε β` for the receiver `depolRApply p`,
2. `J_Eorth_closed p ε β` for the orthogonal `{2, 3}` environment block, and
3. The parity-split `{0, 1}` environment block `S_1, S_2, F` of Appendix A.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

/-! ### Section 1: General BKM Metric Block & Reindexing Identities -/

lemma bkmMetric_reindex {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : J ≃ I) {X σ : Matrix I I ℂ} (hX : X.IsHermitian) (hσ : IsStrictlyPos σ) :
    bkmMetric (X.submatrix e e) (σ.submatrix e e) = bkmMetric X σ := by
  let U : Matrix J I ℂ := Matrix.of fun j i => if e j = i then 1 else 0
  have hU_mul : ∀ A : Matrix I I ℂ, U * A * Uᴴ = A.submatrix e e := fun A => by
    ext j₁ j₂
    simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  -- Reindex via unitary equivalence on `J`? Use resolvent directly!
  have hXH' : (X.submatrix e e).IsHermitian := by
    ext j₁ j₂; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun hX.eq (e j₁)) (e j₂)
  have hσ' : IsStrictlyPos (σ.submatrix e e) := by
    have hpsd : (σ.submatrix e e).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext j₁ j₂; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
        exact congrFun (congrFun hσ.isHermitian.eq (e j₁)) (e j₂)
      · have hq : star v ⬝ᵥ (σ.submatrix e e).mulVec v =
            star (v ∘ e.symm) ⬝ᵥ σ.mulVec (v ∘ e.symm) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Function.comp_apply]
          rw [← e.sum_comp]; refine Finset.sum_congr rfl fun j₁ _ => ?_
          refine congrArg₂ (· * ·) (by simp) ?_
          rw [← e.sum_comp]; simp
        rw [hq]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ.posSemidef).2 _
    refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
    have hq : star v ⬝ᵥ (σ.submatrix e e).mulVec v =
        star (v ∘ e.symm) ⬝ᵥ σ.mulVec (v ∘ e.symm) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Function.comp_apply]
      rw [← e.sum_comp]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      refine congrArg₂ (· * ·) (by simp) ?_
      rw [← e.sum_comp]; simp
    rw [hq]
    refine isStrictlyPos_quad_pos hσ fun h0 => hv ?_
    ext j; have := congrFun h0 (e j); simpa using this
  rw [bkmMetric_eq_resolvent_integral hXH' hσ', bkmMetric_eq_resolvent_integral hX hσ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hres : posResolvent (σ.submatrix e e) t = (posResolvent σ t).submatrix e e := by
    refine posResolvent_eq_of_mul_right hσ' (Set.mem_Ioi.mp ht).le ?_
    ext j₁ j₂
    have hmul := congrFun (congrFun (posResolvent_mul_right hσ (Set.mem_Ioi.mp ht).le) (e j₁)) (e j₂)
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.submatrix_apply, smul_eq_mul, e.injective.eq_iff] at hmul ⊢
    rw [← hmul]
    rw [← e.sum_comp (fun j => (σ (e j₁) j + ↑t * if e j₁ = j then 1 else 0) * posResolvent σ t j (e j₂))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [e.injective.eq_iff]
  rw [hres]
  have htr : ((X.submatrix e e) * (posResolvent σ t).submatrix e e *
      (X.submatrix e e) * (posResolvent σ t).submatrix e e).trace =
      (X * posResolvent σ t * X * posResolvent σ t).trace := by
    have hsub_mul : ∀ A B : Matrix I I ℂ, A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := fun A B => by
      ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact e.sum_comp (fun j => A (e j₁) j * B j (e j₂))
    rw [hsub_mul, hsub_mul, hsub_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact e.sum_comp (fun i => (X * posResolvent σ t * X * posResolvent σ t) i i)
  rw [htr]

private lemma bkm_resolvent_integrable {I : Type*} [Fintype I] [DecidableEq I]
    {X σ : Matrix I I ℂ} (hX : X.IsHermitian) (hσ : IsStrictlyPos σ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => (X * posResolvent σ t * X * posResolvent σ t).trace.re)
      (Set.Ioi (0 : ℝ)) := by
  have hσH := hσ.isHermitian
  let U : Matrix I I ℂ := hσH.eigenvectorUnitary
  let X' := Uᴴ * X * U
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hσH
  have hX'H : X'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hX.eq, ← Matrix.mul_assoc]
  have htrace : ∀ t : ℝ,
      (X * posResolvent σ t * X * posResolvent σ t).trace.re =
        ∑ j : I, ∑ k : I, Complex.normSq (X' j k) *
          ((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹ := by
    intro t
    let D : Matrix I I ℂ := Matrix.diagonal (fun i => (((hσH.eigenvalues i + t)⁻¹ : ℝ) : ℂ))
    have hres : posResolvent σ t = U * D * Uᴴ := matFunc_eq_of_isHermitian _ hσH
    have hcyc : (X * (U * D * Uᴴ) * X * (U * D * Uᴴ)).trace = (X' * D * X' * D).trace := by
      have h1 : X * (U * D * Uᴴ) * X * (U * D * Uᴴ) = (X * (U * D * Uᴴ) * X * (U * D)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      have h2 : Uᴴ * (X * (U * D * Uᴴ) * X * (U * D)) = X' * D * X' * D := by
        simp only [X', Matrix.mul_assoc]
      rw [h2]
    rw [hres, hcyc]
    have hDmul : ∀ A : Matrix I I ℂ, ∀ i j : I,
        (A * D) i j = A i j * (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ) := fun A i j => by
      simp [D, Matrix.mul_diagonal]
    simp only [Matrix.trace, Matrix.diag]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (X' * D * X' * D) j j = ((X' * D) * (X' * D)) j j by rw [Matrix.mul_assoc]]
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDmul, hDmul]
    have hjk : X' k j = starRingEnd ℂ (X' j k) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hX'H.eq k) j).symm
    rw [hjk]
    have hmul : X' j k * (((hσH.eigenvalues k + t)⁻¹ : ℝ) : ℂ) *
        (starRingEnd ℂ (X' j k) * (((hσH.eigenvalues j + t)⁻¹ : ℝ) : ℂ)) =
        ((Complex.normSq (X' j k) * ((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹ : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.mul_conj, mul_inv]
      ring
    rw [hmul, Complex.ofReal_re]
  rw [show (fun t : ℝ => (X * posResolvent σ t * X * posResolvent σ t).trace.re) =
      (fun t : ℝ => ∑ j : I, ∑ k : I, Complex.normSq (X' j k) *
        ((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹) from funext htrace]
  have hsum_int : ∀ (s : Finset I) (f : I → ℝ → ℝ),
      (∀ i ∈ s, MeasureTheory.IntegrableOn (f i) (Set.Ioi (0 : ℝ))) →
      MeasureTheory.IntegrableOn (fun t => ∑ i ∈ s, f i t) (Set.Ioi (0 : ℝ)) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using MeasureTheory.integrableOn_zero
    | insert a s ha ih =>
      have : (fun t => ∑ i ∈ insert a s, f i t) = (fun t => f a t + ∑ i ∈ s, f i t) := by
        ext t; exact Finset.sum_insert ha
      rw [this]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  refine hsum_int Finset.univ (fun j t => ∑ k : I, Complex.normSq (X' j k) *
      ((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹) fun j _ =>
    hsum_int Finset.univ (fun k t => Complex.normSq (X' j k) *
      ((hσH.eigenvalues j + t) * (hσH.eigenvalues k + t))⁻¹) fun k _ => ?_
  exact (integrableOn_Ioi_inv_mul (hσ.eigenvalues_pos j) (hσ.eigenvalues_pos k)).const_mul _

lemma bkmMetric_fromBlocks_diag {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {X₁ σ₁ : Matrix I I ℂ} {X₂ σ₂ : Matrix J J ℂ}
    (hX₁ : X₁.IsHermitian) (hX₂ : X₂.IsHermitian)
    (hσ₁ : IsStrictlyPos σ₁) (hσ₂ : IsStrictlyPos σ₂) :
    bkmMetric (Matrix.fromBlocks X₁ 0 0 X₂) (Matrix.fromBlocks σ₁ 0 0 σ₂) =
      bkmMetric X₁ σ₁ + bkmMetric X₂ σ₂ := by
  have hXH : (Matrix.fromBlocks X₁ 0 0 X₂).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hX₁.eq, hX₂.eq]
  have hσ : IsStrictlyPos (Matrix.fromBlocks σ₁ 0 0 σ₂) := by
    have hq : ∀ v : I ⊕ J → ℂ,
        star v ⬝ᵥ (Matrix.fromBlocks σ₁ 0 0 σ₂).mulVec v =
          star (v ∘ Sum.inl) ⬝ᵥ σ₁.mulVec (v ∘ Sum.inl) +
          star (v ∘ Sum.inr) ⬝ᵥ σ₂.mulVec (v ∘ Sum.inr) := fun v => by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply, Function.comp_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add]
    have hpsd : (Matrix.fromBlocks σ₁ 0 0 σ₂).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
          hσ₁.isHermitian.eq, hσ₂.isHermitian.eq]
      · rw [hq v]
        exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ₁.posSemidef).2 _)
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ₂.posSemidef).2 _)
    refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
    rw [hq v, Complex.add_re]
    have hnn1 : 0 ≤ (star (v ∘ Sum.inl) ⬝ᵥ σ₁.mulVec (v ∘ Sum.inl)).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ₁.posSemidef).2 _)).1
    have hnn2 : 0 ≤ (star (v ∘ Sum.inr) ⬝ᵥ σ₂.mulVec (v ∘ Sum.inr)).re :=
      (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ₂.posSemidef).2 _)).1
    by_cases h1 : (v ∘ Sum.inl) = 0
    · have h2 : (v ∘ Sum.inr) ≠ 0 := by
        intro h2; apply hv; ext x; cases x with
        | inl i => exact congrFun h1 i
        | inr j => exact congrFun h2 j
      linarith [isStrictlyPos_quad_pos hσ₂ h2]
    · linarith [isStrictlyPos_quad_pos hσ₁ h1]
  rw [bkmMetric_eq_resolvent_integral hXH hσ, bkmMetric_eq_resolvent_integral hX₁ hσ₁,
    bkmMetric_eq_resolvent_integral hX₂ hσ₂]
  have hres : ∀ t : ℝ, 0 ≤ t →
      posResolvent (Matrix.fromBlocks σ₁ 0 0 σ₂) t =
        Matrix.fromBlocks (posResolvent σ₁ t) 0 0 (posResolvent σ₂ t) := fun t ht => by
    refine posResolvent_eq_of_mul_right hσ ht ?_
    have h1 : (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) = Matrix.fromBlocks 1 0 0 1 := by
      ext x y; cases x <;> cases y <;> simp [Matrix.one_apply]
    have hsmul : (t : ℂ) • Matrix.fromBlocks (1 : Matrix I I ℂ) 0 0 (1 : Matrix J J ℂ) =
        Matrix.fromBlocks ((t : ℂ) • 1) 0 0 ((t : ℂ) • 1) := by
      ext x y; cases x <;> cases y <;> simp [Matrix.fromBlocks]
    rw [h1, hsmul, Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
    simp only [add_zero, zero_add, Matrix.mul_zero, Matrix.zero_mul,
      posResolvent_mul_right hσ₁ ht, posResolvent_mul_right hσ₂ ht]
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (Matrix.fromBlocks X₁ 0 0 X₂ * posResolvent (Matrix.fromBlocks σ₁ 0 0 σ₂) t *
        Matrix.fromBlocks X₁ 0 0 X₂ * posResolvent (Matrix.fromBlocks σ₁ 0 0 σ₂) t).trace.re =
      (X₁ * posResolvent σ₁ t * X₁ * posResolvent σ₁ t).trace.re +
      (X₂ * posResolvent σ₂ t * X₂ * posResolvent σ₂ t).trace.re := fun t ht => by
    rw [hres t (Set.mem_Ioi.mp ht).le, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Complex.add_re]
  rw [setIntegral_congr_fun measurableSet_Ioi htr,
    MeasureTheory.integral_add (bkm_resolvent_integrable hX₁ hσ₁)
      (bkm_resolvent_integrable hX₂ hσ₂)]

lemma bkmMetric_smul_both {I : Type*} [Fintype I] [DecidableEq I]
    {c : ℝ} (hc : 0 < c) {X σ : Matrix I I ℂ} (hX : X.IsHermitian) (hσ : IsStrictlyPos σ) :
    bkmMetric ((c : ℂ) • X) ((c : ℂ) • σ) = c * bkmMetric X σ := by
  have hcσ : IsStrictlyPos ((c : ℂ) • σ) := by
    have hcC : (0 : ℂ) ≤ (c : ℂ) := Complex.le_def.mpr ⟨by simpa using hc.le, by simp⟩
    refine isStrictlyPos_of_posSemidef_quad_pos (hσ.posSemidef.smul hcC) fun v hv => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_pos hc (isStrictlyPos_quad_pos hσ hv)
  have hcX : ((c : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
  rw [bkmMetric_eq_resolvent_integral hcX hcσ, bkmMetric_eq_resolvent_integral hX hσ]
  have hres : ∀ t : ℝ, 0 ≤ t → posResolvent ((c : ℂ) • σ) t = ((c⁻¹ : ℝ) : ℂ) • posResolvent σ (c⁻¹ * t) := fun t ht => by
    refine posResolvent_eq_of_mul_right hcσ ht ?_
    have hshift : (c : ℂ) • σ + (t : ℂ) • 1 = (c : ℂ) • (σ + ((c⁻¹ * t : ℝ) : ℂ) • 1) := by
      rw [smul_add, smul_smul, ← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [hshift, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
    exact posResolvent_mul_right hσ (mul_nonneg (inv_nonneg.mpr hc.le) ht)
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (((c : ℂ) • X) * posResolvent ((c : ℂ) • σ) t * ((c : ℂ) • X) * posResolvent ((c : ℂ) • σ) t).trace.re =
      (X * posResolvent σ (c⁻¹ * t) * X * posResolvent σ (c⁻¹ * t)).trace.re := fun t ht => by
    rw [hres t (Set.mem_Ioi.mp ht).le]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have h1 : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one]
    have hprod : ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) *
        (X * posResolvent σ (c⁻¹ * t) * X * posResolvent σ (c⁻¹ * t)).trace))) =
        (X * posResolvent σ (c⁻¹ * t) * X * posResolvent σ (c⁻¹ * t)).trace := by
      have : ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) *
          (X * posResolvent σ (c⁻¹ * t) * X * posResolvent σ (c⁻¹ * t)).trace))) =
          ((c : ℂ) * ((c⁻¹ : ℝ) : ℂ)) * ((c : ℂ) * ((c⁻¹ : ℝ) : ℂ)) *
          (X * posResolvent σ (c⁻¹ * t) * X * posResolvent σ (c⁻¹ * t)).trace := by ring
      rw [this, h1, one_mul, one_mul]
    rw [hprod]
  rw [setIntegral_congr_fun measurableSet_Ioi htr]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u => (X * posResolvent σ u * X * posResolvent σ u).trace.re) (0 : ℝ) (inv_pos.mpr hc)
  simpa [mul_zero, inv_inv] using hsub

/-! ### Section 2: Exact `2 × 2` Bloch BKM Formula & Identification of `J_B_closed`, `J_Eorth_closed` -/

/-- Helper: `c • (I + vz Z + vx X)` is strictly positive when `c > 0` and `vz^2 + vx^2 < 1`. -/
private lemma isStrictlyPos_bloch_xz {c vz vx : ℝ} (hc : 0 < c) (hr : vz ^ 2 + vx ^ 2 < 1) :
    IsStrictlyPos ((c : ℂ) • (pauliI + (vz : ℂ) • pauliZ + (vx : ℂ) • pauliX)) := by
  set B := (c : ℂ) • (pauliI + (vz : ℂ) • pauliZ + (vx : ℂ) • pauliX)
  set r0 := Real.sqrt (vz ^ 2 + vx ^ 2)
  have hr0_nn : 0 ≤ r0 := Real.sqrt_nonneg _
  have hr0_sq : r0 ^ 2 = vz ^ 2 + vx ^ 2 := Real.sq_sqrt (by positivity)
  have hr0_lt : r0 < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hBH : B.IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [B, pauliI, pauliZ, pauliX, Matrix.conjTranspose_apply]
  have hq : ∀ v : Fin 2 → ℂ, (star v ⬝ᵥ B.mulVec v).re =
      c * ((1 + vz) * ‖v 0‖ ^ 2 + (1 - vz) * ‖v 1‖ ^ 2 + 2 * vx * (star (v 0) * v 1).re) := by
    intro v
    have h0 : (star (v 0) * v 0).re = ‖v 0‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h1 : (star (v 1) * v 1).re = ‖v 1‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h01 : (star (v 1) * v 0).re = (star (v 0) * v 1).re := by
      have hs : star (star (v 0) * v 1) = star (v 1) * v 0 := by rw [star_mul', star_star, mul_comm]
      rw [← hs, Complex.star_def, Complex.conj_re]
    have hC : star v ⬝ᵥ B.mulVec v =
        ((c * (1 + vz) : ℝ) : ℂ) * (star (v 0) * v 0) +
        ((c * (1 - vz) : ℝ) : ℂ) * (star (v 1) * v 1) +
        ((c * vx : ℝ) : ℂ) * (star (v 0) * v 1) +
        ((c * vx : ℝ) : ℂ) * (star (v 1) * v 0) := by
      simp only [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, pauliI, pauliZ, pauliX,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    rw [hC]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, h0, h1, h01]
    ring
  have hge : ∀ v : Fin 2 → ℂ, c * (1 - r0) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ (star v ⬝ᵥ B.mulVec v).re := by
    intro v; rw [hq v]
    set x := ‖v 0‖ ^ 2
    set y := ‖v 1‖ ^ 2
    set z := (star (v 0) * v 1).re
    have hx : 0 ≤ x := sq_nonneg _
    have hy : 0 ≤ y := sq_nonneg _
    have hcs : z ^ 2 ≤ x * y := by
      have h1 : |z| ≤ ‖v 0‖ * ‖v 1‖ :=
        (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
      have h2 : z ^ 2 ≤ (‖v 0‖ * ‖v 1‖) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
      simpa only [x, y, mul_pow] using h2
    have h4 : (x - y) ^ 2 + 4 * z ^ 2 ≤ (x + y) ^ 2 := by nlinarith
    have hsq : (vz * (x - y) + 2 * vx * z) ^ 2 ≤ r0 ^ 2 * (x + y) ^ 2 := by
      rw [hr0_sq]
      have hcs2 : (vz * (x - y) + 2 * vx * z) ^ 2 ≤ (vz ^ 2 + vx ^ 2) * ((x - y) ^ 2 + 4 * z ^ 2) := by
        nlinarith [sq_nonneg (vz * (2 * z) - vx * (x - y))]
      exact hcs2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have hlin : -(r0 * (x + y)) ≤ vz * (x - y) + 2 * vx * z := by
      have habs : |vz * (x - y) + 2 * vx * z| ≤ r0 * (x + y) := by
        rw [← abs_of_nonneg (mul_nonneg hr0_nn (add_nonneg hx hy))]
        exact sq_le_sq.mp (by rw [mul_pow]; exact hsq)
      exact (abs_le.mp habs).1
    have hinner : (1 - r0) * (x + y) ≤ (1 + vz) * x + (1 - vz) * y + 2 * vx * z := by linarith
    calc c * (1 - r0) * (x + y) = c * ((1 - r0) * (x + y)) := by ring
      _ ≤ c * ((1 + vz) * x + (1 - vz) * y + 2 * vx * z) := mul_le_mul_of_nonneg_left hinner hc.le
  have hpsd : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hBH, fun v => ?_⟩
    rw [Complex.le_def]
    have him : ∀ v : Fin 2 → ℂ, (star v ⬝ᵥ B.mulVec v).im = 0 := fun v => by
      have hC : star v ⬝ᵥ B.mulVec v =
          ((c * (1 + vz) : ℝ) : ℂ) * (star (v 0) * v 0) +
          ((c * (1 - vz) : ℝ) : ℂ) * (star (v 1) * v 1) +
          ((c * vx : ℝ) : ℂ) * (star (v 0) * v 1 + star (v 1) * v 0) := by
        simp only [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, pauliI, pauliZ, pauliX,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hC]; simp [Complex.add_im, Complex.mul_im]; ring
    exact ⟨by rw [Complex.zero_re]; exact le_trans (mul_nonneg (mul_nonneg hc.le (by linarith)) (by positivity)) (hge v),
      by rw [Complex.zero_im]; exact (him v).symm⟩
  refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
  have hpos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    by_contra hle; push Not at hle
    apply hv; ext i; fin_cases i
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by change ‖v 0‖ ^ 2 = 0; nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]))
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by change ‖v 1‖ ^ 2 = 0; nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]))
  exact lt_of_lt_of_le (mul_pos (mul_pos hc (by linarith)) hpos) (hge v)

/-- Exact closed-form BKM metric on a `2 × 2` real symmetric Bloch state
`B = (1/4)(I + ez Z + ex X)` (`r = √(ez^2 + ex^2) ∈ (0, 1)`) and real symmetric perturbation
`M = M0 I + az Z + ax X`. -/
lemma bkmMetric_two_by_two_bloch {ez ex M0 az ax : ℝ}
    (hr_pos : 0 < Real.sqrt (ez ^ 2 + ex ^ 2)) (hr_lt : Real.sqrt (ez ^ 2 + ex ^ 2) < 1) :
    let r := Real.sqrt (ez ^ 2 + ex ^ 2)
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      ((1 / 4 : ℝ) : ℂ) • (pauliI + (ez : ℂ) • pauliZ + (ex : ℂ) • pauliX)
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      (M0 : ℂ) • pauliI + (az : ℂ) • pauliZ + (ax : ℂ) • pauliX
    let Mpar := (ez * az + ex * ax) / r
    let Mperp := (ex * az - ez * ax) / r
    bkmMetric M B =
      4 * ((2 * (M0 ^ 2 + Mpar ^ 2) - 4 * r * M0 * Mpar) / (1 - r ^ 2) +
        2 * Mperp ^ 2 * psiFn (r ^ 2)) := by
  intro r B M Mpar Mperp
  have hr2 : r ^ 2 = ez ^ 2 + ex ^ 2 := Real.sq_sqrt (by positivity)
  have hlp : 0 < (1 + r) / 4 := by linarith
  have hlm : 0 < (1 - r) / 4 := by linarith
  have hMH : M.IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [M, pauliI, pauliZ, pauliX, Matrix.conjTranspose_apply]
  have hBH : B.IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [B, pauliI, pauliZ, pauliX, Matrix.conjTranspose_apply]
  have hBpos : IsStrictlyPos B :=
    isStrictlyPos_bloch_xz (by norm_num : (0 : ℝ) < 1 / 4) (by nlinarith [hr2])
  rw [bkmMetric_eq_resolvent_integral hMH hBpos]
  -- Explicit 2×2 resolvent `(B + t I)⁻¹`
  have hres : ∀ t : ℝ, 0 ≤ t →
      posResolvent B t =
        ((((((1 + r) / 4 + t) * ((1 - r) / 4 + t))⁻¹ : ℝ) : ℂ)) •
          ((((1 / 4 + t : ℝ) : ℂ)) • pauliI - ((1 / 4 : ℝ) : ℂ) • ((ez : ℂ) • pauliZ + (ex : ℂ) • pauliX)) := by
    intro t ht
    refine posResolvent_eq_of_mul_right hBpos ht ?_
    set D : ℝ := ((1 + r) / 4 + t) * ((1 - r) / 4 + t)
    have hD_pos : 0 < D := mul_pos (by linarith) (by linarith)
    have hD_eq : (1 / 4 + t) ^ 2 - (ez ^ 2 + ex ^ 2) / 16 = D := by
      dsimp only [D]; rw [← hr2]; ring
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [B, pauliI, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two]
    · have hC : (D : ℂ) * (D : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hD_pos.ne')
      have hD_C : ((1 / 4 : ℂ) + (t : ℂ)) ^ 2 - (((ez : ℂ) ^ 2 + (ex : ℂ) ^ 2) / 16) = (D : ℂ) := by
        have h := congrArg (fun x : ℝ => (x : ℂ)) hD_eq
        push_cast at h
        exact h
      push_cast; linear_combination (D : ℂ)⁻¹ * hD_C + hC
    · push_cast; ring
    · push_cast; ring
    · have hC : (D : ℂ) * (D : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hD_pos.ne')
      have hD_C : ((1 / 4 : ℂ) + (t : ℂ)) ^ 2 - (((ez : ℂ) ^ 2 + (ex : ℂ) ^ 2) / 16) = (D : ℂ) := by
        have h := congrArg (fun x : ℝ => (x : ℂ)) hD_eq
        push_cast at h
        exact h
      push_cast; linear_combination (D : ℂ)⁻¹ * hD_C + hC
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (M * posResolvent B t * M * posResolvent B t).trace.re =
        (M0 + Mpar) ^ 2 * (((1 + r) / 4 + t) * ((1 + r) / 4 + t))⁻¹ +
        (M0 - Mpar) ^ 2 * (((1 - r) / 4 + t) * ((1 - r) / 4 + t))⁻¹ +
        2 * Mperp ^ 2 * (((1 + r) / 4 + t) * ((1 - r) / 4 + t))⁻¹ := by
    intro t ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [hres t ht0]
    set lp := (1 + r) / 4 + t
    set lm := (1 - r) / 4 + t
    have hlp_ne : lp ≠ 0 := by dsimp [lp]; linarith
    have hlm_ne : lm ≠ 0 := by dsimp [lm]; linarith
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hstep : (M * (((lp * lm)⁻¹ : ℝ) : ℂ) • ((((1 / 4 + t : ℝ) : ℂ)) • pauliI -
        ((1 / 4 : ℝ) : ℂ) • ((ez : ℂ) • pauliZ + (ex : ℂ) • pauliX)) *
        M * (((lp * lm)⁻¹ : ℝ) : ℂ) • ((((1 / 4 + t : ℝ) : ℂ)) • pauliI -
        ((1 / 4 : ℝ) : ℂ) • ((ez : ℂ) • pauliZ + (ex : ℂ) • pauliX))).trace.re =
        (2 * (1 / 4 + t) ^ 2 * (M0 ^ 2 + az ^ 2 + ax ^ 2) -
          2 * (1 / 4 + t) * M0 * (ez * az + ex * ax) +
          (1 / 8) * ((ez * az + ex * ax) ^ 2 - (ex * az - ez * ax) ^ 2 + (ez ^ 2 + ex ^ 2) * M0 ^ 2)) /
          (lp * lm) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, M, pauliI, pauliZ,
        pauliX, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, zero_mul, add_zero,
        zero_add, mul_one, one_mul]
      rw [← Complex.ofReal_re ((2 * (1 / 4 + t) ^ 2 * (M0 ^ 2 + az ^ 2 + ax ^ 2) -
          2 * (1 / 4 + t) * M0 * (ez * az + ex * ax) +
          (1 / 8) * ((ez * az + ex * ax) ^ 2 - (ex * az - ez * ax) ^ 2 + (ez ^ 2 + ex ^ 2) * M0 ^ 2)) /
          (lp * lm) ^ 2)]
      congr 1; push_cast; field_simp [hlp_ne, hlm_ne]; ring
    rw [hstep]
    have hpar_perp : Mpar ^ 2 + Mperp ^ 2 = az ^ 2 + ax ^ 2 := by
      dsimp only [Mpar, Mperp]; field_simp [hr_ne]; rw [hr2]; ring
    have hpar_mul : ez * az + ex * ax = r * Mpar := by
      dsimp only [Mpar]; field_simp [hr_ne]
    have hperp_mul : ex * az - ez * ax = r * Mperp := by
      dsimp only [Mperp]; field_simp [hr_ne]
    have hsum_sq : M0 ^ 2 + az ^ 2 + ax ^ 2 = M0 ^ 2 + (Mpar ^ 2 + Mperp ^ 2) := by linarith
    rw [hsum_sq, hpar_mul, hperp_mul, ← hr2]
    field_simp [hlp_ne, hlm_ne]
    dsimp only [lp, lm]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi htr]
  have hi1 := (integrableOn_Ioi_inv_mul hlp hlp).const_mul ((M0 + Mpar) ^ 2)
  have hi2 := (integrableOn_Ioi_inv_mul hlm hlm).const_mul ((M0 - Mpar) ^ 2)
  have hi3 := (integrableOn_Ioi_inv_mul hlp hlm).const_mul (2 * Mperp ^ 2)
  have hi12 : IntegrableOn (fun t : ℝ =>
      (M0 + Mpar) ^ 2 * (((1 + r) / 4 + t) * ((1 + r) / 4 + t))⁻¹ +
      (M0 - Mpar) ^ 2 * (((1 - r) / 4 + t) * ((1 - r) / 4 + t))⁻¹) (Set.Ioi 0) := hi1.add hi2
  rw [MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_add hi1 hi2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_Ioi_inv_mul_eq_inv_logMean hlp hlp,
    integral_Ioi_inv_mul_eq_inv_logMean hlm hlm, integral_Ioi_inv_mul_eq_inv_logMean hlp hlm,
    logMean_self, logMean_self, logMean_eq_div_psiFn hlp hlm]
  have hsum : (1 + r) / 4 + (1 - r) / 4 = 1 / 2 := by ring
  have hdiff : ((1 + r) / 4 - (1 - r) / 4) / ((1 + r) / 4 + (1 - r) / 4) = r := by ring
  rw [hdiff, hsum]
  have h1pr : 1 + r ≠ 0 := by linarith
  have h1mr : 1 - r ≠ 0 := by linarith
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp [hlp.ne', hlm.ne', h1pr, h1mr, h1r]
  ring


/-- Helper: block-diagonal matrix `fromBlocks S₁ 0 0 S₂` is strictly positive if `S₁, S₂` are. -/
lemma isStrictlyPos_fromBlocks_diag {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] {S₁ : Matrix I₁ I₁ ℂ} {S₂ : Matrix I₂ I₂ ℂ}
    (h1 : IsStrictlyPos S₁) (h2 : IsStrictlyPos S₂) :
    IsStrictlyPos (Matrix.fromBlocks S₁ 0 0 S₂) := by
  have hq : ∀ v : I₁ ⊕ I₂ → ℂ,
      star v ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂).mulVec v =
        star (v ∘ Sum.inl) ⬝ᵥ S₁.mulVec (v ∘ Sum.inl) +
        star (v ∘ Sum.inr) ⬝ᵥ S₂.mulVec (v ∘ Sum.inr) := fun v => by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply, Function.comp_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hpsd : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      h1.isHermitian.eq, h2.isHermitian.eq], fun v => ?_⟩
    rw [hq v]
    exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h1.posSemidef).2 _)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h2.posSemidef).2 _)
  refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
  rw [hq v, Complex.add_re]
  have hre1 : 0 ≤ (star (v ∘ Sum.inl) ⬝ᵥ S₁.mulVec (v ∘ Sum.inl)).re :=
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h1.posSemidef).2 (v ∘ Sum.inl))).1
  have hre2 : 0 ≤ (star (v ∘ Sum.inr) ⬝ᵥ S₂.mulVec (v ∘ Sum.inr)).re :=
    (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h2.posSemidef).2 (v ∘ Sum.inr))).1
  by_cases ha : (v ∘ Sum.inl) = 0
  · have hb : (v ∘ Sum.inr) ≠ 0 := by
      intro hb; apply hv; ext x; cases x with | inl i => exact congrFun ha i | inr j => exact congrFun hb j
    linarith [isStrictlyPos_quad_pos h2 hb]
  · linarith [isStrictlyPos_quad_pos h1 ha]

/-- Helper: reindexing a strictly positive matrix preserves strict positivity. -/
lemma isStrictlyPos_reindex {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : J ≃ I) {S : Matrix I I ℂ} (hS : IsStrictlyPos S) :
    IsStrictlyPos (S.submatrix e e) := by
  have hq : ∀ v : J → ℂ,
      star v ⬝ᵥ (S.submatrix e e).mulVec v = star (v ∘ e.symm) ⬝ᵥ S.mulVec (v ∘ e.symm) := fun v => by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Function.comp_apply]
    rw [← e.sum_comp]; refine Finset.sum_congr rfl fun j₁ _ => ?_
    simp only [e.symm_apply_apply]; congr 1; rw [← e.sum_comp]; simp
  have hpsd : (S.submatrix e e).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]; exact congrFun (congrFun hS.isHermitian.eq _) _,
      fun v => by rw [hq v]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS.posSemidef).2 _⟩
  refine isStrictlyPos_of_posSemidef_quad_pos hpsd fun v hv => ?_
  rw [hq v]; refine isStrictlyPos_quad_pos hS fun h0 => hv ?_
  ext a; have := congrFun h0 (e a); simpa using this

set_option maxHeartbeats 400000 in
/-- **Identification of Receiver BKM with `J_B_closed`**:
For `p ∈ (0, 3/4)`, `ε > 0` with `ε * √(1 + η^2) < 1`, and `β : ℝ`:
`bkmMetric (depolRApply p (X_Eps ε ε β)) (depolRApply p (sigmaEps ε ε)) = J_B_closed p ε β`. -/
theorem bkm_depolR_eq_JB_closed {p ε : ℝ} (hp : p < 3 / 4) (hε : 0 < ε)
    (hr_lt : Real.sqrt (ε ^ 2 + depolEta p ^ 2 * ε ^ 2) < 1) (β : ℝ) :
    bkmMetric (depolRApply p (X_Eps ε ε β)) (depolRApply p (sigmaEps ε ε)) =
      J_B_closed p ε β := by
  set η := depolEta p
  have hη : 0 < η := by unfold η depolEta; linarith
  have hr_pos : 0 < Real.sqrt (ε ^ 2 + (η * ε) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr_lt' : Real.sqrt (ε ^ 2 + (η * ε) ^ 2) < 1 := by
    convert hr_lt using 2; ring
  -- Conjugate by `1 ⊗ H` (Hadamard on A) to block-diagonalize into `B_+ ⊕ B_-`
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![c, c; c, -c]
  have hc2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hHH : Hᴴ = H := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [H, c, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  have hH_u : H * Hᴴ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [H, c, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal]
    · ring_nf; rw [hc2]; norm_num
    · ring_nf; rw [hc2]; norm_num
  have hH_u' : Hᴴ * H = 1 := by rwa [hHH] at hH_u ⊢
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliI ⊗ₖ H
  have hI_H : pauliIᴴ = pauliI := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliI, Matrix.conjTranspose_apply]
  have hI_u : pauliI * pauliIᴴ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauliI, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hUH : Uᴴ = U := by dsimp only [U]; rw [Matrix.conjTranspose_kronecker, hI_H, hHH]
  have hUU : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hH_u, hI_u]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩; fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [Matrix.kroneckerMap_apply]
  have hU'U : Uᴴ * U = 1 := by rwa [hUH] at hUU ⊢
  have hHIH : H * pauliI * Hᴴ = pauliI := by
    have h1 : pauliI = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliI]
    rw [h1, Matrix.mul_one, hH_u]
  have hHXH : H * pauliX * Hᴴ = pauliZ := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [H, c, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      ring_nf <;> simp [hc2] <;> norm_num
  have hdep_S : depolRApply p (sigmaEps ε ε) =
      ((1 / 4 : ℝ) : ℂ) • (pauliI ⊗ₖ pauliI + (ε : ℂ) • (pauliZ ⊗ₖ pauliI) + ((η * ε : ℝ) : ℂ) • (pauliX ⊗ₖ pauliX)) := by
    ext ⟨r1, a1⟩ ⟨r2, a2⟩
    fin_cases r1 <;> fin_cases a1 <;> fin_cases r2 <;> fin_cases a2 <;>
      simp [depolRApply, sigmaEps, pauliI, pauliZ, pauliX, η, depolEta, Matrix.kroneckerMap_apply] <;>
      push_cast <;> ring
  have hdep_X : depolRApply p (X_Eps ε ε β) =
      ((1 / 2 : ℝ) : ℂ) • (pauliX ⊗ₖ pauliI + ((η * ε : ℝ) : ℂ) • (pauliI ⊗ₖ pauliX) + ((η * β * ε ^ 2 : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliX)) := by
    ext ⟨r1, a1⟩ ⟨r2, a2⟩
    fin_cases r1 <;> fin_cases a1 <;> fin_cases r2 <;> fin_cases a2 <;>
      simp [depolRApply, X_Eps, pauliI, pauliZ, pauliX, η, depolEta, Matrix.kroneckerMap_apply] <;>
      push_cast <;> ring
  have hU_kron : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), U * (A ⊗ₖ B) * Uᴴ = A ⊗ₖ (H * B * Hᴴ) := fun A B => by
    dsimp only [U]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hI_H]
    have h1 : pauliI * A * pauliI = A := by
      have hi : pauliI = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [pauliI]
      rw [hi, Matrix.one_mul, Matrix.mul_one]
    rw [h1]
  have hUS_eq : U * depolRApply p (sigmaEps ε ε) * Uᴴ =
      ((1 / 4 : ℝ) : ℂ) • (pauliI ⊗ₖ pauliI + (ε : ℂ) • (pauliZ ⊗ₖ pauliI) + ((η * ε : ℝ) : ℂ) • (pauliX ⊗ₖ pauliZ)) := by
    rw [hdep_S, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hU_kron, hU_kron, hU_kron, hHIH, hHXH]
  have hUX_eq : U * depolRApply p (X_Eps ε ε β) * Uᴴ =
      ((1 / 2 : ℝ) : ℂ) • (pauliX ⊗ₖ pauliI + ((η * ε : ℝ) : ℂ) • (pauliI ⊗ₖ pauliZ) + ((η * β * ε ^ 2 : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliZ)) := by
    rw [hdep_X, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hU_kron, hU_kron, hU_kron, hHIH, hHXH]
  let Bplus : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / 4 : ℝ) : ℂ) • (pauliI + (ε : ℂ) • pauliZ + ((η * ε : ℝ) : ℂ) • pauliX)
  let Bminus : Matrix (Fin 2) (Fin 2) ℂ :=
    ((1 / 4 : ℝ) : ℂ) • (pauliI + (ε : ℂ) • pauliZ + ((-(η * ε) : ℝ) : ℂ) • pauliX)
  let Mplus : Matrix (Fin 2) (Fin 2) ℂ :=
    ((η * ε / 2 : ℝ) : ℂ) • pauliI + ((η * β * ε ^ 2 / 2 : ℝ) : ℂ) • pauliZ + ((1 / 2 : ℝ) : ℂ) • pauliX
  let Mminus : Matrix (Fin 2) (Fin 2) ℂ :=
    ((-(η * ε / 2) : ℝ) : ℂ) • pauliI + ((-(η * β * ε ^ 2 / 2) : ℝ) : ℂ) • pauliZ + ((1 / 2 : ℝ) : ℂ) • pauliX
  -- Reindex `Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2` by `inl r ↦ (r, 0)`, `inr r ↦ (r, 1)`
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 :=
    { toFun := fun x => match x with | Sum.inl r => (r, 0) | Sum.inr r => (r, 1)
      invFun := fun ⟨r, a⟩ => if a = 0 then Sum.inl r else Sum.inr r
      left_inv := fun x => by cases x <;> simp
      right_inv := fun ⟨r, a⟩ => by fin_cases a <;> simp }
  have hS_conj : (U * depolRApply p (sigmaEps ε ε) * Uᴴ).submatrix e e =
      Matrix.fromBlocks Bplus 0 0 Bminus := by
    rw [hUS_eq]; ext x y
    rcases x with r1 | r1 <;> rcases y with r2 | r2 <;> fin_cases r1 <;> fin_cases r2 <;>
      simp [e, Bplus, Bminus, pauliI, pauliX, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply] <;>
      push_cast <;> ring
  have hX_conj : (U * depolRApply p (X_Eps ε ε β) * Uᴴ).submatrix e e =
      Matrix.fromBlocks Mplus 0 0 Mminus := by
    rw [hUX_eq]; ext x y
    rcases x with r1 | r1 <;> rcases y with r2 | r2 <;> fin_cases r1 <;> fin_cases r2 <;>
      simp [e, Mplus, Mminus, pauliI, pauliX, pauliZ, Matrix.submatrix_apply, Matrix.kroneckerMap_apply] <;>
      push_cast <;> ring
  -- `Bplus` and `Bminus` are strictly positive (from `bkmMetric_two_by_two_bloch` setup), and `Mplus, Mminus` Hermitian
  have hBp_pos : IsStrictlyPos Bplus := by
    have h1 : ε ^ 2 + (η * ε) ^ 2 < 1 := by
      have h := (Real.sqrt_lt' zero_lt_one).mp hr_lt'
      linarith
    exact isStrictlyPos_bloch_xz (by norm_num : (0 : ℝ) < 1 / 4) h1
  have hZ_B : pauliZ * Bplus * pauliZᴴ = Bminus := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Bplus, Bminus, pauliI, pauliZ, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring
  have hZ_M : pauliZ * Mplus * pauliZᴴ = -Mminus := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Mplus, Mminus, pauliI, pauliZ, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring
  have hZ_u : pauliZ * pauliZᴴ = 1 := by rw [pauliZ_isHermitian.eq]; exact pauliMat_mul_self 3
  have hZ_u' : pauliZᴴ * pauliZ = 1 := by rw [pauliZ_isHermitian.eq]; exact pauliMat_mul_self 3
  have hBm_pos : IsStrictlyPos Bminus := by
    rw [← hZ_B]; exact isStrictlyPos_unitary_conj hBp_pos hZ_u
  have hMpH : Mplus.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Mplus, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hI_H, pauliZ_isHermitian.eq, pauliX_isHermitian.eq]
  have hMmH : Mminus.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Mminus, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hI_H, pauliZ_isHermitian.eq, pauliX_isHermitian.eq]
  have h_eq_blocks : bkmMetric Mminus Bminus = bkmMetric Mplus Bplus := by
    have h1 := bkmMetric_unitary_conj hMpH hBp_pos hZ_u hZ_u'
    rw [hZ_B, hZ_M] at h1
    have hneg : bkmMetric (-Mminus) Bminus = bkmMetric Mminus Bminus := by
      have hsm := bkmMetric_smul_left (-1 : ℝ) Mminus Bminus
      simpa using hsm
    linarith
  have hS_pos : IsStrictlyPos (depolRApply p (sigmaEps ε ε)) := by
    have hblk_pos : IsStrictlyPos (Matrix.fromBlocks Bplus 0 0 Bminus) :=
      isStrictlyPos_fromBlocks_diag hBp_pos hBm_pos
    have hU_pos : IsStrictlyPos (U * depolRApply p (sigmaEps ε ε) * Uᴴ) := by
      have hsub : U * depolRApply p (sigmaEps ε ε) * Uᴴ = (Matrix.fromBlocks Bplus 0 0 Bminus).submatrix e.symm e.symm := by
        rw [← hS_conj]; ext a b; simp [Matrix.submatrix_apply]
      rw [hsub]
      exact isStrictlyPos_reindex e.symm hblk_pos
    have hrec : depolRApply p (sigmaEps ε ε) = Uᴴ * (U * depolRApply p (sigmaEps ε ε) * Uᴴ) * U := by
      calc depolRApply p (sigmaEps ε ε) = (Uᴴ * U) * depolRApply p (sigmaEps ε ε) * (Uᴴ * U) := by
            rw [hU'U, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * depolRApply p (sigmaEps ε ε) * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    have hU_pos' : IsStrictlyPos (U * depolRApply p (sigmaEps ε ε) * U) := by
      rw [hUH] at hU_pos; exact hU_pos
    rw [hrec, hUH]
    have hconj := isStrictlyPos_unitary_conj hU_pos' hUU
    rw [hUH] at hconj; exact hconj
  have hX_H : (depolRApply p (X_Eps ε ε β)).IsHermitian := by
    have hUX : U * depolRApply p (X_Eps ε ε β) * Uᴴ = (Matrix.fromBlocks Mplus 0 0 Mminus).submatrix e.symm e.symm := by
      rw [← hX_conj]; ext a b; simp [Matrix.submatrix_apply]
    have hUXH : (U * depolRApply p (X_Eps ε ε β) * Uᴴ).IsHermitian := by
      rw [hUX]; ext a b; simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
      have hblkH : (Matrix.fromBlocks Mplus 0 0 Mminus).IsHermitian := by
        simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, hMpH.eq, hMmH.eq]
      exact congrFun (congrFun hblkH.eq _) _
    have hrec : depolRApply p (X_Eps ε ε β) = Uᴴ * (U * depolRApply p (X_Eps ε ε β) * Uᴴ) * U := by
      calc depolRApply p (X_Eps ε ε β) = (Uᴴ * U) * depolRApply p (X_Eps ε ε β) * (Uᴴ * U) := by
            rw [hU'U, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * depolRApply p (X_Eps ε ε β) * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    rw [Matrix.IsHermitian]
    calc (depolRApply p (X_Eps ε ε β))ᴴ
        = (Uᴴ * (U * depolRApply p (X_Eps ε ε β) * Uᴴ) * U)ᴴ := by rw [← hrec]
      _ = Uᴴ * (U * depolRApply p (X_Eps ε ε β) * Uᴴ)ᴴ * U := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * (U * depolRApply p (X_Eps ε ε β) * Uᴴ) * U := by rw [hUXH.eq]
      _ = depolRApply p (X_Eps ε ε β) := hrec.symm
  have hUX_H : (U * depolRApply p (X_Eps ε ε β) * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hX_H.eq, ← Matrix.mul_assoc]
  have hUS_pos : IsStrictlyPos (U * depolRApply p (sigmaEps ε ε) * Uᴴ) :=
    isStrictlyPos_unitary_conj hS_pos hUU
  rw [← bkmMetric_unitary_conj hX_H hS_pos hUU hU'U, ← bkmMetric_reindex e hUX_H hUS_pos,
    hS_conj, hX_conj, bkmMetric_fromBlocks_diag hMpH hMmH hBp_pos hBm_pos, h_eq_blocks]
  have hval := bkmMetric_two_by_two_bloch (ez := ε) (ex := η * ε) (M0 := η * ε / 2)
    (az := η * β * ε ^ 2 / 2) (ax := 1 / 2) hr_pos hr_lt'
  dsimp only at hval
  change bkmMetric Mplus Bplus + bkmMetric Mplus Bplus = J_B_closed p ε β
  rw [hval]
  unfold J_B_closed; dsimp only
  have hr_eq : Real.sqrt (ε ^ 2 + (η * ε) ^ 2) = Real.sqrt (ε ^ 2 + depolEta p ^ 2 * ε ^ 2) :=
    congrArg Real.sqrt (by change ε ^ 2 + (depolEta p * ε) ^ 2 = _; ring)
  have hpar : (ε * (η * β * ε ^ 2 / 2) + η * ε * (1 / 2)) / Real.sqrt (ε ^ 2 + (η * ε) ^ 2) =
      η * ε * (1 + β * ε ^ 2) / (2 * Real.sqrt (ε ^ 2 + (η * ε) ^ 2)) := by ring
  have hperp : ((η * ε * (η * β * ε ^ 2 / 2) - ε * (1 / 2)) / Real.sqrt (ε ^ 2 + (η * ε) ^ 2)) ^ 2 =
      (ε * (1 - η ^ 2 * β * ε ^ 2) / (2 * Real.sqrt (ε ^ 2 + (η * ε) ^ 2))) ^ 2 := by ring
  rw [hpar, hperp, hr_eq]
  generalize Real.sqrt (ε ^ 2 + depolEta p ^ 2 * ε ^ 2) = R
  have hη_eq : η = depolEta p := rfl
  rw [hη_eq]; ring

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
