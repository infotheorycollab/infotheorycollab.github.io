import Mathlib
import InfoTheory.PaperProofs.RisConnectivitySupport.Defs
import InfoTheory.PaperProofs.RisConnectivitySupport.BinaryRank
import InfoTheory.PaperProofs.RisConnectivitySupport.UniformLoss

/-!
# Surface Action Forcing for Theorem 2 (Section IV-A)

This module proves the first reduction of Theorem 2 (`universal_eq_iff_surfaceApprox`),
together with the active-block spectral bound and equality characterization
(`active_block_bound_and_eq`, `unitary_action_eq_of_block_norm`, `capObj_block_embed`).
-/

open scoped Matrix ComplexOrder InnerProductSpace
open Matrix Classical

namespace InfoTheory.PaperProofs.RisConnectivity

attribute [local instance] Complex.partialOrder

/-! ### Part 1: Basic linear algebra & matrix continuity helpers -/

/-- Convenience wrapper around `exists_psd_sqrt`: every PSD matrix `Q` factors as `Rᴴ * R`. -/
lemma psd_sqrt_factor {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ, Q = Rᴴ * R := by
  have htr_nn : 0 ≤ (Q.trace).re := by
    rw [Matrix.trace, Complex.re_sum]
    apply Finset.sum_nonneg; intro i _
    have h0 : (0 : ℂ) ≤ Q i i := by
      have := hQ.2 (Finsupp.single i 1)
      simpa [Finsupp.sum_single_index] using this
    exact (Complex.le_def.mp h0).1
  obtain ⟨R, hRh, hRR, _⟩ := exists_psd_sqrt hQ le_rfl htr_nn
  exact ⟨R, by rw [hRh, hRR]⟩

lemma psd_diag_re_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.PosSemidef) (i : Fin n) :
    0 ≤ (Q i i).re := by
  have h0 : (0 : ℂ) ≤ Q i i := by
    have := hQ.2 (Finsupp.single i 1)
    simpa [Finsupp.sum_single_index] using this
  exact (Complex.le_def.mp h0).1

/-- General-index version of `rank_ge_iff_exists_submatrix_det_ne_zero`. -/
lemma rank_ge_iff_exists_submatrix_det_ne_zero' {α β K : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Field K]
    (A : Matrix α β K) (r : ℕ) :
    r ≤ A.rank ↔ ∃ (rowIdx : Fin r → α) (colIdx : Fin r → β),
      (A.submatrix rowIdx colIdx).det ≠ 0 := by
  let eα := Fintype.equivFin α
  let eβ := Fintype.equivFin β
  let A' : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card β)) K := A.submatrix eα.symm eβ.symm
  have hrank : A'.rank = A.rank := by
    have h1 : A'.mulVecLin =
        (LinearEquiv.funCongrLeft K K eα.symm).toLinearMap.comp
          (A.mulVecLin.comp (LinearEquiv.funCongrLeft K K eβ).toLinearMap) := by
      apply LinearMap.ext; intro v; ext i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply,
        LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, A',
        Matrix.submatrix_apply]
      rw [← Equiv.sum_comp eβ.symm (fun b => A (eα.symm i) b * v (eβ b))]
      apply Finset.sum_congr rfl; intro j _
      simp
    change Module.finrank K (LinearMap.range A'.mulVecLin) =
      Module.finrank K (LinearMap.range A.mulVecLin)
    rw [h1, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact LinearEquiv.finrank_map_eq _ _
  rw [← hrank, rank_ge_iff_exists_submatrix_det_ne_zero A' r]
  constructor
  · rintro ⟨rowIdx, colIdx, hdet⟩
    refine ⟨eα.symm ∘ rowIdx, eβ.symm ∘ colIdx, ?_⟩
    simpa [A', Matrix.submatrix_submatrix] using hdet
  · rintro ⟨rowIdx, colIdx, hdet⟩
    have hrow_inj : Function.Injective rowIdx := by
      intro i₁ i₂ h
      by_contra hne
      apply hdet
      exact Matrix.det_zero_of_row_eq hne (by ext j; simp [h])
    have hcol_inj : Function.Injective colIdx := by
      intro j₁ j₂ h
      by_contra hne
      apply hdet
      exact Matrix.det_zero_of_column_eq hne (fun i => by simp [h])
    refine ⟨⟨eα ∘ rowIdx, eα.injective.comp hrow_inj⟩, ⟨eβ ∘ colIdx, eβ.injective.comp hcol_inj⟩, ?_⟩
    have hsub : A'.submatrix (eα ∘ rowIdx) (eβ ∘ colIdx) = A.submatrix rowIdx colIdx := by
      ext i j; simp [A']
    simpa [hsub] using hdet

lemma q_rig_add_one_eq_min {N M N_R : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) (hNR : 1 ≤ N_R) :
    q_rig N M N_R + 1 = min N (2 * min (D_dim M N_R) N) := by
  unfold q_rig D_dim
  omega

lemma opNorm_le_sum_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    opNorm A ≤ ∑ i, ∑ j, ‖A i j‖ := by
  refine (opNorm_le_iff A (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)).mpr ?_
  intro x
  calc ‖A.toEuclideanLin x‖
      = Real.sqrt (∑ i, ‖(A.toEuclideanLin x).ofLp i‖ ^ 2) := by
          rw [EuclideanSpace.norm_eq]
    _ ≤ ∑ i, ‖(A.toEuclideanLin x).ofLp i‖ := by
          have h1 : ∑ i, ‖(A.toEuclideanLin x).ofLp i‖ ^ 2 ≤
              (∑ i, ‖(A.toEuclideanLin x).ofLp i‖) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
          calc Real.sqrt (∑ i, ‖(A.toEuclideanLin x).ofLp i‖ ^ 2)
              ≤ Real.sqrt ((∑ i, ‖(A.toEuclideanLin x).ofLp i‖) ^ 2) := Real.sqrt_le_sqrt h1
            _ = ∑ i, ‖(A.toEuclideanLin x).ofLp i‖ :=
                Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * ‖x‖ := by
          apply Finset.sum_le_sum; intro i _
          rw [congrFun (toEuclideanLin_ofLp A x) i, Matrix.mulVec, dotProduct]
          calc ‖∑ j, A i j * x.ofLp j‖
              ≤ ∑ j, ‖A i j * x.ofLp j‖ := norm_sum_le _ _
            _ = ∑ j, ‖A i j‖ * ‖x.ofLp j‖ := by simp only [norm_mul]
            _ ≤ ∑ j, ‖A i j‖ * ‖x‖ := by
                  apply Finset.sum_le_sum; intro j _
                  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
    _ = (∑ i, ∑ j, ‖A i j‖) * ‖x‖ := by
          simp_rw [← Finset.sum_mul]

lemma opNorm_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    opNorm Aᴴ = opNorm A := by
  have hle : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ), opNorm Mᴴ ≤ opNorm M := by
    intro p q M
    rw [opNorm_le_iff _ (opNorm_nonneg M)]
    intro x
    by_cases hx : Mᴴ.toEuclideanLin x = 0
    · rw [hx, norm_zero]; exact mul_nonneg (opNorm_nonneg M) (norm_nonneg x)
    · have hsq : ‖Mᴴ.toEuclideanLin x‖ ^ 2 ≤ opNorm M * ‖x‖ * ‖Mᴴ.toEuclideanLin x‖ := by
        have hinner : ⟪Mᴴ.toEuclideanLin x, Mᴴ.toEuclideanLin x⟫_ℂ =
            ⟪x, M.toEuclideanLin (Mᴴ.toEuclideanLin x)⟫_ℂ :=
          (inner_toEuclideanLin M x (Mᴴ.toEuclideanLin x)).symm
        have hre : ‖Mᴴ.toEuclideanLin x‖ ^ 2 =
            (⟪x, M.toEuclideanLin (Mᴴ.toEuclideanLin x)⟫_ℂ).re := by
          have := congrArg Complex.re hinner
          simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using this
        rw [hre]
        calc (⟪x, M.toEuclideanLin (Mᴴ.toEuclideanLin x)⟫_ℂ).re
            ≤ ‖⟪x, M.toEuclideanLin (Mᴴ.toEuclideanLin x)⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖x‖ * ‖M.toEuclideanLin (Mᴴ.toEuclideanLin x)‖ := norm_inner_le_norm _ _
          _ ≤ ‖x‖ * (opNorm M * ‖Mᴴ.toEuclideanLin x‖) := by
                gcongr
                exact opNorm_apply_le M _
          _ = opNorm M * ‖x‖ * ‖Mᴴ.toEuclideanLin x‖ := by ring
      have hpos : 0 < ‖Mᴴ.toEuclideanLin x‖ := norm_pos_iff.mpr hx
      nlinarith
  exact le_antisymm (hle A) (by simpa using hle Aᴴ)

lemma opNorm_map_star_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) :
    opNorm (M.map star) ≤ opNorm M := by
  rw [opNorm_le_iff _ (opNorm_nonneg M)]
  intro x
  let xc : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 (fun j => star (x.ofLp j))
  have hxc : ‖xc‖ = ‖x‖ := by
    simp [EuclideanSpace.norm_eq, xc]
  have hmul : ‖(M.map star).toEuclideanLin x‖ = ‖M.toEuclideanLin xc‖ := by
    simp only [EuclideanSpace.norm_eq]
    congr 1; apply Finset.sum_congr rfl; intro i _
    have hi1 := congrFun (toEuclideanLin_ofLp (M.map star) x) i
    have hi2 := congrFun (toEuclideanLin_ofLp M xc) i
    rw [hi1, hi2]
    have hstar : (M.map star).mulVec x.ofLp i = star (M.mulVec xc.ofLp i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, xc, star_sum, star_mul', star_star]
    rw [hstar, norm_star]
  rw [hmul, ← hxc]
  exact opNorm_apply_le M xc

lemma opNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    opNorm Aᵀ = opNorm A := by
  have h1 : Aᵀ = (Aᴴ).map star := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [h1, ← opNorm_conjTranspose A]
  apply le_antisymm (opNorm_map_star_le Aᴴ)
  have h2 : (Aᴴ.map star).map star = Aᴴ := by
    ext i j; simp
  conv_lhs => rw [← h2]
  exact opNorm_map_star_le (Aᴴ.map star)

lemma opNorm_eq_one_of_orthonormal {N m : ℕ} (X : Matrix (Fin N) (Fin m) ℂ)
    (hX : Xᴴ * X = 1) (v : EuclideanSpace ℂ (Fin m)) :
    ‖X.toEuclideanLin v‖ = ‖v‖ := by
  have hinner : ⟪X.toEuclideanLin v, X.toEuclideanLin v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [inner_toEuclideanLin]
    have hmul : Xᴴ.toEuclideanLin (X.toEuclideanLin v) = v := by
      ext j
      rw [congrFun (toEuclideanLin_ofLp Xᴴ (X.toEuclideanLin v)) j,
          toEuclideanLin_ofLp X v, Matrix.mulVec_mulVec, hX, Matrix.one_mulVec]
    rw [hmul]
  have hsq : ‖X.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    have := congrArg Complex.re hinner
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using this
  nlinarith [norm_nonneg (X.toEuclideanLin v), norm_nonneg v]

lemma opNorm_le_one_of_orthonormal {N m : ℕ} (X : Matrix (Fin N) (Fin m) ℂ)
    (hX : Xᴴ * X = 1) : opNorm X ≤ 1 := by
  rw [opNorm_le_iff _ zero_le_one]
  intro v
  rw [opNorm_eq_one_of_orthonormal X hX v, one_mul]

lemma norm_entry_le_trace_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) (i j : Fin n) :
    ‖Q i j‖ ≤ (Q.trace).re := by
  obtain ⟨R, hR⟩ := psd_sqrt_factor hQ
  have hij : Q i j = ∑ k, star (R k i) * R k j := by
    rw [hR, Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
  have hdiag : ∀ a, (Q a a).re = ∑ k, ‖R k a‖ ^ 2 := by
    intro a
    rw [hR, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl; intro k _
    have h1 : Rᴴ a k * R k a = ((‖R k a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [h1, Complex.ofReal_re]
  have htr : (Q.trace).re = ∑ a, ∑ k, ‖R k a‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ => hdiag a
  have hcs : ‖Q i j‖ ≤ Real.sqrt (∑ k, ‖R k i‖ ^ 2) * Real.sqrt (∑ k, ‖R k j‖ ^ 2) := by
    rw [hij]
    calc ‖∑ k, star (R k i) * R k j‖
        ≤ ∑ k, ‖star (R k i) * R k j‖ := norm_sum_le _ _
      _ = ∑ k, ‖R k i‖ * ‖R k j‖ := by simp
      _ ≤ Real.sqrt (∑ k, ‖R k i‖ ^ 2) * Real.sqrt (∑ k, ‖R k j‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hle_tr : ∀ a, ∑ k, ‖R k a‖ ^ 2 ≤ (Q.trace).re := by
    intro a; rw [htr]
    exact Finset.single_le_sum (f := fun b => ∑ k, ‖R k b‖ ^ 2)
      (fun b _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ a)
  have htr_nn : 0 ≤ (Q.trace).re := by
    rw [htr]; exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  calc ‖Q i j‖
      ≤ Real.sqrt (∑ k, ‖R k i‖ ^ 2) * Real.sqrt (∑ k, ‖R k j‖ ^ 2) := hcs
    _ ≤ Real.sqrt (Q.trace).re * Real.sqrt (Q.trace).re :=
        mul_le_mul (Real.sqrt_le_sqrt (hle_tr i)) (Real.sqrt_le_sqrt (hle_tr j))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (Q.trace).re := Real.mul_self_sqrt htr_nn

lemma continuous_matrix_mul_rect {m n k : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin m) (Fin n) ℂ} {g : X → Matrix (Fin n) (Fin k) ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) := by
  change Continuous (fun x => (fun i j => (f x * g x) i j : Fin m → Fin k → ℂ))
  rw [continuous_pi_iff]; intro i
  rw [continuous_pi_iff]; intro j
  simp only [Matrix.mul_apply]
  have hfij : ∀ a, Continuous (fun x => f x i a) := fun a => (continuous_apply_apply i a).comp hf
  have hgaj : ∀ a, Continuous (fun x => g x a j) := fun a => (continuous_apply_apply a j).comp hg
  fun_prop

lemma continuous_capObj {M N_R : ℕ} (Q : Matrix (Fin N_R) (Fin N_R) ℂ) (hQ : Q.PosSemidef) :
    Continuous (fun H : Matrix (Fin N_R) (Fin M) ℂ => capObj H Q) := by
  unfold capObj
  apply Continuous.log
  · exact Complex.continuous_re.comp <|
      (continuous_const.add <|
        continuous_matrix_mul_rect
          (continuous_matrix_mul_rect continuous_id.matrix_conjTranspose continuous_const)
          continuous_id).matrix_det
  · intro H
    obtain ⟨R, hR⟩ := psd_sqrt_factor hQ
    have h1 : (1 + Hᴴ * Q * H).det.re ≥ 1 := by
      have heq : Hᴴ * Q * H = (R * H)ᴴ * (R * H) := by
        rw [hR, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [heq]
      exact one_le_det_one_add_conjTranspose_mul_re (R * H)
    linarith

lemma tendsto_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℕ → ℂ} {l : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma tendsto_capObj_pair {M N_R : ℕ}
    {Hseq : ℕ → Matrix (Fin N_R) (Fin M) ℂ} {Qseq : ℕ → Matrix (Fin N_R) (Fin N_R) ℂ}
    {H : Matrix (Fin N_R) (Fin M) ℂ} {Q : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hQ : Q.PosSemidef)
    (hH : Filter.Tendsto Hseq Filter.atTop (nhds H))
    (hQ_tend : Filter.Tendsto Qseq Filter.atTop (nhds Q)) :
    Filter.Tendsto (fun n => capObj (Hseq n) (Qseq n)) Filter.atTop (nhds (capObj H Q)) := by
  unfold capObj
  apply Filter.Tendsto.log
  · have h1 : Filter.Tendsto (fun n => (Hseq n)ᴴ) Filter.atTop (nhds Hᴴ) :=
      continuous_id.matrix_conjTranspose.continuousAt.tendsto.comp hH
    have h2 : Filter.Tendsto (fun n => (Hseq n)ᴴ * Qseq n) Filter.atTop (nhds (Hᴴ * Q)) := by
      change Filter.Tendsto (fun n => (fun i j => ((Hseq n)ᴴ * Qseq n) i j : Fin M → Fin N_R → ℂ))
        Filter.atTop (nhds (fun i j => (Hᴴ * Q) i j))
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      simp only [Matrix.mul_apply]
      exact tendsto_sum_finset _ fun a _ =>
        ((continuous_apply_apply i a).continuousAt.tendsto.comp h1).mul
        ((continuous_apply_apply a j).continuousAt.tendsto.comp hQ_tend)
    have h3 : Filter.Tendsto (fun n => (Hseq n)ᴴ * Qseq n * Hseq n) Filter.atTop (nhds (Hᴴ * Q * H)) := by
      change Filter.Tendsto (fun n => (fun i j => ((Hseq n)ᴴ * Qseq n * Hseq n) i j : Fin M → Fin M → ℂ))
        Filter.atTop (nhds (fun i j => (Hᴴ * Q * H) i j))
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      simp only [Matrix.mul_apply]
      exact tendsto_sum_finset _ fun a _ =>
        ((continuous_apply_apply i a).continuousAt.tendsto.comp h2).mul
        ((continuous_apply_apply a j).continuousAt.tendsto.comp hH)
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (continuous_id.matrix_det.continuousAt.tendsto.comp (tendsto_const_nhds.add h3))
  · obtain ⟨R, hR⟩ := psd_sqrt_factor hQ
    have h1 : (1 + Hᴴ * Q * H).det.re ≥ 1 := by
      have heq : Hᴴ * Q * H = (R * H)ᴴ * (R * H) := by
        rw [hR, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [heq]
      exact one_le_det_one_add_conjTranspose_mul_re (R * H)
    linarith

/-! ### Part 2: Active-block embedding, strict concavity & equality characterization -/

/-- Embedding an `m × m` active block `J` into an `N_R × M` zero-padded channel matrix
preserves `capObj`, restricting `Q` to its top-left `m × m` principal submatrix. -/
lemma capObj_block_embed {m M N_R : ℕ} (hmM : m ≤ M) (hmNR : m ≤ N_R)
    (H : Matrix (Fin N_R) (Fin M) ℂ) (J : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin N_R) (Fin N_R) ℂ)
    (hH : ∀ i j, H i j = if hi : i.1 < m then if hj : j.1 < m then J ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0) :
    capObj H Q = capObj J (Q.submatrix (Fin.castLE hmNR) (Fin.castLE hmNR)) := by
  set Q0 := Q.submatrix (Fin.castLE hmNR) (Fin.castLE hmNR)
  let e : Fin m ⊕ Fin (M - m) ≃ Fin M :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmM))
  have he_left : ∀ a : Fin m, e (Sum.inl a) = Fin.castLE hmM a := by
    intro a; ext; simp [e]
  have he_right : ∀ b : Fin (M - m), (e (Sum.inr b)).1 = m + b.1 := by
    intro b; simp [e]
  have hdet_eq : (1 + Hᴴ * Q * H).det = (1 + Jᴴ * Q0 * J).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    have hblk : (1 + Hᴴ * Q * H).submatrix e e =
        Matrix.fromBlocks (1 + Jᴴ * Q0 * J) 0 0 1 := by
      ext a b
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, he_left,
            Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.ext_iff, Fin.val_castLE]
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N_R => k.1 < m)]
          have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin N_R => ¬ k.1 < m),
              (∑ l : Fin N_R, star (H l (Fin.castLE hmM a)) * Q l k) * H k (Fin.castLE hmM b) = 0 := by
            apply Finset.sum_eq_zero; intro k hk
            rw [hH k (Fin.castLE hmM b), dif_neg (Finset.mem_filter.mp hk).2, mul_zero]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
          · intro k _; exact Finset.mem_univ _
          · intro k₁ _ k₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
          · intro k _; exact ⟨Fin.castLE hmNR k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
          · intro k hk
            have hk' : k.1 < m := (Finset.mem_filter.mp hk).2
            have hb' : (Fin.castLE hmM b).1 < m := b.2
            have ha' : (Fin.castLE hmM a).1 < m := a.2
            rw [hH k (Fin.castLE hmM b), dif_pos hk', dif_pos hb']
            congr 1
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin N_R => l.1 < m)]
            have hzero2 : ∑ l ∈ Finset.univ.filter (fun l : Fin N_R => ¬ l.1 < m),
                star (H l (Fin.castLE hmM a)) * Q l k = 0 := by
              apply Finset.sum_eq_zero; intro l hl
              rw [hH l (Fin.castLE hmM a), dif_neg (Finset.mem_filter.mp hl).2, star_zero, zero_mul]
            rw [hzero2, add_zero]
            refine Finset.sum_bij (fun l hl => ⟨l.1, (Finset.mem_filter.mp hl).2⟩) ?_ ?_ ?_ ?_
            · intro l _; exact Finset.mem_univ _
            · intro l₁ _ l₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
            · intro l _; exact ⟨Fin.castLE hmNR l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, rfl⟩
            · intro l hl
              have hl' : l.1 < m := (Finset.mem_filter.mp hl).2
              rw [hH l (Fin.castLE hmM a), dif_pos hl', dif_pos ha']
              rfl
        | inr b =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
            Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          have hne : e (Sum.inl a) ≠ e (Sum.inr b) := fun h => by
            have := congrArg Fin.val h; rw [he_left, he_right] at this; simp at this; omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add]
          apply Finset.sum_eq_zero; intro k _
          have hnot : ¬ (e (Sum.inr b)).1 < m := by rw [he_right]; omega
          rw [hH k (e (Sum.inr b))]
          split_ifs <;> simp_all
      | inr a =>
        cases b with
        | inl b =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
            Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          have hne : e (Sum.inr a) ≠ e (Sum.inl b) := fun h => by
            have := congrArg Fin.val h; rw [he_left, he_right] at this; simp at this; omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_add]
          apply Finset.sum_eq_zero; intro k _
          have hzero : ∑ l : Fin N_R, star (H l (e (Sum.inr a))) * Q l k = 0 := by
            apply Finset.sum_eq_zero; intro l _
            have hnot : ¬ (e (Sum.inr a)).1 < m := by rw [he_right]; omega
            rw [hH l (e (Sum.inr a))]
            split_ifs <;> simp_all
          rw [hzero, zero_mul]
        | inr b =>
          simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
            Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          have hzero : ∑ k : Fin N_R,
              (∑ l : Fin N_R, star (H l (e (Sum.inr a))) * Q l k) * H k (e (Sum.inr b)) = 0 := by
            apply Finset.sum_eq_zero; intro k _
            have hnot : ¬ (e (Sum.inr b)).1 < m := by rw [he_right]; omega
            rw [hH k (e (Sum.inr b))]
            split_ifs <;> simp_all
          rw [hzero, add_zero]
          have hiff : e (Sum.inr a) = e (Sum.inr b) ↔ a = b := by
            constructor
            · intro h; exact Sum.inr.inj (e.injective h)
            · intro h; rw [h]
          simp [hiff]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  unfold capObj
  rw [hdet_eq]

lemma real_log_one_add_le_tangent {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ Real.log (1 + a) + (x - a) / (1 + a) := by
  have h1a : 0 < 1 + a := by linarith
  have h1x : 0 < 1 + x := by linarith
  have hq : 0 < (1 + x) / (1 + a) := div_pos h1x h1a
  have hlog : Real.log ((1 + x) / (1 + a)) ≤ (1 + x) / (1 + a) - 1 :=
    Real.log_le_sub_one_of_pos hq
  rw [Real.log_div h1x.ne' h1a.ne'] at hlog
  have hsub : (1 + x) / (1 + a) - 1 = (x - a) / (1 + a) := by
    field_simp; ring
  linarith

lemma real_log_one_add_eq_tangent_iff {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    Real.log (1 + x) = Real.log (1 + a) + (x - a) / (1 + a) ↔ x = a := by
  constructor
  · intro heq
    have h1a : 0 < 1 + a := by linarith
    have h1x : 0 < 1 + x := by linarith
    have hq : 0 < (1 + x) / (1 + a) := div_pos h1x h1a
    by_contra hne
    have hqne : (1 + x) / (1 + a) ≠ 1 := by
      intro h1
      rw [div_eq_one_iff_eq h1a.ne'] at h1
      exact hne (by linarith)
    have hlt := Real.log_lt_sub_one_of_pos hq hqne
    rw [Real.log_div h1x.ne' h1a.ne'] at hlt
    have hsub : (1 + x) / (1 + a) - 1 = (x - a) / (1 + a) := by
      field_simp; ring
    linarith
  · intro hxa; subst hxa; simp

lemma posSemidef_trace_mul_nonneg {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨R, hR⟩ := psd_sqrt_factor hA
  have htr : (A * B).trace = (R * B * Rᴴ).trace := by
    rw [hR, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [htr, Matrix.trace, Complex.re_sum]
  apply Finset.sum_nonneg; intro i _
  exact psd_diag_re_nonneg (hB.mul_mul_conjTranspose_same R) i

lemma posSemidef_four_sub_mul_conjTranspose {m : ℕ} (J : Matrix (Fin m) (Fin m) ℂ)
    (hJ : opNorm J ≤ 2) : ((4 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - J * Jᴴ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp
  · have hJ' : opNorm Jᴴ ≤ 2 := by rw [opNorm_conjTranspose]; exact hJ
    let v : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 x
    have hnorm : ‖Jᴴ.toEuclideanLin v‖ ≤ 2 * ‖v‖ :=
      le_trans (opNorm_apply_le Jᴴ v) (mul_le_mul_of_nonneg_right hJ' (norm_nonneg v))
    have hquad : star x ⬝ᵥ (J * Jᴴ).mulVec x = ((‖Jᴴ.toEuclideanLin v‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star x ⬝ᵥ (J * Jᴴ).mulVec x = ⟪v, (J * Jᴴ).toEuclideanLin v⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [v, dotProduct, mul_comm]
      have h2 : (J * Jᴴ).toEuclideanLin v = J.toEuclideanLin (Jᴴ.toEuclideanLin v) := by
        ext i; simp [Matrix.mulVec_mulVec]
      rw [h1, h2, inner_toEuclideanLin]
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    have h1x : star x ⬝ᵥ ((4 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVec x =
        ((4 * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      have : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : star x ⬝ᵥ x = ⟪v, v⟫_ℂ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [v, dotProduct, mul_comm]
        rw [h1]
        simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, this]
      push_cast; ring
    rw [Matrix.sub_mulVec, dotProduct_sub, h1x, hquad, Complex.le_def]
    constructor
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re]
      nlinarith [norm_nonneg (Jᴴ.toEuclideanLin v), norm_nonneg v]
    · simp [← Complex.ofReal_pow]

lemma posSemidef_eq_zero_of_trace_re_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) (htr : (A.trace).re = 0) : A = 0 := by
  obtain ⟨R, hR⟩ := psd_sqrt_factor hA
  have hsum : ∑ i, ∑ j, ‖R i j‖ ^ 2 = 0 := by
    have h1 : (A.trace).re = ∑ j, ∑ i, ‖R i j‖ ^ 2 := by
      rw [hR, Matrix.trace, Complex.re_sum]
      apply Finset.sum_congr rfl; intro j _
      change ((Rᴴ * R) j j).re = _
      rw [Matrix.mul_apply, Complex.re_sum]
      apply Finset.sum_congr rfl; intro i _
      have h2 : Rᴴ j i * R i j = ((‖R i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h2, Complex.ofReal_re]
    rw [Finset.sum_comm, ← h1, htr]
  have hR0 : R = 0 := by
    ext i j
    have hi : ∑ j', ‖R i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _).mp
        hsum i (Finset.mem_univ i)
    have hij : ‖R i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  rw [hR, hR0, Matrix.mul_zero]

/-- Spectral bound on `log det(I_m + Jᴴ Q₀ J)` and full equality characterization. -/
lemma active_block_bound_and_eq {m : ℕ} (hm : 1 ≤ m) {P : ℝ} (hP : 0 < P)
    (J Q0 : Matrix (Fin m) (Fin m) ℂ) (hJ : opNorm J ≤ 2)
    (hQ0 : Q0.PosSemidef) (htr : (Q0.trace).re ≤ P) :
    capObj J Q0 ≤ (m : ℝ) * Real.log (1 + 4 * P / (m : ℝ)) ∧
    (capObj J Q0 = (m : ℝ) * Real.log (1 + 4 * P / (m : ℝ)) → Jᴴ * J = (4 : ℂ) • 1) := by
  set A : Matrix (Fin m) (Fin m) ℂ := Jᴴ * Q0 * J
  have hA : A.PosSemidef := by
    simpa [A, Matrix.conjTranspose_conjTranspose] using hQ0.conjTranspose_mul_mul_same J
  have hAh : A.IsHermitian := hA.1
  let eigs : Fin m → ℝ := hAh.eigenvalues
  have heig_nn : ∀ k, 0 ≤ eigs k := fun k => hA.eigenvalues_nonneg k
  have hdet : (1 + A).det = ∏ k : Fin m, ((1 + eigs k : ℝ) : ℂ) := by
    have hdet_eq : (1 + A).det =
        ((1 : Matrix (Fin m) (Fin m) ℂ) + Matrix.diagonal (RCLike.ofReal ∘ eigs)).det := by
      have hspec := hAh.spectral_theorem
      have hU := Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.2
      have hU' := Matrix.mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.2
      set U : Matrix (Fin m) (Fin m) ℂ := (hAh.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
      have h1A : 1 + A = U * (1 + Matrix.diagonal (RCLike.ofReal ∘ eigs)) * star U := by
        have hspec' : A = U * Matrix.diagonal (RCLike.ofReal ∘ eigs) * star U := by
          simpa [U, Unitary.conjStarAlgAut_apply] using hspec
        rw [hspec']
        calc 1 + U * Matrix.diagonal (RCLike.ofReal ∘ eigs) * star U
            = U * 1 * star U + U * Matrix.diagonal (RCLike.ofReal ∘ eigs) * star U := by
                rw [Matrix.mul_one]; exact congrArg (· + _) hU.symm
          _ = U * (1 + Matrix.diagonal (RCLike.ofReal ∘ eigs)) * star U := by
                simp [Matrix.mul_add, Matrix.add_mul]
      rw [h1A, Matrix.det_mul, Matrix.det_mul, mul_comm (U.det), mul_assoc,
          ← Matrix.det_mul, hU, Matrix.det_one, mul_one]
    rw [hdet_eq]
    have hdiag : (1 : Matrix (Fin m) (Fin m) ℂ) + Matrix.diagonal (RCLike.ofReal ∘ eigs) =
        Matrix.diagonal (fun k => ((1 + eigs k : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hdiag, Matrix.det_diagonal]
  have hdet_re : (1 + A).det.re = ∏ k : Fin m, (1 + eigs k) := by
    rw [hdet, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hcap : capObj J Q0 = ∑ k : Fin m, Real.log (1 + eigs k) := by
    unfold capObj
    change Real.log ((1 + A).det.re) = _
    rw [hdet_re, Real.log_prod]
    intro k _; linarith [heig_nn k]
  have htrA_eq : (A.trace).re = ∑ k : Fin m, eigs k := by
    have h1 := hAh.trace_eq_sum_eigenvalues
    have h2 := congrArg Complex.re h1
    simpa [eigs, Complex.re_sum] using h2
  have htrA_le_Q0 : (A.trace).re ≤ 4 * (Q0.trace).re := by
    have h4 : ((4 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - J * Jᴴ).PosSemidef :=
      posSemidef_four_sub_mul_conjTranspose J hJ
    have hnn := posSemidef_trace_mul_nonneg hQ0 h4
    have hcalc : (Q0 * ((4 : ℂ) • 1 - J * Jᴴ)).trace = (4 : ℂ) * Q0.trace - A.trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul]
      congr 1
      change (Q0 * (J * Jᴴ)).trace = (Jᴴ * Q0 * J).trace
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Q0 * J) Jᴴ, ← Matrix.mul_assoc]
    rw [hcalc, Complex.sub_re, Complex.mul_re] at hnn
    simp at hnn
    linarith
  have htrA_le : ∑ k : Fin m, eigs k ≤ 4 * P := by
    rw [← htrA_eq]; linarith
  set a : ℝ := 4 * P / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : m ≠ 0))
  have ha : 0 < a := div_pos (by linarith) hm_pos
  have h1a : 0 < 1 + a := by linarith
  have hsum_le : ∑ k : Fin m, Real.log (1 + eigs k) ≤
      ∑ k : Fin m, (Real.log (1 + a) + (eigs k - a) / (1 + a)) :=
    Finset.sum_le_sum fun k _ => real_log_one_add_le_tangent ha (heig_nn k)
  have hsum_rhs : ∑ k : Fin m, (Real.log (1 + a) + (eigs k - a) / (1 + a)) =
      (m : ℝ) * Real.log (1 + a) + (∑ k : Fin m, eigs k - 4 * P) / (1 + a) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hma : (m : ℝ) * a = 4 * P := mul_div_cancel₀ (4 * P) hm_pos.ne'
    rw [hma]
  have hbound : capObj J Q0 ≤ (m : ℝ) * Real.log (1 + a) := by
    rw [hcap]
    have hdiff : (∑ k : Fin m, eigs k - 4 * P) / (1 + a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) h1a.le
    linarith
  refine ⟨hbound, fun heq => ?_⟩
  rw [hcap] at heq
  have hsum_eq_4P : ∑ k : Fin m, eigs k = 4 * P := by
    by_contra hne
    have hlt : (∑ k : Fin m, eigs k - 4 * P) / (1 + a) < 0 :=
      div_neg_of_neg_of_pos (lt_of_le_of_ne htrA_le hne |> sub_neg.mpr) h1a
    linarith
  have heq_each : ∀ k : Fin m, eigs k = a := by
    intro k
    have hsum_eq : ∑ i : Fin m, Real.log (1 + eigs i) =
        ∑ i : Fin m, (Real.log (1 + a) + (eigs i - a) / (1 + a)) := by
      rw [hsum_rhs, hsum_eq_4P, sub_self, zero_div, add_zero]; exact heq
    have hterm : Real.log (1 + eigs k) = Real.log (1 + a) + (eigs k - a) / (1 + a) := by
      have h0 : ∑ i : Fin m, ((Real.log (1 + a) + (eigs i - a) / (1 + a)) - Real.log (1 + eigs i)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        sub_nonneg.mpr (real_log_one_add_le_tangent ha (heig_nn i))).mp h0 k (Finset.mem_univ k)
      linarith
    exact (real_log_one_add_eq_tangent_iff ha (heig_nn k)).mp hterm
  have hA_eq : A = (a : ℂ) • 1 := by
    have hspec := hAh.spectral_theorem
    have hU := Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.2
    set U : Matrix (Fin m) (Fin m) ℂ := (hAh.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ eigs) = (a : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [heq_each i]
      · simp [hij]
    have hspec' : A = U * Matrix.diagonal (RCLike.ofReal ∘ eigs) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hspec
    rw [hspec', hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
  obtain ⟨R, hR⟩ := psd_sqrt_factor hQ0
  have hdetA : A.det ≠ 0 := by
    rw [hA_eq, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')
  have hdetR : R.det ≠ 0 := by
    have h1 : A.det = Jᴴ.det * Rᴴ.det * R.det * J.det := by
      simp [A, hR, Matrix.det_mul, mul_assoc]
    rw [h1] at hdetA
    intro h0; apply hdetA; simp [h0]
  set M4 : Matrix (Fin m) (Fin m) ℂ := (4 : ℂ) • 1 - J * Jᴴ
  have hM4 : M4.PosSemidef := posSemidef_four_sub_mul_conjTranspose J hJ
  have hRM4 : (R * M4 * Rᴴ).PosSemidef := hM4.mul_mul_conjTranspose_same R
  have htr_RM4 : (R * M4 * Rᴴ).trace.re = 0 := by
    have htr1 : (R * M4 * Rᴴ).trace = (Q0 * M4).trace := by
      rw [hR, Matrix.trace_mul_comm (R * M4) Rᴴ, ← Matrix.mul_assoc]
    have hcalc : (Q0 * M4).trace = (4 : ℂ) * Q0.trace - A.trace := by
      simp only [M4, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul]
      congr 1
      change (Q0 * (J * Jᴴ)).trace = (Jᴴ * Q0 * J).trace
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Q0 * J) Jᴴ, ← Matrix.mul_assoc]
    rw [htr1, hcalc, Complex.sub_re, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    rw [htrA_eq, hsum_eq_4P]
    have hnn := posSemidef_trace_mul_nonneg hQ0 hM4
    rw [hcalc, Complex.sub_re, Complex.mul_re] at hnn
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hnn
    rw [htrA_eq, hsum_eq_4P] at hnn
    linarith
  have hRM4_zero : R * M4 * Rᴴ = 0 := posSemidef_eq_zero_of_trace_re_eq_zero hRM4 htr_RM4
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hdetR
  have hRh_unit : IsUnit Rᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hdetR)
  have hM4_zero : M4 = 0 := by
    have h1 := congrArg (fun X => R⁻¹ * X * (Rᴴ)⁻¹) hRM4_zero
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_unit,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRh_unit, Matrix.mul_one] at h1
    exact h1
  have hJJh : J * Jᴴ = (4 : ℂ) • 1 := (sub_eq_zero.mp hM4_zero).symm
  -- Since J * ((1/4) Jᴴ) = 1, J is invertible and ((1/4) Jᴴ) = J⁻¹, so ((1/4) Jᴴ) * J = 1
  have hright : J * ((1 / 4 : ℂ) • Jᴴ) = 1 := by
    rw [Matrix.mul_smul, hJJh, smul_smul]; norm_num
  have hJ_unit : IsUnit J.det := by
    have hdet1 : J.det * ((1 / 4 : ℂ) • Jᴴ).det = 1 := by
      rw [← Matrix.det_mul, hright, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet1)
  have hinv_eq : (1 / 4 : ℂ) • Jᴴ = J⁻¹ := by
    calc (1 / 4 : ℂ) • Jᴴ = (J⁻¹ * J) * ((1 / 4 : ℂ) • Jᴴ) := by
          rw [Matrix.nonsing_inv_mul _ hJ_unit, Matrix.one_mul]
      _ = J⁻¹ * (J * ((1 / 4 : ℂ) • Jᴴ)) := Matrix.mul_assoc _ _ _
      _ = J⁻¹ := by rw [hright, Matrix.mul_one]
  have hinv : ((1 / 4 : ℂ) • Jᴴ) * J = 1 := by
    rw [hinv_eq, Matrix.nonsing_inv_mul _ hJ_unit]
  calc Jᴴ * J = (4 : ℂ) • (((1 / 4 : ℂ) • Jᴴ) * J) := by
        rw [Matrix.smul_mul, smul_smul]; norm_num
    _ = (4 : ℂ) • 1 := by rw [hinv]

lemma norm_sq_eq_four_of_conjTranspose_mul {m : ℕ} (J : Matrix (Fin m) (Fin m) ℂ)
    (hJ : Jᴴ * J = (4 : ℂ) • 1) (v : EuclideanSpace ℂ (Fin m)) :
    ‖J.toEuclideanLin v‖ ^ 2 = 4 * ‖v‖ ^ 2 := by
  have h1 : ⟪J.toEuclideanLin v, J.toEuclideanLin v⟫_ℂ = ⟪v, (Jᴴ * J).toEuclideanLin v⟫_ℂ := by
    have h2 : (Jᴴ * J).toEuclideanLin v = Jᴴ.toEuclideanLin (J.toEuclideanLin v) := by
      ext i; simp [Matrix.mulVec_mulVec]
    rw [h2]
    have h3 : ⟪Jᴴ.toEuclideanLin (J.toEuclideanLin v), v⟫_ℂ = ⟪J.toEuclideanLin v, J.toEuclideanLin v⟫_ℂ :=
      (inner_toEuclideanLin J (J.toEuclideanLin v) v).symm
    have h4 : (starRingEnd ℂ) ⟪J.toEuclideanLin v, J.toEuclideanLin v⟫_ℂ = ⟪J.toEuclideanLin v, J.toEuclideanLin v⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
    rw [← h4, ← h3, inner_conj_symm]
  rw [hJ] at h1
  have h2 : ((4 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).toEuclideanLin v = (4 : ℂ) • v := by
    ext i
    rw [congrFun (toEuclideanLin_ofLp _ v) i]
    simp [Matrix.smul_mulVec]
  rw [h2, inner_smul_right] at h1
  have h3 := congrArg Complex.re h1
  simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h3

lemma unitary_action_eq_of_block_norm {N m : ℕ}
    (T : Matrix (Fin N) (Fin N) ℂ) (hT : Tᴴ * T = 1)
    (X Y : Matrix (Fin N) (Fin m) ℂ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (hJ : (1 + Yᴴ * T * X)ᴴ * (1 + Yᴴ * T * X) = (4 : ℂ) • 1) :
    T * X = Y := by
  set J : Matrix (Fin m) (Fin m) ℂ := 1 + Yᴴ * T * X
  have hYT : opNorm (Yᴴ * T * X) ≤ 1 := by
    calc opNorm (Yᴴ * T * X)
        ≤ opNorm (Yᴴ * T) * opNorm X := opNorm_mul_le _ _
      _ ≤ (opNorm Yᴴ * opNorm T) * opNorm X :=
            mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg X)
      _ ≤ (1 * 1) * 1 := by
            have hY' : opNorm Yᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact opNorm_le_one_of_orthonormal Y hY
            have hT' : opNorm T ≤ 1 := opNorm_le_one_of_orthonormal T hT
            have hX' : opNorm X ≤ 1 := opNorm_le_one_of_orthonormal X hX
            exact mul_le_mul (mul_le_mul hY' hT' (opNorm_nonneg T) zero_le_one) hX'
              (opNorm_nonneg X) (by norm_num)
      _ = 1 := by norm_num
  have hvec : ∀ v : EuclideanSpace ℂ (Fin m), (T * X).toEuclideanLin v = Y.toEuclideanLin v := by
    intro v
    have hJv : ‖J.toEuclideanLin v‖ ^ 2 = 4 * ‖v‖ ^ 2 :=
      norm_sq_eq_four_of_conjTranspose_mul J hJ v
    set w : EuclideanSpace ℂ (Fin m) := (Yᴴ * T * X).toEuclideanLin v
    have hJvw : J.toEuclideanLin v = v + w := by
      ext i; simp [J, w]
    have hw_le : ‖w‖ ≤ ‖v‖ := by
      calc ‖w‖ ≤ opNorm (Yᴴ * T * X) * ‖v‖ := opNorm_apply_le (Yᴴ * T * X) v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hYT (norm_nonneg v)
        _ = ‖v‖ := one_mul _
    have hpar : ‖v + w‖ ^ 2 + ‖v - w‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      have h := parallelogram_law_with_norm ℂ v w
      linarith
    rw [← hJvw, hJv] at hpar
    have hvw : v - w = 0 := by
      have hsq : ‖v - w‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg v, norm_nonneg w]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v - w)])
    have hwv : w = v := (sub_eq_zero.mp hvw).symm
    have hTX_norm : ‖(T * X).toEuclideanLin v‖ = ‖v‖ := by
      have hTXh : (T * X)ᴴ * (T * X) = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ T X,
            hT, Matrix.one_mul, hX]
      exact opNorm_eq_one_of_orthonormal (T * X) hTXh v
    have hY_norm : ‖Y.toEuclideanLin v‖ = ‖v‖ := opNorm_eq_one_of_orthonormal Y hY v
    have hinner : ⟪Y.toEuclideanLin v, (T * X).toEuclideanLin v⟫_ℂ = ⟪v, v⟫_ℂ := by
      have h1 : Yᴴ.toEuclideanLin ((T * X).toEuclideanLin v) = w := by
        ext i; simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h2 := inner_toEuclideanLin Y ((T * X).toEuclideanLin v) v
      -- h2 : ⟪(T * X).toEuclideanLin v, Y.toEuclideanLin v⟫_ℂ = ⟪Yᴴ.toEuclideanLin ((T * X).toEuclideanLin v), v⟫_ℂ
      rw [← inner_conj_symm, h2, h1, hwv]
      simp [inner_self_eq_norm_sq_to_K]
    have hdiff_sq : ‖(T * X).toEuclideanLin v - Y.toEuclideanLin v‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ)]
      have hre : RCLike.re ⟪(T * X).toEuclideanLin v, Y.toEuclideanLin v⟫_ℂ = ‖v‖ ^ 2 := by
        change (⟪(T * X).toEuclideanLin v, Y.toEuclideanLin v⟫_ℂ).re = ‖v‖ ^ 2
        rw [← inner_conj_symm, Complex.conj_re, hinner]
        simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
      rw [hTX_norm, hY_norm, hre]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  ext i j
  have hv := congrFun (congrArg WithLp.ofLp (hvec (WithLp.toLp 2 (Pi.single j 1)))) i
  have h1 : ((T * X).toEuclideanLin (WithLp.toLp 2 (Pi.single j 1))).ofLp i = (T * X) i j := by
    rw [congrFun (toEuclideanLin_ofLp (T * X) _) i]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : (Y.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1))).ofLp i = Y i j := by
    rw [congrFun (toEuclideanLin_ofLp Y _) i]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← h1, ← h2, hv]

set_option maxHeartbeats 400000 in
/-- Orthonormal column factorization: any `N × m` matrix with `m ≤ N` factors as `X = X_orth * R`
with `X_orthᴴ * X_orth = 1`. -/
lemma exists_orthonormal_factor {N m : ℕ} (hmN : m ≤ N) (X : Matrix (Fin N) (Fin m) ℂ) :
    ∃ (X_orth : Matrix (Fin N) (Fin m) ℂ) (R : Matrix (Fin m) (Fin m) ℂ),
      X_orthᴴ * X_orth = 1 ∧ X = X_orth * R := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := LinearMap.range X.toEuclideanLin
  have hSdim : Module.finrank ℂ S ≤ m := by
    have h1 := LinearMap.finrank_range_le X.toEuclideanLin
    simpa [finrank_euclideanSpace_fin] using h1
  have hexistW : ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin N)),
      S ≤ W ∧ Module.finrank ℂ W = m := by
    let b := stdOrthonormalBasis ℂ (Sᗮ)
    have hcard : Module.finrank ℂ S + Module.finrank ℂ (Sᗮ) = N := by
      have := Submodule.finrank_add_finrank_orthogonal S
      simpa [finrank_euclideanSpace_fin] using this
    let k := m - Module.finrank ℂ S
    have hk : k ≤ Module.finrank ℂ (Sᗮ) := by omega
    let V : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
      Submodule.span ℂ (Set.range (fun i : Fin k => (b (Fin.castLE hk i) : EuclideanSpace ℂ (Fin N))))
    refine ⟨S ⊔ V, le_sup_left, ?_⟩
    have hV_le : V ≤ Sᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (b (Fin.castLE hk i)).2
    have hdisj : Disjoint S V :=
      (Submodule.isCompl_orthogonal (K := S)).disjoint.mono_right hV_le
    have hVdim : Module.finrank ℂ V = k := by
      have hli : LinearIndependent ℂ (fun i : Fin k => (b (Fin.castLE hk i) : EuclideanSpace ℂ (Fin N))) := by
        have h1 := b.orthonormal.linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)
        exact LinearIndependent.map' h1 Sᗮ.subtype Sᗮ.ker_subtype
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq S V
    rw [hdisj.eq_bot, finrank_bot, add_zero, hVdim] at hsup
    omega
  obtain ⟨W, hSW, hWdim⟩ := hexistW
  let bW := (stdOrthonormalBasis ℂ W).reindex (finCongr hWdim)
  let X_orth : Matrix (Fin N) (Fin m) ℂ := fun i j => (bW j : EuclideanSpace ℂ (Fin N)).ofLp i
  have hXorth : X_orthᴴ * X_orth = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply]
    have hinner : ⟪(bW j₁ : EuclideanSpace ℂ (Fin N)), (bW j₂ : EuclideanSpace ℂ (Fin N))⟫_ℂ =
        if j₁ = j₂ then 1 else 0 := by
      by_cases h : j₁ = j₂
      · subst h
        have hn := bW.orthonormal.1 j₁
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        have hself : ⟪(bW j₁ : EuclideanSpace ℂ (Fin N)), (bW j₁ : EuclideanSpace ℂ (Fin N))⟫_ℂ =
            ((‖(bW j₁ : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
        rw [hself]
        have hnorm : ‖(bW j₁ : EuclideanSpace ℂ (Fin N))‖ = 1 := hn
        rw [hnorm]; simp
      · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
        change ⟪bW j₁, bW j₂⟫_ℂ = 0
        exact bW.orthonormal.2 h
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [Matrix.one_apply, X_orth]
    rw [← hinner]
    simp only [dotProduct]
    apply Finset.sum_congr rfl; intro a _
    rw [mul_comm]; rfl
  refine ⟨X_orth, X_orthᴴ * X, hXorth, ?_⟩
  ext i j
  let colj : EuclideanSpace ℂ (Fin N) := X.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1))
  have hcolj_entry : ∀ a : Fin N, colj.ofLp a = X a j := fun a => by
    change (X.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1))).ofLp a = X a j
    rw [congrFun (toEuclideanLin_ofLp X _) a]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hcolj_mem : colj ∈ W := hSW ⟨WithLp.toLp 2 (Pi.single j 1), rfl⟩
  have hrepr : ∑ k : Fin m, ⟪bW k, (⟨colj, hcolj_mem⟩ : W)⟫_ℂ • bW k = ⟨colj, hcolj_mem⟩ :=
    bW.sum_repr' ⟨colj, hcolj_mem⟩
  have hval : (∑ k : Fin m, ⟪bW k, (⟨colj, hcolj_mem⟩ : W)⟫_ℂ • (bW k : EuclideanSpace ℂ (Fin N))).ofLp i =
      colj.ofLp i := by
    have h1 := congrArg (fun w : W => (w : EuclideanSpace ℂ (Fin N)).ofLp i) hrepr
    rw [Submodule.coe_sum] at h1
    simpa only [SetLike.val_smul] using h1
  rw [← hcolj_entry i, ← hval]
  have hsum_ofLp : (∑ k : Fin m, ⟪bW k, (⟨colj, hcolj_mem⟩ : W)⟫_ℂ • (bW k : EuclideanSpace ℂ (Fin N))).ofLp i =
      ∑ k : Fin m, ⟪bW k, (⟨colj, hcolj_mem⟩ : W)⟫_ℂ * (bW k : EuclideanSpace ℂ (Fin N)).ofLp i := by
    simp
  rw [hsum_ofLp, Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro k _
  rw [mul_comm _ ((bW k : EuclideanSpace ℂ (Fin N)).ofLp i)]
  congr 1
  change ⟪(bW k : EuclideanSpace ℂ (Fin N)), colj⟫_ℂ = (X_orthᴴ * X) k j
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
  simp only [dotProduct, Matrix.conjTranspose_apply, X_orth]
  apply Finset.sum_congr rfl; intro a _
  rw [hcolj_entry a, mul_comm]; rfl

/-! ### Part 3: Surface approximation equivalence (Section IV-A) -/

/-- The surface approximation property for `m`-column complex frames. -/
def SurfaceApprox {N : ℕ} (G : SimpleGraph (Fin N)) (m : ℕ) : Prop :=
  ∀ (B : Matrix (Fin N) (Fin N) ℝ), B.IsSymm →
  ∀ (X : Matrix (Fin N) (Fin m) ℂ),
  ∀ ε : ℝ, 0 < ε →
  ∃ C ∈ GraphSymmSet G, opNorm (scattering C * X - scattering B * X) < ε

lemma opNorm_submatrix_finCongr {N M m : ℕ} (h : m = M) (A : Matrix (Fin N) (Fin M) ℂ) :
    opNorm (A.submatrix id (finCongr h)) = opNorm A := by
  subst h; rfl

set_option maxHeartbeats 800000 in
lemma universal_eq_iff_surfaceApprox {N M N_R : ℕ} {ι : Type*} (user : Fin N_R → ι)
    (hN : 2 ≤ N) (hM : 1 ≤ M) (hNR : 1 ≤ N_R)
    (G : SimpleGraph (Fin N)) {P : ℝ} (hP : 0 < P) :
    (∀ (H0 : Matrix (Fin N_R) (Fin M) ℂ) (F : Matrix (Fin N_R) (Fin N) ℂ)
       (Gmat : Matrix (Fin N) (Fin M) ℂ),
       C_cont user G H0 F Gmat P = C_star user H0 F Gmat P) ↔
    SurfaceApprox G (min (D_dim M N_R) N) := by
  set m := min (D_dim M N_R) N
  have hm_pos : 1 ≤ m := by unfold m D_dim; omega
  have hmM : m ≤ M := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmNR : m ≤ N_R := le_trans (min_le_left _ _) (min_le_right _ _)
  have hmN : m ≤ N := min_le_right _ _
  have hsymm_cont : ∀ (H : SimpleGraph (Fin N)) (B : Matrix (Fin N) (Fin N) ℝ),
      B ∈ ContinuousBSet H → B.IsSymm := fun H B hB => by
    rw [continuousBSet_eq_graphSymmSet H] at hB
    exact hB.1
  constructor
  · -- Forward: universal equality → SurfaceApprox
    intro huniv B hB X ε hε
    obtain ⟨Xo, R, hXo, hXR⟩ := exists_orthonormal_factor hmN X
    suffices horth : ∀ δ : ℝ, 0 < δ →
        ∃ C ∈ GraphSymmSet G, opNorm (scattering C * Xo - scattering B * Xo) < δ by
      have hδ : 0 < ε / (opNorm R + 1) := div_pos hε (by linarith [opNorm_nonneg R])
      obtain ⟨C, hC, hCnorm⟩ := horth (ε / (opNorm R + 1)) hδ
      refine ⟨C, hC, ?_⟩
      calc opNorm (scattering C * X - scattering B * X)
          = opNorm ((scattering C * Xo - scattering B * Xo) * R) := by
              rw [hXR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
        _ ≤ opNorm (scattering C * Xo - scattering B * Xo) * opNorm R := opNorm_mul_le _ _
        _ < (ε / (opNorm R + 1)) * (opNorm R + 1) := by
              have hnn : 0 ≤ opNorm R := opNorm_nonneg R
              have h1 : opNorm (scattering C * Xo - scattering B * Xo) * opNorm R ≤
                  opNorm (scattering C * Xo - scattering B * Xo) * (opNorm R + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (opNorm_nonneg _)
              have h2 : opNorm (scattering C * Xo - scattering B * Xo) * (opNorm R + 1) <
                  (ε / (opNorm R + 1)) * (opNorm R + 1) :=
                mul_lt_mul_of_pos_right hCnorm (by linarith)
              linarith
        _ = ε := div_mul_cancel₀ ε (by linarith [opNorm_nonneg R])
    intro δ hδ
    set Y : Matrix (Fin N) (Fin m) ℂ := scattering B * Xo
    have hY : Yᴴ * Y = 1 := by
      simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (scattering B)ᴴ (scattering B) Xo,
        scattering_conjTranspose_mul hB, Matrix.one_mul, hXo]
    let H0 : Matrix (Fin N_R) (Fin M) ℂ :=
      fun i j => if i.1 = j.1 ∧ i.1 < m then 1 else 0
    let F : Matrix (Fin N_R) (Fin N) ℂ :=
      fun i a => if h : i.1 < m then Yᴴ ⟨i.1, h⟩ a else 0
    let Gmat : Matrix (Fin N) (Fin M) ℂ :=
      fun a j => if h : j.1 < m then Xo a ⟨j.1, h⟩ else 0
    have hcap_block : ∀ (T : Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin N_R) (Fin N_R) ℂ),
        capObj (H0 + F * T * Gmat) Q =
        capObj (1 + Yᴴ * T * Xo) (Q.submatrix (Fin.castLE hmNR) (Fin.castLE hmNR)) := by
      intro T Q
      apply capObj_block_embed hmM hmNR (H0 + F * T * Gmat) (1 + Yᴴ * T * Xo) Q
      intro i j
      by_cases hi : i.1 < m
      · by_cases hj : j.1 < m
        · rw [dif_pos hi, dif_pos hj]
          rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
          congr 1
          · simp [H0, Matrix.one_apply, Fin.ext_iff, hi]
          · apply Finset.sum_congr rfl; intro a _
            rw [Matrix.mul_apply, Matrix.mul_apply]
            simp only [F, Gmat, hi, hj, ↓reduceDIte]
        · rw [dif_pos hi, dif_neg hj]
          rw [Matrix.add_apply, Matrix.mul_apply]
          have h0 : H0 i j = 0 := by simp [H0, show i.1 ≠ j.1 by omega]
          rw [h0, zero_add]
          apply Finset.sum_eq_zero; intro a _; simp [Gmat, hj]
      · rw [dif_neg hi]
        rw [Matrix.add_apply, Matrix.mul_apply]
        have h0 : H0 i j = 0 := by simp [H0, hi]
        rw [h0, zero_add]
        apply Finset.sum_eq_zero; intro a _
        rw [Matrix.mul_apply]
        have h1 : ∑ b : Fin N, F i b * T b a = 0 := by
          apply Finset.sum_eq_zero; intro b _; simp [F, hi]
        rw [h1, zero_mul]
    let Qstar : Matrix (Fin N_R) (Fin N_R) ℂ :=
      Matrix.diagonal (fun i => if i.1 < m then ((P / (m : ℝ) : ℝ) : ℂ) else 0)
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : m ≠ 0))
    have hQstar_adm : IsAdmissibleCov user P Qstar := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.posSemidef_diagonal_iff]
        intro i
        split_ifs
        · rw [Complex.le_def]; simp [div_nonneg hP.le hm_pos_r.le]
        · exact le_rfl
      · intro i j hij
        have hne : i ≠ j := fun h => hij (congrArg user h)
        simp [Qstar, hne]
      · rw [Matrix.trace_diagonal, Complex.re_sum]
        have hsum : ∑ i : Fin N_R, (if i.1 < m then ((P / (m : ℝ) : ℝ) : ℂ) else 0).re = P := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N_R => i.1 < m)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N_R => ¬ i.1 < m),
              (if i.1 < m then ((P / (m : ℝ) : ℝ) : ℂ) else 0).re = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            simp [(Finset.mem_filter.mp hi).2]
          rw [h0, add_zero]
          have hcard : (Finset.univ.filter (fun i : Fin N_R => i.1 < m)).card = m := by
            refine Finset.card_eq_of_equiv_fin ?_
            exact ⟨fun ⟨i, hi⟩ => ⟨i.1, (Finset.mem_filter.mp hi).2⟩,
              fun k => ⟨Fin.castLE hmNR k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩,
              fun ⟨i, _⟩ => by ext; rfl, fun k => by ext; rfl⟩
          calc ∑ i ∈ Finset.univ.filter (fun i : Fin N_R => i.1 < m),
                (if i.1 < m then ((P / (m : ℝ) : ℝ) : ℂ) else 0).re
              = ∑ _i ∈ Finset.univ.filter (fun i : Fin N_R => i.1 < m), (P / (m : ℝ)) := by
                  apply Finset.sum_congr rfl; intro i hi
                  simp [(Finset.mem_filter.mp hi).2]
            _ = (m : ℝ) * (P / (m : ℝ)) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
            _ = P := mul_div_cancel₀ P hm_pos_r.ne'
        linarith
    have hCstar_ge : (m : ℝ) * Real.log (1 + 4 * P / (m : ℝ)) ≤ C_star user H0 F Gmat P := by
      have hB_mem : B ∈ ContinuousBSet (⊤ : SimpleGraph (Fin N)) := by
        rw [continuousBSet_eq_graphSymmSet]
        exact ⟨hB, fun i j hij h => absurd (by simp [hij]) h⟩
      have hval : capObj (effChannel H0 F Gmat B) Qstar =
          (m : ℝ) * Real.log (1 + 4 * P / (m : ℝ)) := by
        rw [effChannel, hcap_block (scattering B) Qstar]
        have hJ : 1 + Yᴴ * scattering B * Xo = (2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
          have : Yᴴ * scattering B * Xo = 1 := by
            rw [Matrix.mul_assoc]; exact hY
          rw [this, two_smul]
        have hQ0 : Qstar.submatrix (Fin.castLE hmNR) (Fin.castLE hmNR) =
            ((P / (m : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Qstar, i.2]
          · simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, Qstar]
            exact Matrix.diagonal_apply_ne _ (fun h => hij (Fin.castLE_injective hmNR h))
        rw [hJ, hQ0]
        unfold capObj
        have hmat : (1 : Matrix (Fin m) (Fin m) ℂ) +
            ((2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ *
            (((P / (m : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) *
            ((2 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) =
            ((1 + 4 * P / (m : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp; push_cast; ring
          · simp [hij]
        rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, ← Complex.ofReal_pow,
            Complex.ofReal_re, Real.log_pow, Fintype.card_fin]
      rw [← hval]
      apply le_csSup (capacity_bddAbove user H0 F Gmat hP.le (hsymm_cont ⊤))
      exact ⟨B, hB_mem, Qstar, hQstar_adm, rfl⟩
    have hCcont_ge : (m : ℝ) * Real.log (1 + 4 * P / (m : ℝ)) ≤ C_cont user G H0 F Gmat P := by
      rw [huniv H0 F Gmat]; exact hCstar_ge
    have hseq : ∀ n : ℕ, ∃ C ∈ GraphSymmSet G, ∃ Q, IsAdmissibleCov user P Q ∧
        (m : ℝ) * Real.log (1 + 4 * P / (m : ℝ)) - 1 / ((n : ℝ) + 1) <
        capObj (effChannel H0 F Gmat C) Q := by
      intro n
      have hlt : (m : ℝ) * Real.log (1 + 4 * P / (m : ℝ)) - 1 / ((n : ℝ) + 1) <
          C_cont user G H0 F Gmat P := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hne : { r : ℝ | ∃ C ∈ ContinuousBSet G, ∃ Q, IsAdmissibleCov user P Q ∧
          r = capObj (effChannel H0 F Gmat C) Q }.Nonempty :=
        ⟨capObj (effChannel H0 F Gmat 0) 0, 0, by
          rw [continuousBSet_eq_graphSymmSet]; exact ⟨Matrix.isSymm_zero, fun _ _ _ _ => rfl⟩,
          0, ⟨Matrix.PosSemidef.zero, fun _ _ _ => rfl, by simp [hP.le]⟩, rfl⟩
      obtain ⟨r, ⟨C, hC, Q, hQ, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
      rw [continuousBSet_eq_graphSymmSet] at hC
      exact ⟨C, hC, Q, hQ, hr⟩
    choose Cseq hCseq Qseq hQseq hvalseq using hseq
    -- Pair (scattering (Cseq n), Qseq n) lies in a compact box in the Pi topology
    have : FirstCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
      inferInstanceAs (FirstCountableTopology (Fin N → Fin N → ℂ))
    have : FirstCountableTopology (Matrix (Fin N_R) (Fin N_R) ℂ) :=
      inferInstanceAs (FirstCountableTopology (Fin N_R → Fin N_R → ℂ))
    let K1 : Set (Matrix (Fin N) (Fin N) ℂ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall 0 1
    let K2 : Set (Matrix (Fin N_R) (Fin N_R) ℂ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall 0 P
    let K : Set (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N_R) (Fin N_R) ℂ) := K1 ×ˢ K2
    have hK_compact : IsCompact K :=
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)
    have hmemK : ∀ n, (scattering (Cseq n), Qseq n) ∈ K := by
      intro n
      refine ⟨fun i _ j _ => ?_, fun i _ j _ => ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (norm_entry_le_opNorm _ i j) (scattering_opNorm_le_one (hCseq n).1)
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (norm_entry_le_trace_of_posSemidef (hQseq n).1 i j) (hQseq n).2.2
    obtain ⟨⟨Tinf, Qinf⟩, _, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hmemK
    have hT_tend : Filter.Tendsto (fun n => scattering (Cseq (φ n))) Filter.atTop (nhds Tinf) :=
      (continuous_fst.tendsto _).comp hφ_tend
    have hQ_tend : Filter.Tendsto (fun n => Qseq (φ n)) Filter.atTop (nhds Qinf) :=
      (continuous_snd.tendsto _).comp hφ_tend
    have hTinf_unit : Tinfᴴ * Tinf = 1 := by
      have h1 : Filter.Tendsto (fun n => (scattering (Cseq (φ n)))ᴴ * scattering (Cseq (φ n)))
          Filter.atTop (nhds (Tinfᴴ * Tinf)) :=
        (continuous_matrix_mul_rect continuous_id.matrix_conjTranspose continuous_id).continuousAt.tendsto.comp hT_tend
      have h2 : (fun n => (scattering (Cseq (φ n)))ᴴ * scattering (Cseq (φ n))) = fun _ => 1 := by
        ext n i j; rw [scattering_conjTranspose_mul (hCseq (φ n)).1]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hQinf_psd : Qinf.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · have h1 : Filter.Tendsto (fun n => (Qseq (φ n))ᴴ) Filter.atTop (nhds Qinfᴴ) :=
          continuous_id.matrix_conjTranspose.continuousAt.tendsto.comp hQ_tend
        have h2 : (fun n => (Qseq (φ n))ᴴ) = fun n => Qseq (φ n) := by
          ext n i j; exact congrFun (congrFun (hQseq (φ n)).1.1 i) j
        rw [h2] at h1
        exact tendsto_nhds_unique h1 hQ_tend
      · have h1 : Filter.Tendsto (fun n => star x ⬝ᵥ (Qseq (φ n)).mulVec x)
            Filter.atTop (nhds (star x ⬝ᵥ Qinf.mulVec x)) := by
          have hcont : Continuous (fun M : Matrix (Fin N_R) (Fin N_R) ℂ => star x ⬝ᵥ M.mulVec x) := by
            simp only [Matrix.mulVec, dotProduct]
            have hent : ∀ i j, Continuous (fun M : Matrix (Fin N_R) (Fin N_R) ℂ => M i j) :=
              fun i j => continuous_apply_apply i j
            fun_prop
          exact hcont.continuousAt.tendsto.comp hQ_tend
        have hpsd_n : ∀ n, (0 : ℂ) ≤ star x ⬝ᵥ (Qseq (φ n)).mulVec x :=
          fun n => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hQseq (φ n)).1).2 x
        rw [Complex.le_def]
        refine ⟨?_, ?_⟩
        · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h1)
            (Filter.Eventually.of_forall fun n => (Complex.le_def.mp (hpsd_n n)).1)
        · have him : Filter.Tendsto (fun n => (star x ⬝ᵥ (Qseq (φ n)).mulVec x).im)
              Filter.atTop (nhds (star x ⬝ᵥ Qinf.mulVec x).im) :=
            Complex.continuous_im.continuousAt.tendsto.comp h1
          have hzero : (fun n => (star x ⬝ᵥ (Qseq (φ n)).mulVec x).im) = fun _ => 0 := by
            ext n; exact ((Complex.le_def.mp (hpsd_n n)).2).symm
          rw [hzero] at him
          exact (tendsto_nhds_unique him tendsto_const_nhds).symm
    have hQinf_tr : (Qinf.trace).re ≤ P := by
      have h1 : Filter.Tendsto (fun n => ((Qseq (φ n)).trace).re) Filter.atTop (nhds (Qinf.trace).re) := by
        have hcont : Continuous (fun M : Matrix (Fin N_R) (Fin N_R) ℂ => (M.trace).re) := by
          simp only [Matrix.trace, Matrix.diag_apply]
          have hent : ∀ i, Continuous (fun M : Matrix (Fin N_R) (Fin N_R) ℂ => M i i) :=
            fun i => continuous_apply_apply i i
          fun_prop
        exact hcont.continuousAt.tendsto.comp hQ_tend
      exact le_of_tendsto h1 (Filter.Eventually.of_forall fun n => (hQseq (φ n)).2.2)
    set Jinf := 1 + Yᴴ * Tinf * Xo
    set Q0inf := Qinf.submatrix (Fin.castLE hmNR) (Fin.castLE hmNR)
    have hJinf_norm : opNorm Jinf ≤ 2 := by
      calc opNorm Jinf
          ≤ opNorm (1 : Matrix (Fin m) (Fin m) ℂ) + opNorm (Yᴴ * Tinf * Xo) := opNorm_add_le _ _
        _ ≤ 1 + (opNorm Yᴴ * opNorm Tinf) * opNorm Xo := by
              have h1 : opNorm (1 : Matrix (Fin m) (Fin m) ℂ) ≤ 1 := opNorm_one_le
              have h2 : opNorm (Yᴴ * Tinf * Xo) ≤ (opNorm Yᴴ * opNorm Tinf) * opNorm Xo :=
                le_trans (opNorm_mul_le _ _) (mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _))
              linarith
        _ ≤ 1 + (1 * 1) * 1 := by
              have hY' : opNorm Yᴴ ≤ 1 := by rw [opNorm_conjTranspose]; exact opNorm_le_one_of_orthonormal Y hY
              have hT' : opNorm Tinf ≤ 1 := opNorm_le_one_of_orthonormal Tinf hTinf_unit
              have hX' : opNorm Xo ≤ 1 := opNorm_le_one_of_orthonormal Xo hXo
              have hprod : (opNorm Yᴴ * opNorm Tinf) * opNorm Xo ≤ (1 * 1) * 1 :=
                mul_le_mul (mul_le_mul hY' hT' (opNorm_nonneg _) zero_le_one) hX' (opNorm_nonneg _) (by norm_num)
              linarith
        _ = 2 := by norm_num
    have hQ0inf_psd : Q0inf.PosSemidef := hQinf_psd.submatrix (Fin.castLE hmNR)
    have hQ0inf_tr : (Q0inf.trace).re ≤ P := by
      have hle : (Q0inf.trace).re ≤ (Qinf.trace).re := by
        rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum]
        calc ∑ i : Fin m, (Qinf (Fin.castLE hmNR i) (Fin.castLE hmNR i)).re
            = ∑ j ∈ Finset.univ.image (Fin.castLE hmNR), (Qinf j j).re := by
                rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hmNR h)]
          _ ≤ ∑ j : Fin N_R, (Qinf j j).re :=
                Finset.sum_le_univ_sum_of_nonneg fun j => psd_diag_re_nonneg hQinf_psd j
      linarith
    have hcap_inf_ge : (m : ℝ) * Real.log (1 + 4 * P / (m : ℝ)) ≤ capObj Jinf Q0inf := by
      have hH_tend : Filter.Tendsto (fun n => H0 + F * scattering (Cseq (φ n)) * Gmat)
          Filter.atTop (nhds (H0 + F * Tinf * Gmat)) :=
        (continuous_const.add
          (continuous_matrix_mul_rect (continuous_matrix_mul_rect continuous_const continuous_id)
            continuous_const)).continuousAt.tendsto.comp hT_tend
      have hcap_tend : Filter.Tendsto (fun n => capObj (effChannel H0 F Gmat (Cseq (φ n))) (Qseq (φ n)))
          Filter.atTop (nhds (capObj (H0 + F * Tinf * Gmat) Qinf)) := by
        simp only [effChannel]
        exact tendsto_capObj_pair hQinf_psd hH_tend hQ_tend
      rw [← hcap_block Tinf Qinf]
      have hlim : Filter.Tendsto (fun n => (m : ℝ) * Real.log (1 + 4 * P / (m : ℝ)) - 1 / ((φ n : ℝ) + 1))
          Filter.atTop (nhds ((m : ℝ) * Real.log (1 + 4 * P / (m : ℝ)) - 0)) := by
        apply Filter.Tendsto.sub tendsto_const_nhds
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      rw [sub_zero] at hlim
      exact le_of_tendsto_of_tendsto hlim hcap_tend
        (Filter.Eventually.of_forall fun n => le_of_lt (hvalseq (φ n)))
    obtain ⟨hcap_le, hcap_eq⟩ := active_block_bound_and_eq hm_pos hP Jinf Q0inf hJinf_norm hQ0inf_psd hQ0inf_tr
    have hJinf_eq : Jinfᴴ * Jinf = (4 : ℂ) • 1 := hcap_eq (le_antisymm hcap_le hcap_inf_ge)
    have hTinf_eq : Tinf * Xo = Y := unitary_action_eq_of_block_norm Tinf hTinf_unit Xo Y hXo hY hJinf_eq
    have hnorm_tend : Filter.Tendsto (fun n => opNorm (scattering (Cseq (φ n)) * Xo - Y))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n => ∑ i, ∑ j, ‖(scattering (Cseq (φ n)) * Xo - Y) i j‖)
          Filter.atTop (nhds 0) := by
        have hsub_tend : Filter.Tendsto (fun n => scattering (Cseq (φ n)) * Xo - Y)
            Filter.atTop (nhds 0) := by
          rw [← sub_self Y, ← hTinf_eq]
          exact ((continuous_matrix_mul_rect continuous_id continuous_const).sub
            continuous_const).continuousAt.tendsto.comp hT_tend
        have hcont : Continuous (fun A : Matrix (Fin N) (Fin m) ℂ => ∑ i, ∑ j, ‖A i j‖) := by
          have hent : ∀ i j, Continuous (fun A : Matrix (Fin N) (Fin m) ℂ => A i j) :=
            fun i j => continuous_apply_apply i j
          fun_prop
        have hcomp := hcont.continuousAt.tendsto.comp hsub_tend
        have h0val : (∑ i : Fin N, ∑ j : Fin m, ‖(0 : Matrix (Fin N) (Fin m) ℂ) i j‖) = 0 := by simp
        rw [h0val] at hcomp
        exact hcomp
      exact squeeze_zero (fun n => opNorm_nonneg _) (fun n => opNorm_le_sum_norm _) h0
    obtain ⟨n, hn⟩ := (hnorm_tend.eventually (gt_mem_nhds hδ)).exists
    exact ⟨Cseq (φ n), hCseq (φ n), hn⟩
  · -- Backward: SurfaceApprox → universal equality
    intro happrox H0 F Gmat
    apply le_antisymm
    · apply csSup_le_csSup (capacity_bddAbove user H0 F Gmat hP.le (hsymm_cont ⊤))
      · exact ⟨capObj (effChannel H0 F Gmat 0) 0, 0, by
          rw [continuousBSet_eq_graphSymmSet]; exact ⟨Matrix.isSymm_zero, fun _ _ _ _ => rfl⟩,
          0, ⟨Matrix.PosSemidef.zero, fun _ _ _ => rfl, by simp [hP.le]⟩, rfl⟩
      · rintro r ⟨C, hC, Q, hQ, rfl⟩
        rw [continuousBSet_eq_graphSymmSet] at hC
        exact ⟨C, by rw [continuousBSet_eq_graphSymmSet]; exact ⟨hC.1, fun i j hij h => absurd (by simp [hij]) h⟩,
          Q, hQ, rfl⟩
    · apply csSup_le
      · exact ⟨capObj (effChannel H0 F Gmat 0) 0, 0, by
          rw [continuousBSet_eq_graphSymmSet]; exact ⟨Matrix.isSymm_zero, fun _ _ _ _ => rfl⟩,
          0, ⟨Matrix.PosSemidef.zero, fun _ _ _ => rfl, by simp [hP.le]⟩, rfl⟩
      · rintro r ⟨B, hB, Q, hQ, rfl⟩
        rw [continuousBSet_eq_graphSymmSet] at hB
        have hex_approx : ∀ δ : ℝ, 0 < δ → ∃ C ∈ GraphSymmSet G,
            opNorm (effChannel H0 F Gmat C - effChannel H0 F Gmat B) < δ := by
          intro δ hδ
          have hcases : m = M ∨ m = N_R ∨ m = N := by unfold m D_dim; omega
          rcases hcases with hm_eq | hm_eq | hm_eq
          · let X : Matrix (Fin N) (Fin m) ℂ := Gmat.submatrix id (finCongr hm_eq)
            have hδ' : 0 < δ / (opNorm F + 1) := div_pos hδ (by linarith [opNorm_nonneg F])
            obtain ⟨C, hC, hCnorm⟩ := happrox B hB.1 X (δ / (opNorm F + 1)) hδ'
            refine ⟨C, hC, ?_⟩
            have hsub : effChannel H0 F Gmat C - effChannel H0 F Gmat B =
                F * (scattering C * Gmat - scattering B * Gmat) := by
              simp [effChannel, Matrix.mul_sub, Matrix.mul_assoc]
            rw [hsub]
            have hnorm_eq : opNorm (scattering C * Gmat - scattering B * Gmat) =
                opNorm (scattering C * X - scattering B * X) := by
              rw [← opNorm_submatrix_finCongr hm_eq]
              congr 1
            calc opNorm (F * (scattering C * Gmat - scattering B * Gmat))
                ≤ opNorm F * opNorm (scattering C * Gmat - scattering B * Gmat) := opNorm_mul_le _ _
              _ = opNorm F * opNorm (scattering C * X - scattering B * X) := by rw [hnorm_eq]
              _ < (opNorm F + 1) * (δ / (opNorm F + 1)) := by
                    have h1 : opNorm F * opNorm (scattering C * X - scattering B * X) ≤
                        (opNorm F + 1) * opNorm (scattering C * X - scattering B * X) :=
                      mul_le_mul_of_nonneg_right (by linarith) (opNorm_nonneg _)
                    have h2 : (opNorm F + 1) * opNorm (scattering C * X - scattering B * X) <
                        (opNorm F + 1) * (δ / (opNorm F + 1)) :=
                      mul_lt_mul_of_pos_left hCnorm (by linarith [opNorm_nonneg F])
                    linarith
              _ = δ := mul_div_cancel₀ δ (by linarith [opNorm_nonneg F])
          · let X : Matrix (Fin N) (Fin m) ℂ := Fᵀ.submatrix id (finCongr hm_eq)
            have hδ' : 0 < δ / (opNorm Gmat + 1) := div_pos hδ (by linarith [opNorm_nonneg Gmat])
            obtain ⟨C, hC, hCnorm⟩ := happrox B hB.1 X (δ / (opNorm Gmat + 1)) hδ'
            refine ⟨C, hC, ?_⟩
            have hsub : effChannel H0 F Gmat C - effChannel H0 F Gmat B =
                (F * scattering C - F * scattering B) * Gmat := by
              simp [effChannel, Matrix.sub_mul, Matrix.mul_assoc]
            rw [hsub]
            have htr_eq : (F * scattering C - F * scattering B)ᵀ =
                scattering C * Fᵀ - scattering B * Fᵀ := by
              rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
                  scattering_transpose hC.1, scattering_transpose hB.1]
            have hnorm_eq : opNorm (F * scattering C - F * scattering B) =
                opNorm (scattering C * X - scattering B * X) := by
              rw [← opNorm_transpose, htr_eq, ← opNorm_submatrix_finCongr hm_eq]
              congr 1
            calc opNorm ((F * scattering C - F * scattering B) * Gmat)
                ≤ opNorm (F * scattering C - F * scattering B) * opNorm Gmat := opNorm_mul_le _ _
              _ = opNorm (scattering C * X - scattering B * X) * opNorm Gmat := by rw [hnorm_eq]
              _ < (δ / (opNorm Gmat + 1)) * (opNorm Gmat + 1) := by
                    have h1 : opNorm (scattering C * X - scattering B * X) * opNorm Gmat ≤
                        opNorm (scattering C * X - scattering B * X) * (opNorm Gmat + 1) :=
                      mul_le_mul_of_nonneg_left (by linarith) (opNorm_nonneg _)
                    have h2 : opNorm (scattering C * X - scattering B * X) * (opNorm Gmat + 1) <
                        (δ / (opNorm Gmat + 1)) * (opNorm Gmat + 1) :=
                      mul_lt_mul_of_pos_right hCnorm (by linarith [opNorm_nonneg Gmat])
                    linarith
              _ = δ := div_mul_cancel₀ δ (by linarith [opNorm_nonneg Gmat])
          · let X : Matrix (Fin N) (Fin m) ℂ := (1 : Matrix (Fin N) (Fin N) ℂ).submatrix id (finCongr hm_eq)
            have hdenom : 0 < opNorm F * opNorm Gmat + 1 := by
              have := mul_nonneg (opNorm_nonneg F) (opNorm_nonneg Gmat)
              linarith
            obtain ⟨C, hC, hCnorm⟩ := happrox B hB.1 X (δ / (opNorm F * opNorm Gmat + 1)) (div_pos hδ hdenom)
            refine ⟨C, hC, ?_⟩
            have hsub : effChannel H0 F Gmat C - effChannel H0 F Gmat B =
                F * (scattering C - scattering B) * Gmat := by
              simp [effChannel, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
            rw [hsub]
            have hnorm_eq : opNorm (scattering C - scattering B) =
                opNorm (scattering C * X - scattering B * X) := by
              rw [← opNorm_submatrix_finCongr hm_eq]
              congr 1; ext i j; simp [X, Matrix.mul_apply, Matrix.one_apply]
            calc opNorm (F * (scattering C - scattering B) * Gmat)
                ≤ opNorm (F * (scattering C - scattering B)) * opNorm Gmat := opNorm_mul_le _ _
              _ ≤ (opNorm F * opNorm (scattering C - scattering B)) * opNorm Gmat :=
                    mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
              _ = (opNorm F * opNorm Gmat) * opNorm (scattering C * X - scattering B * X) := by
                    rw [hnorm_eq]; ring
              _ < (opNorm F * opNorm Gmat + 1) * (δ / (opNorm F * opNorm Gmat + 1)) := by
                    have h1 : (opNorm F * opNorm Gmat) * opNorm (scattering C * X - scattering B * X) ≤
                        (opNorm F * opNorm Gmat + 1) * opNorm (scattering C * X - scattering B * X) :=
                      mul_le_mul_of_nonneg_right (by linarith) (opNorm_nonneg _)
                    have h2 : (opNorm F * opNorm Gmat + 1) * opNorm (scattering C * X - scattering B * X) <
                        (opNorm F * opNorm Gmat + 1) * (δ / (opNorm F * opNorm Gmat + 1)) :=
                      mul_lt_mul_of_pos_left hCnorm hdenom
                    linarith
              _ = δ := mul_div_cancel₀ δ hdenom.ne'
        have hseqC : ∀ n : ℕ, ∃ C ∈ GraphSymmSet G,
            opNorm (effChannel H0 F Gmat C - effChannel H0 F Gmat B) < 1 / ((n : ℝ) + 1) :=
          fun n => hex_approx (1 / ((n : ℝ) + 1)) (by positivity)
        choose Cseq hCseq hCnorm using hseqC
        have hH_tend : Filter.Tendsto (fun n => effChannel H0 F Gmat (Cseq n))
            Filter.atTop (nhds (effChannel H0 F Gmat B)) := by
          change Filter.Tendsto (fun n => (fun i j => effChannel H0 F Gmat (Cseq n) i j : Fin N_R → Fin M → ℂ))
            Filter.atTop (nhds (fun i j => effChannel H0 F Gmat B i j))
          rw [tendsto_pi_nhds]; intro i
          rw [tendsto_pi_nhds]; intro j
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hε
          refine ⟨N0, fun n hn => ?_⟩
          rw [dist_eq_norm]
          have h1 : ‖(effChannel H0 F Gmat (Cseq n) - effChannel H0 F Gmat B) i j‖ ≤
              opNorm (effChannel H0 F Gmat (Cseq n) - effChannel H0 F Gmat B) := norm_entry_le_opNorm _ i j
          have h2 := hCnorm n
          have h3 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N0 : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          exact lt_of_le_of_lt (le_trans h1 h2.le) (lt_of_le_of_lt h3 hN0)
        have hcap_tend := (continuous_capObj Q hQ.1).continuousAt.tendsto.comp hH_tend
        exact le_of_tendsto hcap_tend (Filter.Eventually.of_forall fun n => by
          apply le_csSup (capacity_bddAbove user H0 F Gmat hP.le (hsymm_cont G))
          exact ⟨Cseq n, by rw [continuousBSet_eq_graphSymmSet]; exact hCseq n, Q, hQ, rfl⟩)

end InfoTheory.PaperProofs.RisConnectivity
