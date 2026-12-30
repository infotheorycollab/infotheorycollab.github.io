import InfoTheory.PaperProofs.PauliHashingGapSupport.LocalBoundActual

/-!
# Theorem 1 Local Inequality for Arbitrary Finite References (BB84 & General Pauli)

Completes Handover Item 1 by reducing any `ρ : DensityMatrix (2 * m)` (`0 < m`, arbitrary
possibly singular marginal `σ = partialTraceA ρ.mat`) to the diagonal full-rank case
(`theorem1_local_diag_pos`) via unitary diagonalization of `σ` and support restriction to
`supp(σ)`, yielding:
- `theorem1_local_bb84_actual`
- `theorem1_local_genPauli_actual`
- `theorem1_local_genPauli_uniform_actual`
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-- If `A` is PSD and `(A i i).re = 0`, then the `i`-th row and column of `A` vanish. -/
theorem posSemidef_entry_eq_zero_of_diag_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {i : Fin d} (hi : (A i i).re = 0) (j : Fin d) :
    A i j = 0 ∧ A j i = 0 := by
  have hAii : A i i = 0 := by
    have hH := congrFun (congrFun hA.isHermitian.eq i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
    have him : (A i i).im = 0 := by
      have := congrArg Complex.im hH; simp at this; linarith
    exact Complex.ext hi him
  have hAjj_nn : 0 ≤ (A j j).re := by
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (Pi.single j 1)
    have hdot : star (Pi.single j (1 : ℂ)) ⬝ᵥ A.mulVec (Pi.single j 1) = A j j := by
      simp [Matrix.mulVec_single]
    rw [hdot] at hv; exact (Complex.le_def.mp hv).1
  have hAij : A i j = 0 := by
    by_contra hne
    -- Test v = t • e_i - (star (A i j)) • e_j for real t:
    -- vᴴ A v = |A i j|^2 * (A j j) - 2 t |A i j|^2 < 0 for large t!
    let t : ℝ := (A j j).re + 1
    let v : Fin d → ℂ := (t : ℂ) • Pi.single i (1 : ℂ) - (star (A i j)) • Pi.single j (1 : ℂ)
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v
    have hji : A j i = star (A i j) := by
      have := congrFun (congrFun hA.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hcalc : star v ⬝ᵥ A.mulVec v =
        ((Complex.normSq (A i j) : ℝ) : ℂ) * A j j -
        ((2 * t * Complex.normSq (A i j) : ℝ) : ℂ) := by
      have hv_mul : A.mulVec v =
          (t : ℂ) • A.mulVec (Pi.single i 1) - (star (A i j)) • A.mulVec (Pi.single j 1) := by
        simp [v, Matrix.mulVec_sub, Matrix.mulVec_smul]
      rw [hv_mul]
      have hsv : star v =
          (t : ℂ) • (Pi.single i (1 : ℂ)) - (A i j) • (Pi.single j (1 : ℂ)) := by
        ext k
        simp only [v, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          star_sub, star_mul', star_star]
        by_cases h1 : k = i <;> by_cases h2 : k = j <;>
          simp [Pi.single_apply, h1, h2, Complex.star_def, Complex.conj_ofReal]
      have hdot : ∀ p q : Fin d,
          (Pi.single p (1 : ℂ)) ⬝ᵥ A.mulVec (Pi.single q 1) = A p q := fun p q => by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hsv, dotProduct_sub, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, hdot, hdot, hdot, hdot]
      simp only [smul_eq_mul, hAii, hji]
      have hns1 : A i j * star (A i j) = (Complex.normSq (A i j) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      push_cast
      linear_combination A j j * hns1 - 2 * (t : ℂ) * hns1
    rw [hcalc] at hv
    have hre := (Complex.le_def.mp hv).1
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hns_pos : 0 < Complex.normSq (A i j) := Complex.normSq_pos.mpr hne
    dsimp [t] at hre
    nlinarith
  have hAji : A j i = 0 := by
    have := congrFun (congrFun hA.isHermitian.eq j) i
    simp only [Matrix.conjTranspose_apply, hAij, star_zero] at this
    exact this.symm
  exact ⟨hAij, hAji⟩

/-- For an injective index map `emb : Fin d' → Fin d`, if `V` is PSD and vanishes outside
`range emb`, `V' a b = V (emb a) (emb b)`, and `w i = 0` outside `range emb`, then
`relEntropyNat V (diag w) = relEntropyNat V' (diag (w ∘ emb))`. -/
theorem relEntropyNat_emb_restrict {d d' : ℕ} (emb : Fin d' → Fin d) (hemb : Function.Injective emb)
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : V.PosSemidef)
    (w : Fin d → ℝ)
    (hsuppV : ∀ i j : Fin d, (∀ a : Fin d', emb a ≠ i) ∨ (∀ b : Fin d', emb b ≠ j) → V i j = 0)
    (hsuppW : ∀ i : Fin d, (∀ a : Fin d', emb a ≠ i) → w i = 0) :
    let V' : Matrix (Fin d') (Fin d') ℂ := Matrix.of fun a b => V (emb a) (emb b)
    relEntropyNat V (Matrix.diagonal (fun i => (w i : ℂ))) =
      relEntropyNat V' (Matrix.diagonal (fun a => (w (emb a) : ℂ))) := by
  intro V'
  let W : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (w i : ℂ))
  let W' : Matrix (Fin d') (Fin d') ℂ := Matrix.diagonal (fun a => (w (emb a) : ℂ))
  have hWH : W.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [W]
    · simp [W, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hW'H : W'.IsHermitian := by
    ext a b; by_cases h : a = b
    · subst h; simp [W']
    · simp [W', Matrix.conjTranspose_apply, h, Ne.symm h]
  let M : Matrix (Fin d) (Fin d') ℂ := Matrix.of fun i a => if i = emb a then 1 else 0
  have hMHM : Mᴴ * M = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ i : Fin d,
        star (if i = emb a then (1 : ℂ) else 0) * (if i = emb b then 1 else 0) =
        if i = emb a ∧ a = b then 1 else 0 := by
      intro i
      by_cases ha : i = emb a
      · by_cases hb : i = emb b
        · have hab : a = b := hemb (ha.symm.trans hb)
          simp [ha, hb, hab]
        · have hab : a ≠ b := fun h => hb (h ▸ ha)
          rw [if_pos ha, if_neg hb, if_neg (fun h => hab h.2), mul_zero]
      · simp [ha]
    simp_rw [hterm]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hV_eq : V = M * V' * Mᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, V', Matrix.of_apply]
    by_cases hi : ∃ a : Fin d', emb a = i
    · rcases hi with ⟨a, ha⟩
      by_cases hj : ∃ b : Fin d', emb b = j
      · rcases hj with ⟨b, hb⟩
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [ha, hb]
          · intro a' _ ha'
            have hne : i ≠ emb a' := fun h => ha' (hemb (ha.trans h)).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro b' _ hb'
          have hne : j ≠ emb b' := fun h => hb' (hemb (hb.trans h)).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ b) h
      · push_neg at hj
        rw [hsuppV i j (Or.inr hj)]
        symm; refine Finset.sum_eq_zero fun b _ => ?_
        simp [Ne.symm (hj b)]
    · push_neg at hi
      rw [hsuppV i j (Or.inl hi)]
      symm; refine Finset.sum_eq_zero fun b _ => ?_
      have h0 : ∑ x : Fin d', (if i = emb x then (1 : ℂ) else 0) * V (emb x) (emb b) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [Ne.symm (hi a)]
      rw [h0, zero_mul]
  have hV'_psd : V'.PosSemidef := by
    have heq : V' = Mᴴ * V * M := by
      rw [hV_eq]; simp only [Matrix.mul_assoc]; rw [hMHM, Matrix.mul_one, ← Matrix.mul_assoc, hMHM, Matrix.one_mul]
    rw [heq]
    simpa [Matrix.conjTranspose_conjTranspose] using hV.conjTranspose_mul_mul_same M
  have hS_eq : vnEntropyNat V = vnEntropyNat V' := by
    let R := matSqrt V'
    have hRH : R.IsHermitian := by
      unfold R matSqrt; rw [dite_eq_left hV'_psd.isHermitian]
      let U : Matrix (Fin d') (Fin d') ℂ := hV'_psd.isHermitian.eigenvectorUnitary
      let D : Matrix (Fin d') (Fin d') ℂ :=
        Matrix.diagonal (fun a => ((Real.sqrt (max (hV'_psd.isHermitian.eigenvalues a) 0) : ℝ) : ℂ))
      have hD : D.IsHermitian := by
        ext a b; by_cases h : a = b
        · subst h; simp [D]
        · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
      change (U * D * Uᴴ).IsHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]
    have hRR : R * R = V' := by
      unfold R matSqrt; rw [dite_eq_left hV'_psd.isHermitian]
      let U : Matrix (Fin d') (Fin d') ℂ := hV'_psd.isHermitian.eigenvectorUnitary
      have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hV'_psd.isHermitian.eigenvectorUnitary.2
      let D := Matrix.diagonal (fun a => ((Real.sqrt (max (hV'_psd.isHermitian.eigenvalues a) 0) : ℝ) : ℂ))
      have hDD : D * D = Matrix.diagonal (fun a => (hV'_psd.isHermitian.eigenvalues a : ℂ)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext a
        have hnn : 0 ≤ hV'_psd.isHermitian.eigenvalues a := hV'_psd.eigenvalues_nonneg a
        rw [max_eq_left hnn, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
      have hspec : V' = U * Matrix.diagonal (fun a => (hV'_psd.isHermitian.eigenvalues a : ℂ)) * Uᴴ := by
        have h := hV'_psd.isHermitian.spectral_theorem
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using h
      change (U * D * Uᴴ) * (U * D * Uᴴ) = V'
      calc (U * D * Uᴴ) * (U * D * Uᴴ)
          = U * D * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU'U]; simp [Matrix.mul_assoc]
        _ = V' := by rw [hDD, ← hspec]
    have hV_MR : V = (M * R) * (M * R)ᴴ := by
      rw [Matrix.conjTranspose_mul, hRH.eq, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRR,
        ← Matrix.mul_assoc, ← hV_eq]
    have hV'_MR : V' = (M * R)ᴴ * (M * R) := by
      rw [Matrix.conjTranspose_mul, hRH.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hMHM,
        Matrix.one_mul, hRR]
    rw [hV_MR, hV'_MR]
    exact vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul (M * R)
  have hlin_diag : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (f : Fin k → ℝ)
      (hD : (Matrix.diagonal (fun i => (f i : ℂ))).IsHermitian),
      (∑ i : Fin k, (((hD.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)ᴴ * A *
        (hD.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)) i i).re * Real.log (hD.eigenvalues i)) =
      ∑ i : Fin k, (A i i).re * Real.log (f i) := by
    intro k A f hD
    let U : Matrix (Fin k) (Fin k) ℂ := hD.eigenvectorUnitary
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.2
    have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.2
    have hspec : Matrix.diagonal (fun i => (f i : ℂ)) =
        U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
      have h := hD.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    have hinter : Matrix.diagonal (fun i => (f i : ℂ)) * U =
        U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by
      calc Matrix.diagonal (fun i => (f i : ℂ)) * U
          = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            conv_lhs => rw [hspec]
            rw [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by rw [hU'U, Matrix.mul_one]
    have hU_zero : ∀ i j : Fin k, f i ≠ hD.eigenvalues j → U i j = 0 := by
      intro i j hne
      have hij := congrFun (congrFun hinter i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have hsub : ((f i : ℂ) - (hD.eigenvalues j : ℂ)) * U i j = 0 := by linear_combination hij
      have hneC : (f i : ℂ) - (hD.eigenvalues j : ℂ) ≠ 0 := fun h =>
        hne (Complex.ofReal_injective (sub_eq_zero.mp h))
      exact (mul_eq_zero.mp hsub).resolve_left hneC
    have hinter_log : Matrix.diagonal (fun i => (Real.log (f i) : ℂ)) * U =
        U * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ)) := by
      ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : f i = hD.eigenvalues j
      · rw [h]; ring
      · simp [hU_zero i j h]
    have htr : ((Uᴴ * A * U) * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ))).trace =
        (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))).trace := by
      calc ((Uᴴ * A * U) * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ))).trace
          = (Uᴴ * A * (U * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Uᴴ * A * (Matrix.diagonal (fun i => (Real.log (f i) : ℂ)) * U)).trace := by
            rw [← hinter_log]
        _ = ((Uᴴ * A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))) * U).trace := by
            simp only [Matrix.mul_assoc]
        _ = (U * (Uᴴ * A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((U * Uᴴ) * (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))).trace := by rw [hUU, Matrix.one_mul]
    have hre := congrArg Complex.re htr
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum] at hre
    have hconv : ∀ (B : Matrix (Fin k) (Fin k) ℂ) (g : Fin k → ℝ),
        (∑ i : Fin k, (B i i * (g i : ℂ)).re) = ∑ i : Fin k, (B i i).re * g i := fun B g =>
      Finset.sum_congr rfl fun i _ => by simp [Complex.mul_re]
    rw [hconv, hconv] at hre
    exact hre
  unfold relEntropyNat
  rw [dite_eq_left hWH, dite_eq_left hW'H, hS_eq, hlin_diag V w hWH,
    hlin_diag V' (fun a => w (emb a)) hW'H]
  congr 1
  have hsplit : ∑ i : Fin d, (V i i).re * Real.log (w i) =
      ∑ i ∈ Finset.univ.image emb, (V i i).re * Real.log (w i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hnot : ∀ a : Fin d', emb a ≠ i := fun a ha =>
      hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    simp [hsuppW i hnot]
  rw [hsplit, Finset.sum_image (fun a _ b _ h => hemb h)]
  rfl

private theorem kronMat_one_conj_entry {k m : ℕ} (hm : 0 < m)
    (U : Matrix (Fin m) (Fin m) ℂ) (A : Matrix (Fin (k * m)) (Fin (k * m)) ℂ)
    (i j : Fin k) (a b : Fin m) :
    (kronMat (1 : Matrix (Fin k) (Fin k) ℂ) Uᴴ * A * kronMat (1 : Matrix (Fin k) (Fin k) ℂ) U)
      ⟨i.1 * m + a.1, by nlinarith [i.2, a.2]⟩ ⟨j.1 * m + b.1, by nlinarith [j.2, b.2]⟩ =
    ∑ y : Fin m, ∑ x : Fin m, Uᴴ a y *
      A ⟨i.1 * m + y.1, by nlinarith [i.2, y.2]⟩ ⟨j.1 * m + x.1, by nlinarith [j.2, x.2]⟩ *
      U x b := by
  let e : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
  have he : ∀ (u : Fin k) (v : Fin m), e (u, v) = ⟨u.1 * m + v.1, by nlinarith [u.2, v.2]⟩ := by
    intro u v; apply Fin.ext; simp [e, finProdFinEquiv]; ring
  have hdiv : ∀ (u : Fin k) (v : Fin m),
      (⟨(u.1 * m + v.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [u.2, v.2])⟩ : Fin k) = u := by
    intro u v; apply Fin.ext; dsimp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt v.2, zero_add]
  have hmod : ∀ (u : Fin k) (v : Fin m),
      (⟨(u.1 * m + v.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = v := by
    intro u v; apply Fin.ext; dsimp only
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]
  simp only [Matrix.mul_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [he j x]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp_rw [he i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [kronMat, Matrix.of_apply]
      rw [hdiv i a, hmod i a, hdiv i y, hmod i y, hdiv j x, hmod j x, hdiv j b, hmod j b]
      simp [Matrix.one_apply]
    · intro u _ hu
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [he u y]
      simp only [kronMat, Matrix.of_apply]
      rw [hdiv i a, hdiv u y]
      simp [Matrix.one_apply, Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro u _ hu
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [he u x]
    simp only [kronMat, Matrix.of_apply]
    rw [hdiv u x, hdiv j b]
    simp [Matrix.one_apply, hu]
  · intro h; exact absurd (Finset.mem_univ j) h

set_option maxHeartbeats 400000 in
/-- Reduction of any `ρ : DensityMatrix (2 * m)` (`0 < m`) to a density matrix `ρ'` on `2 * m'`
(`0 < m'`) with strictly positive diagonal marginal `diag(s')`, preserving `localDivB` and `localDivE`. -/
theorem reduce_to_diag_pos_marginal {p : Fin 4 → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    {m : ℕ} (hm : 0 < m) (ρ : DensityMatrix (2 * m)) :
    ∃ (m' : ℕ) (_ : 0 < m') (ρ' : DensityMatrix (2 * m')) (s' : Fin m' → ℝ),
      (∀ j, 0 < s' j) ∧ (∑ j : Fin m', s' j = 1) ∧
      partialTraceA ρ'.mat = Matrix.diagonal (fun j => (s' j : ℂ)) ∧
      localDivB p m ρ = localDivB p m' ρ' ∧
      localDivE p m ρ = localDivE p m' ρ' := by
  -- Step 1: Unitary conjugation by I_2 ⊗ U_σᴴ diagonalizes σ = partialTraceA ρ.mat.
  let σ := partialTraceA ρ.mat
  have hσ_psd : σ.PosSemidef := partialTraceA_posSemidef ρ.posSemidef
  have hσH : σ.IsHermitian := hσ_psd.isHermitian
  let Uσ : Matrix (Fin m) (Fin m) ℂ := hσH.eigenvectorUnitary
  have hUσ_U : Uσ * Uσᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hσH.eigenvectorUnitary.2
  have hUσ_U' : Uσᴴ * Uσ = 1 := Matrix.mem_unitaryGroup_iff'.mp hσH.eigenvectorUnitary.2
  let s : Fin m → ℝ := hσH.eigenvalues
  have hs_nn : ∀ j, 0 ≤ s j := hσ_psd.eigenvalues_nonneg
  have hσ_diag : Uσᴴ * σ * Uσ = Matrix.diagonal (fun j => (s j : ℂ)) := by
    have hspec : σ = Uσ * Matrix.diagonal (fun j => (s j : ℂ)) * Uσᴴ := by
      have h := hσH.spectral_theorem
      simpa [Uσ, s, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    calc Uσᴴ * σ * Uσ = Uσᴴ * (Uσ * Matrix.diagonal (fun j => (s j : ℂ)) * Uσᴴ) * Uσ := by
          conv_lhs => rw [hspec]
      _ = (Uσᴴ * Uσ) * Matrix.diagonal (fun j => (s j : ℂ)) * (Uσᴴ * Uσ) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (s j : ℂ)) := by rw [hUσ_U']; simp
  have hs_sum : ∑ j : Fin m, s j = 1 := by
    have htr : σ.trace = 1 := by
      rw [← ρ.trace_one]
      simp only [σ, partialTraceA, Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [Finset.sum_comm]
      let e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
      symm
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      have he : e (a, j) = ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ := by
        apply Fin.ext; simp [e, finProdFinEquiv]; ring
      rw [he]
    have htr2 : (∑ j : Fin m, (s j : ℂ)) = σ.trace := by
      rw [← Matrix.trace_diagonal, ← hσ_diag, Matrix.trace_mul_cycle, hUσ_U, Matrix.one_mul]
    rw [htr, ← Complex.ofReal_sum] at htr2
    exact Complex.ofReal_injective (htr2.trans Complex.ofReal_one.symm)
  let W2 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Uσᴴ
  have hW2H : W2ᴴ = kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) Uσ := by
    dsimp [W2]; rw [kronMat_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
  have hW2_unit : W2ᴴ * W2 = 1 ∧ W2 * W2ᴴ = 1 := by
    rw [hW2H]; dsimp [W2]
    exact ⟨by rw [kronMat_mul, Matrix.one_mul, hUσ_U, kronMat_one],
           by rw [kronMat_mul, Matrix.one_mul, hUσ_U', kronMat_one]⟩
  let ρ1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := W2 * ρ.mat * W2ᴴ
  have hρ1_psd : ρ1.PosSemidef := ρ.posSemidef.mul_mul_conjTranspose_same W2
  have hρ1_marg : partialTraceA ρ1 = Matrix.diagonal (fun j => (s j : ℂ)) := by
    rw [← hσ_diag]
    ext j l
    simp only [ρ1, σ, partialTraceA, Matrix.of_apply, W2, hW2H]
    simp_rw [kronMat_one_conj_entry hm Uσ ρ.mat]
    simp only [Matrix.mul_apply, partialTraceA, Matrix.of_apply]
    -- LHS: ∑ a : Fin 2, ∑ y, ∑ x, Uσᴴ j y * ρ (a*m+y, a*m+x) * Uσ x l
    -- RHS: ∑ x, (∑ y, Uσᴴ j y * (∑ a, ρ (a*m+y, a*m+x))) * Uσ x l
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hB_conj : pauliBExt p m ρ1 = W2 * pauliBExt p m ρ.mat * W2ᴴ := by
    unfold pauliBExt
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    apply congrArg ((p i : ℂ) • ·)
    dsimp [ρ1, W2]; rw [hW2H]
    calc kronMat (pauliMat i) 1 * (kronMat 1 Uσᴴ * ρ.mat * kronMat 1 Uσ) * kronMat (pauliMat i) 1
        = (kronMat (pauliMat i) 1 * kronMat 1 Uσᴴ) * ρ.mat * (kronMat 1 Uσ * kronMat (pauliMat i) 1) := by
          simp only [Matrix.mul_assoc]
      _ = (kronMat 1 Uσᴴ * kronMat (pauliMat i) 1) * ρ.mat * (kronMat (pauliMat i) 1 * kronMat 1 Uσ) := by
          simp only [kronMat_mul, Matrix.mul_one, Matrix.one_mul]
      _ = kronMat 1 Uσᴴ * (kronMat (pauliMat i) 1 * ρ.mat * kronMat (pauliMat i) 1) * kronMat 1 Uσ := by
          simp only [Matrix.mul_assoc]
  let W4 : Matrix (Fin (4 * m)) (Fin (4 * m)) ℂ := kronMat (1 : Matrix (Fin 4) (Fin 4) ℂ) Uσᴴ
  have hW4H : W4ᴴ = kronMat (1 : Matrix (Fin 4) (Fin 4) ℂ) Uσ := by
    dsimp [W4]; rw [kronMat_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]
  have hW4_unit : W4ᴴ * W4 = 1 ∧ W4 * W4ᴴ = 1 := by
    rw [hW4H]; dsimp [W4]
    exact ⟨by rw [kronMat_mul, Matrix.one_mul, hUσ_U, kronMat_one],
           by rw [kronMat_mul, Matrix.one_mul, hUσ_U', kronMat_one]⟩
  have hE_conj : pauliEExt p m ρ1 = W4 * pauliEExt p m ρ.mat * W4ᴴ := by
    ext r c
    let ri : Fin 4 := ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
    let ci : Fin 4 := ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
    let ra : Fin m := ⟨r.1 % m, Nat.mod_lt _ hm⟩
    let cb : Fin m := ⟨c.1 % m, Nat.mod_lt _ hm⟩
    have hr_eq : (⟨ri.1 * m + ra.1, by nlinarith [ri.2, ra.2]⟩ : Fin (4 * m)) = r := by
      apply Fin.ext; dsimp [ri, ra]; rw [mul_comm, Nat.div_add_mod]
    have hc_eq : (⟨ci.1 * m + cb.1, by nlinarith [ci.2, cb.2]⟩ : Fin (4 * m)) = c := by
      apply Fin.ext; dsimp [ci, cb]; rw [mul_comm, Nat.div_add_mod]
    rw [← hr_eq, ← hc_eq]
    have hdiv4 : ∀ (i : Fin 4) (a : Fin m),
        (⟨(i.1 * m + a.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [i.2, a.2])⟩ : Fin 4) = i := by
      intro i a; apply Fin.ext; dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.2, zero_add]
    have hmod4_val : ∀ (i : Fin 4) (a : Fin m), (i.1 * m + a.1) % m = a.1 := by
      intro i a
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
    dsimp only [W4]; rw [hW4H, kronMat_one_conj_entry hm Uσ (pauliEExt p m ρ.mat) ri ci ra cb]
    have hρ1_ent : ∀ (v u : Fin 2),
        ρ1 ⟨v.1 * m + ra.1, by nlinarith [v.2, ra.2]⟩ ⟨u.1 * m + cb.1, by nlinarith [u.2, cb.2]⟩ =
        ∑ y : Fin m, ∑ x : Fin m, Uσᴴ ra y *
          ρ.mat ⟨v.1 * m + y.1, by nlinarith [v.2, y.2]⟩ ⟨u.1 * m + x.1, by nlinarith [u.2, x.2]⟩ *
          Uσ x cb := fun v u => by
      dsimp only [ρ1, W2]; rw [hW2H]; exact kronMat_one_conj_entry hm Uσ ρ.mat v u ra cb
    simp only [pauliEExt, Matrix.of_apply]
    simp_rw [hdiv4, hmod4_val, hρ1_ent]
    have hswap4 : ∀ f : Fin 2 → Fin 2 → Fin m → Fin m → ℂ,
        (∑ u, ∑ v, ∑ y, ∑ x, f u v y x) = (∑ y, ∑ x, ∑ u, ∑ v, f u v y x) := by
      intro f
      conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext y; arg 2; ext u; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    trans ∑ u : Fin 2, ∑ v : Fin 2, ∑ y : Fin m, ∑ x : Fin m,
        ((Real.sqrt (p ri * p ci) : ℝ) : ℂ) * ((pauliMat ci * pauliMat ri) u v *
          (Uσᴴ ra y * ρ.mat ⟨v.1 * m + y.1, by nlinarith [v.2, y.2]⟩ ⟨u.1 * m + x.1, by nlinarith [u.2, x.2]⟩ * Uσ x cb))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    · rw [hswap4]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
  -- Step 2: Restrict ρ1 to S_ref = {j : Fin m | 0 < s j}.
  let S_ref := Finset.univ.filter (fun j : Fin m => 0 < s j)
  have hSref_pos : 0 < S_ref.card := by
    rw [Finset.card_pos]
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ j : Fin m, s j = 0 := Finset.sum_eq_zero fun j _ => by
      have hj : ¬ 0 < s j := fun h => by
        have : j ∈ S_ref := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hempty] at this; exact Finset.notMem_empty j this
      exact le_antisymm (not_lt.mp hj) (hs_nn j)
    linarith
  let m' := S_ref.card
  let e_ref : Fin m' ↪o Fin m := S_ref.orderEmbOfFin rfl
  let s' : Fin m' → ℝ := fun j => s (e_ref j)
  have hs'_pos : ∀ j : Fin m', 0 < s' j := fun j => by
    have hmem : e_ref j ∈ S_ref := by
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S_ref rfl]; exact ⟨j, rfl⟩
    exact (Finset.mem_filter.mp hmem).2
  have hs'_sum : ∑ j : Fin m', s' j = 1 := by
    rw [← hs_sum]
    have hsplit : ∑ j : Fin m, s j = ∑ j ∈ S_ref, s j := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hnot : ¬ 0 < s j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact le_antisymm (not_lt.mp hnot) (hs_nn j)
    rw [hsplit]
    refine Finset.sum_nbij (fun j => e_ref j) ?_ ?_ ?_ ?_
    · intro j _; rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S_ref rfl]; exact ⟨j, rfl⟩
    · intro j₁ _ j₂ _ h; exact e_ref.injective h
    · intro j hj; have : j ∈ Set.range e_ref := by rw [Finset.range_orderEmbOfFin]; exact hj
      rcases this with ⟨a, rfl⟩; exact ⟨a, Finset.mem_univ a, rfl⟩
    · intro j _; rfl
  -- Define ρ' on Fin (2 * m') as principal submatrix of ρ1 on Fin 2 × S_ref.
  let emb2 : Fin (2 * m') → Fin (2 * m) := fun idx =>
    ⟨(idx.1 / m') * m + (e_ref ⟨idx.1 % m', Nat.mod_lt _ hSref_pos⟩).1,
      by nlinarith [Nat.div_lt_of_lt_mul (by linarith [idx.2] : idx.1 < m' * 2),
        (e_ref ⟨idx.1 % m', Nat.mod_lt _ hSref_pos⟩).2]⟩
  let ρ'_mat : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ := Matrix.of fun r c => ρ1 (emb2 r) (emb2 c)
  have hρ1_zero_off : ∀ (a : Fin 2) (j : Fin m) (c : Fin (2 * m)),
      s j = 0 → ρ1 ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ c = 0 ∧
                ρ1 c ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ = 0 := by
    intro a j c hsj
    -- ∑_{u : Fin 2} (ρ1 (u, j) (u, j)).re = s j = 0, and each diagonal entry is ≥ 0.
    have hdiag_nn : ∀ u : Fin 2, 0 ≤ (ρ1 ⟨u.1 * m + j.1, by nlinarith [u.2, j.2]⟩
        ⟨u.1 * m + j.1, by nlinarith [u.2, j.2]⟩).re := by
      intro u
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ1_psd).2
        (Pi.single ⟨u.1 * m + j.1, by nlinarith [u.2, j.2]⟩ 1)
      have hdot : star (Pi.single ⟨u.1 * m + j.1, by nlinarith [u.2, j.2]⟩ (1 : ℂ)) ⬝ᵥ
          ρ1.mulVec (Pi.single ⟨u.1 * m + j.1, by nlinarith [u.2, j.2]⟩ 1) =
          ρ1 ⟨u.1 * m + j.1, by nlinarith [u.2, j.2]⟩ ⟨u.1 * m + j.1, by nlinarith [u.2, j.2]⟩ := by
        simp [Matrix.mulVec_single]
      rw [hdot] at hv; exact (Complex.le_def.mp hv).1
    have hdiag_sum : ∑ u : Fin 2, (ρ1 ⟨u.1 * m + j.1, by nlinarith [u.2, j.2]⟩
        ⟨u.1 * m + j.1, by nlinarith [u.2, j.2]⟩).re = 0 := by
      have hjj := congrFun (congrFun hρ1_marg j) j
      simp only [partialTraceA, Matrix.of_apply, Matrix.diagonal_apply_eq] at hjj
      have hre := congrArg Complex.re hjj
      rw [Complex.re_sum, Complex.ofReal_re, hsj] at hre
      exact hre
    have hdiag_zero : (ρ1 ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩
        ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩).re = 0 := by
      have hle := Finset.single_le_sum (fun u _ => hdiag_nn u) (Finset.mem_univ a)
      linarith [hdiag_nn a]
    exact posSemidef_entry_eq_zero_of_diag_zero hρ1_psd hdiag_zero c
  have hρ'_psd : ρ'_mat.PosSemidef := by
    let M : Matrix (Fin (2 * m)) (Fin (2 * m')) ℂ := Matrix.of fun i r => if i = emb2 r then 1 else 0
    have heq : ρ'_mat = Mᴴ * ρ1 * M := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, ρ'_mat, Matrix.of_apply]
      rw [Finset.sum_eq_single (emb2 c)]
      · rw [Finset.sum_eq_single (emb2 r)]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    simpa [Matrix.conjTranspose_conjTranspose] using hρ1_psd.conjTranspose_mul_mul_same M
  have hρ'_marg : partialTraceA ρ'_mat = Matrix.diagonal (fun j => (s' j : ℂ)) := by
    have hdivmod' : ∀ (a : Fin 2) (j : Fin m'),
        (a.1 * m' + j.1) / m' = a.1 ∧ (a.1 * m' + j.1) % m' = j.1 := by
      intro a j
      exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSref_pos, Nat.div_eq_of_lt j.2, zero_add],
             by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]⟩
    ext j l
    simp only [partialTraceA, ρ'_mat, Matrix.of_apply, Matrix.diagonal_apply, emb2,
      (hdivmod' _ _).1, (hdivmod' _ _).2]
    have h1 := congrFun (congrFun hρ1_marg (e_ref j)) (e_ref l)
    simp only [partialTraceA, Matrix.of_apply, Matrix.diagonal_apply] at h1
    rw [h1]
    by_cases hjl : j = l
    · subst hjl; simp [s']
    · have hne : e_ref j ≠ e_ref l := fun h => hjl (e_ref.injective h)
      simp [hjl, hne]
  have hρ'_tr : ρ'_mat.trace = 1 := by
    have htr : ρ'_mat.trace = (partialTraceA ρ'_mat).trace := by
      simp only [partialTraceA, Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [Finset.sum_comm]
      let e : Fin 2 × Fin m' ≃ Fin (2 * m') := finProdFinEquiv
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      have he : e (a, j) = ⟨a.1 * m' + j.1, by nlinarith [a.2, j.2]⟩ := by
        apply Fin.ext; simp [e, finProdFinEquiv]; ring
      rw [he]
    rw [htr, hρ'_marg, Matrix.trace_diagonal, ← Complex.ofReal_sum, hs'_sum, Complex.ofReal_one]
  let ρ' : DensityMatrix (2 * m') := ⟨ρ'_mat, hρ'_psd, hρ'_tr⟩
  -- Compare localDivB and localDivE between ρ, ρ1, and ρ'!
  have hDB_eq : localDivB p m ρ = localDivB p m' ρ' := by
    unfold localDivB
    have h1 : relEntropyNat (pauliBExt p m ρ.mat) (kronMat maxMixed2 σ) =
        relEntropyNat (pauliBExt p m ρ1) (kronMat maxMixed2 (Matrix.diagonal (fun j => (s j : ℂ)))) := by
      have hW_conj : W2 * kronMat maxMixed2 σ * W2ᴴ =
          kronMat maxMixed2 (Matrix.diagonal (fun j => (s j : ℂ))) := by
        dsimp [W2]; rw [hW2H, kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one, hσ_diag]
      rw [hB_conj, ← hW_conj]
      have hWH : (kronMat maxMixed2 σ).IsHermitian :=
        kronMat_isHermitian (by unfold maxMixed2; rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
          Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]) hσH
      exact (relEntropyNat_unitary_conj W2 (pauliBExt p m ρ.mat) (kronMat maxMixed2 σ)
        hW2_unit.1 hWH).symm
    rw [h1, hρ'_marg]
    -- Apply relEntropyNat_support_restrict to both sides (or directly equate via emb2)!
    -- Actually, emb2 is the exact order embedding of S_B = {idx | 0 < s (idx % m) / 2}!
    let wB : Fin (2 * m) → ℝ := fun idx => s ⟨idx.1 % m, Nat.mod_lt _ hm⟩ / 2
    have hwB_nn : ∀ idx, 0 ≤ wB idx := fun idx => div_nonneg (hs_nn _) (by norm_num)
    have hWB_diag : kronMat maxMixed2 (Matrix.diagonal (fun j => (s j : ℂ))) =
        Matrix.diagonal (fun idx => (wB idx : ℂ)) := by
      ext r c; simp only [kronMat, maxMixed2, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul, wB]
      by_cases hrc : r = c
      · subst hrc; simp; ring
      · simp only [hrc, ↓reduceIte]
        by_cases hdiv : r.1 / m = c.1 / m
        · have hmod : r.1 % m ≠ c.1 % m := by
            intro hmod; apply hrc; ext
            have hr := Nat.div_add_mod r.1 m
            have hc := Nat.div_add_mod c.1 m
            rw [hdiv, hmod] at hr
            linarith
          have hfin : (⟨r.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨c.1 % m, Nat.mod_lt _ hm⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [hfin]
        · have hfin : (⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) ≠
              ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [hfin]
    have hsuppB : ∀ r c : Fin (2 * m), wB r = 0 ∨ wB c = 0 → pauliBExt p m ρ1 r c = 0 := by
      intro r c hrc
      unfold pauliBExt
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hterm : (kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) * ρ1 *
          kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ)) r c = 0 := by
        let ra : Fin 2 := ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
        let ca : Fin 2 := ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
        let rj : Fin m := ⟨r.1 % m, Nat.mod_lt _ hm⟩
        let cj : Fin m := ⟨c.1 % m, Nat.mod_lt _ hm⟩
        have hdivmod : ∀ (u : Fin 2) (a : Fin m), (u.1 * m + a.1) / m = u.1 ∧ (u.1 * m + a.1) % m = a.1 := by
          intro u a
          exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.2, zero_add],
                 by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]⟩
        simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Matrix.one_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : y.1 % m = cj.1
        · have hinner : ∑ x : Fin (2 * m),
              (pauliMat i ra ⟨x.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
                (if rj = ⟨x.1 % m, Nat.mod_lt _ hm⟩ then (1 : ℂ) else 0)) * ρ1 x y = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases hx : rj = ⟨x.1 % m, Nat.mod_lt _ hm⟩
            · rcases hrc with hr | hc
              · have hs0 : s rj = 0 := by dsimp [wB] at hr; linarith
                have hx_eq : x = ⟨(x.1 / m) * m + rj.1,
                    by nlinarith [Nat.div_lt_of_lt_mul (by linarith [x.2] : x.1 < m * 2), rj.2]⟩ := by
                  apply Fin.ext; dsimp only
                  have h2 : rj.1 = x.1 % m := congrArg Fin.val hx
                  rw [h2]; symm; rw [mul_comm]; exact Nat.div_add_mod x.1 m
                rw [hx_eq, (hρ1_zero_off ⟨x.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ rj y hs0).1, mul_zero]
              · have hs0 : s cj = 0 := by dsimp [wB] at hc; linarith
                have hy_eq : y = ⟨(y.1 / m) * m + cj.1,
                    by nlinarith [Nat.div_lt_of_lt_mul (by linarith [y.2] : y.1 < m * 2), cj.2]⟩ := by
                  apply Fin.ext; dsimp only
                  rw [← hy]; symm; rw [mul_comm]; exact Nat.div_add_mod y.1 m
                rw [hy_eq, (hρ1_zero_off ⟨y.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ cj x hs0).2, mul_zero]
            · simp [hx]
          rw [hinner, zero_mul]
        · have hne : (⟨y.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨c.1 % m, Nat.mod_lt _ hm⟩ :=
            fun h => hy (congrArg Fin.val h)
          simp [hne]
      rw [hterm, mul_zero]
    have hemb2_inj : Function.Injective emb2 := by
      intro r₁ r₂ h
      have hv : (r₁.1 / m') * m + (e_ref ⟨r₁.1 % m', Nat.mod_lt _ hSref_pos⟩).1 =
          (r₂.1 / m') * m + (e_ref ⟨r₂.1 % m', Nat.mod_lt _ hSref_pos⟩).1 := congrArg Fin.val h
      have hdiv : r₁.1 / m' = r₂.1 / m' := by
        have h1 := congrArg (· / m) hv
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (e_ref _).2, zero_add,
            Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (e_ref _).2, zero_add] at h1
        exact h1
      have hmod : r₁.1 % m' = r₂.1 % m' := by
        have h1 : (e_ref ⟨r₁.1 % m', Nat.mod_lt _ hSref_pos⟩).1 =
            (e_ref ⟨r₂.1 % m', Nat.mod_lt _ hSref_pos⟩).1 := by
          rw [hdiv] at hv; linarith
        have h2 : e_ref ⟨r₁.1 % m', Nat.mod_lt _ hSref_pos⟩ =
            e_ref ⟨r₂.1 % m', Nat.mod_lt _ hSref_pos⟩ := Fin.ext h1
        exact congrArg Fin.val (e_ref.injective h2)
      ext
      have h1 := Nat.div_add_mod r₁.1 m'
      have h2 := Nat.div_add_mod r₂.1 m'
      rw [hdiv, hmod] at h1; linarith
    have hnot_in_emb2 : ∀ idx : Fin (2 * m), (∀ a : Fin (2 * m'), emb2 a ≠ idx) → wB idx = 0 := by
      intro idx hnot
      by_contra hne
      have hpos : 0 < s ⟨idx.1 % m, Nat.mod_lt _ hm⟩ := by
        have hnn := hs_nn ⟨idx.1 % m, Nat.mod_lt _ hm⟩
        rcases eq_or_lt_of_le hnn with h0 | hlt
        · exfalso; apply hne; dsimp [wB]; linarith
        · exact hlt
      have hmem : (⟨idx.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ S_ref :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have hrng : (⟨idx.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ Set.range e_ref := by
        rw [Finset.range_orderEmbOfFin]; exact hmem
      rcases hrng with ⟨j', hj'⟩
      let a : Fin (2 * m') := ⟨(idx.1 / m) * m' + j'.1,
        by nlinarith [Nat.div_lt_of_lt_mul (by linarith [idx.2] : idx.1 < m * 2), j'.2]⟩
      apply hnot a
      ext
      have hdiv : a.1 / m' = idx.1 / m := by
        dsimp [a]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSref_pos, Nat.div_eq_of_lt j'.2, zero_add]
      have hmod : a.1 % m' = j'.1 := by
        dsimp [a]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.2]
      simp only [emb2, hdiv, hmod]
      have hj'v : (e_ref j').1 = idx.1 % m := congrArg Fin.val hj'
      rw [hj'v, mul_comm, Nat.div_add_mod]
    have hsuppV : ∀ r c : Fin (2 * m),
        (∀ a : Fin (2 * m'), emb2 a ≠ r) ∨ (∀ b : Fin (2 * m'), emb2 b ≠ c) → pauliBExt p m ρ1 r c = 0 := by
      intro r c hrc
      rcases hrc with hr | hc
      · exact hsuppB r c (Or.inl (hnot_in_emb2 r hr))
      · exact hsuppB r c (Or.inr (hnot_in_emb2 c hc))
    rw [hWB_diag, relEntropyNat_emb_restrict emb2 hemb2_inj (pauliBExt_posSemidef hp_nn hρ1_psd) wB
      hsuppV hnot_in_emb2]
    -- Show restricted pauliBExt and diagonal match pauliBExt p m' ρ'_mat and kronMat maxMixed2 (diag s')!
    apply congrArg₂ relEntropyNat
    · ext r c
      simp only [Matrix.of_apply, pauliBExt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      apply congrArg ((p i : ℂ) * ·)
      have hdivmod' : ∀ (a : Fin 2) (j : Fin m'), (a.1 * m' + j.1) / m' = a.1 ∧ (a.1 * m' + j.1) % m' = j.1 := by
        intro a j
        exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSref_pos, Nat.div_eq_of_lt j.2, zero_add],
               by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]⟩
      have hdivmod_emb : ∀ (u : Fin (2 * m')),
          (emb2 u).1 / m = u.1 / m' ∧ (emb2 u).1 % m = (e_ref ⟨u.1 % m', Nat.mod_lt _ hSref_pos⟩).1 := by
        intro u
        exact ⟨by dsimp [emb2]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (e_ref _).2, zero_add],
               by dsimp [emb2]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e_ref _).2]⟩
      simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Matrix.one_apply,
        (hdivmod_emb _).1, (hdivmod_emb _).2]
      -- On the LHS, only x, y with x % m = e_ref (r % m') and y % m = e_ref (c % m') contribute!
      let rj : Fin m' := ⟨r.1 % m', Nat.mod_lt _ hSref_pos⟩
      let cj : Fin m' := ⟨c.1 % m', Nat.mod_lt _ hSref_pos⟩
      let e2m : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
      let e2m' : Fin 2 × Fin m' ≃ Fin (2 * m') := finProdFinEquiv
      have hreidx : ∀ f : Fin (2 * m) → ℂ,
          ∑ idx : Fin (2 * m), f idx = ∑ u : Fin 2, ∑ a : Fin m, f ⟨u.1 * m + a.1, by nlinarith [u.2, a.2]⟩ := by
        intro f; rw [← Equiv.sum_comp e2m, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
        congr 1; ext; simp [e2m, finProdFinEquiv]; ring
      have hreidx' : ∀ f : Fin (2 * m') → ℂ,
          ∑ idx : Fin (2 * m'), f idx = ∑ u : Fin 2, ∑ a : Fin m', f ⟨u.1 * m' + a.1, by nlinarith [u.2, a.2]⟩ := by
        intro f; rw [← Equiv.sum_comp e2m', Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
        congr 1; ext; simp [e2m', finProdFinEquiv]; ring
      rw [hreidx, hreidx']
      refine Finset.sum_congr rfl fun v _ => ?_
      have hdiv2 : ∀ (u : Fin 2) (a : Fin m),
          (⟨(u.1 * m + a.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [u.2, a.2])⟩ : Fin 2) = u := by
        intro u a; apply Fin.ext; dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.2, zero_add]
      have hmod2 : ∀ (u : Fin 2) (a : Fin m),
          (⟨(u.1 * m + a.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = a := by
        intro u a; apply Fin.ext; dsimp only
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
      have hdiv2' : ∀ (u : Fin 2) (a : Fin m'),
          (⟨(u.1 * m' + a.1) / m', Nat.div_lt_of_lt_mul (by nlinarith [u.2, a.2])⟩ : Fin 2) = u := by
        intro u a; apply Fin.ext; dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSref_pos, Nat.div_eq_of_lt a.2, zero_add]
      have hmod2' : ∀ (u : Fin 2) (a : Fin m'),
          (⟨(u.1 * m' + a.1) % m', Nat.mod_lt _ hSref_pos⟩ : Fin m') = a := by
        intro u a; apply Fin.ext; dsimp only
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
      rw [Finset.sum_eq_single (e_ref cj), Finset.sum_eq_single cj]
      · simp only [hdiv2, hmod2, hdiv2', hmod2']
        simp only [cj, ↓reduceIte, mul_one]
        apply congrArg (· * pauliMat i v ⟨c.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩)
        rw [hreidx, hreidx']
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (e_ref rj), Finset.sum_eq_single rj]
        · simp only [hdiv2, hmod2, hdiv2', hmod2']
          simp only [rj, ↓reduceIte, mul_one, ρ'_mat, Matrix.of_apply]
          apply congrArg (pauliMat i ⟨r.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩ u * ·)
          apply congrArg₂ ρ1
          · apply Fin.ext; dsimp only [emb2]
            have hf : (⟨(u.1 * m' + rj.1) % m', Nat.mod_lt _ hSref_pos⟩ : Fin m') = rj :=
              Fin.ext (hdivmod' u rj).2
            rw [(hdivmod' u rj).1, hf]
          · apply Fin.ext; dsimp only [emb2]
            have hf : (⟨(v.1 * m' + cj.1) % m', Nat.mod_lt _ hSref_pos⟩ : Fin m') = cj :=
              Fin.ext (hdivmod' v cj).2
            rw [(hdivmod' v cj).1, hf]
        · intro a' _ ha'; simp only [hmod2']; dsimp only [rj] at ha'; simp [Ne.symm ha']
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; simp only [hmod2]; dsimp only [rj] at ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ ha'; simp only [hmod2']; dsimp only [cj] at ha'; simp [ha']
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; simp only [hmod2]; dsimp only [cj] at ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · ext r c
      have hmod_emb : (emb2 r).1 % m = (e_ref ⟨r.1 % m', Nat.mod_lt _ hSref_pos⟩).1 := by
        dsimp [emb2]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e_ref _).2]
      simp only [Matrix.diagonal_apply, kronMat, maxMixed2, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, wB, s']
      by_cases hrc : r = c
      · subst hrc
        have hfin : (⟨(emb2 r).1 % m, Nat.mod_lt _ hm⟩ : Fin m) = e_ref ⟨r.1 % m', Nat.mod_lt _ hSref_pos⟩ := by
          ext; exact hmod_emb
        simp [hfin]; ring
      · simp only [hrc, ↓reduceIte]
        by_cases hdiv : r.1 / m' = c.1 / m'
        · have hmod : r.1 % m' ≠ c.1 % m' := by
            intro hmod; apply hrc; ext
            have hr := Nat.div_add_mod r.1 m'
            have hc := Nat.div_add_mod c.1 m'
            rw [hdiv, hmod] at hr
            linarith
          have hfin : (⟨r.1 % m', Nat.mod_lt _ hSref_pos⟩ : Fin m') ≠ ⟨c.1 % m', Nat.mod_lt _ hSref_pos⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [hfin]
        · have hfin : (⟨r.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) ≠
              ⟨c.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [hfin]
  have hDE_eq : localDivE p m ρ = localDivE p m' ρ' := by
    unfold localDivE
    have h1 : relEntropyNat (pauliEExt p m ρ.mat) (kronMat (Matrix.diagonal (fun i => (p i : ℂ))) σ) =
        relEntropyNat (pauliEExt p m ρ1)
          (kronMat (Matrix.diagonal (fun i => (p i : ℂ))) (Matrix.diagonal (fun j => (s j : ℂ)))) := by
      have hW_conj : W4 * kronMat (Matrix.diagonal (fun i => (p i : ℂ))) σ * W4ᴴ =
          kronMat (Matrix.diagonal (fun i => (p i : ℂ))) (Matrix.diagonal (fun j => (s j : ℂ))) := by
        dsimp [W4]; rw [hW4H, kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one, hσ_diag]
      rw [hE_conj, ← hW_conj]
      have hWH : (kronMat (Matrix.diagonal (fun i => (p i : ℂ))) σ).IsHermitian :=
        kronMat_isHermitian (by ext i j; by_cases h : i = j <;> simp [h, Matrix.conjTranspose_apply, Ne.symm]) hσH
      exact (relEntropyNat_unitary_conj W4 (pauliEExt p m ρ.mat)
        (kronMat (Matrix.diagonal (fun i => (p i : ℂ))) σ) hW4_unit.1 hWH).symm
    rw [h1, hρ'_marg]
    let emb4 : Fin (4 * m') → Fin (4 * m) := fun idx =>
      ⟨(idx.1 / m') * m + (e_ref ⟨idx.1 % m', Nat.mod_lt _ hSref_pos⟩).1,
        by nlinarith [Nat.div_lt_of_lt_mul (by linarith [idx.2] : idx.1 < m' * 4),
          (e_ref ⟨idx.1 % m', Nat.mod_lt _ hSref_pos⟩).2]⟩
    have hemb4_inj : Function.Injective emb4 := by
      intro r₁ r₂ h
      have hv : (r₁.1 / m') * m + (e_ref ⟨r₁.1 % m', Nat.mod_lt _ hSref_pos⟩).1 =
          (r₂.1 / m') * m + (e_ref ⟨r₂.1 % m', Nat.mod_lt _ hSref_pos⟩).1 := congrArg Fin.val h
      have hdiv : r₁.1 / m' = r₂.1 / m' := by
        have h1 := congrArg (· / m) hv
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (e_ref _).2, zero_add,
            Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (e_ref _).2, zero_add] at h1
        exact h1
      have hmod : r₁.1 % m' = r₂.1 % m' := by
        have h1 : (e_ref ⟨r₁.1 % m', Nat.mod_lt _ hSref_pos⟩).1 =
            (e_ref ⟨r₂.1 % m', Nat.mod_lt _ hSref_pos⟩).1 := by
          rw [hdiv] at hv; linarith
        have h2 : e_ref ⟨r₁.1 % m', Nat.mod_lt _ hSref_pos⟩ =
            e_ref ⟨r₂.1 % m', Nat.mod_lt _ hSref_pos⟩ := Fin.ext h1
        exact congrArg Fin.val (e_ref.injective h2)
      ext
      have h1 := Nat.div_add_mod r₁.1 m'
      have h2 := Nat.div_add_mod r₂.1 m'
      rw [hdiv, hmod] at h1; linarith
    let wE : Fin (4 * m) → ℝ := fun idx =>
      p ⟨idx.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ * s ⟨idx.1 % m, Nat.mod_lt _ hm⟩
    have hWE_diag : kronMat (Matrix.diagonal (fun i => (p i : ℂ))) (Matrix.diagonal (fun j => (s j : ℂ))) =
        Matrix.diagonal (fun idx => (wE idx : ℂ)) := by
      ext r c; simp only [kronMat, Matrix.of_apply, Matrix.diagonal_apply, wE]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp only [hrc, ↓reduceIte]
        by_cases hdiv : r.1 / m = c.1 / m
        · have hmod : r.1 % m ≠ c.1 % m := by
            intro hmod; apply hrc; ext
            have hr := Nat.div_add_mod r.1 m
            have hc := Nat.div_add_mod c.1 m
            rw [hdiv, hmod] at hr
            linarith
          have hfin : (⟨r.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨c.1 % m, Nat.mod_lt _ hm⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [hfin]
        · have hfin : (⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 4) ≠
              ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [hfin]
    have hnot_in_emb4 : ∀ idx : Fin (4 * m), (∀ a : Fin (4 * m'), emb4 a ≠ idx) →
        s ⟨idx.1 % m, Nat.mod_lt _ hm⟩ = 0 := by
      intro idx hnot
      by_contra hne
      have hpos : 0 < s ⟨idx.1 % m, Nat.mod_lt _ hm⟩ := lt_of_le_of_ne (hs_nn _) (Ne.symm hne)
      have hmem : (⟨idx.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ S_ref :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      have hrng : (⟨idx.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ∈ Set.range e_ref := by
        rw [Finset.range_orderEmbOfFin]; exact hmem
      rcases hrng with ⟨j', hj'⟩
      let a : Fin (4 * m') := ⟨(idx.1 / m) * m' + j'.1,
        by nlinarith [Nat.div_lt_of_lt_mul (by linarith [idx.2] : idx.1 < m * 4), j'.2]⟩
      apply hnot a
      ext
      have hdiv : a.1 / m' = idx.1 / m := by
        dsimp [a]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSref_pos, Nat.div_eq_of_lt j'.2, zero_add]
      have hmod : a.1 % m' = j'.1 := by
        dsimp [a]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.2]
      simp only [emb4, hdiv, hmod]
      have hj'v : (e_ref j').1 = idx.1 % m := congrArg Fin.val hj'
      rw [hj'v, mul_comm, Nat.div_add_mod]
    have hsuppW4 : ∀ idx : Fin (4 * m), (∀ a : Fin (4 * m'), emb4 a ≠ idx) → wE idx = 0 := by
      intro idx hnot; dsimp [wE]; rw [hnot_in_emb4 idx hnot, mul_zero]
    have hsuppV4 : ∀ r c : Fin (4 * m),
        (∀ a : Fin (4 * m'), emb4 a ≠ r) ∨ (∀ b : Fin (4 * m'), emb4 b ≠ c) →
        pauliEExt p m ρ1 r c = 0 := by
      intro r c hrc
      unfold pauliEExt; simp only [Matrix.of_apply]
      have hsum0 : ∑ u : Fin 2, ∑ v : Fin 2,
          (pauliMat ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
            pauliMat ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩) u v *
          ρ1 ⟨v.1 * m + r.1 % m, by nlinarith [v.2, Nat.mod_lt r.1 hm]⟩
             ⟨u.1 * m + c.1 % m, by nlinarith [u.2, Nat.mod_lt c.1 hm]⟩ = 0 := by
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        rcases hrc with hr | hc
        · rw [(hρ1_zero_off v ⟨r.1 % m, Nat.mod_lt _ hm⟩ _ (hnot_in_emb4 r hr)).1, mul_zero]
        · rw [(hρ1_zero_off u ⟨c.1 % m, Nat.mod_lt _ hm⟩ _ (hnot_in_emb4 c hc)).2, mul_zero]
      rw [hsum0, mul_zero]
    rw [hWE_diag, relEntropyNat_emb_restrict emb4 hemb4_inj (pauliEExt_posSemidef hp_nn hρ1_psd) wE
      hsuppV4 hsuppW4]
    apply congrArg₂ relEntropyNat
    · ext r c
      have hdivmod_emb4 : ∀ (u : Fin (4 * m')),
          (emb4 u).1 / m = u.1 / m' ∧ (emb4 u).1 % m = (e_ref ⟨u.1 % m', Nat.mod_lt _ hSref_pos⟩).1 := by
        intro u
        exact ⟨by dsimp [emb4]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (e_ref _).2, zero_add],
               by dsimp [emb4]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e_ref _).2]⟩
      have hdivmod' : ∀ (a : Fin 2) (j : Fin m'), (a.1 * m' + j.1) / m' = a.1 ∧ (a.1 * m' + j.1) % m' = j.1 := by
        intro a j
        exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hSref_pos, Nat.div_eq_of_lt j.2, zero_add],
               by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]⟩
      simp only [Matrix.of_apply, pauliEExt, (hdivmod_emb4 _).1, (hdivmod_emb4 _).2, ρ'_mat]
      apply congrArg (((Real.sqrt (p ⟨r.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩ *
        p ⟨c.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩) : ℝ) : ℂ) * ·)
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      apply congrArg ((pauliMat ⟨c.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩ *
        pauliMat ⟨r.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩) u v * ·)
      apply congrArg₂ ρ1
      · apply Fin.ext; dsimp only [emb2]
        have hf : (⟨(v.1 * m' + r.1 % m') % m', Nat.mod_lt _ hSref_pos⟩ : Fin m') =
            ⟨r.1 % m', Nat.mod_lt _ hSref_pos⟩ :=
          Fin.ext (hdivmod' v ⟨r.1 % m', Nat.mod_lt _ hSref_pos⟩).2
        rw [(hdivmod' v ⟨r.1 % m', Nat.mod_lt _ hSref_pos⟩).1, hf]
      · apply Fin.ext; dsimp only [emb2]
        have hf : (⟨(u.1 * m' + c.1 % m') % m', Nat.mod_lt _ hSref_pos⟩ : Fin m') =
            ⟨c.1 % m', Nat.mod_lt _ hSref_pos⟩ :=
          Fin.ext (hdivmod' u ⟨c.1 % m', Nat.mod_lt _ hSref_pos⟩).2
        rw [(hdivmod' u ⟨c.1 % m', Nat.mod_lt _ hSref_pos⟩).1, hf]
    · ext r c
      have hdivmod_emb4 : ∀ (u : Fin (4 * m')),
          (emb4 u).1 / m = u.1 / m' ∧ (emb4 u).1 % m = (e_ref ⟨u.1 % m', Nat.mod_lt _ hSref_pos⟩).1 := by
        intro u
        exact ⟨by dsimp [emb4]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (e_ref _).2, zero_add],
               by dsimp [emb4]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e_ref _).2]⟩
      simp only [Matrix.diagonal_apply, kronMat, Matrix.of_apply, wE, s']
      by_cases hrc : r = c
      · subst hrc
        have hfin1 : (⟨(emb4 r).1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 4) =
            ⟨r.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩ := by ext; exact (hdivmod_emb4 r).1
        have hfin2 : (⟨(emb4 r).1 % m, Nat.mod_lt _ hm⟩ : Fin m) =
            e_ref ⟨r.1 % m', Nat.mod_lt _ hSref_pos⟩ := by ext; exact (hdivmod_emb4 r).2
        simp [hfin1, hfin2]
      · simp only [hrc, ↓reduceIte]
        by_cases hdiv : r.1 / m' = c.1 / m'
        · have hmod : r.1 % m' ≠ c.1 % m' := by
            intro hmod; apply hrc; ext
            have hr := Nat.div_add_mod r.1 m'
            have hc := Nat.div_add_mod c.1 m'
            rw [hdiv, hmod] at hr
            linarith
          have hfin : (⟨r.1 % m', Nat.mod_lt _ hSref_pos⟩ : Fin m') ≠ ⟨c.1 % m', Nat.mod_lt _ hSref_pos⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [hfin]
        · have hfin : (⟨r.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 4) ≠
              ⟨c.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [hfin]
  exact ⟨m', hSref_pos, ρ', s', hs'_pos, hs'_sum, hρ'_marg, hDB_eq, hDE_eq⟩

/-! ### Theorem 1 local inequality for arbitrary `DensityMatrix (2 * m)` -/

/-- **Theorem 1 (BB84 local inequality for actual states and channels)**:
for every `0 < q ≤ 10^{-3}`, every `m > 0`, and every bipartite state `ρ : DensityMatrix (2 * m)`,
`localDivE (bb84Law q) m ρ - (1 - q^2) * localDivB (bb84Law q) m ρ ≤ theorem1U q (4 * q + q^2)`. -/
theorem theorem1_local_bb84_actual {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    {m : ℕ} (hm : 0 < m) (ρ : DensityMatrix (2 * m)) (hFrenkel : FrenkelDivIntegral) :
    localDivE (bb84Law q) m ρ - (1 - q ^ 2) * localDivB (bb84Law q) m ρ ≤
      theorem1U q (4 * q + q ^ 2) := by
  have hp_nn : ∀ i, 0 ≤ bb84Law q i := bb84Law_nonneg hq0.le (by linarith)
  rcases reduce_to_diag_pos_marginal hp_nn hm ρ with
    ⟨m', hm', ρ', s', hs'_pos, hs'_sum, hmarg', hDB, hDE⟩
  rw [hDB, hDE]
  let w : Fin 3 → ℝ := fun k => (pauliWeight k.succ : ℝ)
  have hw_ge1 : ∀ k : Fin 3, 1 ≤ w k := by intro k; fin_cases k <;> simp [w, pauliWeight]
  have hw_sum : ∑ k : Fin 3, w k ≤ 4 := by
    rw [Fin.sum_univ_three]; simp [w, pauliWeight]; norm_num
  have hshift := fun k : Fin 3 => fun y : ℝ =>
    bb84_shift_bounds hq0 hq1 k.succ (Fin.succ_ne_zero k) y
  have hbk_le1 : ∀ k : Fin 3, (1 - q ^ 2) * pauliMultiplier (bb84Law q) k.succ ^ 2 ≤ 1 := by
    intro k
    have hsum := bb84Law_sum q
    rw [Fin.sum_univ_four] at hsum
    have hpm : pauliMultiplier (bb84Law q) k.succ ^ 2 ≤ 1 := by
      simp only [pauliMultiplier, Fin.succ_ne_zero, ↓reduceIte]
      have h0k : bb84Law q 0 + bb84Law q k.succ ≤ 1 := by
        have hsub : ({(0 : Fin 4), k.succ} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hp_nn i)
        rw [Finset.sum_pair (Fin.succ_ne_zero k).symm, bb84Law_sum q] at hle
        exact hle
      have h0k_nn : 0 ≤ bb84Law q 0 + bb84Law q k.succ := add_nonneg (hp_nn 0) (hp_nn _)
      nlinarith
    nlinarith [sq_nonneg q, sq_nonneg (pauliMultiplier (bb84Law q) k.succ)]
  exact theorem1_local_diag_pos hm' hp_nn (bb84Law_sum q) hq0 hq1 (by positivity)
    w hw_ge1 hw_sum (fun k y => (hshift k y).1) (fun k y => (hshift k y).2.1)
    (fun k => (hshift k 0).2.2.1) hbk_le1
    (fun k => (hshift k 0).2.2.2) ρ' s' hs'_pos hs'_sum hmarg' hFrenkel

/-- **Theorem 1 (General Pauli local inequality for actual states and channels)**:
for every `0 < q ≤ 10^{-3}`, every probability vector `u : Fin 3 → ℝ` (possibly with vanishing
components) with `u_min ≤ u k` for all `k`, every `m > 0`, and every `ρ : DensityMatrix (2 * m)`,
`localDivE (genPauliLaw q u) m ρ - (1 - q^2) * localDivB (genPauliLaw q u) m ρ ≤
  theorem1U q (4 * q * (1 - u_min) + q^2)`. -/
theorem theorem1_local_genPauli_actual {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    {u : Fin 3 → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hu_sum : ∑ k : Fin 3, u k = 1)
    {u_min : ℝ} (humin_le : ∀ k, u_min ≤ u k)
    {m : ℕ} (hm : 0 < m) (ρ : DensityMatrix (2 * m)) (hFrenkel : FrenkelDivIntegral) :
    localDivE (genPauliLaw q u) m ρ - (1 - q ^ 2) * localDivB (genPauliLaw q u) m ρ ≤
      theorem1U q (4 * q * (1 - u_min) + q ^ 2) := by
  have hp_nn : ∀ i, 0 ≤ genPauliLaw q u i := genPauliLaw_nonneg hq0.le (by linarith) hu_nn
  rcases reduce_to_diag_pos_marginal hp_nn hm ρ with
    ⟨m', hm', ρ', s', hs'_pos, hs'_sum, hmarg', hDB, hDE⟩
  rw [hDB, hDE]
  have humin_le1 : u_min ≤ 1 := by
    have h0 : u 0 ≤ ∑ k : Fin 3, u k := Finset.single_le_sum (fun k _ => hu_nn k) (Finset.mem_univ 0)
    linarith [humin_le 0]
  have hd_pos : 0 < 4 * q * (1 - u_min) + q ^ 2 := by nlinarith
  have hshift := fun k : Fin 3 => fun y : ℝ =>
    genPauli_shift_bounds hq0 hq1 u hu_nn hu_sum k y
  have hbk_le1 : ∀ k : Fin 3, (1 - q ^ 2) * pauliMultiplier (genPauliLaw q u) k.succ ^ 2 ≤ 1 := by
    intro k
    have hsum := genPauliLaw_sum hu_sum (q := q)
    rw [Fin.sum_univ_four] at hsum
    have hpm : pauliMultiplier (genPauliLaw q u) k.succ ^ 2 ≤ 1 := by
      simp only [pauliMultiplier, Fin.succ_ne_zero, ↓reduceIte]
      have h0k : genPauliLaw q u 0 + genPauliLaw q u k.succ ≤ 1 := by
        have hsub : ({(0 : Fin 4), k.succ} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hp_nn i)
        rw [Finset.sum_pair (Fin.succ_ne_zero k).symm, genPauliLaw_sum hu_sum] at hle
        exact hle
      have h0k_nn : 0 ≤ genPauliLaw q u 0 + genPauliLaw q u k.succ := add_nonneg (hp_nn 0) (hp_nn _)
      nlinarith
    nlinarith [sq_nonneg q, sq_nonneg (pauliMultiplier (genPauliLaw q u) k.succ)]
  refine theorem1_local_diag_pos hm' hp_nn (genPauliLaw_sum hu_sum) hq0 hq1 hd_pos
    (fun _ => 1) (fun _ => le_rfl) (by norm_num)
    (fun k y => by simpa using (hshift k y).1)
    (fun k y => by simpa using (hshift k y).2.1)
    (fun k => (hshift k 0).2.2.1)
    hbk_le1
    (fun k => ?_) ρ' s' hs'_pos hs'_sum hmarg' hFrenkel
  have hhi := (hshift k 0).2.2.2
  have humin_le_min : u_min ≤ min (u 0) (min (u 1) (u 2)) :=
    le_min (humin_le 0) (le_min (humin_le 1) (humin_le 2))
  nlinarith

/-- Uniform general Pauli local inequality with `d = 4 * q + q^2` (specializing `u_min = 0`). -/
theorem theorem1_local_genPauli_uniform_actual {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    {u : Fin 3 → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hu_sum : ∑ k : Fin 3, u k = 1)
    {m : ℕ} (hm : 0 < m) (ρ : DensityMatrix (2 * m)) (hFrenkel : FrenkelDivIntegral) :
    localDivE (genPauliLaw q u) m ρ - (1 - q ^ 2) * localDivB (genPauliLaw q u) m ρ ≤
      theorem1U q (4 * q + q ^ 2) := by
  simpa using theorem1_local_genPauli_actual hq0 hq1 hu_nn hu_sum (u_min := 0) hu_nn hm ρ hFrenkel

end

end InfoTheory.PaperProofs.PauliHashingGap
