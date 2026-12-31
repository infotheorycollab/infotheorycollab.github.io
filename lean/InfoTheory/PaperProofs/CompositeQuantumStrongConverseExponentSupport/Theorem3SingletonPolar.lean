import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.SingletonTheorems

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-! ### 1. Reindexing and Tensor-Product Multiplicativity of `matRpow` and `sandwichedRenyiExp` -/

lemma reindexMat_mul {m n : ℕ} (e : Fin m ≃ Fin n) (A B : Matrix (Fin m) (Fin m) ℂ) :
    reindexMat e (A * B) = reindexMat e A * reindexMat e B := by
  ext i j
  simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j))).symm

lemma reindexMat_one {m n : ℕ} (e : Fin m ≃ Fin n) :
    reindexMat e (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext i j
  simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply_eq]
  · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
    simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne]

lemma reindexMat_conjTranspose {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) ℂ) :
    (reindexMat e A)ᴴ = reindexMat e Aᴴ := by
  ext i j; simp [reindexMat, Matrix.conjTranspose_apply]

lemma reindexMat_smul {m n : ℕ} (e : Fin m ≃ Fin n) (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    reindexMat e (c • A) = c • reindexMat e A := by
  ext i j; simp [reindexMat]

lemma reindexMat_posSemidef {m n : ℕ} (e : Fin m ≃ Fin n) {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) : (reindexMat e A).PosSemidef :=
  hA.submatrix e.symm

lemma reindexMat_effectSet {m n : ℕ} (e : Fin m ≃ Fin n) {T : Matrix (Fin m) (Fin m) ℂ}
    (hT : T ∈ EffectSet m) : reindexMat e T ∈ EffectSet n := by
  refine ⟨reindexMat_posSemidef e hT.1, ?_⟩
  rw [Matrix.le_iff]
  have hdiff : (1 : Matrix (Fin n) (Fin n) ℂ) - reindexMat e T = reindexMat e (1 - T) := by
    calc (1 : Matrix (Fin n) (Fin n) ℂ) - reindexMat e T
        = reindexMat e 1 - reindexMat e T := by rw [reindexMat_one e]
      _ = reindexMat e (1 - T) := by ext i j; simp only [Matrix.sub_apply, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hdiff]; exact reindexMat_posSemidef e (Matrix.le_iff.mp hT.2)

lemma reindexMat_trReal {m n : ℕ} (e : Fin m ≃ Fin n) (A B : Matrix (Fin m) (Fin m) ℂ) :
    trReal (reindexMat e A) (reindexMat e B) = trReal A B := by
  unfold trReal; rw [← reindexMat_mul, reindexMat_trace]

lemma matRpow_reindexMat {m n : ℕ} (e : Fin m ≃ Fin n) {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (s : ℝ) :
    matRpow (reindexMat e A) s = reindexMat e (matRpow A s) := by
  set U : Matrix (Fin m) (Fin m) ℂ := ↑hA.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAs : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  set V : Matrix (Fin n) (Fin n) ℂ := reindexMat e U
  have hVstar : star V = reindexMat e (star U) := reindexMat_conjTranspose e U
  have hVV : V * star V = 1 := by rw [hVstar, ← reindexMat_mul, hUU, reindexMat_one]
  have hVstarV : star V * V = 1 := by rw [hVstar, ← reindexMat_mul, hUstarU, reindexMat_one]
  have hdiag : ∀ (f : Fin m → ℂ), reindexMat e (Matrix.diagonal f) = Matrix.diagonal (fun i => f (e.symm i)) := by
    intro f; ext i j
    simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      simp [hij, hne]
  have hspec : reindexMat e A = V * Matrix.diagonal (fun i => (hA.eigenvalues (e.symm i) : ℂ)) * star V := by
    conv_lhs => rw [hAs]
    rw [reindexMat_mul, reindexMat_mul, hdiag, hVstar]
  rw [matRpow_eq_of_unitary_diag hVV hVstarV _ hspec s]
  have hArp : matRpow A s = U * Matrix.diagonal (fun i =>
      ((if hA.eigenvalues i ≤ 0 then 0 else (hA.eigenvalues i) ^ s : ℝ) : ℂ)) * star U := by
    simp only [matRpow, hA, ↓reduceDIte, U]
  rw [hArp, reindexMat_mul, reindexMat_mul, hdiag, hVstar]

lemma matRpow_kronMat {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (s : ℝ) :
    matRpow (kronMat A B) s = kronMat (matRpow A s) (matRpow B s) := by
  set UA : Matrix (Fin d₁) (Fin d₁) ℂ := ↑hA.isHermitian.eigenvectorUnitary
  set UB : Matrix (Fin d₂) (Fin d₂) ℂ := ↑hB.isHermitian.eigenvectorUnitary
  have hUAA : UA * star UA = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hUAA' : star UA * UA = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hUBB : UB * star UB = 1 := Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hUBB' : star UB * UB = 1 := Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary
  have hAs : A = UA * Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ)) * star UA := by
    simpa [UA, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.isHermitian.spectral_theorem
  have hBs : B = UB * Matrix.diagonal (fun j => (hB.isHermitian.eigenvalues j : ℂ)) * star UB := by
    simpa [UB, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.isHermitian.spectral_theorem
  set U := kronMat UA UB
  have hUstar : star U = kronMat (star UA) (star UB) := kronMat_conjTranspose UA UB
  have hUU : U * star U = 1 := by rw [hUstar, kronMat_mul, hUAA, hUBB, kronMat_one]
  have hUstarU : star U * U = 1 := by rw [hUstar, kronMat_mul, hUAA', hUBB', kronMat_one]
  have hdiag : ∀ (f : Fin d₁ → ℂ) (g : Fin d₂ → ℂ),
      kronMat (Matrix.diagonal f) (Matrix.diagonal g) =
      Matrix.diagonal (fun k => f (finProdFinEquiv.symm k).1 * g (finProdFinEquiv.symm k).2) := by
    intro f g; ext i j
    simp only [kronMat_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h => hij (finProdFinEquiv.symm.injective h)
      simp only [hij, ↓reduceIte]
      by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 => hne (Prod.ext h1 h2)
        simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  have hspec : kronMat A B = U * Matrix.diagonal (fun k =>
      ((hA.isHermitian.eigenvalues (finProdFinEquiv.symm k).1 *
        hB.isHermitian.eigenvalues (finProdFinEquiv.symm k).2 : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hAs, hBs]
    rw [← kronMat_mul, ← kronMat_mul, hdiag, hUstar]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [matRpow_eq_of_unitary_diag hUU hUstarU _ hspec s]
  have hArp : matRpow A s = UA * Matrix.diagonal (fun i =>
      ((if hA.isHermitian.eigenvalues i ≤ 0 then 0 else (hA.isHermitian.eigenvalues i) ^ s : ℝ) : ℂ)) * star UA := by
    simp only [matRpow, hA.isHermitian, ↓reduceDIte, UA]
  have hBrp : matRpow B s = UB * Matrix.diagonal (fun j =>
      ((if hB.isHermitian.eigenvalues j ≤ 0 then 0 else (hB.isHermitian.eigenvalues j) ^ s : ℝ) : ℂ)) * star UB := by
    simp only [matRpow, hB.isHermitian, ↓reduceDIte, UB]
  rw [hArp, hBrp, ← kronMat_mul, ← kronMat_mul, hdiag, hUstar]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have ha := hA.eigenvalues_nonneg (finProdFinEquiv.symm i).1
    have hb := hB.eigenvalues_nonneg (finProdFinEquiv.symm i).2
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · rw [← ha0]; simp
    · rcases eq_or_lt_of_le hb with hb0 | hbpos
      · rw [← hb0]; simp
      · have hab : 0 < hA.isHermitian.eigenvalues (finProdFinEquiv.symm i).1 *
            hB.isHermitian.eigenvalues (finProdFinEquiv.symm i).2 := mul_pos hapos hbpos
        simp only [not_le.mpr hapos, not_le.mpr hbpos, not_le.mpr hab, ↓reduceIte, ← Complex.ofReal_mul]
        congr 1; exact Real.mul_rpow hapos.le hbpos.le
  · simp [hij]

lemma sandwichedRenyiExp_kronMat {d₁ d₂ : ℕ} {α : ℝ} (hα : 1 < α)
    {ρ₁ σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : ρ₁ ∈ DensitySet d₁) (hρ₂ : ρ₂ ∈ DensitySet d₂)
    (hσ₁ : σ₁ ∈ SubNormSet d₁) (hσ₂ : σ₂ ∈ SubNormSet d₂) :
    sandwichedRenyiExp α (kronMat ρ₁ ρ₂) (kronMat σ₁ σ₂) =
      sandwichedRenyiExp α ρ₁ σ₁ * sandwichedRenyiExp α ρ₂ σ₂ := by
  classical
  have hα0 : 0 < α := by linarith
  by_cases h1 : SuppIncluded ρ₁ σ₁
  · by_cases h2 : SuppIncluded ρ₂ σ₂
    · have h12 : SuppIncluded (kronMat ρ₁ ρ₂) (kronMat σ₁ σ₂) := by
        refine ⟨?_, ?_⟩
        · intro h0
          -- If kronMat σ₁ σ₂ = 0 then σ₁ = 0 or σ₂ = 0!
          have hne1 : ∃ i₁ j₁, σ₁ i₁ j₁ ≠ 0 := by
            by_contra hall; push Not at hall; exact h1.1 (by ext a b; exact hall a b)
          have hne2 : ∃ i₂ j₂, σ₂ i₂ j₂ ≠ 0 := by
            by_contra hall; push Not at hall; exact h2.1 (by ext a b; exact hall a b)
          obtain ⟨i₁, j₁, hσ1⟩ := hne1; obtain ⟨i₂, j₂, hσ2⟩ := hne2
          have h := congrFun (congrFun h0 (finProdFinEquiv (i₁, i₂))) (finProdFinEquiv (j₁, j₂))
          simp [kronMat_apply] at h
          exact h.elim hσ1 hσ2
        · rw [matRpow_kronMat hσ₁.1 hσ₂.1 0, kronMat_mul, kronMat_mul, h1.2, h2.2]
      simp only [sandwichedRenyiExp, h1, h2, h12, ↓reduceIte, ← EReal.coe_mul]
      congr 1
      set t := (α - 1) / α
      rw [matRpow_kronMat hσ₁.1 hσ₂.1 (-t / 2), kronMat_mul, kronMat_mul]
      have hA1 : (matRpow σ₁ (-t / 2) * ρ₁ * matRpow σ₁ (-t / 2)).PosSemidef := by
        have h := hρ₁.1.conjTranspose_mul_mul_same (matRpow σ₁ (-t / 2))
        rwa [(matRpow_isHermitian σ₁ (-t / 2)).eq] at h
      have hA2 : (matRpow σ₂ (-t / 2) * ρ₂ * matRpow σ₂ (-t / 2)).PosSemidef := by
        have h := hρ₂.1.conjTranspose_mul_mul_same (matRpow σ₂ (-t / 2))
        rwa [(matRpow_isHermitian σ₂ (-t / 2)).eq] at h
      rw [matRpow_kronMat hA1 hA2 α, kronMat_trace, Complex.mul_re]
      have him1 : (matRpow (matRpow σ₁ (-t / 2) * ρ₁ * matRpow σ₁ (-t / 2)) α).trace.im = 0 :=
        (Complex.nonneg_iff.mp (matRpow_posSemidef _ α).trace_nonneg).2.symm
      have him2 : (matRpow (matRpow σ₂ (-t / 2) * ρ₂ * matRpow σ₂ (-t / 2)) α).trace.im = 0 :=
        (Complex.nonneg_iff.mp (matRpow_posSemidef _ α).trace_nonneg).2.symm
      rw [him1, him2, mul_zero, sub_zero]
    · -- ¬ SuppIncluded ρ₂ σ₂ => RHS = _ * ⊤ = ⊤ (since LHS factor ≥ 1 > 0) and LHS = ⊤!
      have hns : ¬ SuppIncluded (kronMat ρ₁ ρ₂) (kronMat σ₁ σ₂) := by
        intro h12
        apply h2
        refine ⟨?_, ?_⟩
        · intro hσ2; apply h12.1; ext i j; simp [kronMat_apply, hσ2]
        · have h := h12.2
          rw [matRpow_kronMat hσ₁.1 hσ₂.1 0, kronMat_mul, kronMat_mul] at h
          -- Take trace over first factor (since Tr(ρ₁) = 1 ≠ 0, some entry ρ₁ i₁ j₁ ≠ 0)!
          have hne1 : ∃ i₁ j₁, ρ₁ i₁ j₁ ≠ 0 := by
            by_contra hall; push Not at hall
            have hρ0 : ρ₁ = 0 := by ext a b; exact hall a b
            have := hρ₁.2; rw [hρ0, Matrix.trace_zero] at this; exact zero_ne_one this
          obtain ⟨i₁, j₁, hρ1ne⟩ := hne1
          ext i₂ j₂
          have heq := congrFun (congrFun h (finProdFinEquiv (i₁, i₂))) (finProdFinEquiv (j₁, j₂))
          simp only [kronMat_apply, Equiv.symm_apply_apply, h1.2] at heq
          exact mul_left_cancel₀ hρ1ne heq
      simp only [sandwichedRenyiExp, h1, h2, hns, ↓reduceIte]
      have hpos1 : (0 : EReal) < (((matRpow (matRpow σ₁ (-((α - 1) / α) / 2) * ρ₁ *
          matRpow σ₁ (-((α - 1) / α) / 2)) α).trace.re : ℝ) : EReal) := by
        have hge1 : (1 : EReal) ≤ sandwichedRenyiExp α ρ₁ σ₁ := by
          refine le_trans ?_ (measuredRenyiExp_le_sandwichedRenyiExp hα hρ₁ hσ₁)
          let M1 : Fin 1 → Matrix (Fin d₁) (Fin d₁) ℂ := fun _ => 1
          have hM1 : IsPOVM M1 := ⟨fun _ => Matrix.PosSemidef.one, by simp [M1]⟩
          refine le_trans ?_ (le_measuredRenyiExp hM1)
          rw [Fin.sum_univ_one]
          have hp1 : trReal (M1 0) ρ₁ = 1 := by simp [M1, trReal, hρ₁.2]
          have hq1 : trReal (M1 0) σ₁ ≤ 1 := by simp [M1, trReal]; exact hσ₁.2
          unfold renyiTerm; rw [hp1]; simp only [not_le.mpr zero_lt_one, ↓reduceIte]
          split_ifs with hq0
          · exact le_top
          · push Not at hq0; rw [← EReal.coe_one, EReal.coe_le_coe_iff, Real.one_rpow, one_mul]
            simpa using Real.rpow_le_rpow_of_nonpos hq0 hq1 (by linarith : 1 - α ≤ 0)
        simp only [sandwichedRenyiExp, h1, ↓reduceIte] at hge1
        exact lt_of_lt_of_le (EReal.coe_pos.mpr zero_lt_one) hge1
      rw [EReal.mul_top_of_pos hpos1]
  · -- ¬ SuppIncluded ρ₁ σ₁: symmetric!
    have hns : ¬ SuppIncluded (kronMat ρ₁ ρ₂) (kronMat σ₁ σ₂) := by
      intro h12
      apply h1
      refine ⟨?_, ?_⟩
      · intro hσ1; apply h12.1; ext i j; simp [kronMat_apply, hσ1]
      · have h := h12.2
        rw [matRpow_kronMat hσ₁.1 hσ₂.1 0, kronMat_mul, kronMat_mul] at h
        have hP_le1 : ∀ {d : ℕ} (σ : Matrix (Fin d) (Fin d) ℂ), σ.PosSemidef → matRpow σ 0 ≤ 1 := by
          intro d σ hσ
          set U : Matrix (Fin d) (Fin d) ℂ := ↑hσ.isHermitian.eigenvectorUnitary
          have hUU : U * star U = 1 := Unitary.coe_mul_star_self hσ.isHermitian.eigenvectorUnitary
          have h1s : (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * star U := by
            have : Matrix.diagonal (fun _ : Fin d => (1 : ℂ)) = 1 := by
              ext a b; by_cases hab : a = b
              · subst hab; simp [Matrix.one_apply_eq]
              · simp [hab, Matrix.one_apply_ne hab]
            rw [this, Matrix.mul_one, hUU]
          have hPs : matRpow σ 0 = U * Matrix.diagonal (fun i =>
              ((if hσ.isHermitian.eigenvalues i ≤ 0 then 0 else (1 : ℝ) : ℝ) : ℂ)) * star U := by
            simp only [matRpow, hσ.isHermitian, ↓reduceDIte, U]
            congr 2; ext a b; by_cases hab : a = b
            · subst hab; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
            · simp [hab]
          rw [Matrix.le_iff]
          have hdiff : (1 : Matrix (Fin d) (Fin d) ℂ) - matRpow σ 0 =
              U * Matrix.diagonal (fun i => if hσ.isHermitian.eigenvalues i ≤ 0 then (1 : ℂ) else 0) * star U := by
            rw [h1s, hPs, ← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext a b; by_cases hab : a = b
            · subst hab; simp; split_ifs <;> simp
            · simp [hab]
          rw [hdiff]
          exact (Matrix.posSemidef_diagonal_iff.mpr fun i => by split_ifs <;> simp).mul_mul_conjTranspose_same U
        have htr_le1 : ∀ {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ),
            ρ ∈ DensitySet d → σ.PosSemidef →
            0 ≤ (matRpow σ 0 * ρ * matRpow σ 0).trace.re ∧
            (matRpow σ 0 * ρ * matRpow σ 0).trace.re ≤ 1 ∧
            (matRpow σ 0 * ρ * matRpow σ 0).trace.im = 0 := by
          intro d ρ σ hρ hσ
          have hP_herm : (matRpow σ 0)ᴴ = matRpow σ 0 := matRpow_isHermitian σ 0
          have hP_idem : matRpow σ 0 * matRpow σ 0 = matRpow σ 0 := by
            rw [matRpow_add hσ.isHermitian, add_zero]
          have hpsd : (matRpow σ 0 * ρ * matRpow σ 0).PosSemidef := by
            have h1 := hρ.1.conjTranspose_mul_mul_same (matRpow σ 0); rwa [hP_herm] at h1
          have htr_eq : (matRpow σ 0 * ρ * matRpow σ 0).trace.re = trReal ρ (matRpow σ 0) := by
            unfold trReal; congr 1
            calc (matRpow σ 0 * ρ * matRpow σ 0).trace
                = (matRpow σ 0 * (ρ * matRpow σ 0)).trace := by rw [Matrix.mul_assoc]
              _ = (ρ * matRpow σ 0 * matRpow σ 0).trace := Matrix.trace_mul_comm _ _
              _ = (ρ * matRpow σ 0).trace := by rw [Matrix.mul_assoc, hP_idem]
          refine ⟨(Complex.nonneg_iff.mp hpsd.trace_nonneg).1, ?_,
            (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm⟩
          rw [htr_eq]
          have h1 := trReal_mono_right hρ.1 (hP_le1 σ hσ)
          rwa [trReal_one_right, hρ.2, Complex.one_re] at h1
        have htr1 := htr_le1 ρ₁ σ₁ hρ₁ hσ₁.1
        have htr2 := htr_le1 ρ₂ σ₂ hρ₂ hσ₂.1
        have htr_prod := congrArg (fun M => M.trace.re) h
        rw [kronMat_trace, kronMat_trace, hρ₁.2, hρ₂.2, mul_one, Complex.one_re,
          Complex.mul_re, htr1.2.2, htr2.2.2, mul_zero, sub_zero] at htr_prod
        have htr2_re : (matRpow σ₂ 0 * ρ₂ * matRpow σ₂ 0).trace.re = 1 := by nlinarith
        have htr2_eq1 : (matRpow σ₂ 0 * ρ₂ * matRpow σ₂ 0).trace = 1 :=
          Complex.ext htr2_re htr2.2.2
        ext i₁ j₁
        -- Sum h over diagonal of second factor:
        have hsum := congrArg (fun M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ =>
          ∑ i₂ : Fin d₂, M (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, i₂))) h
        simp only [kronMat_apply, Equiv.symm_apply_apply, ← Finset.mul_sum] at hsum
        change (matRpow σ₁ 0 * ρ₁ * matRpow σ₁ 0) i₁ j₁ * (matRpow σ₂ 0 * ρ₂ * matRpow σ₂ 0).trace =
          ρ₁ i₁ j₁ * ρ₂.trace at hsum
        rw [htr2_eq1, hρ₂.2, mul_one, mul_one] at hsum
        exact hsum
    have hpos2 : (0 : EReal) < sandwichedRenyiExp α ρ₂ σ₂ := by
      refine lt_of_lt_of_le (EReal.coe_pos.mpr zero_lt_one) ?_
      refine le_trans ?_ (measuredRenyiExp_le_sandwichedRenyiExp hα hρ₂ hσ₂)
      let M1 : Fin 1 → Matrix (Fin d₂) (Fin d₂) ℂ := fun _ => 1
      have hM1 : IsPOVM M1 := ⟨fun _ => Matrix.PosSemidef.one, by simp [M1]⟩
      refine le_trans ?_ (le_measuredRenyiExp hM1)
      rw [Fin.sum_univ_one]
      have hp1 : trReal (M1 0) ρ₂ = 1 := by simp [M1, trReal, hρ₂.2]
      have hq1 : trReal (M1 0) σ₂ ≤ 1 := by simp [M1, trReal]; exact hσ₂.2
      unfold renyiTerm; rw [hp1]; simp only [not_le.mpr zero_lt_one, ↓reduceIte]
      split_ifs with hq0
      · exact le_top
      · push Not at hq0; rw [EReal.coe_le_coe_iff, Real.one_rpow, one_mul]
        simpa using Real.rpow_le_rpow_of_nonpos hq0 hq1 (by linarith : 1 - α ≤ 0)
    have hL : sandwichedRenyiExp α (kronMat ρ₁ ρ₂) (kronMat σ₁ σ₂) = ⊤ := by simp [sandwichedRenyiExp, hns]
    have hR1 : sandwichedRenyiExp α ρ₁ σ₁ = ⊤ := by simp [sandwichedRenyiExp, h1]
    rw [hL, hR1, EReal.top_mul_of_pos hpos2]

/-- Canonical equivalence `Fin (d ^ (m + 1) * d ^ (n + 1)) ≃ Fin (d ^ (m + n + 1 + 1))`. -/
def finPowAddSuccEquiv (d m n : ℕ) : Fin (d ^ (m + 1) * d ^ (n + 1)) ≃ Fin (d ^ (m + n + 1 + 1)) :=
  finCongr (by rw [← pow_add]; congr 1; omega)

lemma reindex_kronMat_matPow_succ {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (m n : ℕ) :
    reindexMat (finPowAddSuccEquiv d m n) (kronMat (matPow ρ (m + 1)) (matPow ρ (n + 1))) =
      matPow ρ (m + n + 1 + 1) := by
  have h := reindex_kronMat_matPow ρ (m + 1) (n + 1)
  have heq : m + 1 + (n + 1) = m + n + 1 + 1 := by omega
  ext i j
  have h1 := congrFun (congrFun h (finCongr (congrArg (d ^ ·) heq.symm) i))
    (finCongr (congrArg (d ^ ·) heq.symm) j)
  have hmat : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (a b : Fin (d ^ k₂)),
      matPow ρ k₁ (finCongr (congrArg (d ^ ·) hk.symm) a) (finCongr (congrArg (d ^ ·) hk.symm) b) =
        matPow ρ k₂ a b := by
    intro k₁ k₂ hk a b; subst hk; rfl
  rw [hmat _ _ heq i j] at h1
  simpa [reindexMat, finPowAddSuccEquiv, finPowAddEquiv] using h1

/-! ### 2. Theorem 3 (`thm:singleton-polar`): Singleton i.i.d. Null vs. Polar-Tensor-Stable Alternative -/

/-- **Theorem 3 (`thm:singleton-polar`, Singleton i.i.d. Null vs. Polar-Tensor-Stable Alternative)**:
for any state `ρ ∈ DensitySet d` and any sequence `H n` of `BlockHypothesis (d^(n+1)) (n+1) c₀`
with `(H n).A = {ρ^{⊗(n+1)}}` that is both primal-tensor-stable (`B_m ⊗ B_n ⊆ B_{m+n}`) and
polar-tensor-stable (`B_m^∘ ⊗ B_n^∘ ⊆ B_{m+n}^∘`):
1. The regularized sandwiched Rényi divergence limit `d_α = lim_{n→∞} d_{α, n}` exists for every `α > 1`.
2. For every `r ∈ ℝ`, `s̲(r) = s̄(r) = H(r)`. -/
theorem theorem3_singleton_polar {d : ℕ} {c₀ : ℝ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ ∈ DensitySet d)
    (H : ∀ n : ℕ, BlockHypothesis (d ^ (n + 1)) (n + 1) c₀)
    (hA : ∀ n : ℕ, (H n).A = {matPow ρ (n + 1)})
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B) :
    let s : ℕ → ℝ → ℝ := fun n => finiteExp (H n).A (H n).B (n + 1)
    ∃ d_lim : ℝ → ℝ,
      (∀ α : ℝ, 1 < α → Filter.Tendsto (fun n => dAlphaN (H n) α) Filter.atTop (nhds (d_lim α))) ∧
      (∀ r : ℝ, lowerExp s r = upperExp s r ∧ upperExp s r = hoeffdingAntiDiv d_lim r) := by
  intro s
  have hc₀ : 0 ≤ c₀ := (H 0).hc₀
  -- Step 1: Existence of d_lim α = lim_{n → ∞} dAlphaN (H n) α via Fekete subadditivity!
  have hd_subadd : ∀ α : ℝ, 1 < α →
      ∃ L : ℝ, Filter.Tendsto (fun n => dAlphaN (H n) α) Filter.atTop (nhds L) := by
    intro α hα
    -- Define a : ℕ → ℝ by a 0 = 0 and a (n + 1) = (n + 1) * dAlphaN (H n) α.
    let a : ℕ → ℝ := fun k => match k with
      | 0 => 0
      | n + 1 => ((n + 1 : ℕ) : ℝ) * dAlphaN (H n) α
    have ha_sub : Subadditive a := by
      intro m n
      rcases m with _ | m
      · simp [a]
      · rcases n with _ | n
        · simp [a]
        · -- Show (m + n + 2) * dAlphaN (H (m + n + 1)) α ≤ (m + 1) * dAlphaN (H m) α + (n + 1) * dAlphaN (H n) α!
          -- Equivalently, Q_{m+n+1} ≤ Q_m * Q_n in EReal!
          simp only [a, Nat.add_succ, Nat.succ_add]
          have hα1 : 0 < α - 1 := by linarith
          set Qm : EReal := ⨅ ρ' ∈ (H m).A, ⨅ σ' ∈ (H m).B, sandwichedRenyiExp α ρ' σ'
          set Qn : EReal := ⨅ ρ' ∈ (H n).A, ⨅ σ' ∈ (H n).B, sandwichedRenyiExp α ρ' σ'
          set Qmn : EReal := ⨅ ρ' ∈ (H (m + n + 1)).A, ⨅ σ' ∈ (H (m + n + 1)).B, sandwichedRenyiExp α ρ' σ'
          obtain ⟨hQm1, hQme⟩ := sandwichedRenyiExp_inf_bounds (H m) hα
          obtain ⟨hQn1, hQne⟩ := sandwichedRenyiExp_inf_bounds (H n) hα
          obtain ⟨hQmn1, hQmne⟩ := sandwichedRenyiExp_inf_bounds (H (m + n + 1)) hα
          have hQm_coe : (Qm.toReal : EReal) = Qm :=
            EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt hQme (EReal.coe_lt_top _)))
              (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQm1))
          have hQn_coe : (Qn.toReal : EReal) = Qn :=
            EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt hQne (EReal.coe_lt_top _)))
              (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQn1))
          have hQmn_coe : (Qmn.toReal : EReal) = Qmn :=
            EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt hQmne (EReal.coe_lt_top _)))
              (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQmn1))
          have hQmn_le : Qmn ≤ Qm * Qn := by
            -- For any σ₁ ∈ (H m).B, σ₂ ∈ (H n).B, Qmn ≤ sandwichedRenyiExp α (ρ^{m+n+2}) (σ₁ ⊗ σ₂) = S₁ * S₂!
            have hpair : ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
                Qmn ≤ sandwichedRenyiExp α (matPow ρ (m + 1)) σ₁ * sandwichedRenyiExp α (matPow ρ (n + 1)) σ₂ := by
              intro σ₁ hσ₁ σ₂ hσ₂
              set σ₁₂ := reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂)
              have hσ₁₂_mem : σ₁₂ ∈ (H (m + n + 1)).B := hB_primal m n σ₁ hσ₁ σ₂ hσ₂
              have hρ₁₂_mem : matPow ρ (m + n + 1 + 1) ∈ (H (m + n + 1)).A := by
                rw [hA]; exact Set.mem_singleton _
              have hle1 : Qmn ≤ sandwichedRenyiExp α (matPow ρ (m + n + 1 + 1)) σ₁₂ :=
                iInf₂_le_of_le _ hρ₁₂_mem (iInf₂_le_of_le σ₁₂ hσ₁₂_mem le_rfl)
              -- Show sandwichedRenyiExp is invariant under reindexMat!
              have hreind : sandwichedRenyiExp α (matPow ρ (m + n + 1 + 1)) σ₁₂ =
                  sandwichedRenyiExp α (kronMat (matPow ρ (m + 1)) (matPow ρ (n + 1))) (kronMat σ₁ σ₂) := by
                rw [← reindex_kronMat_matPow_succ ρ m n]
                classical
                set e := finPowAddSuccEquiv d m n
                set X := kronMat (matPow ρ (m + 1)) (matPow ρ (n + 1))
                set Y := kronMat σ₁ σ₂
                have hY_psd : Y.PosSemidef := kronMat_posSemidef ((H m).hB_sub hσ₁).1 ((H n).hB_sub hσ₂).1
                have hsupp_iff : SuppIncluded (reindexMat e X) (reindexMat e Y) ↔ SuppIncluded X Y := by
                  constructor
                  · rintro ⟨hne, heq⟩
                    refine ⟨fun h0 => hne (by rw [h0]; ext i j; simp [reindexMat]), ?_⟩
                    rw [matRpow_reindexMat e hY_psd.isHermitian 0, ← reindexMat_mul, ← reindexMat_mul] at heq
                    ext i j
                    have := congrFun (congrFun heq (e i)) (e j)
                    simpa [reindexMat] using this
                  · rintro ⟨hne, heq⟩
                    refine ⟨fun h0 => hne (by ext i j; have := congrFun (congrFun h0 (e i)) (e j); simpa [reindexMat] using this), ?_⟩
                    rw [matRpow_reindexMat e hY_psd.isHermitian 0, ← reindexMat_mul, ← reindexMat_mul, heq]
                change sandwichedRenyiExp α (reindexMat e X) (reindexMat e Y) = sandwichedRenyiExp α X Y
                unfold sandwichedRenyiExp
                by_cases hs : SuppIncluded X Y
                · simp only [hsupp_iff.mpr hs, hs, ↓reduceIte]
                  congr 1
                  set t := (α - 1) / α
                  rw [matRpow_reindexMat e hY_psd.isHermitian (-t / 2), ← reindexMat_mul, ← reindexMat_mul]
                  have hM_herm : (matRpow Y (-t / 2) * X * matRpow Y (-t / 2)).IsHermitian := by
                    have hX_psd : X.PosSemidef := kronMat_posSemidef (matPow_posSemidef hρ.1 _) (matPow_posSemidef hρ.1 _)
                    have h1 := hX_psd.conjTranspose_mul_mul_same (matRpow Y (-t / 2))
                    rw [(matRpow_isHermitian Y (-t / 2)).eq] at h1; exact h1.isHermitian
                  rw [matRpow_reindexMat e hM_herm α, reindexMat_trace]
                · simp [hsupp_iff, hs]
              rw [hreind, sandwichedRenyiExp_kronMat hα (matPow_densitySet hρ _) (matPow_densitySet hρ _)
                ((H m).hB_sub hσ₁) ((H n).hB_sub hσ₂)] at hle1
              exact hle1
            -- Taking inf over σ₁, σ₂ gives Qmn ≤ Qm * Qn!
            rw [← hQmn_coe, ← hQm_coe, ← hQn_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff]
            refine le_of_forall_pos_le_add fun ε hε => ?_
            -- Pick δ > 0 with (Qm.toReal + δ) * (Qn.toReal + δ) ≤ Qm.toReal * Qn.toReal + ε!
            have hQm_pos : 0 < Qm.toReal := by
              have : 1 ≤ Qm.toReal := by rw [← EReal.coe_le_coe_iff, hQm_coe]; exact hQm1
              linarith
            have hQn_pos : 0 < Qn.toReal := by
              have : 1 ≤ Qn.toReal := by rw [← EReal.coe_le_coe_iff, hQn_coe]; exact hQn1
              linarith
            set δ : ℝ := min 1 (ε / (Qm.toReal + Qn.toReal + 1))
            have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
            have hlt_m : Qm < ((Qm.toReal + δ : ℝ) : EReal) :=
              calc Qm = (Qm.toReal : EReal) := hQm_coe.symm
                _ < ((Qm.toReal + δ : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
            have hlt_n : Qn < ((Qn.toReal + δ : ℝ) : EReal) :=
              calc Qn = (Qn.toReal : EReal) := hQn_coe.symm
                _ < ((Qn.toReal + δ : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
            rw [iInf_lt_iff] at hlt_m; obtain ⟨ρ₁, hlt_m⟩ := hlt_m
            rw [iInf_lt_iff] at hlt_m; obtain ⟨hρ₁, hlt_m⟩ := hlt_m
            rw [iInf_lt_iff] at hlt_m; obtain ⟨σ₁, hlt_m⟩ := hlt_m
            rw [iInf_lt_iff] at hlt_m; obtain ⟨hσ₁, hs₁⟩ := hlt_m
            rw [iInf_lt_iff] at hlt_n; obtain ⟨ρ₂, hlt_n⟩ := hlt_n
            rw [iInf_lt_iff] at hlt_n; obtain ⟨hρ₂, hlt_n⟩ := hlt_n
            rw [iInf_lt_iff] at hlt_n; obtain ⟨σ₂, hlt_n⟩ := hlt_n
            rw [iInf_lt_iff] at hlt_n; obtain ⟨hσ₂, hs₂⟩ := hlt_n
            rw [hA m, Set.mem_singleton_iff] at hρ₁; subst hρ₁
            rw [hA n, Set.mem_singleton_iff] at hρ₂; subst hρ₂
            have hp := hpair σ₁ hσ₁ σ₂ hσ₂
            have hprod_le : Qmn ≤ (((Qm.toReal + δ) * (Qn.toReal + δ) : ℝ) : EReal) := by
              rw [EReal.coe_mul]
              exact le_trans hp (mul_le_mul hs₁.le hs₂.le
                (le_trans (EReal.coe_nonneg.mpr zero_le_one) (le_trans hQn1
                  (iInf₂_le_of_le _ (by rw [hA n]; exact Set.mem_singleton _) (iInf₂_le_of_le σ₂ hσ₂ le_rfl))))
                (EReal.coe_nonneg.mpr (by linarith)))
            rw [← hQmn_coe, EReal.coe_le_coe_iff] at hprod_le
            have hδ1 : δ ≤ 1 := min_le_left _ _
            have hδ2 : δ * (Qm.toReal + Qn.toReal + 1) ≤ ε :=
              (le_div_iff₀ (by positivity : (0 : ℝ) < Qm.toReal + Qn.toReal + 1)).mp (min_le_right _ _)
            nlinarith
          rw [← hQmn_coe, ← hQm_coe, ← hQn_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hQmn_le
          have hQm_pos : 0 < Qm.toReal := by
            have : 1 ≤ Qm.toReal := by rw [← EReal.coe_le_coe_iff, hQm_coe]; exact hQm1
            linarith
          have hQn_pos : 0 < Qn.toReal := by
            have : 1 ≤ Qn.toReal := by rw [← EReal.coe_le_coe_iff, hQn_coe]; exact hQn1
            linarith
          have hQmn_pos : 0 < Qmn.toReal := by
            have : 1 ≤ Qmn.toReal := by rw [← EReal.coe_le_coe_iff, hQmn_coe]; exact hQmn1
            linarith
          have hlog := Real.log_le_log hQmn_pos hQmn_le
          rw [Real.log_mul hQm_pos.ne' hQn_pos.ne'] at hlog
          -- Convert to dAlphaN:
          have hsimp : ∀ (k : ℕ) (Qk : EReal),
              ((k + 1 : ℕ) : ℝ) * ((1 / (((k + 1 : ℕ) : ℝ) * (α - 1))) * Real.log Qk.toReal) =
                Real.log Qk.toReal / (α - 1) := fun k Qk => by
            have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
            field_simp [hk, hα1.ne']
          simp only [dAlphaN]
          rw [hsimp (m + n + 1) Qmn, hsimp m Qm, hsimp n Qn, ← add_div]
          exact div_le_div_of_nonneg_right hlog hα1.le
    have ha_bdd : BddBelow (Set.range fun k : ℕ => a k / (k : ℝ)) := by
      refine ⟨0, ?_⟩; rintro _ ⟨k, rfl⟩
      rcases k with _ | n
      · simp [a]
      · simp only [a]
        have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        rw [mul_div_cancel_left₀ _ hn.ne']
        obtain ⟨hQ1, hQe⟩ := sandwichedRenyiExp_inf_bounds (H n) hα
        have hQc : 1 ≤ (⨅ ρ' ∈ (H n).A, ⨅ σ' ∈ (H n).B, sandwichedRenyiExp α ρ' σ').toReal := by
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
            (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
            (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))]
          exact hQ1
        exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg hn.le (by linarith))) (Real.log_nonneg hQc)
    refine ⟨ha_sub.lim, ?_⟩
    have htend := ha_sub.tendsto_lim ha_bdd
    have hcomp := htend.comp (Filter.tendsto_add_atTop_nat 1)
    refine hcomp.congr fun n => ?_
    simp only [Function.comp_apply, a]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact mul_div_cancel_left₀ _ hn
  let d_fn : ℝ → ℝ := fun α => if hα : 1 < α then (hd_subadd α hα).choose else 0
  have hd_fn : ∀ α : ℝ, 1 < α → Filter.Tendsto (fun n => dAlphaN (H n) α) Filter.atTop (nhds (d_fn α)) :=
    fun α hα => by simp only [d_fn, hα, ↓reduceDIte]; exact (hd_subadd α hα).choose_spec
  refine ⟨d_fn, hd_fn, ?_⟩
  -- Step 2: Time-sharing inequality from polar tensor-stability!
  have htimeshare : ∀ m n : ℕ, ∀ r₁ r₂ : ℝ,
      ((m + n + 2 : ℕ) : ℝ) * s (m + n + 1) ((((m + 1 : ℕ) : ℝ) * r₁ + ((n + 1 : ℕ) : ℝ) * r₂) / ((m + n + 2 : ℕ) : ℝ)) ≤
        ((m + 1 : ℕ) : ℝ) * s m r₁ + ((n + 1 : ℕ) : ℝ) * s n r₂ := by
    intro m n r₁ r₂
    obtain ⟨Tm, hTm_eff, hTm_μ, hTm_eq, hTm_pos, _⟩ := (H m).optDetectProb_attained r₁
    obtain ⟨Tn, hTn_eff, hTn_μ, hTn_eq, hTn_pos, _⟩ := (H n).optDetectProb_attained r₂
    set ωm : Matrix (Fin (d ^ (m + 1))) (Fin (d ^ (m + 1))) ℂ :=
      ((Real.exp (((m + 1 : ℕ) : ℝ) * r₁) : ℝ) : ℂ) • Tm
    set ωn : Matrix (Fin (d ^ (n + 1))) (Fin (d ^ (n + 1))) ℂ :=
      ((Real.exp (((n + 1 : ℕ) : ℝ) * r₂) : ℝ) : ℂ) • Tn
    have hωm_pol : ωm ∈ posPolar (H m).B := by
      refine ⟨posSemidef_smul_real hTm_eff.1 (Real.exp_pos _).le, ?_⟩
      rw [supportFunc_smul (H m).hB_ne (H m).hB_comp (Real.exp_pos _).le]
      calc Real.exp (((m + 1 : ℕ) : ℝ) * r₁) * supportFunc (H m).B Tm
          ≤ Real.exp (((m + 1 : ℕ) : ℝ) * r₁) * Real.exp (-((m + 1 : ℕ) : ℝ) * r₁) :=
            mul_le_mul_of_nonneg_left hTm_μ (Real.exp_pos _).le
        _ = 1 := by
          rw [← Real.exp_add, show ((m + 1 : ℕ) : ℝ) * r₁ + -((m + 1 : ℕ) : ℝ) * r₁ = 0 by ring,
            Real.exp_zero]
    have hωn_pol : ωn ∈ posPolar (H n).B := by
      refine ⟨posSemidef_smul_real hTn_eff.1 (Real.exp_pos _).le, ?_⟩
      rw [supportFunc_smul (H n).hB_ne (H n).hB_comp (Real.exp_pos _).le]
      calc Real.exp (((n + 1 : ℕ) : ℝ) * r₂) * supportFunc (H n).B Tn
          ≤ Real.exp (((n + 1 : ℕ) : ℝ) * r₂) * Real.exp (-((n + 1 : ℕ) : ℝ) * r₂) :=
            mul_le_mul_of_nonneg_left hTn_μ (Real.exp_pos _).le
        _ = 1 := by
          rw [← Real.exp_add, show ((n + 1 : ℕ) : ℝ) * r₂ + -((n + 1 : ℕ) : ℝ) * r₂ = 0 by ring,
            Real.exp_zero]
    have hωmn_pol := hB_polar m n ωm hωm_pol ωn hωn_pol
    set Tmn := reindexMat (finPowAddSuccEquiv d m n) (kronMat Tm Tn)
    have hTmn_eff : Tmn ∈ EffectSet (d ^ (m + n + 1 + 1)) :=
      reindexMat_effectSet (finPowAddSuccEquiv d m n) (kronMat_effectSet hTm_eff hTn_eff)
    set r_avg := (((m + 1 : ℕ) : ℝ) * r₁ + ((n + 1 : ℕ) : ℝ) * r₂) / ((m + n + 2 : ℕ) : ℝ)
    have hTmn_μ : supportFunc (H (m + n + 1)).B Tmn ≤ Real.exp (-((m + n + 2 : ℕ) : ℝ) * r_avg) := by
      have hω_eq : reindexMat (finPowAddSuccEquiv d m n) (kronMat ωm ωn) =
          ((Real.exp (((m + 1 : ℕ) : ℝ) * r₁ + ((n + 1 : ℕ) : ℝ) * r₂) : ℝ) : ℂ) • Tmn := by
        simp only [ωm, ωn, Tmn, kronMat_smul_left, kronMat_smul_right, reindexMat_smul, smul_smul,
          ← Complex.ofReal_mul, ← Real.exp_add, add_comm]
      have h1 := hωmn_pol.2
      rw [hω_eq, supportFunc_smul (H (m + n + 1)).hB_ne (H (m + n + 1)).hB_comp (Real.exp_pos _).le] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(((m + 1 : ℕ) : ℝ) * r₁ + ((n + 1 : ℕ) : ℝ) * r₂))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hmul
      have havg : -((m + n + 2 : ℕ) : ℝ) * r_avg = -(((m + 1 : ℕ) : ℝ) * r₁ + ((n + 1 : ℕ) : ℝ) * r₂) := by
        simp only [r_avg]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : ((m + n + 2 : ℕ) : ℝ) ≠ 0)]
      rwa [havg]
    have hTmn_acc : minAccept (H (m + n + 1)).A Tmn =
        optDetectProb (H m).A (H m).B (m + 1) r₁ * optDetectProb (H n).A (H n).B (n + 1) r₂ := by
      rw [hTm_eq, hTn_eq]
      simp only [minAccept, hA, Set.image_singleton, csInf_singleton]
      rw [← reindex_kronMat_matPow_succ ρ m n, reindexMat_trReal,
        kronMat_trReal hTm_eff.1.isHermitian (matPow_posSemidef hρ.1 _).isHermitian
          hTn_eff.1.isHermitian (matPow_posSemidef hρ.1 _).isHermitian]
    obtain ⟨_, _, _, hpmn_eq, hpmn_pos, hpmn_max⟩ := (H (m + n + 1)).optDetectProb_attained r_avg
    have hopt_ge : optDetectProb (H m).A (H m).B (m + 1) r₁ * optDetectProb (H n).A (H n).B (n + 1) r₂ ≤
        optDetectProb (H (m + n + 1)).A (H (m + n + 1)).B (m + n + 2) r_avg := by
      rw [← hTmn_acc, hpmn_eq]
      exact hpmn_max Tmn hTmn_eff hTmn_μ
    have hlog := Real.log_le_log (mul_pos hTm_pos hTn_pos) hopt_ge
    rw [Real.log_mul hTm_pos.ne' hTn_pos.ne'] at hlog
    simp only [s, finiteExp]
    have h1 : ((m + n + 2 : ℕ) : ℝ) * (-Real.log (optDetectProb (H (m + n + 1)).A (H (m + n + 1)).B (m + n + 2) r_avg) /
        ((m + n + 2 : ℕ) : ℝ)) = -Real.log (optDetectProb (H (m + n + 1)).A (H (m + n + 1)).B (m + n + 2) r_avg) := by
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : ((m + n + 2 : ℕ) : ℝ) ≠ 0)]
    have h2 : ((m + 1 : ℕ) : ℝ) * (-Real.log (optDetectProb (H m).A (H m).B (m + 1) r₁) / ((m + 1 : ℕ) : ℝ)) =
        -Real.log (optDetectProb (H m).A (H m).B (m + 1) r₁) := by
      field_simp [(Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m + 1 : ℕ) : ℝ) ≠ 0)]
    have h3 : ((n + 1 : ℕ) : ℝ) * (-Real.log (optDetectProb (H n).A (H n).B (n + 1) r₂) / ((n + 1 : ℕ) : ℝ)) =
        -Real.log (optDetectProb (H n).A (H n).B (n + 1) r₂) := by
      field_simp [(Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℝ) ≠ 0)]
    linarith
  -- Step 3: For every r, s n r → s_lim r := inf_{k ≥ 1} s k r (Fekete's lemma)!
  have hs_lim_ex : ∀ r : ℝ, ∃ L : ℝ, Filter.Tendsto (fun n => s n r) Filter.atTop (nhds L) ∧
      ∀ n : ℕ, L ≤ s n r := by
    intro r
    let a : ℕ → ℝ := fun k => match k with
      | 0 => 0
      | n + 1 => ((n + 1 : ℕ) : ℝ) * s n r
    have ha_sub : Subadditive a := by
      intro m n
      rcases m with _ | m
      · simp [a]
      · rcases n with _ | n
        · simp [a]
        · have hts := htimeshare m n r r
          have havg : (((m + 1 : ℕ) : ℝ) * r + ((n + 1 : ℕ) : ℝ) * r) / ((m + n + 2 : ℕ) : ℝ) = r := by
            have hne : ((m + n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [← add_mul, show ((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = ((m + n + 2 : ℕ) : ℝ) by push_cast; ring,
              mul_div_cancel_left₀ _ hne]
          rw [havg] at hts
          have hidx : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
          rw [hidx]
          exact hts
    have ha_bdd : BddBelow (Set.range fun k : ℕ => a k / (k : ℝ)) := by
      refine ⟨0, ?_⟩; rintro _ ⟨k, rfl⟩
      rcases k with _ | n
      · simp [a]
      · simp only [a]
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [mul_div_cancel_left₀ _ hn]; exact ((H n).lemma1_basic_sn.2.1 r).1
    refine ⟨ha_sub.lim, ?_, fun n => ?_⟩
    · exact (ha_sub.tendsto_lim ha_bdd |>.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, a]
        exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    · have hle := ha_sub.lim_le_div ha_bdd (Nat.succ_ne_zero n)
      simp only [a] at hle
      rwa [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))] at hle
  let s_lim : ℝ → ℝ := fun r => (hs_lim_ex r).choose
  have hs_lim_tend : ∀ r, Filter.Tendsto (fun n => s n r) Filter.atTop (nhds (s_lim r)) :=
    fun r => (hs_lim_ex r).choose_spec.1
  have hs_lim_le : ∀ r n, s_lim r ≤ s n r :=
    fun r n => (hs_lim_ex r).choose_spec.2 n
  -- Step 4: s_lim is 1-Lipschitz, nondecreasing, zero on (-∞, 0], saturates at c₀, and convex on ℝ!
  have hs_lim_lip : LipschitzWith 1 s_lim := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    have htend : Filter.Tendsto (fun n => dist (s n x) (s n y)) Filter.atTop (nhds (dist (s_lim x) (s_lim y))) :=
      (hs_lim_tend x).dist (hs_lim_tend y)
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun n => (H n).lemma1_basic_sn.2.2.2.1.dist_le_mul x y)
  have hs_lim_mono : Monotone s_lim := fun x y hxy =>
    le_of_tendsto_of_tendsto (hs_lim_tend x) (hs_lim_tend y)
      (Filter.Eventually.of_forall fun n => (H n).lemma1_basic_sn.2.2.1 hxy)
  have hs_lim_zero : ∀ r ≤ 0, s_lim r = 0 := fun r hr =>
    tendsto_nhds_unique (hs_lim_tend r) (by
      have : (fun n => s n r) = fun _ => (0 : ℝ) := funext fun n => (H n).lemma1_basic_sn.1 r hr
      rw [this]; exact tendsto_const_nhds)
  have hs_lim_sat : ∀ r ≥ c₀, s_lim r = s_lim c₀ + (r - c₀) := fun r hr =>
    tendsto_nhds_unique (hs_lim_tend r) (by
      have : (fun n => s n r) = fun n => s n c₀ + (r - c₀) :=
        funext fun n => (H n).lemma1_basic_sn.2.2.2.2.1 r hr
      rw [this]; exact (hs_lim_tend c₀).add tendsto_const_nhds)
  -- Rational convexity of s_lim from htimeshare!
  have hs_lim_rat_conv : ∀ (p q : ℕ), 0 < p → 0 < q → ∀ r₁ r₂ : ℝ,
      s_lim (((p : ℝ) * r₁ + (q : ℝ) * r₂) / ((p + q : ℕ) : ℝ)) ≤
        ((p : ℝ) / ((p + q : ℕ) : ℝ)) * s_lim r₁ + ((q : ℝ) / ((p + q : ℕ) : ℝ)) * s_lim r₂ := by
    intro p q hp hq r₁ r₂
    have hle_k : ∀ k : ℕ,
        s ((k + 1) * (p + q) - 1) (((p : ℝ) * r₁ + (q : ℝ) * r₂) / ((p + q : ℕ) : ℝ)) ≤
          ((p : ℝ) / ((p + q : ℕ) : ℝ)) * s ((k + 1) * p - 1) r₁ +
          ((q : ℝ) / ((p + q : ℕ) : ℝ)) * s ((k + 1) * q - 1) r₂ := by
      intro k
      set m := (k + 1) * p - 1
      set n := (k + 1) * q - 1
      have hm1 : m + 1 = (k + 1) * p := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) hp)
      have hn1 : n + 1 = (k + 1) * q := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) hq)
      have hdist : (k + 1) * p + (k + 1) * q = (k + 1) * (p + q) := by ring
      have hmn1 : m + n + 1 = (k + 1) * (p + q) - 1 := by omega
      have hmn2 : m + n + 2 = (k + 1) * (p + q) := by omega
      have hts := htimeshare m n r₁ r₂
      have havg : (((m + 1 : ℕ) : ℝ) * r₁ + ((n + 1 : ℕ) : ℝ) * r₂) / ((m + n + 2 : ℕ) : ℝ) =
          ((p : ℝ) * r₁ + (q : ℝ) * r₂) / ((p + q : ℕ) : ℝ) := by
        rw [hm1, hn1, hmn2]; push_cast
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hpq : ((p : ℝ) + (q : ℝ)) ≠ 0 := by positivity
        field_simp [hk, hpq]
      rw [havg, hmn1] at hts
      have hpos : (0 : ℝ) < ((m + n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv := div_le_div_of_nonneg_right hts hpos.le
      rw [mul_div_cancel_left₀ _ hpos.ne'] at hdiv
      have hL : ((m + 1 : ℕ) : ℝ) * s m r₁ / ((m + n + 2 : ℕ) : ℝ) =
          ((p : ℝ) / ((p + q : ℕ) : ℝ)) * s m r₁ := by
        rw [hm1, hmn2]; push_cast
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hpq : ((p : ℝ) + (q : ℝ)) ≠ 0 := by positivity
        field_simp [hk, hpq]
      have hR : ((n + 1 : ℕ) : ℝ) * s n r₂ / ((m + n + 2 : ℕ) : ℝ) =
          ((q : ℝ) / ((p + q : ℕ) : ℝ)) * s n r₂ := by
        rw [hn1, hmn2]; push_cast
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hpq : ((p : ℝ) + (q : ℝ)) ≠ 0 := by positivity
        field_simp [hk, hpq]
      conv_rhs at hdiv => rw [add_div, hL, hR]
      exact hdiv
    have hL := (hs_lim_tend (((p : ℝ) * r₁ + (q : ℝ) * r₂) / ((p + q : ℕ) : ℝ))).comp
      (Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by
        show N ≤ (k + 1) * (p + q) - 1
        have : k + 1 ≤ (k + 1) * (p + q) := Nat.le_mul_of_pos_right _ (by omega)
        omega⟩)
    have hR1 := (hs_lim_tend r₁).comp (Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by
      show N ≤ (k + 1) * p - 1
      have : k + 1 ≤ (k + 1) * p := Nat.le_mul_of_pos_right _ hp
      omega⟩)
    have hR2 := (hs_lim_tend r₂).comp (Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by
      show N ≤ (k + 1) * q - 1
      have : k + 1 ≤ (k + 1) * q := Nat.le_mul_of_pos_right _ hq
      omega⟩)
    have hR := ((tendsto_const_nhds (x := (p : ℝ) / ((p + q : ℕ) : ℝ))).mul hR1).add
      ((tendsto_const_nhds (x := (q : ℝ) / ((p + q : ℕ) : ℝ))).mul hR2)
    exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall hle_k)
  -- Continuous + rationally convex => ConvexOn ℝ Set.univ s_lim!
  have hs_lim_conv : ConvexOn ℝ Set.univ s_lim := by
    refine ⟨convex_univ, fun r₁ _ r₂ _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        rw [ha1]; simp
      · -- Approximate a ∈ (0, 1) by rationals p / (p + q) with p, q > 0!
        refine le_of_forall_pos_le_add fun ε hε => ?_
        set M := |r₁ - r₂| + |s_lim r₁ - s_lim r₂| + 1
        set N : ℕ := Nat.ceil (M / ε) + 2
        have hN_pos : (0 : ℝ) < (N : ℝ) := by simp only [N]; positivity
        set p : ℕ := max 1 (min (N - 1) (Nat.floor (a * (N : ℝ))))
        have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hp_lt : p < N := by
          have : p ≤ N - 1 := max_le (by simp only [N]; omega) (min_le_left _ _)
          simp only [N] at this ⊢; omega
        set q : ℕ := N - p
        have hq_pos : 0 < q := by omega
        have hpq : p + q = N := Nat.add_sub_cancel' hp_lt.le
        have hrat := hs_lim_rat_conv p q hp_pos hq_pos r₁ r₂
        set lam : ℝ := (p : ℝ) / (N : ℝ)
        have hlam_diff : |lam - a| ≤ 1 / (N : ℝ) := by
          have hfl_le : (Nat.floor (a * (N : ℝ)) : ℝ) ≤ a * (N : ℝ) := Nat.floor_le (by positivity)
          have hfl_lt : a * (N : ℝ) < (Nat.floor (a * (N : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
          have haN_lt : a * (N : ℝ) < (N : ℝ) := by nlinarith
          have hp_dist : |(p : ℝ) - a * (N : ℝ)| ≤ 1 := by
            rw [abs_le]
            constructor
            · by_cases h1 : Nat.floor (a * (N : ℝ)) = 0
              · rw [h1, Nat.cast_zero] at hfl_lt
                have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
                linarith
              · have hfl_le_N : Nat.floor (a * (N : ℝ)) ≤ N - 1 := by
                  have : Nat.floor (a * (N : ℝ)) < N := by
                    exact_mod_cast lt_of_le_of_lt hfl_le haN_lt
                  omega
                have hp_eq : p = Nat.floor (a * (N : ℝ)) := by
                  simp only [p, min_eq_right hfl_le_N]
                  exact max_eq_right (Nat.pos_of_ne_zero h1)
                rw [hp_eq]; linarith
            · by_cases h1 : Nat.floor (a * (N : ℝ)) = 0
              · have hp_eq : p = 1 := by
                  simp only [p, h1, Nat.min_zero, max_eq_left zero_le_one]
                rw [hp_eq]; push_cast; linarith
              · have hfl_le_N : Nat.floor (a * (N : ℝ)) ≤ N - 1 := by
                  have : Nat.floor (a * (N : ℝ)) < N := by
                    exact_mod_cast lt_of_le_of_lt hfl_le haN_lt
                  omega
                have hp_eq : p = Nat.floor (a * (N : ℝ)) := by
                  simp only [p, min_eq_right hfl_le_N]
                  exact max_eq_right (Nat.pos_of_ne_zero h1)
                rw [hp_eq]; linarith
          have hsub : lam - a = ((p : ℝ) - a * (N : ℝ)) / (N : ℝ) := by
            simp only [lam]; field_simp [hN_pos.ne']
          rw [hsub, abs_div, abs_of_pos hN_pos]
          exact div_le_div_of_nonneg_right hp_dist hN_pos.le
        have hqN : (q : ℝ) / ((p + q : ℕ) : ℝ) = 1 - lam := by
          rw [hpq]; simp only [lam]
          have hq_cast : (q : ℝ) = (N : ℝ) - (p : ℝ) := by simp only [q, Nat.cast_sub hp_lt.le]
          rw [hq_cast, sub_div, div_self hN_pos.ne']
        have harg : ((p : ℝ) * r₁ + (q : ℝ) * r₂) / ((p + q : ℕ) : ℝ) = lam * r₁ + (1 - lam) * r₂ := by
          rw [add_div, mul_div_right_comm, mul_div_right_comm, hqN, hpq]
        rw [harg, hqN, hpq] at hrat
        change s_lim (lam * r₁ + (1 - lam) * r₂) ≤ lam * s_lim r₁ + (1 - lam) * s_lim r₂ at hrat
        have hlip1 := hs_lim_lip.dist_le_mul (a * r₁ + b * r₂) (lam * r₁ + (1 - lam) * r₂)
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hlip1
        have hdiff_arg : (a * r₁ + b * r₂) - (lam * r₁ + (1 - lam) * r₂) = (a - lam) * (r₁ - r₂) := by
          have : b = 1 - a := by linarith
          rw [this]; ring
        have hdiff_val : (lam * s_lim r₁ + (1 - lam) * s_lim r₂) - (a * s_lim r₁ + b * s_lim r₂) =
            (lam - a) * (s_lim r₁ - s_lim r₂) := by
          have : b = 1 - a := by linarith
          rw [this]; ring
        rw [hdiff_arg, abs_mul, abs_sub_comm a lam] at hlip1
        have hbound_eps : |lam - a| * M ≤ ε := by
          have h1 : M / ε ≤ (N : ℝ) := by
            simp only [N]; push_cast; linarith [Nat.le_ceil (M / ε)]
          have h2 : M ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp h1
          have h3 : (1 / (N : ℝ)) * M ≤ ε := by rw [one_div_mul_eq_div, div_le_iff₀ hN_pos]; linarith
          exact le_trans (mul_le_mul_of_nonneg_right hlam_diff (by positivity)) h3
        have hv2 : (lam - a) * (s_lim r₁ - s_lim r₂) ≤ |lam - a| * |s_lim r₁ - s_lim r₂| := by
          rw [← abs_mul]; exact le_abs_self _
        have hlip1' : s_lim (a * r₁ + b * r₂) - s_lim (lam * r₁ + (1 - lam) * r₂) ≤ |lam - a| * |r₁ - r₂| :=
          (abs_le.mp hlip1).2
        have hM_def : M = |r₁ - r₂| + |s_lim r₁ - s_lim r₂| + 1 := rfl
        have hlam_nn : 0 ≤ |lam - a| := abs_nonneg _
        nlinarith
  -- Step 5: For every r ∈ ℝ, s_lim r = hoeffdingAntiDiv d_fn r!
  intro r
  have hlow_eq : lowerExp s r = s_lim r := (hs_lim_tend r).liminf_eq
  have hup_eq : upperExp s r = s_lim r := (hs_lim_tend r).limsup_eq
  rw [hlow_eq, hup_eq]
  refine ⟨rfl, ?_⟩
  -- s_lim r = fenchelBiconj s_lim r = hoeffdingAntiDiv d_fn r!
  -- Wait: we know H(r) ≤ s_lim^{**}(r) ≤ s_lim(r) from Theorem 1(3), AND s_lim^{**}(r) = s_lim(r)!
  -- Even simpler: s_lim(r) ≤ s_n(r) for all n => s_lim^*(t) ≥ s_n^*(t) → Φ(t) on (0, 1),
  -- so s_lim^{**}(r) ≤ H(r) ≤ s_lim(r) = s_lim^{**}(r)!
  -- WAIT A SECOND!! THAT'S EVEN SHORTER!
  -- s_lim(r) ≤ s_n(r) => s_lim^*(t) ≥ s_n^*(t) => s_lim^*(t) ≥ Φ(t) on (0, 1) =>
  --   sup_{t ∈ (0, 1)} (t r - s_lim^*(t)) ≤ sup_{t ∈ (0, 1)} (t r - Φ(t)) = H(r)!
  -- AND by Theorem 1(3), H(r) ≤ s_lim(r)!
  -- AND by 1D Fenchel-Moreau, s_lim(r) = s_lim^{**}(r) = sup_{t ∈ (0, 1)} (t r - s_lim^*(t)) ≤ H(r)!
  have hH_le : hoeffdingAntiDiv d_fn r ≤ s_lim r := by
    have h := (theorem1_part3_two_stage_gaps H hd_fn r)
    change hoeffdingAntiDiv d_fn r ≤ _ ∧ _ ≤ lowerExp s r ∧ _ at h
    rw [hlow_eq] at h; linarith [h.1, h.2.1]
  have hconj_ge : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * d_fn (1 / (1 - t)) ≤ fenchelConj s_lim t := by
    intro t ht
    have hpt := (theorem2_phi_props H (fun n => matPow ρ (n + 1)) hA hd_fn).2.2 t ht
    have hbdd_lim : BddAbove (Set.range fun x : ℝ => t * x - s_lim x) := by
      refine ⟨c₀, ?_⟩; rintro _ ⟨x, rfl⟩; dsimp only
      by_cases hx0 : x ≤ 0
      · rw [hs_lim_zero x hx0, sub_zero]; nlinarith [ht.1, hc₀]
      · push Not at hx0
        by_cases hxc : x ≤ c₀
        · have : 0 ≤ s_lim x := by rw [← hs_lim_zero 0 le_rfl]; exact hs_lim_mono hx0.le
          nlinarith [ht.2]
        · push Not at hxc
          have : 0 ≤ s_lim c₀ := by rw [← hs_lim_zero 0 le_rfl]; exact hs_lim_mono hc₀
          rw [hs_lim_sat x hxc.le]; nlinarith [ht.2, hc₀]
    have hle_n : ∀ n, fenchelConj (s n) t ≤ fenchelConj s_lim t := fun n => by
      obtain ⟨r', _, hr'eq, _⟩ := (H n).lemma1_basic_sn.2.2.2.2.2.1 t ht
      dsimp only [s]; rw [hr'eq]
      have h1 : t * r' - s_lim r' ≤ fenchelConj s_lim t := le_csSup hbdd_lim ⟨r', rfl⟩
      linarith [hs_lim_le r' n]
    exact le_of_tendsto hpt (Filter.Eventually.of_forall hle_n)
  -- Show s_lim r ≤ hoeffdingAntiDiv d_fn r using global subgradient g ∈ [0, 1] of s_lim at r!
  set g : ℝ := sInf ((fun v => (s_lim v - s_lim r) / (v - r)) '' Set.Ioi r)
  have hne_g : ((fun v => (s_lim v - s_lim r) / (v - r)) '' Set.Ioi r).Nonempty :=
    ⟨_, r + 1, show r < r + 1 by linarith, rfl⟩
  have hsec_b : ∀ v > r, 0 ≤ (s_lim v - s_lim r) / (v - r) ∧ (s_lim v - s_lim r) / (v - r) ≤ 1 := by
    intro v hv
    have hdist := hs_lim_lip.dist_le_mul v r
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_pos (sub_pos.mpr hv)] at hdist
    exact ⟨div_nonneg (sub_nonneg.mpr (hs_lim_mono hv.le)) (sub_pos.mpr hv).le,
      (div_le_one (sub_pos.mpr hv)).mpr (abs_le.mp hdist).2⟩
  have hbdd_g : BddBelow ((fun v => (s_lim v - s_lim r) / (v - r)) '' Set.Ioi r) :=
    ⟨0, by rintro _ ⟨v, hv, rfl⟩; exact (hsec_b v hv).1⟩
  have hg0 : 0 ≤ g := le_csInf hne_g (by rintro _ ⟨v, hv, rfl⟩; exact (hsec_b v hv).1)
  have hg1 : g ≤ 1 := le_trans (csInf_le hbdd_g ⟨r + 1, show r < r + 1 by linarith, rfl⟩)
    (hsec_b (r + 1) (by linarith)).2
  have hsubgrad : ∀ x : ℝ, g * (x - r) ≤ s_lim x - s_lim r := by
    intro x
    rcases lt_trichotomy x r with hlt | rfl | hgt
    · have hle_g : (s_lim r - s_lim x) / (r - x) ≤ g := by
        refine le_csInf hne_g ?_; rintro _ ⟨v, hv, rfl⟩
        have hv' : r < v := hv
        have hvx : 0 < v - x := by linarith
        have hcv := hs_lim_conv.2 (x := x) (y := v) trivial trivial
          (div_nonneg (by linarith : 0 ≤ v - r) hvx.le)
          (div_nonneg (by linarith : 0 ≤ r - x) hvx.le) (by field_simp [hvx.ne']; ring)
        have hcomb : ((v - r) / (v - x)) • x + ((r - x) / (v - x)) • v = r := by
          simp only [smul_eq_mul]; field_simp [hvx.ne']; ring
        rw [hcomb] at hcv; simp only [smul_eq_mul] at hcv
        rw [div_le_div_iff₀ (sub_pos.mpr hlt) (sub_pos.mpr hv)]
        have hmul := mul_le_mul_of_nonneg_right hcv hvx.le
        have hR : ((v - r) / (v - x) * s_lim x + (r - x) / (v - x) * s_lim v) * (v - x) =
            (v - r) * s_lim x + (r - x) * s_lim v := by field_simp [hvx.ne']
        rw [hR] at hmul; nlinarith
      linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hle_g]
    · simp
    · exact (le_div_iff₀ (sub_pos.mpr hgt)).mp (csInf_le hbdd_g ⟨x, hgt, rfl⟩)
  have hconj_g : fenchelConj s_lim g = g * r - s_lim r := by
    apply le_antisymm
    · refine csSup_le ⟨g * r - s_lim r, r, rfl⟩ ?_
      rintro _ ⟨x, rfl⟩; dsimp only; linarith [hsubgrad x]
    · exact le_csSup ⟨g * r - s_lim r, by rintro _ ⟨x, rfl⟩; dsimp only; linarith [hsubgrad x]⟩ ⟨r, rfl⟩
  have hbdd_H : BddAbove ((fun t => t * r - t * d_fn (1 / (1 - t))) '' Set.Ioo (0 : ℝ) 1) := by
    refine ⟨max r 0, ?_⟩; rintro _ ⟨t, ht, rfl⟩; dsimp only
    have hαt : 1 < 1 / (1 - t) := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
    have hd_nn : 0 ≤ d_fn (1 / (1 - t)) := by
      refine ge_of_tendsto (hd_fn _ hαt) (Filter.Eventually.of_forall fun n => ?_)
      obtain ⟨hQ1, hQe⟩ := sandwichedRenyiExp_inf_bounds (H n) hαt
      have hQc : 1 ≤ (⨅ ρ' ∈ (H n).A, ⨅ σ' ∈ (H n).B, sandwichedRenyiExp (1 / (1 - t)) ρ' σ').toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
          (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
          (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))]
        exact hQ1
      exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
        (Real.log_nonneg hQc)
    nlinarith [ht.1, ht.2, le_max_left r 0, le_max_right r 0]
  have hs_le_H : s_lim r ≤ hoeffdingAntiDiv d_fn r := by
    rcases eq_or_lt_of_le hg0 with hg_eq | hg0'
    · -- g = 0 => s_lim r = s_lim 0 = 0 (since 0 * (0 - r) ≤ s_lim 0 - s_lim r)!
      have h0 := hsubgrad 0
      rw [← hg_eq, hs_lim_zero 0 le_rfl, zero_mul, zero_sub] at h0
      have hs0 : s_lim r ≤ 0 := by linarith
      refine le_trans hs0 (le_of_forall_pos_le_add fun ε hε => ?_)
      set t : ℝ := min (1 / 2) (ε / (|r| + c₀ + 1))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hle1 : t * r - t * d_fn (1 / (1 - t)) ≤ hoeffdingAntiDiv d_fn r :=
        le_csSup hbdd_H ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hΦt_le : t * d_fn (1 / (1 - t)) ≤ t * c₀ := by
        have hpt := (theorem2_phi_props H (fun n => matPow ρ (n + 1)) hA hd_fn).2.2 t ⟨ht0, ht1⟩
        refine le_of_tendsto hpt (Filter.Eventually.of_forall fun k => ?_)
        obtain ⟨r', hr'm, hr'eq, _⟩ := (H k).lemma1_basic_sn.2.2.2.2.2.1 t ⟨ht0, ht1⟩
        rw [hr'eq]; nlinarith [hr'm.2, ((H k).lemma1_basic_sn.2.1 r').1]
      have ht_le : t * (|r| + c₀ + 1) ≤ ε :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < |r| + c₀ + 1)).mp (min_le_right _ _)
      have : -t * |r| ≤ t * r := by nlinarith [neg_abs_le r, ht0]
      nlinarith
    · rcases eq_or_lt_of_le hg1 with hg_eq1 | hg1'
      · -- g = 1 => for every u ∈ (0, 1), fenchelConj s_lim u ≤ u * fenchelConj s_lim 1 = u * (r - s_lim r),
        -- so u * r - u * d_fn(1/(1-u)) ≥ u * r - fenchelConj s_lim u ≥ u * s_lim r → s_lim r as u ↑ 1!
        have hconj_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1, fenchelConj s_lim u ≤ u * fenchelConj s_lim 1 := by
          intro u hu
          refine csSup_le ⟨u * 0 - s_lim 0, 0, rfl⟩ ?_
          rintro _ ⟨x, rfl⟩; dsimp only
          have hx_nn : 0 ≤ s_lim x := by
            rcases le_total x 0 with hx | hx
            · rw [hs_lim_zero x hx]
            · rw [← hs_lim_zero 0 le_rfl]; exact hs_lim_mono hx
          have h1 : 1 * x - s_lim x ≤ fenchelConj s_lim 1 := by
            rw [← hg_eq1, hconj_g]; linarith [hsubgrad x]
          nlinarith [hu.1, hu.2]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        set δ : ℝ := min (1 / 2) (ε / (|s_lim r| + 1))
        have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
        set u : ℝ := 1 - δ
        have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [min_le_left (1 / 2 : ℝ) (ε / (|s_lim r| + 1))], by linarith⟩
        have h1 : u * r - u * d_fn (1 / (1 - u)) ≤ hoeffdingAntiDiv d_fn r := le_csSup hbdd_H ⟨u, hu, rfl⟩
        have h2 := hconj_ge u hu
        have h3 := hconj_u u hu
        rw [← hg_eq1, hconj_g, hg_eq1, one_mul] at h3
        have hδ_le : δ * (|s_lim r| + 1) ≤ ε :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < |s_lim r| + 1)).mp (min_le_right _ _)
        have hs_nn : 0 ≤ s_lim r := by
          rcases le_total r 0 with hr | hr
          · rw [hs_lim_zero r hr]
          · rw [← hs_lim_zero 0 le_rfl]; exact hs_lim_mono hr
        rw [abs_of_nonneg hs_nn] at hδ_le
        have h4 : u * s_lim r = s_lim r - δ * s_lim r := by simp only [u]; ring
        nlinarith
      · -- g ∈ (0, 1): directly test t = g in hoeffdingAntiDiv d_fn r!
        have h1 : g * r - g * d_fn (1 / (1 - g)) ≤ hoeffdingAntiDiv d_fn r :=
          le_csSup hbdd_H ⟨g, ⟨hg0', hg1'⟩, rfl⟩
        have h2 := hconj_ge g ⟨hg0', hg1'⟩
        rw [hconj_g] at h2
        linarith
  exact le_antisymm hs_le_H hH_le

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
end