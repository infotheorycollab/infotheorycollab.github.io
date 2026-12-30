import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Mixed
import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.EntTools

/-!
# Channels with one coherent block: tail parameter and rigidity of convex decompositions
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

variable {A R D₀ D₁ : Type} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]
  [Fintype D₀] [DecidableEq D₀] [Fintype D₁] [DecidableEq D₁]

/-- Part of a coefficient matrix with output in the coherent block. -/
def top (M : Matrix R (D₀ ⊕ D₁) ℂ) : Matrix R D₀ ℂ := M.submatrix id Sum.inl

/-- Part of a coefficient matrix with output in the flagged block. -/
def bot (M : Matrix R (D₀ ⊕ D₁) ℂ) : Matrix R D₁ ℂ := M.submatrix id Sum.inr

theorem hs_top_bot (M : Matrix R (D₀ ⊕ D₁) ℂ) : hs M = hs (top M) + hs (bot M) := by
  simp only [hs, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl

theorem tail_top_le (M : Matrix R (D₀ ⊕ D₁) ℂ) : tail (top M) ≤ tail M := by
  have h : lamMax M ≤ lamMax (top M) + hs (bot M) := by
    rw [← lamMax_transpose, ← lamMax_transpose (top M)]
    refine lamMax_le (add_nonneg (lamMax_nonneg _) (hs_nonneg _)) fun y => ?_
    have e : hv (Mᵀ *ᵥ y) = hv ((top M)ᵀ *ᵥ y) + hv ((bot M)ᵀ *ᵥ y) := by
      simp only [hv, Fintype.sum_sum_type]; rfl
    rw [e, add_mul]
    refine add_le_add (hv_mulVec_le _ _) ((hv_mulVec_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right ((lamMax_le_hs _).trans (hs_transpose _).le) (hv_nonneg _)
  rw [tail, tail, hs_top_bot M]; linarith

theorem top_mul (X : Matrix R A ℂ) (K : Matrix (D₀ ⊕ D₁) A ℂ) :
    top (X * Kᵀ) = X * (K.submatrix Sum.inl id)ᵀ := by
  ext r d; simp [top, Matrix.mul_apply]

theorem proj_top (M : Matrix R (D₀ ⊕ D₁) ℂ) :
    proj (top M) = (proj M).submatrix (Prod.map id Sum.inl) (Prod.map id Sum.inl) := rfl

/-- If the coherent block of every Kraus operator is proportional to `K₀`, with total weight one,
the tail roof of an output is at least the tail of the coherent output. -/
theorem le_tailRoof_of_top {M : Chan A (D₀ ⊕ D₁)} {K₀ : Matrix D₀ A ℂ} {c : M.κ → ℂ}
    (h : ∀ j, (M.K j).submatrix Sum.inl id = c j • K₀) (hc : ∑ j, ‖c j‖ ^ 2 = 1)
    {X : Matrix R A ℂ} (hX : hs X = 1) : tail (X * K₀ᵀ) ≤ tailRoof (M.ext (proj X)) := by
  refine le_roof tail_homog (ext_isState M (isState_proj hX)) fun m ψ hψ => ?_
  have h1 : ∑ k, proj (top (ψ k)) = proj (X * K₀ᵀ) := by
    have h2 := congrArg (fun Z : Matrix (R × (D₀ ⊕ D₁)) (R × (D₀ ⊕ D₁)) ℂ =>
      Z.submatrix (Prod.map id Sum.inl) (Prod.map id Sum.inl)) hψ
    have h3 : ∀ {ι : Type} [Fintype ι] (φ : ι → Matrix R (D₀ ⊕ D₁) ℂ),
        (∑ k, proj (φ k)).submatrix (Prod.map id Sum.inl) (Prod.map id Sum.inl) =
          ∑ k, proj (top (φ k)) := fun φ => by
      ext p q; simp only [Matrix.submatrix_apply, Matrix.sum_apply]; rfl
    simp only [ext_proj, h3] at h2
    rw [← h2]
    have h4 : ∀ j, proj (top (X * (M.K j)ᵀ)) = ((‖c j‖ ^ 2 : ℝ) : ℂ) • proj (X * K₀ᵀ) :=
      fun j => by
        rw [top_mul, h j, Matrix.transpose_smul, Matrix.mul_smul, proj_smul]
    simp only [h4, ← Finset.sum_smul, ← Complex.ofReal_sum, hc, Complex.ofReal_one, one_smul]
  obtain ⟨a, ha, ha1⟩ := extremal h1
  have h5 : tail (X * K₀ᵀ) = ∑ k, tail (top (ψ k)) := by
    by_cases h0 : X * K₀ᵀ = 0
    · have : tail (0 : Matrix R D₀ ℂ) = 0 := by
        have := tail_homog.smul 0 (0 : Matrix R D₀ ℂ)
        simpa using this
      simp only [ha, h0, smul_zero, this, Finset.sum_const_zero]
    · simp only [ha, tail_homog.smul, ← Finset.sum_mul, ha1 h0, one_mul]
  rw [h5]
  exact Finset.sum_le_sum fun k _ => tail_top_le _

/-! ### Channels with one coherent block and distinguishable rank-one branches -/

/-- Kraus family: `K₀` into the coherent block, and `|μ⟩⟨r̄_μ|` into level `μ` of the flag block. -/
def lvlK (K₀ : Matrix D₀ A ℂ) (r : D₁ → A → ℂ) : Option D₁ → Matrix (D₀ ⊕ D₁) A ℂ
  | none => Matrix.of fun d a => Sum.elim (fun d => K₀ d a) (fun _ => 0) d
  | some μ => Matrix.of fun d a => Sum.elim (fun _ => 0) (fun ν => if ν = μ then r μ a else 0) d

theorem lvlK_complete {K₀ : Matrix D₀ A ℂ} {r : D₁ → A → ℂ}
    (h : K₀ᴴ * K₀ + ∑ μ, Matrix.vecMulVec (star (r μ)) (r μ) = 1) :
    ∑ i, (lvlK K₀ r i)ᴴ * lvlK K₀ r i = 1 := by
  rw [Fintype.sum_option, ← h]
  congr 1
  · ext a a'; simp [lvlK, Matrix.mul_apply, Fintype.sum_sum_type]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    ext a a'
    simp [lvlK, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMulVec_apply]

/-- The channel with coherent block `K₀` and flagged rank-one branches `r`. -/
def lvl (K₀ : Matrix D₀ A ℂ) (r : D₁ → A → ℂ)
    (h : K₀ᴴ * K₀ + ∑ μ, Matrix.vecMulVec (star (r μ)) (r μ) = 1) : Chan A (D₀ ⊕ D₁) where
  κ := Option D₁
  K := lvlK K₀ r
  tp := lvlK_complete h

theorem lvl_top {K₀ : Matrix D₀ A ℂ} {r : D₁ → A → ℂ}
    (h : K₀ᴴ * K₀ + ∑ μ, Matrix.vecMulVec (star (r μ)) (r μ) = 1) :
    ∃ c : Option D₁ → ℂ, (∀ j, ((lvl K₀ r h).K j).submatrix Sum.inl id = c j • K₀) ∧
      ∑ j, ‖c j‖ ^ 2 = 1 := by
  refine ⟨fun j => if j = none then 1 else 0, fun j => ?_, by simp [Fintype.sum_option]⟩
  cases j with
  | none => ext d a; simp [lvl, lvlK]
  | some μ => ext d a; simp [lvl, lvlK]

/-- Rigidity: if the effects determine the weight of the coherent block, then every channel in a
convex decomposition has coherent block exactly `K₀`. -/
theorem rigid {K₀ : Matrix D₀ (Fin 2) ℂ} {r : D₁ → Fin 2 → ℂ}
    (h : K₀ᴴ * K₀ + ∑ μ, Matrix.vecMulVec (star (r μ)) (r μ) = 1)
    (hind : ∀ (c₀ : ℝ) (c : D₁ → ℝ), (c₀ : ℂ) • (K₀ᴴ * K₀) +
      ∑ μ, (c μ : ℂ) • Matrix.vecMulVec (star (r μ)) (r μ) = 1 → c₀ = 1)
    {m : ℕ} {p : Fin m → ℝ} {C : Fin m → Chan (Fin 2) (D₀ ⊕ D₁)}
    (hmix : IsMix (lvl K₀ r h) p C) (k : Fin m) (hk : 0 < p k) :
    ∃ c : (C k).κ → ℂ, (∀ j, ((C k).K j).submatrix Sum.inl id = c j • K₀) ∧
      ∑ j, ‖c j‖ ^ 2 = 1 := by
  let s : ℂ := ((Real.sqrt (p k) : ℝ) : ℂ)
  have hs0 : s ≠ 0 := by
    simp only [s]; exact_mod_cast (Real.sqrt_pos.2 hk).ne'
  let F : (Σ k, (C k).κ) → Matrix (D₀ ⊕ D₁) (Fin 2) ℂ := fun x =>
    ((Real.sqrt (p x.1) : ℝ) : ℂ) • (C x.1).K x.2
  have hF : ∑ x, proj (F x)ᵀ = ∑ i, proj (lvlK K₀ r i)ᵀ := by
    have h1 := hmix.eq
    rw [Chan.choi_eq] at h1
    change ∑ i, proj (lvlK K₀ r i)ᵀ = _ at h1
    rw [h1, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Chan.choi_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F]
    rw [Matrix.transpose_smul, proj_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hmix.nonneg k)]
  -- the coherent block
  have hT : ∑ x, proj ((F x).submatrix Sum.inl id)ᵀ = proj K₀ᵀ := by
    ext u v
    have := congrFun (congrFun hF (u.1, Sum.inl u.2)) (v.1, Sum.inl v.2)
    rw [Matrix.sum_apply, Matrix.sum_apply, Fintype.sum_option] at this
    rw [Matrix.sum_apply]
    simpa [proj, lvlK] using this
  obtain ⟨c, hc, -⟩ := extremal hT
  -- the flagged levels
  have hL : ∀ μ, ∑ x, proj (Matrix.of fun (a : Fin 2) (_ : Unit) => F x (Sum.inr μ) a) =
      proj (Matrix.of fun (a : Fin 2) (_ : Unit) => r μ a) := fun μ => by
    ext u v
    have := congrFun (congrFun hF (u.1, Sum.inr μ)) (v.1, Sum.inr μ)
    rw [Matrix.sum_apply, Matrix.sum_apply, Fintype.sum_option] at this
    rw [Matrix.sum_apply]
    simp only [proj, lvlK, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr, star_zero,
      mul_zero, zero_add] at this ⊢
    rw [this, Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [Ne.symm hν]
    · simp
  choose e he _ using fun μ => extremal (hL μ)
  have hc' : ∀ j, ((C k).K j).submatrix Sum.inl id = (c ⟨k, j⟩ / s) • K₀ := fun j => by
    have h1 := congrArg Matrix.transpose (hc ⟨k, j⟩)
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_transpose] at h1
    have h2 : (F ⟨k, j⟩).submatrix Sum.inl id = s • ((C k).K j).submatrix Sum.inl id := rfl
    rw [h2] at h1
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have he' : ∀ j μ a, (C k).K j (Sum.inr μ) a = (e μ ⟨k, j⟩ / s) * r μ a := fun j μ a => by
    have h1 := congrFun (congrFun (he μ ⟨k, j⟩) a) ()
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, F] at h1
    change s * _ = _ at h1
    rw [div_mul_eq_mul_div, ← h1, mul_div_cancel_left₀ _ hs0]
  refine ⟨fun j => c ⟨k, j⟩ / s, hc', ?_⟩
  refine hind _ (fun μ => ∑ j, ‖e μ ⟨k, j⟩ / s‖ ^ 2) ?_
  rw [← (C k).tp]
  ext a a'
  have hstar : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [RCLike.star_def, Complex.conj_mul']; push_cast; rfl
  have hj : ∀ j, (((C k).K j)ᴴ * (C k).K j) a a' =
      ((‖c ⟨k, j⟩ / s‖ ^ 2 : ℝ) : ℂ) * (K₀ᴴ * K₀) a a' +
        ∑ μ, ((‖e μ ⟨k, j⟩ / s‖ ^ 2 : ℝ) : ℂ) * (star (r μ a) * r μ a') := fun j => by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    congr 1
    · have h1 : ∀ d a, (C k).K j (Sum.inl d) a = (c ⟨k, j⟩ / s) * K₀ d a := fun d a =>
        congrFun (congrFun (hc' j) d) a
      simp only [Matrix.conjTranspose_apply, h1, Matrix.mul_apply, Finset.mul_sum, ← hstar,
        star_mul']
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [Matrix.conjTranspose_apply, he', ← hstar, star_mul']
      exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Matrix.sum_apply, hj, Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
  push_cast
  rw [Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => by rw [Finset.sum_mul]

/-! ### Diagonal coherent block -/

/-- `diag(√a, √b)`. -/
noncomputable def dg (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((Real.sqrt a : ℝ) : ℂ), ((Real.sqrt b : ℝ) : ℂ)]

theorem card_block (n : ℕ) : 2 ≤ Fintype.card (Fin 2 ⊕ Fin n) := by simp

theorem dg_gram {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (dg a b)ᴴ * dg a b = Matrix.diagonal ![(a : ℂ), (b : ℂ)] := by
  rw [dg, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  fin_cases i
  · simp [← Complex.ofReal_mul, Real.mul_self_sqrt ha]
  · simp [← Complex.ofReal_mul, Real.mul_self_sqrt hb]

/-- The tail is at most the weight of either column. -/
theorem tail_le_col (T : Matrix R (Fin 2) ℂ) :
    tail T ≤ hv (fun r => T r 0) ∧ tail T ≤ hv (fun r => T r 1) := by
  have h1 : hs T = hv (fun r => T r 0) + hv (fun r => T r 1) := by
    rw [hs_eq_sum_col, Fin.sum_univ_two]
  have h2 : ∀ j : Fin 2, hv (fun r => T r j) ≤ lamMax T := fun j => by
    have := hv_mulVec_le T (Pi.single j 1)
    have e1 : T *ᵥ Pi.single j 1 = fun r => T r j := by
      funext r; simp
    have e2 : hv (Pi.single j (1 : ℂ)) = 1 := by
      simp [hv, Pi.single_apply, apply_ite]
    rwa [e1, e2, mul_one] at this
  rw [tail, h1]
  exact ⟨by linarith [h2 1], by linarith [h2 0]⟩

theorem tail_dg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {X : Matrix R (Fin 2) ℂ} (hX : hs X = 1) :
    tail (X * (dg a b)ᵀ) ≤ a * b / (a + b) := by
  obtain ⟨h1, h2⟩ := tail_le_col (X * (dg a b)ᵀ)
  have hc : ∀ j, hv (fun r => (X * (dg a b)ᵀ) r j) = ![a, b] j * hv (fun r => X r j) := by
    intro j
    simp only [dg, Matrix.diagonal_transpose, Matrix.mul_diagonal, hv, norm_mul, mul_pow,
      ← Finset.sum_mul]
    rw [mul_comm]; congr 1
    fin_cases j
    · simp [Real.sq_sqrt ha]
    · simp [Real.sq_sqrt hb]
  rw [hc] at h1 h2
  have h3 : hv (fun r => X r 0) + hv (fun r => X r 1) = 1 := by
    rw [← hX, hs_eq_sum_col, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0; simpa using h1
  · rw [le_div_iff₀ h0]
    have h4 : a * b * (hv (fun r => X r 0) + hv (fun r => X r 1)) = a * b := by rw [h3, mul_one]
    have h5 := mul_le_mul_of_nonneg_left h1 hb
    have h6 := mul_le_mul_of_nonneg_left h2 ha
    linarith

/-- The input balancing the two coherent amplitudes. -/
theorem exists_balanced {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ, hs X = 1 ∧ a * b / (a + b) ≤ tail (X * (dg a b)ᵀ) := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · refine ⟨stdRes 0, hs_stdRes le_rfl zero_le_one, ?_⟩
    rw [← h0, div_zero]; exact tail_nonneg _
  let p := b / (a + b)
  have hp0 : 0 ≤ p := div_nonneg hb h0.le
  have hp1 : 1 - p = a / (a + b) := by simp only [p]; field_simp; ring
  have hp1' : 0 ≤ 1 - p := by rw [hp1]; exact div_nonneg ha h0.le
  refine ⟨dg p (1 - p), ?_, ?_⟩
  · have : (hs (dg p (1 - p)) : ℂ) = 1 := by
      rw [← trace_conjTranspose_mul, dg_gram hp0 hp1', Matrix.trace_diagonal, Fin.sum_univ_two]
      simp
    exact_mod_cast this
  · let τ := a * b / (a + b)
    have hτ : 0 ≤ τ := div_nonneg (mul_nonneg ha hb) h0.le
    have e1 : p * a = τ := by simp only [p, τ]; ring
    have e2 : (1 - p) * b = τ := by rw [hp1]; simp only [τ]; ring
    have e : dg p (1 - p) * (dg a b)ᵀ = ((Real.sqrt τ : ℝ) : ℂ) • 1 := by
      rw [dg, dg, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [← Complex.ofReal_mul, ← Real.sqrt_mul hp0, e1]
      · simp
      · simp
      · simp [← Complex.ofReal_mul, ← Real.sqrt_mul hp1', e2]
    have h1 : hs (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
      simp [hs, Fin.sum_univ_two, Matrix.one_apply]; norm_num
    have h2 : lamMax (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ 1 := lamMax_le zero_le_one fun x => by simp
    rw [e, tail_homog.smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hτ, tail, h1]
    change τ ≤ _
    nlinarith

section diag
variable {n : ℕ} {a b : ℝ} {r : Fin n → Fin 2 → ℂ}

theorem lvl_tail (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (dg a b)ᴴ * dg a b + ∑ μ, Matrix.vecMulVec (star (r μ)) (r μ) = 1) :
    chanTail (lvl (dg a b) r h) = a * b / (a + b) := by
  have hD := card_block n
  have hab : (dg a b)ᴴ * dg a b = Matrix.diagonal ![(a : ℂ), (b : ℂ)] := dg_gram ha hb
  have hle : a ≤ 1 ∧ b ≤ 1 := by
    have hd : ∀ i, ((![a, b] i : ℝ) : ℂ) + ∑ μ, ((‖r μ i‖ ^ 2 : ℝ) : ℂ) = 1 := fun i => by
      have h1 := congrFun (congrFun h i) i
      rw [hab, Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq] at h1
      rw [← h1]; congr 1
      · fin_cases i <;> rfl
      · exact Finset.sum_congr rfl fun μ _ => by
          rw [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
          push_cast; rfl
    have hd' : ∀ i, ![a, b] i ≤ 1 := fun i => by
      have h2 : ![a, b] i + ∑ μ, ‖r μ i‖ ^ 2 = 1 := by exact_mod_cast hd i
      have h3 : 0 ≤ ∑ μ, ‖r μ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    exact ⟨hd' 0, hd' 1⟩
  refine le_antisymm ?_ ?_
  · refine chanTail_le (mem_effSet_of_forall_le hD _
      (div_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)) ?_ fun X hX => ?_)
    · rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
      · rw [← h0, div_zero]; norm_num
      · rw [div_le_div_iff₀ h0 two_pos]; nlinarith [hle.1, hle.2, mul_nonneg ha hb]
    · rw [ext_proj]
      refine (roof_le tail_homog _ (by rw [sum_hs_kraus (lvl (dg a b) r h).tp, hX])).trans ?_
      change ∑ i : Option (Fin n), tail (X * (lvlK (dg a b) r i)ᵀ) ≤ _
      rw [Fintype.sum_option]
      have h0 : ∀ μ, tail (X * (lvlK (dg a b) r (some μ))ᵀ) = 0 := fun μ => by
        have : X * (lvlK (dg a b) r (some μ))ᵀ =
            Matrix.vecMulVec (X *ᵥ r μ) (Pi.single (Sum.inr μ) 1) := by
          ext x d
          rcases d with d | ν
          · simp [lvlK, Function.swap, Matrix.mul_apply, Matrix.vecMulVec_apply]
          · by_cases hν : ν = μ
            · subst hν
              simp [lvlK, Function.swap, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
            · simp [lvlK, Function.swap, Matrix.mul_apply, Matrix.vecMulVec_apply, hν, Pi.single_apply]
        rw [this, tail_vecMulVec]
      simp only [h0, Finset.sum_const_zero, add_zero]
      have h1 : bot (X * (lvlK (dg a b) r none)ᵀ) = 0 := by
        ext x d; simp [bot, lvlK, Function.swap, Matrix.mul_apply]
      have h2 : top (X * (lvlK (dg a b) r none)ᵀ) = X * (dg a b)ᵀ := by
        ext x d; simp [top, lvlK, Function.swap, Matrix.mul_apply]
      have h3 : tail (X * (lvlK (dg a b) r none)ᵀ) = tail (X * (dg a b)ᵀ) := by
        refine le_antisymm ?_ (h2 ▸ tail_top_le _)
        rw [tail, tail, hs_top_bot, h1, h2]
        have h4 : lamMax (X * (dg a b)ᵀ) ≤ lamMax (X * (lvlK (dg a b) r none)ᵀ) := by
          rw [← h2]
          refine lamMax_le (lamMax_nonneg _) fun x => ?_
          have h5 := hv_mulVec_le (X * (lvlK (dg a b) r none)ᵀ) (Sum.elim x 0)
          have h6 : (X * (lvlK (dg a b) r none)ᵀ) *ᵥ (Sum.elim x 0) =
              top (X * (lvlK (dg a b) r none)ᵀ) *ᵥ x := by
            funext y; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, top]
          have h7 : hv (Sum.elim x (0 : Fin n → ℂ)) = hv x := by
            simp [hv, Fintype.sum_sum_type]
          rwa [h6, h7] at h5
        have h8 : hs (0 : Matrix (Fin 2) (Fin n) ℂ) = 0 := by simp [hs]
        rw [h8]; linarith
      rw [h3]; exact tail_dg_le ha hb hX
  · obtain ⟨X, hX, hle'⟩ := exists_balanced ha hb
    obtain ⟨c, hc, hc1⟩ := lvl_top h
    exact (hle'.trans (le_tailRoof_of_top hc hc1 hX)).trans
      (tailRoof_le_chanTail hD _ (isState_proj hX))

/-- When the coherent weight is determined by the effects, mixed resources do not help. -/
theorem lvl_mixed (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (dg a b)ᴴ * dg a b + ∑ μ, Matrix.vecMulVec (star (r μ)) (r μ) = 1)
    (hind : ∀ (c₀ : ℝ) (c : Fin n → ℝ), (c₀ : ℂ) • ((dg a b)ᴴ * dg a b) +
      ∑ μ, (c μ : ℂ) • Matrix.vecMulVec (star (r μ)) (r μ) = 1 → c₀ = 1) :
    mixedCost (lvl (dg a b) r h) = binaryEntropy (a * b / (a + b)) := by
  have hD := card_block n
  have ht := lvl_tail ha hb h
  refine le_antisymm ?_ ?_
  · rw [← ht, ← pureCost_eq hD]; exact mixedCost_le_pureCost hD _
  · rw [mixedCost_eq hD]
    refine le_csInf ⟨_, 1, _, _, trivial_mix _, rfl⟩ ?_
    rintro v ⟨m, p, C, hmix, rfl⟩
    obtain ⟨X, hX, hle⟩ := exists_balanced ha hb
    have hk : ∀ k, p k * binaryEntropy (a * b / (a + b)) ≤
        p k * binaryEntropy (chanTail (C k)) := fun k => by
      rcases (hmix.nonneg k).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ h0.le
      obtain ⟨c, hc, hc1⟩ := rigid h hind hmix k h0
      have h1 : a * b / (a + b) ≤ chanTail (C k) :=
        (hle.trans (le_tailRoof_of_top hc hc1 hX)).trans
          (tailRoof_le_chanTail hD _ (isState_proj hX))
      have h2 := chanTail_le_half hD (C k)
      exact h2_strictMono.monotoneOn
        ⟨div_nonneg (mul_nonneg ha hb) (add_nonneg ha hb), h1.trans h2⟩
        ⟨chanTail_nonneg _, h2⟩ h1
    calc binaryEntropy (a * b / (a + b)) = ∑ k, p k * binaryEntropy (a * b / (a + b)) := by
          rw [← Finset.sum_mul, hmix.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => hk k

end diag

end InfoTheory.PaperProofs.QubitLocc
