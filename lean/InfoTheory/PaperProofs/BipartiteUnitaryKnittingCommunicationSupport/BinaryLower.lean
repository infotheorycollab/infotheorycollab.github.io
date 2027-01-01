import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.FactorizationSDP

/-! Weighted operator Schmidt tests for the binary controlled-unitary bound. -/

open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private def cols (A : Fin 2 → Matrix α α ℂ) : Matrix (α × α) (Fin 2) ℂ :=
  Matrix.of fun i j => krausVec (A j) i

private lemma weighted_gram (A : Fin 2 → Matrix α α ℂ) (ρ : Matrix α α ℂ) (i j : Fin 2) :
    ((cols A)ᴴ * kron ρᵀ (1 : Matrix α α ℂ) * cols A) i j =
      (ρ * ((A i)ᴴ * A j)).trace := by
  simp only [Matrix.mul_apply, Matrix.trace, Matrix.diag, cols,krausVec,Matrix.of_apply,
    Matrix.conjTranspose_apply,kron,Matrix.transpose_apply,Fintype.sum_prod_type,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

private lemma weighted_gram_right (B : Fin 2 → Matrix β β ℂ) (ρ : Matrix β β ℂ) (i j : Fin 2) :
    ((cols B)ᵀ * kron ρ (1 : Matrix β β ℂ) * (cols B)ᵀᴴ) i j =
      (ρ * ((B j)ᴴ * B i)).trace := by
  rw [← weighted_gram]
  have ht : (kron ρᵀ (1 : Matrix β β ℂ))ᵀ = kron ρ (1 : Matrix β β ℂ) := by
    ext a b; simp [kron,Matrix.one_apply,eq_comm]
  change _ = ((cols B)ᴴ * kron ρᵀ (1 : Matrix β β ℂ) * cols B)ᵀ i j
  rw [Matrix.transpose_mul, Matrix.transpose_mul,ht,← Matrix.mul_assoc]
  rfl

private lemma partial_isometry_lower {L : Matrix α (Fin 2) ℂ} {R : Matrix (Fin 2) β ℂ}
    (hl : Lᴴ * L = 1) (hr : R * Rᴴ = 1) (a : Fin 2 → ℝ) :
    a 0 + a 1 ≤ traceNorm (L * Matrix.diagonal (fun i => (a i : ℂ)) * R) := by
  have hW : (1 - (L*R)ᴴ * (L*R)).PosSemidef := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, hl, Matrix.one_mul]
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - Rᴴ*R)
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
        Matrix.mul_one, ← Matrix.mul_assoc (Rᴴ * R) Rᴴ R, Matrix.mul_assoc Rᴴ R Rᴴ,hr,
        Matrix.mul_one,sub_self,sub_zero] at h
    exact h
  apply le_trans _ (trace_mul_le_traceNorm_of_contraction hW)
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, ← Matrix.mul_assoc Lᴴ,
      hl,Matrix.one_mul,Matrix.trace_mul_comm, Matrix.mul_assoc, hr, Matrix.mul_one,
      Matrix.trace_diagonal,Fin.sum_univ_two,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re]

theorem weighted_schmidt_lower (U : Matrix (α × β) (α × β) ℂ)
    (A : Fin 2 → Matrix α α ℂ) (B : Fin 2 → Matrix β β ℂ)
    (a : Fin 2 → ℝ)
    (h : U = ∑ i, (a i : ℂ) • kron (A i) (B i))
    {σ : Matrix α α ℂ} {ρ : Matrix β β ℂ} (hσ : IsDensityMatrix σ) (hρ : IsDensityMatrix ρ)
    (ha : ∀ i j, (σ * ((A i)ᴴ * A j)).trace = if i = j then 1 else 0)
    (hb : ∀ i j, (ρ * ((B i)ᴴ * B j)).trace = if i = j then 1 else 0) :
    a 0 + a 1 ≤ S_param U := by
  have hs : IsDensityMatrix σᵀ := ⟨hσ.1.transpose, by rw [Matrix.trace_transpose,hσ.2]⟩
  let X := kron (posSemidefSqrt hs.1) (1 : Matrix α α ℂ)
  let Y := kron (posSemidefSqrt hρ.1) (1 : Matrix β β ℂ)
  have hle : traceNorm (X * realign U * Y) ≤ S_param U :=
    le_csSup (S_param_bddAbove U) ⟨_,_,hs,hρ,rfl⟩
  apply le_trans _ hle
  have hM : realign U = cols A * Matrix.diagonal (fun i => (a i : ℂ)) * (cols B)ᵀ := by
    rw [h]
    ext i j
    simp only [Matrix.mul_apply, cols, Matrix.transpose_apply, krausVec,
      Matrix.of_apply, realign, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,kron]
    simp [Matrix.diagonal_apply]
    ring
  have hl : (X * cols A)ᴴ * (X * cols A) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ]
    unfold X
    rw [kron_conjTranspose,kron_mul,(posSemidefSqrt_isHermitian hs.1).eq,
      posSemidefSqrt_mul_self,Matrix.conjTranspose_one,Matrix.one_mul,← Matrix.mul_assoc]
    ext i j; rw [weighted_gram,ha,Matrix.one_apply]
  have hr : ((cols B)ᵀ * Y) * ((cols B)ᵀ * Y)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Y]
    unfold Y
    rw [kron_conjTranspose,kron_mul,(posSemidefSqrt_isHermitian hρ.1).eq,
      posSemidefSqrt_mul_self,Matrix.conjTranspose_one,Matrix.one_mul]
    ext i j; rw [weighted_gram_right,hb,Matrix.one_apply]; simp [eq_comm]
  rw [hM]
  simpa only [Matrix.mul_assoc] using partial_isometry_lower hl hr a

lemma control_density {P : Fin 2 → Matrix α α ℂ} (hp : IsOrthogonalProjectors P)
    (hn : ∀ i, P i ≠ 0) :
    ∃ σ, IsDensityMatrix σ ∧ ∀ i, (σ * P i).trace = 1/2 := by
  have hps : ∀ i, (P i).PosSemidef := by
    intro i
    have h := Matrix.posSemidef_conjTranspose_mul_self (P i)
    simpa only [(hp.1 i).eq,hp.2.1,↓reduceIte] using h
  have htr : ∀ i, 0 < (P i).trace.re := by
    intro i
    by_contra! h
    apply hn i
    ext a b
    exact norm_le_zero_iff.mp ((posSemidef_entry_norm_le_trace (hps i) a b).trans h)
  let s := fun i => ((2*(P i).trace.re)⁻¹ : ℝ)
  let σ := ∑ i, (s i : ℂ) • P i
  have hσ : σ.PosSemidef := posSemidef_sum _ _ fun i _ =>
    (hps i).smul (Complex.zero_le_real.mpr (by unfold s; have := htr i; positivity))
  have hhalf : ∀ i, (σ * P i).trace = 1/2 := by
    intro i
    unfold σ
    rw [Matrix.sum_mul,Finset.sum_eq_single i]
    · rw [Matrix.smul_mul,hp.2.1,ite_eq_left rfl,Matrix.trace_smul,smul_eq_mul]
      have hr : ((P i).trace.re : ℂ) = (P i).trace := by
        apply Complex.ext
        · simp
        · have h := congrArg Matrix.trace (hp.1 i).eq
          rw [Matrix.trace_conjTranspose] at h
          exact (Complex.conj_eq_iff_im.mp h).symm
      have hnz : ((P i).trace.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (htr i).ne'
      dsimp [s]
      push_cast
      rw [← hr,Complex.ofReal_re]
      field_simp
    · intro j _ hj; rw [Matrix.smul_mul,hp.2.1,ite_eq_right hj,smul_zero]
    · simp
  refine ⟨σ,⟨hσ,?_⟩,hhalf⟩
  have h := congrArg (fun M => (σ * M).trace) hp.2.2
  simp only [Matrix.mul_sum, Matrix.trace_sum, hhalf, Matrix.mul_one] at h
  rw [Fin.sum_univ_two] at h
  rw [← h]; norm_num

def binSign (i : Fin 2) : ℂ := if i = 0 then 1 else -1

noncomputable def controlW (P : Fin 2 → Matrix α α ℂ) (w : ℂ) (i : Fin 2) :=
  P 0 + (binSign i * star w) • P 1

noncomputable def targetE (V : Fin 2 → Matrix β β ℂ) (w : ℂ) (i : Fin 2) :=
  (2 : ℂ)⁻¹ • (V 0 + (binSign i * w) • V 1)

lemma controlW_product {P : Fin 2 → Matrix α α ℂ} (hp : IsOrthogonalProjectors P)
    {w : ℂ} (hw : w * star w = 1) (i j : Fin 2) :
    (controlW P w i)ᴴ * controlW P w j = P 0 + (binSign i * binSign j) • P 1 := by
  unfold controlW
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,(hp.1 0).eq,(hp.1 1).eq,
      Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs : star (binSign i) = binSign i := by unfold binSign; split <;> simp
  have hc : star (binSign i * star w) * (binSign j * star w) = binSign i * binSign j := by
    rw [star_mul, star_star,hs]
    linear_combination binSign i * binSign j * hw
  rw [hc]; simp [hp.2.1]

lemma controlW_unitary {P : Fin 2 → Matrix α α ℂ} (hp : IsOrthogonalProjectors P)
    {w : ℂ} (hw : w * star w = 1) (i : Fin 2) : IsUnitary (controlW P w i) := by
  unfold IsUnitary
  rw [controlW_product hp hw]
  have h := hp.2.2
  rw [Fin.sum_univ_two] at h
  fin_cases i <;> simp [binSign,h]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
lemma binary_expansion (P : Fin 2 → Matrix α α ℂ) (V : Fin 2 → Matrix β β ℂ)
    {w : ℂ} (hw : w * star w = 1) :
    controlledUnitary P V = controlledUnitary (controlW P w) (targetE V w) := by
  ext i j
  simp only [controlledUnitary, Fin.sum_univ_two, controlW,targetE,binSign, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Matrix.add_apply,kron,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination -(P 1 i.1 j.1 * V 1 i.2 j.2) * hw

lemma target_gram {V : Fin 2 → Matrix β β ℂ} (hv : ∀ i, IsUnitary (V i))
    {w : ℂ} (hw : w * star w = 1) {c : ℝ}
    {ρ : Matrix β β ℂ} (hρ : IsDensityMatrix ρ)
    (ho : w * (ρ * ((V 0)ᴴ * V 1)).trace = (c : ℂ))
    (i j : Fin 2) :
    (ρ * ((targetE V w i)ᴴ * targetE V w j)).trace =
      if i = j then (1 + binSign i * (c : ℂ)) / 2 else 0 := by
  have ho' : star w * (ρ * ((V 1)ᴴ * V 0)).trace = (c : ℂ) := by
    have h := congrArg star ho
    rw [star_mul, ← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hρ.1.isHermitian.eq,
        Matrix.trace_mul_comm,mul_comm,show star (c : ℂ) = c by simp] at h
    exact h
  have h0 : star w * w = 1 := (mul_comm _ _).trans hw
  unfold IsUnitary at hv
  have hs : star (binSign i) = binSign i := by unfold binSign; split <;> simp
  simp only [targetE,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,hv 0,hv 1,Matrix.mul_one,
      Matrix.trace_smul,Matrix.trace_add,hρ.2,smul_eq_mul,star_mul,hs,star_inv₀,star_ofNat]
  have he : binSign i * binSign j = if i=j then 1 else -1 := by
    fin_cases i <;> fin_cases j <;> norm_num [binSign]
  have hf : binSign i + binSign j = if i=j then 2 * binSign i else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [binSign]
  have ht : (1 + binSign i * binSign j + (binSign i + binSign j) * (c : ℂ)) / 4 =
      if i = j then (1 + binSign i * (c : ℂ)) / 2 else 0 := by
    rw [he,hf]; split <;> ring
  rw [← ht]
  linear_combination binSign j / 4 * ho + binSign i / 4 * ho' +
    (binSign i * binSign j / 4) * h0

theorem binary_lower {P : Fin 2 → Matrix α α ℂ} (hp : IsOrthogonalProjectors P)
    (hn : ∀ i, P i ≠ 0) {V : Fin 2 → Matrix β β ℂ} (hv : ∀ i, IsUnitary (V i))
    {w : ℂ} (hw : w * star w = 1) {c a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha2 : a ^ 2 = (1 + c)/2) (hb2 : b ^ 2 = (1 - c)/2)
    {ρ : Matrix β β ℂ} (hρ : IsDensityMatrix ρ)
    (ho : w * (ρ * ((V 0)ᴴ * V 1)).trace = (c : ℂ)) :
    1 + 2 * (2 * a * b) ≤ L_e (controlledUnitary P V) := by
  obtain ⟨σ,hσ,hhalf⟩ := control_density hp hn
  let s := ![a,b]
  have hs : ∀ i, (s i : ℂ) ≠ 0 := by
    intro i
    apply Complex.ofReal_ne_zero.mpr
    fin_cases i
    · exact ha.ne'
    · exact hb.ne'
  let B := fun i => (s i : ℂ)⁻¹ • targetE V w i
  have hh : a + b ≤ S_param (controlledUnitary P V) := by
    refine weighted_schmidt_lower _ (controlW P w) B s ?_ hσ hρ ?_ ?_
    · rw [binary_expansion P V hw]
      unfold controlledUnitary
      refine Finset.sum_congr rfl fun i _ => ?_
      ext x y
      simp only [B,kron,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
      field_simp [hs]
    · intro i j
      rw [controlW_product hp hw, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul,smul_eq_mul,hhalf,hhalf]
      fin_cases i <;> fin_cases j <;> norm_num [binSign]
    · intro i j
      unfold B
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_smul,Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,smul_eq_mul,
        target_gram hv hw hρ ho,star_inv₀,Complex.star_def,Complex.conj_ofReal]
      by_cases h : i = j
      · subst j
        have hsq : (s i : ℂ)^2 = (1 + binSign i * (c : ℂ))/2 := by
          fin_cases i
          · simpa [s,binSign] using congrArg Complex.ofReal ha2
          · simpa [s,binSign,sub_eq_add_neg] using congrArg Complex.ofReal hb2
        rw [ite_eq_left rfl, ite_eq_left rfl, ← hsq]
        field_simp [hs]
      · simp [h]
  unfold L_e
  nlinarith [sq_le_sq₀ (show 0 ≤ a + b by positivity)
    (show 0 ≤ S_param (controlledUnitary P V) by linarith) |>.mpr hh]

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
