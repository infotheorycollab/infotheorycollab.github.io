import InfoTheory.PaperProofs.StabilizerRoofSupport.FiniteCopies

/-!
# Deterministic Stabilizer Maps and Full Theorem 3

Constructs explicit deterministic stabilizer operations (`StabilizerInstrument` +
`detStabilizerApply`) for:
- single-qubit and local Clifford unitaries (`hadamard1Mat`, `pauliX1Mat`, `id1Mat`,
  `localUnitaryMat`),
- qubit-permutation Clifford unitaries (`permCliffordMat`),
- partial trace / qubit discarding (`discardFirstInstrument`, `discardLeftInstrument`,
  `discardRightInstrument`),
- interconversion `ρ_r ↔ ρ_0` (`discardTagInstrument`, `prepareTagInstrument`),
and assembles the complete **Theorem 3** (`thm:two`).
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.StabilizerRoof

/-! ### Index-splitting helpers for `joinIdx` / `splitIdx` -/

lemma joinIdx_apply_lt {n₁ n₂ : ℕ} {β : Type*} (a : Fin n₁ → β) (b : Fin n₂ → β)
    (i : Fin (n₁ + n₂)) (hi : i.1 < n₁) :
    joinIdx a b i = a ⟨i.1, hi⟩ := by
  have heq : i = Fin.castAdd n₂ ⟨i.1, hi⟩ := Fin.ext rfl
  rw [joinIdx]; conv_lhs => rw [heq]
  exact Fin.addCases_left ⟨i.1, hi⟩

lemma joinIdx_apply_ge {n₁ n₂ : ℕ} {β : Type*} (a : Fin n₁ → β) (b : Fin n₂ → β)
    (i : Fin (n₁ + n₂)) (hi : n₁ ≤ i.1) :
    joinIdx a b i = b ⟨i.1 - n₁, by omega⟩ := by
  have heq : i = Fin.natAdd n₁ ⟨i.1 - n₁, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [joinIdx]; conv_lhs => rw [heq]
  exact Fin.addCases_right ⟨i.1 - n₁, by omega⟩

lemma splitIdx_joinIdx {n₁ n₂ : ℕ} {β : Type*} (a : Fin n₁ → β) (b : Fin n₂ → β) :
    splitIdx (joinIdx a b) = (a, b) :=
  (splitEquiv n₁ n₂ β).apply_symm_apply (a, b)

/-! ### Helper lemmas for `StabilizerInstrument` composition and casting -/

/-- Dimension-casting stabilizer instrument (definitional identity when `n₁ = n₂`). -/
def castInstrument {n₁ n₂ : ℕ} (h : n₁ = n₂) : StabilizerInstrument n₁ n₂ :=
  h ▸ StabilizerInstrument.id n₁

lemma castInstrument_apply_card {n₁ n₂ : ℕ} (h : n₁ = n₂) (ρ : DensityMatrix n₁) :
    ((castInstrument h).apply ρ).card = 1 := by
  subst h; rfl

lemma detStabilizerApply_id {n : ℕ} (ρ : DensityMatrix n) :
    detStabilizerApply (.id n) ρ = ρ := by
  apply DensityMatrix.ext
  change ∑ _ : Fin 1, ((1 : ℝ) : ℂ) • ρ.mat = ρ.mat
  rw [Fin.sum_univ_one, Complex.ofReal_one, one_smul]

lemma detStabilizerApply_clifford {n : ℕ} (U : QubitMat n) (hU : IsClifford U)
    (ρ : DensityMatrix n) :
    detStabilizerApply (.clifford U hU) ρ = cliffordDM U hU ρ := by
  apply DensityMatrix.ext
  change ∑ _ : Fin 1, ((1 : ℝ) : ℂ) • (cliffordDM U hU ρ).mat = (cliffordDM U hU ρ).mat
  rw [Fin.sum_univ_one, Complex.ofReal_one, one_smul]

lemma detStabilizerApply_ancilla {n k : ℕ} (ρ : DensityMatrix n) :
    detStabilizerApply (.ancilla n k) ρ = dmTensor ρ (pureZero k).toDensityMatrix := by
  apply DensityMatrix.ext
  change ∑ _ : Fin 1, ((1 : ℝ) : ℂ) • (dmTensor ρ (pureZero k).toDensityMatrix).mat =
    (dmTensor ρ (pureZero k).toDensityMatrix).mat
  rw [Fin.sum_univ_one, Complex.ofReal_one, one_smul]

lemma detStabilizerApply_coarseGrain {n₁ n₂ : ℕ} (I : StabilizerInstrument n₁ n₂)
    (ρ : DensityMatrix n₁) :
    detStabilizerApply (.coarseGrain I) ρ = detStabilizerApply I ρ := by
  apply DensityMatrix.ext
  change ∑ _ : Fin 1, ((1 : ℝ) : ℂ) • (detStabilizerApply I ρ).mat =
    (detStabilizerApply I ρ).mat
  rw [Fin.sum_univ_one, Complex.ofReal_one, one_smul]

lemma comp_apply_card_eq_one {n₁ n₂ n₃ : ℕ} (I₁ : StabilizerInstrument n₁ n₂)
    (I₂ : ℕ → StabilizerInstrument n₂ n₃) (ρ : DensityMatrix n₁)
    (h1 : (I₁.apply ρ).card = 1)
    (h2 : ∀ i : Fin (I₁.apply ρ).card, ((I₂ i.1).apply ((I₁.apply ρ).state i)).card = 1) :
    ((StabilizerInstrument.comp I₁ I₂).apply ρ).card = 1 := by
  change Fintype.card (Σ i : Fin (I₁.apply ρ).card, Fin ((I₂ i.1).apply ((I₁.apply ρ).state i)).card) = 1
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h1, smul_eq_mul]

lemma detStabilizerApply_comp_mat {n₁ n₂ n₃ : ℕ} (I₁ : StabilizerInstrument n₁ n₂)
    (I₂ : ℕ → StabilizerInstrument n₂ n₃) (ρ : DensityMatrix n₁) :
    (detStabilizerApply (.comp I₁ I₂) ρ).mat =
      ∑ i : Fin (I₁.apply ρ).card,
        ((I₁.apply ρ).prob i : ℂ) • (detStabilizerApply (I₂ i.1) ((I₁.apply ρ).state i)).mat := by
  unfold detStabilizerApply coarseGrainDM
  dsimp only [StabilizerInstrument.apply]
  let O₁ := I₁.apply ρ
  let O₂ : Fin O₁.card → InstrumentOutput n₃ := fun i => (I₂ i.1).apply (O₁.state i)
  let ι := Σ i : Fin O₁.card, Fin (O₂ i).card
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  change ∑ k : Fin (Fintype.card ι),
      ((O₁.prob (e.symm k).1 * (O₂ (e.symm k).1).prob (e.symm k).2 : ℝ) : ℂ) •
        ((O₂ (e.symm k).1).state (e.symm k).2).mat = _
  rw [Fintype.sum_equiv e.symm _
    (fun p : ι => ((O₁.prob p.1 * (O₂ p.1).prob p.2 : ℝ) : ℂ) • ((O₂ p.1).state p.2).mat)
    (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, mul_smul]

lemma detStabilizerApply_comp_det {n₁ n₂ n₃ : ℕ} (I₁ : StabilizerInstrument n₁ n₂)
    (I₂ : StabilizerInstrument n₂ n₃) (ρ : DensityMatrix n₁)
    (hcard : (I₁.apply ρ).card = 1) :
    detStabilizerApply (.comp I₁ (fun _ => I₂)) ρ =
      detStabilizerApply I₂ (detStabilizerApply I₁ ρ) := by
  apply DensityMatrix.ext
  rw [detStabilizerApply_comp_mat]
  have hfin : (Finset.univ : Finset (Fin (I₁.apply ρ).card)) = {⟨0, by omega⟩} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  have h1 : ∀ f : Fin (I₁.apply ρ).card → QubitMat n₃,
      ∑ i, f i = f ⟨0, by omega⟩ := fun f => by rw [hfin, Finset.sum_singleton]
  have hprob : (I₁.apply ρ).prob ⟨0, by omega⟩ = 1 := by
    have hsum := (I₁.apply ρ).sum_prob
    rw [hfin, Finset.sum_singleton] at hsum
    exact hsum
  have hcg : detStabilizerApply I₁ ρ = (I₁.apply ρ).state ⟨0, by omega⟩ := by
    apply DensityMatrix.ext
    unfold detStabilizerApply coarseGrainDM
    dsimp only
    rw [hfin, Finset.sum_singleton, hprob, Complex.ofReal_one, one_smul]
  rw [h1, hprob, Complex.ofReal_one, one_smul, hcg]

/-! ### Single-qubit and local Clifford unitaries -/

/-- Single-qubit Clifford predicate matching `IsClifford`. -/
def IsClifford1 (U : QubitMat 1) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ P : Pauli1, ∃ (Q : Pauli1) (s : ℝ),
    (s = 1 ∨ s = -1) ∧ Uᴴ * pauliMat (fun _ => P) * U = (s : ℂ) • pauliMat (fun _ => Q)

/-- Identity single-qubit gate. -/
def id1Mat : QubitMat 1 := 1

/-- Pauli-X single-qubit gate. -/
def pauliX1Mat : QubitMat 1 := pauliMat (fun _ => Pauli1.X)

/-- Hadamard single-qubit gate. -/
noncomputable def hadamard1Mat : QubitMat 1 :=
  Matrix.of fun x y =>
    if x 0 = true ∧ y 0 = true then -((1 / Real.sqrt 2 : ℝ) : ℂ)
    else ((1 / Real.sqrt 2 : ℝ) : ℂ)

lemma id1Mat_isClifford1 : IsClifford1 id1Mat := by
  refine ⟨by simp [id1Mat], by simp [id1Mat], fun P => ⟨P, 1, Or.inl rfl, by simp [id1Mat]⟩⟩

lemma pauliX1Mat_herm : pauliX1Matᴴ = pauliX1Mat :=
  (pauliMat_isHermitian _).eq

lemma pauliX1Mat_mul_self : pauliX1Mat * pauliX1Mat = 1 := by
  unfold pauliX1Mat
  rw [pauliMat_mul_eq]
  have hmul : pauliMul (fun _ : Fin 1 => Pauli1.X) (fun _ => Pauli1.X) = pauliId 1 := by
    funext i; simp [pauliMul, pauli1Mul, pauliId]
  have hph : pauliPhase (fun _ : Fin 1 => Pauli1.X) (fun _ => Pauli1.X) = 1 := by
    simp [pauliPhase, pauli1Phase]
  rw [hmul, hph, one_smul, pauliMat_id]

lemma pauliX1Mat_isClifford1 : IsClifford1 pauliX1Mat := by
  refine ⟨by rw [pauliX1Mat_herm, pauliX1Mat_mul_self],
    by rw [pauliX1Mat_herm, pauliX1Mat_mul_self], ?_⟩
  intro P
  have hconj : ∀ (s : ℝ),
      pauli1Phase .X P * pauli1Phase (pauli1Mul .X P) .X = (s : ℂ) →
      pauliX1Matᴴ * pauliMat (fun _ => P) * pauliX1Mat = (s : ℂ) • pauliMat (fun _ => P) := by
    intro s hs
    rw [pauliX1Mat_herm]
    unfold pauliX1Mat
    rw [pauliMat_mul_eq, Matrix.smul_mul, pauliMat_mul_eq, smul_smul]
    have hmul : pauliMul (pauliMul (fun _ : Fin 1 => Pauli1.X) (fun _ => P)) (fun _ => Pauli1.X) =
        fun _ => P := by
      funext i; fin_cases i
      cases P <;> simp [pauliMul, pauli1Mul]
    have hph1 : pauliPhase (fun _ : Fin 1 => Pauli1.X) (fun _ => P) = pauli1Phase .X P := by
      simp [pauliPhase]
    have hph2 : pauliPhase (pauliMul (fun _ : Fin 1 => Pauli1.X) (fun _ => P))
        (fun _ : Fin 1 => Pauli1.X) = pauli1Phase (pauli1Mul .X P) .X := by
      simp [pauliPhase, pauliMul]
    rw [hmul, hph1, hph2, hs]
  cases P
  · exact ⟨.I, 1, Or.inl rfl, hconj 1 (by simp [pauli1Phase, pauli1Mul])⟩
  · exact ⟨.X, 1, Or.inl rfl, hconj 1 (by simp [pauli1Phase, pauli1Mul])⟩
  · exact ⟨.Y, -1, Or.inr rfl, hconj (-1) (by simp [pauli1Phase, pauli1Mul])⟩
  · exact ⟨.Z, -1, Or.inr rfl, hconj (-1) (by simp [pauli1Phase, pauli1Mul])⟩

lemma hadamard1Mat_herm : hadamard1Matᴴ = hadamard1Mat := by
  ext x y
  simp only [Matrix.conjTranspose_apply, hadamard1Mat, Matrix.of_apply, Complex.star_def]
  by_cases h : y 0 = true ∧ x 0 = true
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩, map_neg, Complex.conj_ofReal]
  · have h' : ¬(x 0 = true ∧ y 0 = true) := fun ⟨hx, hy⟩ => h ⟨hy, hx⟩
    rw [if_neg h, if_neg h', Complex.conj_ofReal]

lemma hadamard1Mat_mul_self : hadamard1Mat * hadamard1Mat = 1 := by
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [← sq, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    rw [← Complex.ofReal_mul, h]; push_cast; rfl
  ext x y
  simp only [Matrix.mul_apply, Matrix.one_apply]
  let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv e _ (fun b => hadamard1Mat x (fun _ => b) * hadamard1Mat (fun _ => b) y)
    (fun z => by
      have hz : (fun _ : Fin 1 => e z) = z := by funext i; fin_cases i; rfl
      rw [hz])]
  rw [Fintype.sum_bool]
  have hx : x = fun _ => x 0 := by funext i; fin_cases i; rfl
  have hy : y = fun _ => y 0 := by funext i; fin_cases i; rfl
  have hxy : (x = y) ↔ (x 0 = y 0) :=
    ⟨fun h => congrFun h 0, fun h => by rw [hx, hy, h]⟩
  simp_rw [hxy]
  cases hx0 : x 0 <;> cases hy0 : y 0 <;>
    simp only [hadamard1Mat, Matrix.of_apply, hx0, hy0, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg]
  · linear_combination 2 * hsq
  · ring
  · ring
  · linear_combination 2 * hsq

lemma hadamard1Mat_isClifford1 : IsClifford1 hadamard1Mat := by
  refine ⟨by rw [hadamard1Mat_herm, hadamard1Mat_mul_self],
    by rw [hadamard1Mat_herm, hadamard1Mat_mul_self], ?_⟩
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [← sq, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    rw [← Complex.ofReal_mul, h]; push_cast; rfl
  have hsq' : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq]; simpa [one_div] using hsq
  intro P
  let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hconj : ∀ (P Q : Pauli1) (s : ℝ),
      (∀ a b : Bool,
        ∑ u : Bool, ∑ v : Bool,
          hadamard1Mat (fun _ => a) (fun _ => u) * pauli1Mat P u v *
            hadamard1Mat (fun _ => v) (fun _ => b) = (s : ℂ) * pauli1Mat Q a b) →
      hadamard1Matᴴ * pauliMat (fun _ => P) * hadamard1Mat = (s : ℂ) • pauliMat (fun _ => Q) := by
    intro P Q s hcheck
    rw [hadamard1Mat_herm]
    ext x y
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMat, Matrix.of_apply,
      Fin.prod_univ_one]
    have hx : x = fun _ => x 0 := by funext i; fin_cases i; rfl
    have hy : y = fun _ => y 0 := by funext i; fin_cases i; rfl
    rw [Fintype.sum_equiv e _ (fun v =>
      (∑ u : QubitIdx 1, hadamard1Mat x u * pauli1Mat P (u 0) v) * hadamard1Mat (fun _ => v) y)
      (fun z => by
        have hz : (fun _ : Fin 1 => e z) = z := by funext i; fin_cases i; rfl
        rw [hz]; rfl)]
    have hinner : ∀ v : Bool,
        (∑ u : QubitIdx 1, hadamard1Mat x u * pauli1Mat P (u 0) v) * hadamard1Mat (fun _ => v) y =
        ∑ u : Bool, hadamard1Mat (fun _ => x 0) (fun _ => u) * pauli1Mat P u v *
          hadamard1Mat (fun _ => v) (fun _ => y 0) := by
      intro v
      rw [Fintype.sum_equiv e _ (fun u => hadamard1Mat x (fun _ => u) * pauli1Mat P u v)
        (fun z => by
          have hz : (fun _ : Fin 1 => e z) = z := by funext i; fin_cases i; rfl
          rw [hz]; rfl)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by rw [← hx, ← hy]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    exact hcheck (x 0) (y 0)
  cases P
  · refine ⟨.I, 1, Or.inl rfl, hconj .I .I 1 fun a b => ?_⟩
    cases a <;> cases b <;>
      (simp [Fintype.sum_bool, hadamard1Mat, pauli1Mat]; try ring_nf; try rw [hsq']; try ring)
  · refine ⟨.Z, 1, Or.inl rfl, hconj .X .Z 1 fun a b => ?_⟩
    cases a <;> cases b <;>
      (simp [Fintype.sum_bool, hadamard1Mat, pauli1Mat]; try ring_nf; try rw [hsq']; try ring)
  · refine ⟨.Y, -1, Or.inr rfl, hconj .Y .Y (-1) fun a b => ?_⟩
    cases a <;> cases b <;>
      (simp [Fintype.sum_bool, hadamard1Mat, pauli1Mat]; try ring_nf; try rw [hsq']; try ring)
  · refine ⟨.X, 1, Or.inl rfl, hconj .Z .X 1 fun a b => ?_⟩
    cases a <;> cases b <;>
      (simp [Fintype.sum_bool, hadamard1Mat, pauli1Mat]; try ring_nf; try rw [hsq']; try ring)

/-- Tensor product of `n` single-qubit matrices. -/
def localUnitaryMat {n : ℕ} (U : Fin n → QubitMat 1) : QubitMat n :=
  Matrix.of fun x y => ∏ i : Fin n, U i (fun _ => x i) (fun _ => y i)

lemma localUnitaryMat_conjTranspose {n : ℕ} (U : Fin n → QubitMat 1) :
    (localUnitaryMat U)ᴴ = localUnitaryMat (fun i => (U i)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, localUnitaryMat, Matrix.of_apply, star_prod]

lemma localUnitaryMat_mul {n : ℕ} (U V : Fin n → QubitMat 1) :
    localUnitaryMat U * localUnitaryMat V = localUnitaryMat (fun i => U i * V i) := by
  ext x y
  simp only [Matrix.mul_apply, localUnitaryMat, Matrix.of_apply]
  have hterm : ∀ z : QubitIdx n,
      (∏ i : Fin n, U i (fun _ => x i) (fun _ => z i)) *
      (∏ i : Fin n, V i (fun _ => z i) (fun _ => y i)) =
      ∏ i : Fin n, (U i (fun _ => x i) (fun _ => z i) * V i (fun _ => z i) (fun _ => y i)) :=
    fun z => (Finset.prod_mul_distrib).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    U i (fun _ => x i) (fun _ => b) * V i (fun _ => b) (fun _ => y i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  exact (Fintype.sum_equiv e _ (fun b =>
    U i (fun _ => x i) (fun _ => b) * V i (fun _ => b) (fun _ => y i)) (fun z => by
    have hz : (fun _ : Fin 1 => e z) = z := by funext j; fin_cases j; rfl
    rw [hz])).symm

lemma localUnitaryMat_eq_one {n : ℕ} (V : Fin n → QubitMat 1) (hV : ∀ i, V i = 1) :
    localUnitaryMat V = 1 := by
  ext x y
  simp only [localUnitaryMat, Matrix.of_apply, Matrix.one_apply]
  have h1 : ∀ i : Fin n, V i (fun _ => x i) (fun _ => y i) =
      if x i = y i then (1 : ℂ) else 0 := fun i => by
    rw [hV i, Matrix.one_apply]
    have : ((fun _ : Fin 1 => x i) = (fun _ : Fin 1 => y i)) ↔ x i = y i :=
      ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
    simp [this]
  simp_rw [h1]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    have ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hall; push_neg at hall; exact hxy (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma localUnitaryMat_isClifford {n : ℕ} (U : Fin n → QubitMat 1)
    (hU : ∀ i, IsClifford1 (U i)) : IsClifford (localUnitaryMat U) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [localUnitaryMat_conjTranspose, localUnitaryMat_mul]
    exact localUnitaryMat_eq_one _ fun i => (hU i).1
  · rw [localUnitaryMat_conjTranspose, localUnitaryMat_mul]
    exact localUnitaryMat_eq_one _ fun i => (hU i).2.1
  · intro P
    choose Q s hs hconj using fun i => (hU i).2.2 (P i)
    refine ⟨Q, ∏ i, s i, ?_, ?_⟩
    · have hprod_pm : ∀ (S : Finset (Fin n)), (∏ i ∈ S, s i) = 1 ∨ (∏ i ∈ S, s i) = -1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => left; simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha]
          rcases hs a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
      exact hprod_pm Finset.univ
    · have hP : pauliMat P = localUnitaryMat (fun i => pauliMat (fun _ => P i)) := by
        ext x y; simp [pauliMat, localUnitaryMat]
      have hQ : pauliMat Q = localUnitaryMat (fun i => pauliMat (fun _ => Q i)) := by
        ext x y; simp [pauliMat, localUnitaryMat]
      rw [hP, localUnitaryMat_conjTranspose, localUnitaryMat_mul, localUnitaryMat_mul, hQ]
      ext x y
      simp only [localUnitaryMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_prod]
      have hterm : ∀ i : Fin n,
          (((U i)ᴴ * pauliMat (fun _ => P i) * U i : QubitMat 1)) (fun _ => x i) (fun _ => y i) =
          (s i : ℂ) * pauliMat (fun _ => Q i) (fun _ => x i) (fun _ => y i) := fun i => by
        rw [hconj i, Matrix.smul_apply, smul_eq_mul]
      simp_rw [hterm, Finset.prod_mul_distrib]

lemma localUnitaryMat_mulVec_prod {n : ℕ} (U : Fin n → QubitMat 1) (f : Fin n → QubitVec 1) :
    (localUnitaryMat U).mulVec (fun x => ∏ i, f i (fun _ => x i)) =
      fun x => ∏ i, (U i).mulVec (f i) (fun _ => x i) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, localUnitaryMat, Matrix.of_apply]
  have hterm : ∀ y : QubitIdx n,
      (∏ i : Fin n, U i (fun _ => x i) (fun _ => y i)) * (∏ i : Fin n, f i (fun _ => y i)) =
      ∏ i : Fin n, (U i (fun _ => x i) (fun _ => y i) * f i (fun _ => y i)) :=
    fun y => (Finset.prod_mul_distrib).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    U i (fun _ => x i) (fun _ => b) * f i (fun _ => b))]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  exact (Fintype.sum_equiv e _ (fun b =>
    U i (fun _ => x i) (fun _ => b) * f i (fun _ => b)) (fun z => by
    have hz : (fun _ : Fin 1 => e z) = z := by funext j; fin_cases j; rfl
    rw [hz])).symm

lemma id1Mat_mulVec (v : QubitVec 1) : id1Mat.mulVec v = v := by
  simp [id1Mat]

lemma pauliX1Mat_mulVec_ket0 : pauliX1Mat.mulVec ket0 = ket1 := by
  ext x
  simp only [Matrix.mulVec, dotProduct, pauliX1Mat, pauliMat, Matrix.of_apply, Fin.prod_univ_one]
  let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv e _ (fun b => pauli1Mat .X (x 0) b * ket0 (fun _ => b)) (fun z => by
    have hz : (fun _ : Fin 1 => e z) = z := by funext i; fin_cases i; rfl
    rw [hz]; rfl)]
  cases hx : x 0 <;> simp [Fintype.sum_bool, pauli1Mat, ket0, ket1, hx]

lemma hadamard1Mat_mulVec_ket0 : hadamard1Mat.mulVec ket0 = ketPlus := by
  ext x
  simp only [Matrix.mulVec, dotProduct]
  let e : QubitIdx 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv e _ (fun b => hadamard1Mat x (fun _ => b) * ket0 (fun _ => b)) (fun z => by
    have hz : (fun _ : Fin 1 => e z) = z := by funext i; fin_cases i; rfl
    rw [hz])]
  cases hx : x 0 <;> simp [Fintype.sum_bool, hadamard1Mat, ket0, ketPlus, hx]

/-! ### Qubit-permutation Clifford unitaries -/

/-- Permutation matrix on `n` qubits induced by `σ : Equiv.Perm (Fin n)`:
`(permCliffordMat σ).mulVec v x = v (x ∘ σ)`. -/
def permCliffordMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : QubitMat n :=
  Matrix.of fun x y => if y = x ∘ σ then 1 else 0

lemma permCliffordMat_mulVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : QubitVec n) :
    (permCliffordMat σ).mulVec v = fun x => v (x ∘ σ) := by
  ext x
  simp [Matrix.mulVec, dotProduct, permCliffordMat]

lemma permCliffordMat_conjTranspose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permCliffordMat σ)ᴴ = permCliffordMat σ.symm := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permCliffordMat, Matrix.of_apply]
  have hiff : x = y ∘ σ ↔ y = x ∘ σ.symm := by
    constructor
    · intro h; funext i; rw [h]; simp
    · intro h; funext i; rw [h]; simp
  by_cases h : x = y ∘ σ
  · rw [if_pos h, if_pos (hiff.mp h), star_one]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

lemma permCliffordMat_mul_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permCliffordMat σ * permCliffordMat σ.symm = 1 := by
  ext x y
  simp only [Matrix.mul_apply, permCliffordMat, Matrix.of_apply, Matrix.one_apply]
  have h1 : ∀ z : QubitIdx n,
      (if z = x ∘ σ then (1 : ℂ) else 0) * (if y = z ∘ σ.symm then 1 else 0) =
      if z = x ∘ σ then (if y = x then 1 else 0) else 0 := by
    intro z
    by_cases hz : z = x ∘ σ
    · subst hz
      have hcomp : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
      simp [hcomp]
    · simp [hz]
  simp_rw [h1]
  simp [eq_comm]

lemma permCliffordMat_isClifford {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsClifford (permCliffordMat σ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [permCliffordMat_conjTranspose]
    simpa using permCliffordMat_mul_symm σ.symm
  · rw [permCliffordMat_conjTranspose]
    exact permCliffordMat_mul_symm σ
  · intro P
    refine ⟨P ∘ σ, 1, Or.inl rfl, ?_⟩
    rw [permCliffordMat_conjTranspose]
    ext x y
    simp only [Matrix.mul_apply, permCliffordMat, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_one, one_mul]
    have h1 : ∀ z : QubitIdx n,
        (∑ w : QubitIdx n, (if w = x ∘ σ.symm then (1 : ℂ) else 0) * pauliMat P w z) =
        pauliMat P (x ∘ σ.symm) z := fun z => by simp
    simp_rw [h1]
    have h2 : ∀ z : QubitIdx n,
        pauliMat P (x ∘ σ.symm) z * (if y = z ∘ σ then (1 : ℂ) else 0) =
        if z = y ∘ σ.symm then pauliMat P (x ∘ σ.symm) (y ∘ σ.symm) else 0 := by
      intro z
      have hiff : y = z ∘ σ ↔ z = y ∘ σ.symm := by
        constructor
        · intro h; funext i; rw [h]; simp
        · intro h; funext i; rw [h]; simp
      by_cases hz : z = y ∘ σ.symm
      · rw [if_pos (hiff.mpr hz), if_pos hz, mul_one, hz]
      · rw [if_neg (mt hiff.mp hz), if_neg hz, mul_zero]
    simp_rw [h2]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pauliMat, Matrix.of_apply]
    exact (Fintype.prod_equiv σ
      (fun j => pauli1Mat ((P ∘ σ) j) (x j) (y j))
      (fun i => pauli1Mat (P i) ((x ∘ σ.symm) i) ((y ∘ σ.symm) i))
      (fun j => by simp)).symm

lemma clifford_proj {n : ℕ} (U : QubitMat n) (ψ : QubitVec n) :
    U * proj ψ * Uᴴ = proj (U.mulVec ψ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, proj, Matrix.of_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul']
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-! ### Partial trace and qubit discarding via stabilizer instruments -/

lemma detStabilizerApply_measFirst_mat {l : ℕ} (ρ : DensityMatrix (1 + l)) (x y : QubitIdx l) :
    (detStabilizerApply (.measFirst l) ρ).mat x y =
      ρ.mat (joinIdx (fun _ => false) x) (joinIdx (fun _ => false) y) +
      ρ.mat (joinIdx (fun _ => true) x) (joinIdx (fun _ => true) y) := by
  unfold detStabilizerApply coarseGrainDM
  change (∑ i : Fin 2,
      ((if i = 0 then (measFirstOutcome ρ false).1 else (measFirstOutcome ρ true).1 : ℝ) : ℂ) •
        (if i = 0 then (measFirstOutcome ρ false).2 else (measFirstOutcome ρ true).2).mat) x y = _
  rw [Fin.sum_univ_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.zero_eq_one_iff,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  have hbranch : ∀ b : Bool,
      ((measFirstOutcome ρ b).1 : ℂ) * ((measFirstOutcome ρ b).2).mat x y =
      ρ.mat (joinIdx (fun _ => b) x) (joinIdx (fun _ => b) y) := by
    intro b
    unfold measFirstOutcome; dsimp only
    set block : QubitMat l := Matrix.of fun u v =>
      ρ.mat (joinIdx (fun _ => b) u) (joinIdx (fun _ => b) v)
    have hsub : block.PosSemidef := by
      have h := ρ.posSemidef.submatrix (fun u : QubitIdx l => joinIdx (fun _ : Fin 1 => b) u)
      convert h using 1; ext u v; rfl
    split_ifs with ht
    · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_mul, block, Matrix.of_apply]
    · simp only [Complex.ofReal_zero, zero_mul]
      have htr_nn : 0 ≤ block.trace.re := (Complex.le_def.mp hsub.trace_nonneg).1
      have htr_zero : block.trace.re = 0 := le_antisymm (not_lt.mp ht) htr_nn
      have hdiag_zero : ∀ u : QubitIdx l, block u u = 0 := by
        have hdiag_nn : ∀ u : QubitIdx l, 0 ≤ (block u u).re := fun u =>
          (Complex.le_def.mp (hsub.diag_nonneg (i := u))).1
        have hsum : ∑ u : QubitIdx l, (block u u).re = 0 := by
          simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using htr_zero
        have hre0 : ∀ u : QubitIdx l, (block u u).re = 0 := fun u =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hdiag_nn v)).mp hsum u (Finset.mem_univ u)
        intro u
        apply Complex.ext
        · exact hre0 u
        · have hH := congrFun (congrFun hsub.isHermitian u) u
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
          have him := congrArg Complex.im hH
          simp only [Complex.conj_im] at him
          simp only [Complex.zero_im]; linarith
      have hzero : block x y = 0 := by
        by_contra hne
        let v : QubitIdx l → ℂ := fun u =>
          if u = x then -(block x y) else if u = y then (1 : ℂ) else 0
        have hquad : 0 ≤ star v ⬝ᵥ block.mulVec v :=
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 v
        have hval : star v ⬝ᵥ block.mulVec v =
            -((Complex.normSq (block x y) : ℝ) : ℂ) * 2 := by
          by_cases hxy : x = y
          · subst hxy; exfalso; exact hne (hdiag_zero x)
          · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v]
            have h1 : ∀ u : QubitIdx l,
                (∑ w, block u w * (if w = x then -block x y else if w = y then 1 else 0)) =
                block u x * (-block x y) + block u y := fun u => by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)]
              have hrest : ∑ w ∈ (Finset.univ.erase x).erase y,
                  block u w * (if w = x then -block x y else if w = y then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun w hw => by
                  have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
                  have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
                  simp [hwx, hwy]
              rw [hrest, add_zero, if_pos rfl, if_neg (Ne.symm hxy), if_pos rfl, mul_one]
            simp_rw [h1]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)]
            have hrest2 : ∑ u ∈ (Finset.univ.erase x).erase y,
                star (if u = x then -block x y else if u = y then 1 else 0) *
                  (block u x * -block x y + block u y) = 0 :=
              Finset.sum_eq_zero fun u hu => by
                have huy : u ≠ y := (Finset.mem_erase.mp hu).1
                have hux : u ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
                simp [hux, huy]
            rw [hrest2, add_zero, if_pos rfl, if_neg (Ne.symm hxy), if_pos rfl,
              hdiag_zero x, hdiag_zero y]
            have hyx : block y x = star (block x y) := by
              have hH := congrFun (congrFun hsub.isHermitian y) x
              simpa [Matrix.conjTranspose_apply] using hH.symm
            rw [hyx, star_neg, star_one, one_mul, zero_mul, zero_add, add_zero]
            have hns := complex_star_mul (block x y)
            linear_combination -2 * hns
        rw [hval] at hquad
        have hre := (Complex.le_def.mp hquad).1
        simp only [Complex.zero_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero] at hre
        have hpos : 0 < Complex.normSq (block x y) := Complex.normSq_pos.mpr hne
        linarith
      exact hzero.symm
  rw [hbranch false, hbranch true]

/-- Stabilizer instrument that discards the first qubit (measure in Z basis and forget outcome). -/
def discardFirstInstrument (l : ℕ) : StabilizerInstrument (1 + l) l :=
  .coarseGrain (.measFirst l)

lemma detStabilizerApply_discardFirst_mat {l : ℕ} (ρ : DensityMatrix (1 + l)) (x y : QubitIdx l) :
    (detStabilizerApply (discardFirstInstrument l) ρ).mat x y =
      ρ.mat (joinIdx (fun _ => false) x) (joinIdx (fun _ => false) y) +
      ρ.mat (joinIdx (fun _ => true) x) (joinIdx (fun _ => true) y) := by
  rw [discardFirstInstrument, detStabilizerApply_coarseGrain]
  exact detStabilizerApply_measFirst_mat ρ x y

/-- Stabilizer instrument that discards the first `k` qubits of a `(k + l)`-qubit state. -/
def discardLeftInstrument : ∀ (k l : ℕ), StabilizerInstrument (k + l) l
  | 0, l => castInstrument (zero_add l)
  | k + 1, l =>
      .comp (castInstrument (by omega : (k + 1) + l = 1 + (k + l)))
        (fun _ => .comp (discardFirstInstrument (k + l)) (fun _ => discardLeftInstrument k l))

lemma castInstrument_detApply_mat {n₁ n₂ : ℕ} (h : n₁ = n₂) (ρ : DensityMatrix n₁)
    (x y : QubitIdx n₂) :
    (detStabilizerApply (castInstrument h) ρ).mat x y =
      ρ.mat (fun i => x (Fin.cast h i)) (fun i => y (Fin.cast h i)) := by
  subst h
  rw [castInstrument, detStabilizerApply_id]
  rfl

lemma discardLeftInstrument_apply_card : ∀ (k l : ℕ) (ρ : DensityMatrix (k + l)),
    ((discardLeftInstrument k l).apply ρ).card = 1
  | 0, l, ρ => castInstrument_apply_card (zero_add l) ρ
  | k + 1, l, ρ =>
      comp_apply_card_eq_one _ _ ρ (castInstrument_apply_card _ ρ) fun _ =>
        comp_apply_card_eq_one _ _ _ rfl fun _ => discardLeftInstrument_apply_card k l _

lemma detStabilizerApply_discardLeft_mat : ∀ (k l : ℕ) (ρ : DensityMatrix (k + l)) (x y : QubitIdx l),
    (detStabilizerApply (discardLeftInstrument k l) ρ).mat x y =
      ∑ a : QubitIdx k, ρ.mat (joinIdx a x) (joinIdx a y)
  | 0, l, ρ, x, y => by
      rw [discardLeftInstrument, castInstrument_detApply_mat]
      have huniq : ∀ (u : QubitIdx l) (a : QubitIdx 0),
          joinIdx a u = fun i => u (Fin.cast (zero_add l) i) := fun u a => by
        funext i; rw [joinIdx_apply_ge a u i (Nat.zero_le _)]; rfl
      simp_rw [huniq x, huniq y, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  | k + 1, l, ρ, x, y => by
      dsimp only [discardLeftInstrument]
      rw [detStabilizerApply_comp_det _ _ ρ (castInstrument_apply_card _ ρ)]
      set ρ' := detStabilizerApply (castInstrument (by omega : (k + 1) + l = 1 + (k + l))) ρ
      rw [detStabilizerApply_comp_det _ _ ρ' rfl]
      rw [detStabilizerApply_discardLeft_mat k l _ x y]
      simp_rw [detStabilizerApply_discardFirst_mat]
      rw [Finset.sum_add_distrib]
      have hcast : ∀ (b : Bool) (a : QubitIdx k),
          ρ'.mat (joinIdx (fun _ => b) (joinIdx a x)) (joinIdx (fun _ => b) (joinIdx a y)) =
          ρ.mat (joinIdx (joinIdx (fun _ => b) a ∘ Fin.cast (by omega : k + 1 = 1 + k)) x)
            (joinIdx (joinIdx (fun _ => b) a ∘ Fin.cast (by omega : k + 1 = 1 + k)) y) := by
        intro b a
        rw [castInstrument_detApply_mat]
        congr 1 <;>
        · funext i
          have hi_lt : i.1 < (k + 1) + l := i.2
          by_cases hi : i.1 < k + 1
          · rw [joinIdx_apply_lt _ _ i hi]
            by_cases hi0 : i.1 < 1
            · rw [joinIdx_apply_lt _ _ _ (by dsimp; omega : (Fin.cast (by omega : (k + 1) + l = 1 + (k + l)) i).1 < 1)]
              simp only [Function.comp_apply]
              rw [joinIdx_apply_lt _ _ _ (by dsimp; omega : (Fin.cast (by omega : k + 1 = 1 + k) ⟨i.1, hi⟩).1 < 1)]
            · rw [joinIdx_apply_ge _ _ _ (by dsimp; omega : 1 ≤ (Fin.cast (by omega : (k + 1) + l = 1 + (k + l)) i).1)]
              simp only [Function.comp_apply]
              rw [joinIdx_apply_ge _ _ _ (by dsimp; omega : 1 ≤ (Fin.cast (by omega : k + 1 = 1 + k) ⟨i.1, hi⟩).1),
                joinIdx_apply_lt _ _ _ (by dsimp; omega)]
              rfl
          · rw [joinIdx_apply_ge _ _ i (by omega),
              joinIdx_apply_ge _ _ _ (by dsimp; omega : 1 ≤ (Fin.cast (by omega : (k + 1) + l = 1 + (k + l)) i).1),
              joinIdx_apply_ge _ _ _ (by dsimp; omega)]
            congr 1; apply Fin.ext; dsimp; omega
      simp_rw [hcast]
      let e : QubitIdx (k + 1) ≃ Bool × QubitIdx k :=
        (Equiv.arrowCongr (finCongr (by omega : k + 1 = 1 + k)) (Equiv.refl Bool)).trans
          ((splitEquiv 1 k Bool).trans (Equiv.prodCongr (Equiv.funUnique (Fin 1) Bool) (Equiv.refl _)))
      symm
      rw [Fintype.sum_equiv e _ (fun p =>
        ρ.mat (joinIdx (joinIdx (fun _ => p.1) p.2 ∘ Fin.cast (by omega : k + 1 = 1 + k)) x)
          (joinIdx (joinIdx (fun _ => p.1) p.2 ∘ Fin.cast (by omega : k + 1 = 1 + k)) y))
        (fun a => by
          have ha : joinIdx (fun _ => (e a).1) (e a).2 ∘ Fin.cast (by omega : k + 1 = 1 + k) = a := by
            funext i
            simp only [Function.comp_apply, Fin.cast_mk]
            by_cases hi : i.1 < 1
            · rw [joinIdx_apply_lt _ _ _ (by dsimp; omega : (Fin.cast (by omega : k + 1 = 1 + k) i).1 < 1)]
              simp only [e, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
                Equiv.prodCongr_apply, Equiv.funUnique_apply, splitEquiv, Equiv.coe_fn_mk,
                splitIdx, finCongr_symm, finCongr_apply]
              exact congrArg a (Fin.ext (by dsimp; omega))
            · rw [joinIdx_apply_ge _ _ _ (by dsimp; omega : 1 ≤ (Fin.cast (by omega : k + 1 = 1 + k) i).1)]
              simp only [e, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
                Equiv.prodCongr_apply, Equiv.funUnique_apply, splitEquiv, Equiv.coe_fn_mk,
                splitIdx, finCongr_symm, finCongr_apply]
              exact congrArg a (Fin.ext (by dsimp; omega))
          rw [ha])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      exact add_comm _ _

/-- Permutation moving the first `n` qubits after the last `k` qubits (`n + k → k + n`). -/
def swapBlockPerm (n k : ℕ) : Equiv.Perm (Fin (n + k)) where
  toFun i :=
    if h : i.1 < n then ⟨i.1 + k, by omega⟩
    else ⟨i.1 - n, by omega⟩
  invFun j :=
    if h : j.1 < k then ⟨j.1 + n, by omega⟩
    else ⟨j.1 - k, by omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    by_cases h : i.1 < n
    · simp only [h, ↓reduceDIte, show ¬(i.1 + k < k) by omega]; omega
    · simp only [h, ↓reduceDIte, show i.1 - n < k by omega]; omega
  right_inv j := by
    apply Fin.ext; dsimp only
    by_cases h : j.1 < k
    · simp only [h, ↓reduceDIte, show ¬(j.1 + n < n) by omega]; omega
    · simp only [h, ↓reduceDIte, show j.1 - k < n by omega]; omega

/-- Stabilizer instrument that discards the last `k` qubits of an `(n + k)`-qubit state. -/
def discardRightInstrument (n k : ℕ) : StabilizerInstrument (n + k) n :=
  .comp (.clifford (permCliffordMat (swapBlockPerm n k)) (permCliffordMat_isClifford _))
    (fun _ => .comp (castInstrument (Nat.add_comm n k)) (fun _ => discardLeftInstrument k n))

lemma discardRightInstrument_apply_card (n k : ℕ) (ρ : DensityMatrix (n + k)) :
    ((discardRightInstrument n k).apply ρ).card = 1 :=
  comp_apply_card_eq_one _ _ ρ rfl fun _ =>
    comp_apply_card_eq_one _ _ _ (castInstrument_apply_card (Nat.add_comm n k) _) fun _ =>
      discardLeftInstrument_apply_card k n _

lemma detStabilizerApply_discardRight_mat {n k : ℕ} (ρ : DensityMatrix (n + k))
    (x y : QubitIdx n) :
    (detStabilizerApply (discardRightInstrument n k) ρ).mat x y =
      ∑ b : QubitIdx k, ρ.mat (joinIdx x b) (joinIdx y b) := by
  dsimp only [discardRightInstrument]
  rw [detStabilizerApply_comp_det _ _ ρ rfl, detStabilizerApply_clifford]
  rw [detStabilizerApply_comp_det _ _ _ (castInstrument_apply_card (Nat.add_comm n k) _)]
  rw [detStabilizerApply_discardLeft_mat]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [castInstrument_detApply_mat]
  simp only [cliffordDM, Matrix.mul_apply, Matrix.conjTranspose_apply, permCliffordMat,
    Matrix.of_apply]
  have h1 : ∀ z : QubitIdx (n + k),
      (∑ w : QubitIdx (n + k),
        (if w = (fun i => joinIdx b x (Fin.cast (Nat.add_comm n k) i)) ∘ swapBlockPerm n k
          then (1 : ℂ) else 0) * ρ.mat w z) =
      ρ.mat ((fun i => joinIdx b x (Fin.cast (Nat.add_comm n k) i)) ∘ swapBlockPerm n k) z :=
    fun z => by simp
  simp_rw [h1]
  have h2 : ∀ z : QubitIdx (n + k),
      ρ.mat ((fun i => joinIdx b x (Fin.cast (Nat.add_comm n k) i)) ∘ swapBlockPerm n k) z *
        star (if z = (fun i => joinIdx b y (Fin.cast (Nat.add_comm n k) i)) ∘ swapBlockPerm n k
          then (1 : ℂ) else 0) =
      if z = (fun i => joinIdx b y (Fin.cast (Nat.add_comm n k) i)) ∘ swapBlockPerm n k then
        ρ.mat ((fun i => joinIdx b x (Fin.cast (Nat.add_comm n k) i)) ∘ swapBlockPerm n k)
          ((fun i => joinIdx b y (Fin.cast (Nat.add_comm n k) i)) ∘ swapBlockPerm n k)
      else 0 := fun z => by
    split_ifs with h
    · subst h; simp
    · simp
  simp_rw [h2]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hjoin : ∀ u : QubitIdx n,
      (fun i => joinIdx b u (Fin.cast (Nat.add_comm n k) i)) ∘ swapBlockPerm n k = joinIdx u b := by
    intro u; funext i
    simp only [Function.comp_apply, swapBlockPerm, Equiv.coe_fn_mk]
    by_cases hi : i.1 < n
    · simp only [hi, ↓reduceDIte]
      rw [joinIdx_apply_lt u b i hi,
        joinIdx_apply_ge b u _ (by dsimp; omega : k ≤ (Fin.cast (Nat.add_comm n k) ⟨i.1 + k, by omega⟩).1)]
      congr 1; apply Fin.ext; dsimp; omega
    · simp only [hi, ↓reduceDIte]
      rw [joinIdx_apply_ge u b i (by omega),
        joinIdx_apply_lt b u _ (by dsimp; omega : (Fin.cast (Nat.add_comm n k) ⟨i.1 - n, by omega⟩).1 < k)]
      rfl
  rw [hjoin x, hjoin y]

/-! ### Deterministic stabilizer interconversion `ρ_r ↔ ρ_0` -/

/-- Deterministic stabilizer instrument discarding the `r` tag qubits: `ρ_r ↦ ρ_0`. -/
def discardTagInstrument (m r : ℕ) : StabilizerInstrument (blockSize m r) (blockSize m 0) :=
  .comp (castInstrument (by dsimp [blockSize]; omega : blockSize m r = (1 + m) + r))
    (fun _ => .comp (discardRightInstrument (1 + m) r)
      (fun _ => castInstrument (rfl : 1 + m = blockSize m 0)))

lemma detStabilizerApply_discardTag {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m r : ℕ) :
    detStabilizerApply (discardTagInstrument m r) (rhoFlag q hq0 hq1 m r) =
      rhoFlag q hq0 hq1 m 0 := by
  apply DensityMatrix.ext
  ext x y
  dsimp only [discardTagInstrument]
  rw [detStabilizerApply_comp_det _ _ _ (castInstrument_apply_card _ _)]
  rw [detStabilizerApply_comp_det _ _ _ (discardRightInstrument_apply_card (1 + m) r _)]
  rw [castInstrument_detApply_mat, detStabilizerApply_discardRight_mat]
  simp_rw [castInstrument_detApply_mat]
  have hU_fac : ∀ (h₁ : 1 + m = blockSize m 0) (h₂ : blockSize m r = (1 + m) + r)
      (u : QubitIdx (blockSize m 0)) (b : QubitIdx r),
      blockU m r (fun i => joinIdx (fun j => u (Fin.cast h₁ j)) b (Fin.cast h₂ i)) =
      blockU m 0 u * vecPow ket0 r b := by
    intro h₁ h₂ u b
    simp only [blockU, dataTagU, vecTensor, splitIdx]
    have h1 : (fun i : Fin 1 =>
        joinIdx (fun j : Fin (1 + m) => u (Fin.cast h₁ j)) b
          (Fin.cast h₂ (Fin.castAdd (m + r) i))) =
        fun i : Fin 1 => u (Fin.castAdd (m + 0) i) := by
      funext i; rw [joinIdx_apply_lt _ _ _ (by dsimp; omega)]; rfl
    have h2 : vecPow ket0 m (fun i : Fin m =>
        joinIdx (fun j : Fin (1 + m) => u (Fin.cast h₁ j)) b
          (Fin.cast h₂ (Fin.natAdd 1 (Fin.castAdd r i)))) =
        vecPow ket0 m (fun i : Fin m => u (Fin.natAdd 1 (Fin.castAdd 0 i))) := by
      congr 1; funext i; rw [joinIdx_apply_lt _ _ _ (by dsimp; omega)]; rfl
    have h3 : vecPow ket0 r (fun i : Fin r =>
        joinIdx (fun j : Fin (1 + m) => u (Fin.cast h₁ j)) b
          (Fin.cast h₂ (Fin.natAdd 1 (Fin.natAdd m i)))) =
        vecPow ket0 r b := by
      congr 1; funext i; rw [joinIdx_apply_ge _ _ _ (by dsimp; omega)]
      congr 1; apply Fin.ext; dsimp; omega
    have h4 : vecPow ket0 0 (fun i : Fin 0 => u (Fin.natAdd 1 (Fin.natAdd m i))) = 1 := by
      simp [vecPow]
    rw [h1, h2, h3, h4, mul_one, mul_assoc]
  have hV_fac : ∀ (h₁ : 1 + m = blockSize m 0) (h₂ : blockSize m r = (1 + m) + r)
      (u : QubitIdx (blockSize m 0)) (b : QubitIdx r),
      blockV m r (fun i => joinIdx (fun j => u (Fin.cast h₁ j)) b (Fin.cast h₂ i)) =
      blockV m 0 u * vecPow ketPlus r b := by
    intro h₁ h₂ u b
    simp only [blockV, dataTagV, vecTensor, splitIdx]
    have h1 : (fun i : Fin 1 =>
        joinIdx (fun j : Fin (1 + m) => u (Fin.cast h₁ j)) b
          (Fin.cast h₂ (Fin.castAdd (m + r) i))) =
        fun i : Fin 1 => u (Fin.castAdd (m + 0) i) := by
      funext i; rw [joinIdx_apply_lt _ _ _ (by dsimp; omega)]; rfl
    have h2 : vecPow ketT m (fun i : Fin m =>
        joinIdx (fun j : Fin (1 + m) => u (Fin.cast h₁ j)) b
          (Fin.cast h₂ (Fin.natAdd 1 (Fin.castAdd r i)))) =
        vecPow ketT m (fun i : Fin m => u (Fin.natAdd 1 (Fin.castAdd 0 i))) := by
      congr 1; funext i; rw [joinIdx_apply_lt _ _ _ (by dsimp; omega)]; rfl
    have h3 : vecPow ketPlus r (fun i : Fin r =>
        joinIdx (fun j : Fin (1 + m) => u (Fin.cast h₁ j)) b
          (Fin.cast h₂ (Fin.natAdd 1 (Fin.natAdd m i)))) =
        vecPow ketPlus r b := by
      congr 1; funext i; rw [joinIdx_apply_ge _ _ _ (by dsimp; omega)]
      congr 1; apply Fin.ext; dsimp; omega
    have h4 : vecPow ketPlus 0 (fun i : Fin 0 => u (Fin.natAdd 1 (Fin.natAdd m i))) = 1 := by
      simp [vecPow]
    rw [h1, h2, h3, h4, mul_one, mul_assoc]
  have hnorm0 : ∑ b : QubitIdx r, vecPow ket0 r b * star (vecPow ket0 r b) = 1 := by
    have h : qNormSq (vecPow ket0 r) = 1 := by rw [qNormSq_vecPow, ket0_normSq, one_pow]
    have h1 : ∑ b : QubitIdx r, vecPow ket0 r b * star (vecPow ket0 r b) =
        ((qNormSq (vecPow ket0 r) : ℝ) : ℂ) := by
      rw [qNormSq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => complex_mul_star _
    rw [h1, h, Complex.ofReal_one]
  have hnormP : ∑ b : QubitIdx r, vecPow ketPlus r b * star (vecPow ketPlus r b) = 1 := by
    have h : qNormSq (vecPow ketPlus r) = 1 := by rw [qNormSq_vecPow, ketPlus_normSq, one_pow]
    have h1 : ∑ b : QubitIdx r, vecPow ketPlus r b * star (vecPow ketPlus r b) =
        ((qNormSq (vecPow ketPlus r) : ℝ) : ℂ) := by
      rw [qNormSq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => complex_mul_star _
    rw [h1, h, Complex.ofReal_one]
  simp only [rhoFlag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.of_apply,
    hU_fac, hV_fac, star_mul']
  rw [Finset.sum_add_distrib]
  have hsumU : ∑ b : QubitIdx r,
      ((1 - q : ℝ) : ℂ) * (blockU m 0 x * vecPow ket0 r b * (star (blockU m 0 y) * star (vecPow ket0 r b))) =
      ((1 - q : ℝ) : ℂ) * (blockU m 0 x * star (blockU m 0 y)) := by
    have hfac : ∀ b : QubitIdx r,
        ((1 - q : ℝ) : ℂ) * (blockU m 0 x * vecPow ket0 r b * (star (blockU m 0 y) * star (vecPow ket0 r b))) =
        ((1 - q : ℝ) : ℂ) * (blockU m 0 x * star (blockU m 0 y)) * (vecPow ket0 r b * star (vecPow ket0 r b)) := by
      intro b; ring
    simp_rw [hfac, ← Finset.mul_sum, hnorm0, mul_one]
  have hsumV : ∑ b : QubitIdx r,
      (q : ℂ) * (blockV m 0 x * vecPow ketPlus r b * (star (blockV m 0 y) * star (vecPow ketPlus r b))) =
      (q : ℂ) * (blockV m 0 x * star (blockV m 0 y)) := by
    have hfac : ∀ b : QubitIdx r,
        (q : ℂ) * (blockV m 0 x * vecPow ketPlus r b * (star (blockV m 0 y) * star (vecPow ketPlus r b))) =
        (q : ℂ) * (blockV m 0 x * star (blockV m 0 y)) * (vecPow ketPlus r b * star (vecPow ketPlus r b)) := by
      intro b; ring
    simp_rw [hfac, ← Finset.mul_sum, hnormP, mul_one]
  rw [hsumU, hsumV]

/-- Permutation on `blockSize m r` moving qubit `m` (first ancilla) to position `0` (flag),
shifting `[0..m-1]` to `[1..m]`, and fixing `[m+1..m+r]`. -/
def flagInsertPerm (m r : ℕ) : Equiv.Perm (Fin (blockSize m r)) where
  toFun i :=
    if h1 : i.1 < m then ⟨i.1 + 1, by dsimp [blockSize]; omega⟩
    else if h2 : i.1 = m then ⟨0, by dsimp [blockSize]; omega⟩
    else i
  invFun j :=
    if h1 : j.1 = 0 then ⟨m, by dsimp [blockSize]; omega⟩
    else if h2 : j.1 ≤ m then ⟨j.1 - 1, by dsimp [blockSize]; omega⟩
    else j
  left_inv i := by
    apply Fin.ext; dsimp only
    by_cases h1 : i.1 < m
    · simp only [h1, ↓reduceDIte, show i.1 + 1 ≠ 0 by omega, show i.1 + 1 ≤ m by omega]; omega
    · by_cases h2 : i.1 = m
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceDIte, show i.1 ≠ 0 by omega, show ¬(i.1 ≤ m) by omega]
  right_inv j := by
    apply Fin.ext; dsimp only
    by_cases h1 : j.1 = 0
    · simp only [h1, ↓reduceDIte, show ¬(m < m) by omega]
    · by_cases h2 : j.1 ≤ m
      · simp only [h1, h2, ↓reduceDIte, show j.1 - 1 < m by omega]; omega
      · simp only [h1, h2, ↓reduceDIte, show ¬(j.1 < m) by omega, show j.1 ≠ m by omega]

lemma flagInsertPerm_val (m r : ℕ) (i : Fin (blockSize m r)) :
    (flagInsertPerm m r i).1 =
      if i.1 < m then i.1 + 1 else if i.1 = m then 0 else i.1 := by
  simp only [flagInsertPerm, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Local Clifford layer for branch 1 (`|0⟩|T⟩^{⊗ m}|0⟩^{⊗ r} ↦ |1⟩|T⟩^{⊗ m}|+⟩^{⊗ r}`). -/
noncomputable def prepareBranch1Local (m r : ℕ) : Fin (blockSize m r) → QubitMat 1 := fun i =>
  if i.1 = 0 then pauliX1Mat
  else if i.1 ≤ m then id1Mat
  else hadamard1Mat

lemma prepareBranch1Local_isClifford (m r : ℕ) :
    IsClifford (localUnitaryMat (prepareBranch1Local m r)) := by
  refine localUnitaryMat_isClifford _ fun i => ?_
  dsimp only [prepareBranch1Local]
  split_ifs
  · exact pauliX1Mat_isClifford1
  · exact id1Mat_isClifford1
  · exact hadamard1Mat_isClifford1

/-- Branch 0 of `prepareTagInstrument`: `|0⟩^{⊗ m} ↦ |0⟩|0⟩^{⊗ m}|0⟩^{⊗ r}`. -/
def prepareBranch0 (m r : ℕ) : StabilizerInstrument (m + 0) (blockSize m r) :=
  .comp (.ancilla (m + 0) (1 + r))
    (fun _ => castInstrument (by dsimp [blockSize]; omega : (m + 0) + (1 + r) = blockSize m r))

/-- Branch 1 of `prepareTagInstrument`: `|T⟩^{⊗ m} ↦ |1⟩|T⟩^{⊗ m}|+⟩^{⊗ r}`. -/
noncomputable def prepareBranch1 (m r : ℕ) : StabilizerInstrument (m + 0) (blockSize m r) :=
  .comp (.ancilla (m + 0) (1 + r))
    (fun _ => .comp (castInstrument (by dsimp [blockSize]; omega : (m + 0) + (1 + r) = blockSize m r))
      (fun _ => .comp (.clifford (permCliffordMat (flagInsertPerm m r)) (permCliffordMat_isClifford _))
        (fun _ => .clifford (localUnitaryMat (prepareBranch1Local m r))
          (prepareBranch1Local_isClifford m r))))

/-- Deterministic stabilizer instrument preparing the `r` tag qubits: `ρ_0 ↦ ρ_r`. -/
noncomputable def prepareTagInstrument (m r : ℕ) :
    StabilizerInstrument (blockSize m 0) (blockSize m r) :=
  .comp (.measFirst (m + 0)) (fun i => if i = 0 then prepareBranch0 m r else prepareBranch1 m r)

lemma pureZero_vec_eq_vecPow (k : ℕ) : (pureZero k).vec = vecPow ket0 k := by
  ext x
  simp only [pureZero, vecPow, ket0]
  by_cases hx : x = fun _ => false
  · rw [if_pos hx]; subst hx; simp
  · rw [if_neg hx]
    have hne : ∃ i : Fin k, x i ≠ false := by
      by_contra h; push_neg at h; exact hx (funext h)
    rcases hne with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

lemma measFirstOutcome_rhoFlag {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m r : ℕ) :
    (measFirstOutcome (rhoFlag q hq0.le hq1.le m r) false).1 = 1 - q ∧
    ((measFirstOutcome (rhoFlag q hq0.le hq1.le m r) false).2).mat = proj (dataTagU m r) ∧
    (measFirstOutcome (rhoFlag q hq0.le hq1.le m r) true).1 = q ∧
    ((measFirstOutcome (rhoFlag q hq0.le hq1.le m r) true).2).mat = proj (dataTagV m r) := by
  have hblock0 : (Matrix.of fun x y : QubitIdx (m + r) =>
      (rhoFlag q hq0.le hq1.le m r).mat (joinIdx (fun _ => false) x) (joinIdx (fun _ => false) y)) =
      ((1 - q : ℝ) : ℂ) • proj (dataTagU m r) := by
    ext x y
    simp only [Matrix.of_apply, rhoFlag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      proj, blockU, blockV, vecTensor, splitIdx_joinIdx]
    have hf0 : ket0 (fun _ : Fin 1 => false) = 1 := by simp [ket0]
    have hf1 : ket1 (fun _ : Fin 1 => false) = 0 := by simp [ket1]
    simp [hf0, hf1]
  have hblock1 : (Matrix.of fun x y : QubitIdx (m + r) =>
      (rhoFlag q hq0.le hq1.le m r).mat (joinIdx (fun _ => true) x) (joinIdx (fun _ => true) y)) =
      (q : ℂ) • proj (dataTagV m r) := by
    ext x y
    simp only [Matrix.of_apply, rhoFlag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      proj, blockU, blockV, vecTensor, splitIdx_joinIdx]
    have hf0 : ket0 (fun _ : Fin 1 => true) = 0 := by simp [ket0]
    have hf1 : ket1 (fun _ : Fin 1 => true) = 1 := by simp [ket1]
    simp [hf0, hf1]
  have htrU : (proj (dataTagU m r)).trace = 1 := by
    rw [proj_trace, dataTagU_normSq, Complex.ofReal_one]
  have htrV : (proj (dataTagV m r)).trace = 1 := by
    rw [proj_trace, dataTagV_normSq, Complex.ofReal_one]
  have ht0 : (Matrix.of fun x y : QubitIdx (m + r) =>
      (rhoFlag q hq0.le hq1.le m r).mat (joinIdx (fun _ => false) x) (joinIdx (fun _ => false) y)).trace.re =
      1 - q := by
    rw [hblock0, Matrix.trace_smul, htrU, smul_eq_mul, mul_one, Complex.ofReal_re]
  have ht1 : (Matrix.of fun x y : QubitIdx (m + r) =>
      (rhoFlag q hq0.le hq1.le m r).mat (joinIdx (fun _ => true) x) (joinIdx (fun _ => true) y)).trace.re =
      q := by
    rw [hblock1, Matrix.trace_smul, htrV, smul_eq_mul, mul_one, Complex.ofReal_re]
  have h1q : 0 < 1 - q := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold measFirstOutcome; dsimp only; split_ifs with ht
    · exact ht0
    · exfalso; exact ht (by rw [ht0]; exact h1q)
  · unfold measFirstOutcome; dsimp only; split_ifs with ht
    · dsimp only
      rw [ht0, hblock0, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h1q.ne',
        Complex.ofReal_one, one_smul]
    · exfalso; exact ht (by rw [ht0]; exact h1q)
  · unfold measFirstOutcome; dsimp only; split_ifs with ht
    · exact ht1
    · exfalso; exact ht (by rw [ht1]; exact hq0)
  · unfold measFirstOutcome; dsimp only; split_ifs with ht
    · dsimp only
      rw [ht1, hblock1, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hq0.ne',
        Complex.ofReal_one, one_smul]
    · exfalso; exact ht (by rw [ht1]; exact hq0)

lemma detStabilizerApply_prepareTag {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m r : ℕ) :
    detStabilizerApply (prepareTagInstrument m r) (rhoFlag q hq0.le hq1.le m 0) =
      rhoFlag q hq0.le hq1.le m r := by
  apply DensityMatrix.ext
  dsimp only [prepareTagInstrument]
  rw [detStabilizerApply_comp_mat]
  change ∑ i : Fin 2,
      ((if i = 0 then (measFirstOutcome (rhoFlag q hq0.le hq1.le m 0) false).1
        else (measFirstOutcome (rhoFlag q hq0.le hq1.le m 0) true).1 : ℝ) : ℂ) •
      (detStabilizerApply (if i.1 = 0 then prepareBranch0 m r else prepareBranch1 m r)
        (if i = 0 then (measFirstOutcome (rhoFlag q hq0.le hq1.le m 0) false).2
        else (measFirstOutcome (rhoFlag q hq0.le hq1.le m 0) true).2)).mat = _
  rw [Fin.sum_univ_two]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Fin.val_zero, Fin.val_one, Nat.one_ne_zero]
  obtain ⟨hp0, hs0, hp1, hs1⟩ := measFirstOutcome_rhoFlag hq0 hq1 m 0
  rw [hp0, hp1]
  set σ₀ := (measFirstOutcome (rhoFlag q hq0.le hq1.le m 0) false).2
  set σ₁ := (measFirstOutcome (rhoFlag q hq0.le hq1.le m 0) true).2
  have hbr0 : (detStabilizerApply (prepareBranch0 m r) σ₀).mat = proj (blockU m r) := by
    dsimp only [prepareBranch0]
    rw [detStabilizerApply_comp_det _ _ σ₀ rfl, detStabilizerApply_ancilla]
    ext x y
    rw [castInstrument_detApply_mat]
    simp only [dmTensor, matTensor, PureState.toDensityMatrix, hs0, Matrix.of_apply, proj,
      pureZero_vec_eq_vecPow]
    have hvec : ∀ u : QubitIdx (blockSize m r),
        vecTensor (dataTagU m 0) (vecPow ket0 (1 + r))
          (fun i => u (Fin.cast (by dsimp [blockSize]; omega) i)) = blockU m r u := by
      intro u
      have hLHS : vecTensor (dataTagU m 0) (vecPow ket0 (1 + r))
          (fun i => u (Fin.cast (by dsimp [blockSize]; omega) i)) =
          vecPow ket0 (blockSize m r) u := by
        simp only [vecTensor, dataTagU, vecPow, splitIdx]
        rw [Fin.prod_univ_zero, mul_one]
        symm
        rw [← Fintype.prod_equiv (finCongr (by dsimp [blockSize]; omega : (m + 0) + (1 + r) = blockSize m r))
          (fun i => ket0 (fun _ => u (Fin.cast (by dsimp [blockSize]; omega) i)))
          (fun i => ket0 (fun _ => u i)) (fun _ => rfl)]
        rw [Fin.prod_univ_add]
        congr 1
      have hRHS : blockU m r u = vecPow ket0 (blockSize m r) u := by
        simp only [blockU, dataTagU, vecTensor, vecPow, splitIdx]
        symm
        rw [Fin.prod_univ_add, Fin.prod_univ_one, Fin.prod_univ_add]
        congr 1
      rw [hLHS, hRHS]
    have hx := hvec x
    have hy := hvec y
    simp only [vecTensor] at hx hy
    rw [← hx, ← hy, star_mul']; ring
  have hbr1 : (detStabilizerApply (prepareBranch1 m r) σ₁).mat = proj (blockV m r) := by
    dsimp only [prepareBranch1]
    rw [detStabilizerApply_comp_det _ _ σ₁ rfl, detStabilizerApply_ancilla]
    rw [detStabilizerApply_comp_det _ _ _ (castInstrument_apply_card _ _)]
    rw [detStabilizerApply_comp_det _ _ _ rfl, detStabilizerApply_clifford]
    rw [detStabilizerApply_clifford]
    set w0 : QubitVec (blockSize m r) := fun u =>
      vecTensor (dataTagV m 0) (vecPow ket0 (1 + r))
        (fun i => u (Fin.cast (by dsimp [blockSize]; omega) i))
    have hmat0 : (detStabilizerApply (castInstrument (by dsimp [blockSize]; omega :
        (m + 0) + (1 + r) = blockSize m r)) (dmTensor σ₁ (pureZero (1 + r)).toDensityMatrix)).mat =
        proj w0 := by
      ext x y
      rw [castInstrument_detApply_mat]
      simp only [dmTensor, matTensor, PureState.toDensityMatrix, hs1, Matrix.of_apply, proj,
        pureZero_vec_eq_vecPow, w0, vecTensor, star_mul']
      ring
    simp only [cliffordDM, hmat0, clifford_proj]
    congr 1
    have hperm : (permCliffordMat (flagInsertPerm m r)).mulVec w0 =
        fun u => ∏ i : Fin (blockSize m r),
          (if i.1 = 0 then ket0 else if i.1 ≤ m then ketT else ket0) (fun _ => u i) := by
      rw [permCliffordMat_mulVec]
      ext u
      simp only [w0, vecTensor, dataTagV, vecPow, splitIdx, Function.comp_apply]
      rw [Fin.prod_univ_zero, mul_one]
      have h1 : (∏ i : Fin (1 + r), ket0 (fun _ => u (flagInsertPerm m r
            (Fin.cast (by dsimp [blockSize]; omega) (Fin.natAdd (m + 0) i))))) =
          ket0 (fun _ => u (Fin.castAdd (m + r) 0)) *
          ∏ j : Fin r, ket0 (fun _ => u (Fin.natAdd 1 (Fin.natAdd m j))) := by
        rw [Fin.prod_univ_add, Fin.prod_univ_one]
        congr 1
        · congr 1; funext _; congr 1
          apply Fin.ext; rw [flagInsertPerm_val]
          simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero]
          split_ifs <;> omega
        · refine Finset.prod_congr rfl fun j _ => ?_
          congr 1; funext _; congr 1
          apply Fin.ext; rw [flagInsertPerm_val]
          simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
          split_ifs <;> omega
      have h2 : (∏ i : Fin m, ketT (fun _ => u (flagInsertPerm m r
            (Fin.cast (by dsimp [blockSize]; omega) (Fin.castAdd (1 + r) (Fin.castAdd 0 i)))))) =
          ∏ i : Fin m, ketT (fun _ => u (Fin.natAdd 1 (Fin.castAdd r i))) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; funext _; congr 1
        apply Fin.ext; rw [flagInsertPerm_val]
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
        split_ifs <;> omega
      rw [h1, h2]
      symm
      rw [Fin.prod_univ_add, Fin.prod_univ_one]
      simp only [Fin.coe_castAdd, Fin.val_zero, ↓reduceIte]
      rw [Fin.prod_univ_add]
      have hA : (∏ i : Fin m, (if (Fin.natAdd 1 (Fin.castAdd r i)).1 = 0 then ket0
            else if (Fin.natAdd 1 (Fin.castAdd r i)).1 ≤ m then ketT else ket0)
          (fun _ => u (Fin.natAdd 1 (Fin.castAdd r i)))) =
          ∏ i : Fin m, ketT (fun _ => u (Fin.natAdd 1 (Fin.castAdd r i))) :=
        Finset.prod_congr rfl fun i _ => by
          simp only [Fin.coe_natAdd, Fin.coe_castAdd, show 1 + i.1 ≠ 0 by omega,
            show 1 + i.1 ≤ m by omega, ↓reduceIte]
      have hB : (∏ j : Fin r, (if (Fin.natAdd 1 (Fin.natAdd m j)).1 = 0 then ket0
            else if (Fin.natAdd 1 (Fin.natAdd m j)).1 ≤ m then ketT else ket0)
          (fun _ => u (Fin.natAdd 1 (Fin.natAdd m j)))) =
          ∏ j : Fin r, ket0 (fun _ => u (Fin.natAdd 1 (Fin.natAdd m j))) :=
        Finset.prod_congr rfl fun j _ => by
          simp only [Fin.coe_natAdd, show 1 + (m + j.1) ≠ 0 by omega,
            show ¬(1 + (m + j.1) ≤ m) by omega, ↓reduceIte]
      rw [hA, hB]; ring
    rw [hperm, localUnitaryMat_mulVec_prod]
    ext u
    have hfactor : ∀ i : Fin (blockSize m r),
        (prepareBranch1Local m r i).mulVec
          (if i.1 = 0 then ket0 else if i.1 ≤ m then ketT else ket0) (fun _ => u i) =
        (if i.1 = 0 then ket1 else if i.1 ≤ m then ketT else ketPlus) (fun _ => u i) := by
      intro i
      dsimp only [prepareBranch1Local]
      split_ifs
      · rw [pauliX1Mat_mulVec_ket0]
      · rw [id1Mat_mulVec]
      · rw [hadamard1Mat_mulVec_ket0]
    simp_rw [hfactor]
    simp only [blockV, dataTagV, vecTensor, vecPow, splitIdx]
    rw [Fin.prod_univ_add, Fin.prod_univ_one]
    simp only [Fin.coe_castAdd, Fin.val_zero, ↓reduceIte]
    rw [Fin.prod_univ_add]
    have hA : (∏ i : Fin m, (if (Fin.natAdd 1 (Fin.castAdd r i)).1 = 0 then ket1
          else if (Fin.natAdd 1 (Fin.castAdd r i)).1 ≤ m then ketT else ketPlus)
        (fun _ => u (Fin.natAdd 1 (Fin.castAdd r i)))) =
        ∏ i : Fin m, ketT (fun _ => u (Fin.natAdd 1 (Fin.castAdd r i))) :=
      Finset.prod_congr rfl fun i _ => by
        simp only [Fin.coe_natAdd, Fin.coe_castAdd, show 1 + i.1 ≠ 0 by omega,
          show 1 + i.1 ≤ m by omega, ↓reduceIte]
    have hB : (∏ j : Fin r, (if (Fin.natAdd 1 (Fin.natAdd m j)).1 = 0 then ket1
          else if (Fin.natAdd 1 (Fin.natAdd m j)).1 ≤ m then ketT else ketPlus)
        (fun _ => u (Fin.natAdd 1 (Fin.natAdd m j)))) =
        ∏ j : Fin r, ketPlus (fun _ => u (Fin.natAdd 1 (Fin.natAdd m j))) :=
      Finset.prod_congr rfl fun j _ => by
        simp only [Fin.coe_natAdd, show 1 + (m + j.1) ≠ 0 by omega,
          show ¬(1 + (m + j.1) ≤ m) by omega, ↓reduceIte]
    rw [hA, hB]
    congr 1
  rw [hbr0, hbr1]; rfl

/-! ### Complete Theorem 3 (`thm:two`) -/

/-- **Theorem 3** (`thm:two`):
For `q = 1/2` and any `α > 1`, there exists `m₀` such that for all `m ≥ m₀`:
1. Two-copy strict subadditivity: `C(ρ_r^{⊗ 2}) < 2 C(ρ_r)` for every `r ≥ 0`.
2. Strict increase under a deterministic stabilizer operation: for all sufficiently large `r`,
   `C(ρ_0) < C(ρ_r)`, while `ρ_0` and `ρ_r` are deterministically interconvertible by
   stabilizer operations (`discardTagInstrument` and `prepareTagInstrument`). -/
theorem theorem3_two_copy_and_increase {α : ℝ} (hα : 1 < α) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (∀ r : ℕ,
        roofC α (dmPow (rhoFlag (1 / 2) (by norm_num) (by norm_num) m r) 2) <
          2 * roofC α (rhoFlag (1 / 2) (by norm_num) (by norm_num) m r)) ∧
      (∃ r₀ : ℕ, ∀ r ≥ r₀,
        roofC α (rhoFlag (1 / 2) (by norm_num) (by norm_num) m 0) <
          roofC α (rhoFlag (1 / 2) (by norm_num) (by norm_num) m r)) ∧
      (∀ r : ℕ,
        detStabilizerApply (discardTagInstrument m r)
          (rhoFlag (1 / 2) (by norm_num) (by norm_num) m r) =
          rhoFlag (1 / 2) (by norm_num) (by norm_num) m 0 ∧
        detStabilizerApply (prepareTagInstrument m r)
          (rhoFlag (1 / 2) (by norm_num) (by norm_num) m 0) =
          rhoFlag (1 / 2) (by norm_num) (by norm_num) m r) := by
  obtain ⟨m₀, hm₀⟩ := theorem3_inequalities hα
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨hsub, hinc⟩ := hm₀ m hm
  exact ⟨hsub, hinc, fun r =>
    ⟨detStabilizerApply_discardTag (by norm_num) (by norm_num) m r,
     detStabilizerApply_prepareTag (by norm_num) (by norm_num) m r⟩⟩

end InfoTheory.PaperProofs.StabilizerRoof
