import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderLimit

/-!
# Pauli reflections of the two-parameter BKM difference

The reference-qubit Pauli X flips the z parameter on both channel outputs.
The transmitted-qubit Pauli Z flips the x parameter. The receiver transforms
by Pauli Z and the environment transforms by the signs of Pauli conjugation
in the Kraus basis (I, X, Y, Z).
-/

open scoped BigOperators Matrix Kronecker

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

private abbrev QubitPair := Fin 2 × Fin 2
private abbrev QubitEnvironment := Fin 2 × Fin 4

private def reflectZ : Matrix QubitPair QubitPair ℂ := pauliX ⊗ₖ pauliI

private def reflectZEnvironment : Matrix QubitEnvironment QubitEnvironment ℂ :=
  pauliX ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)

private lemma pauliI_eq_identity : pauliI = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliI]

private lemma reflectZ_adjoint : reflectZᴴ = reflectZ := by
  rw [reflectZ, Matrix.conjTranspose_kronecker, pauliX_isHermitian.eq, pauliI_eq_identity,
    Matrix.conjTranspose_one]

private lemma reflectZEnvironment_adjoint : reflectZEnvironmentᴴ = reflectZEnvironment := by
  rw [reflectZEnvironment, Matrix.conjTranspose_kronecker, pauliX_isHermitian.eq,
    Matrix.conjTranspose_one]

private lemma reflectZ_mul_self : reflectZ * reflectZ = 1 := by
  change (pauliX ⊗ₖ pauliI) * (pauliX ⊗ₖ pauliI) = 1
  rw [← Matrix.mul_kronecker_mul, pauliI_eq_identity, one_mul, show pauliX * pauliX = 1 from
    pauliMat_mul_self 1, Matrix.one_kronecker_one]

private lemma reflectZEnvironment_mul_self : reflectZEnvironment * reflectZEnvironment = 1 := by
  change (pauliX ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
    (pauliX ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 1
  rw [← Matrix.mul_kronecker_mul, one_mul, show pauliX * pauliX = 1 from
    pauliMat_mul_self 1, Matrix.one_kronecker_one]

private lemma sigmaEps_reflect_z (ez ex : ℝ) :
    sigmaEps (-ez) ex = reflectZ * sigmaEps ez ex * reflectZᴴ := by
  rw [reflectZ_adjoint]
  ext ⟨r, a⟩ ⟨s, b⟩
  fin_cases r <;> fin_cases a <;> fin_cases s <;> fin_cases b <;>
    simp [reflectZ, sigmaEps, pauliX, pauliI, pauliZ, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private lemma X_Eps_reflect_z (ez ex β : ℝ) :
    X_Eps (-ez) ex β = reflectZ * X_Eps ez ex β * reflectZᴴ := by
  rw [reflectZ_adjoint]
  ext ⟨r, a⟩ ⟨s, b⟩
  fin_cases r <;> fin_cases a <;> fin_cases s <;> fin_cases b <;>
    simp [reflectZ, X_Eps, pauliX, pauliI, pauliZ, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private lemma receiver_reflect_z (p : ℝ) (M : Matrix QubitPair QubitPair ℂ) :
    depolRApply p (reflectZ * M * reflectZᴴ) =
      reflectZ * depolRApply p M * reflectZᴴ := by
  rw [reflectZ_adjoint]
  unfold reflectZ
  rw [depolRApply_right_mul_kron_I, depolRApply_left_mul_kron_I]

private lemma environment_reflect_z (p : ℝ) (M : Matrix QubitPair QubitPair ℂ) :
    depolCompRApply p (reflectZ * M * reflectZᴴ) =
      reflectZEnvironment * depolCompRApply p M * reflectZEnvironmentᴴ := by
  rw [reflectZ_adjoint, reflectZEnvironment_adjoint]
  unfold reflectZ reflectZEnvironment
  rw [depolCompRApply_right_mul_kron_I, depolCompRApply_left_mul_kron_I]

private def qubitSign (a : Fin 2) : ℂ := if a = 0 then 1 else -1

private def environmentSign (e : Fin 4) : ℂ := if e = 1 ∨ e = 2 then -1 else 1

private def reflectX : Matrix QubitPair QubitPair ℂ :=
  Matrix.diagonal fun i => qubitSign i.2

private def reflectXEnvironment : Matrix QubitEnvironment QubitEnvironment ℂ :=
  Matrix.diagonal fun i => environmentSign i.2

private lemma qubitSign_sq (a : Fin 2) : qubitSign a * qubitSign a = 1 := by
  simp [qubitSign, apply_ite₂]

private lemma environmentSign_sq (e : Fin 4) : environmentSign e * environmentSign e = 1 := by
  simp [environmentSign, apply_ite₂]

private lemma diagonal_sign_adjoint {ι : Type*} [DecidableEq ι] (d : ι → ℂ)
    (hd : ∀ i, star (d i) = d i) : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.conjTranspose_apply, hd]
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

private lemma reflectX_adjoint : reflectXᴴ = reflectX := by
  refine diagonal_sign_adjoint _ fun i => ?_
  by_cases h : i.2 = 0 <;> simp [qubitSign, h]

private lemma reflectXEnvironment_adjoint : reflectXEnvironmentᴴ = reflectXEnvironment := by
  refine diagonal_sign_adjoint _ fun i => ?_
  by_cases h : i.2 = 1 ∨ i.2 = 2 <;> simp [environmentSign, h]

private lemma reflectX_mul_self : reflectX * reflectX = 1 := by
  simp [reflectX, Matrix.diagonal_mul_diagonal, qubitSign_sq]

private lemma reflectXEnvironment_mul_self : reflectXEnvironment * reflectXEnvironment = 1 := by
  simp [reflectXEnvironment, Matrix.diagonal_mul_diagonal, environmentSign_sq]

private lemma reflectX_entry (M : Matrix QubitPair QubitPair ℂ) (i j : QubitPair) :
    (reflectX * M * reflectXᴴ) i j = qubitSign i.2 * M i j * qubitSign j.2 := by
  rw [reflectX_adjoint]
  simp [reflectX, Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma reflectXEnvironment_entry (M : Matrix QubitEnvironment QubitEnvironment ℂ)
    (i j : QubitEnvironment) :
    (reflectXEnvironment * M * reflectXEnvironmentᴴ) i j =
      environmentSign i.2 * M i j * environmentSign j.2 := by
  rw [reflectXEnvironment_adjoint]
  simp [reflectXEnvironment, Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma sigmaEps_reflect_x (ez ex : ℝ) :
    sigmaEps ez (-ex) = reflectX * sigmaEps ez ex * reflectXᴴ := by
  ext ⟨r, a⟩ ⟨s, b⟩
  rw [reflectX_entry]
  fin_cases r <;> fin_cases a <;> fin_cases s <;> fin_cases b <;>
    simp [qubitSign, sigmaEps, pauliX, pauliI, pauliZ, Matrix.kroneckerMap_apply]

private lemma X_Eps_reflect_x (ez ex β : ℝ) :
    X_Eps ez (-ex) β = reflectX * X_Eps ez ex β * reflectXᴴ := by
  ext ⟨r, a⟩ ⟨s, b⟩
  rw [reflectX_entry]
  fin_cases r <;> fin_cases a <;> fin_cases s <;> fin_cases b <;>
    simp [qubitSign, X_Eps, pauliX, pauliI, pauliZ, Matrix.kroneckerMap_apply] <;> ring

private lemma receiver_reflect_x (p : ℝ) (M : Matrix QubitPair QubitPair ℂ) :
    depolRApply p (reflectX * M * reflectXᴴ) =
      reflectX * depolRApply p M * reflectXᴴ := by
  ext ⟨r, a⟩ ⟨s, b⟩
  rw [reflectX_entry]
  fin_cases a <;> fin_cases b <;>
    simp [depolRApply, reflectX_entry, qubitSign]

private lemma kraus_qubitSign (p : ℝ) (e : Fin 4) (b a : Fin 2) :
    depolKraus p e b a * qubitSign a =
      qubitSign b * environmentSign e * depolKraus p e b a := by
  fin_cases e <;> fin_cases b <;> fin_cases a <;>
    simp [depolKraus, qubitSign, environmentSign, pauliI, pauliX, pauliY, pauliZ,
      Matrix.smul_apply, smul_eq_mul]

private lemma kraus_adjoint_qubitSign (p : ℝ) (e : Fin 4) (b a : Fin 2) :
    qubitSign a * (depolKraus p e)ᴴ a b =
      qubitSign b * environmentSign e * (depolKraus p e)ᴴ a b := by
  fin_cases e <;> fin_cases b <;> fin_cases a <;>
    simp [depolKraus, qubitSign, environmentSign, pauliI, pauliX, pauliY, pauliZ,
      Matrix.conjTranspose_apply, smul_eq_mul]

private lemma environment_reflect_x (p : ℝ) (M : Matrix QubitPair QubitPair ℂ) :
    depolCompRApply p (reflectX * M * reflectXᴴ) =
      reflectXEnvironment * depolCompRApply p M * reflectXEnvironmentᴴ := by
  ext ⟨r, e⟩ ⟨s, f⟩
  rw [reflectXEnvironment_entry]
  simp only [depolCompRApply, Matrix.of_apply, reflectX_entry,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => ?_
  calc
    _ = (depolKraus p e b a * qubitSign a) * M (r, a) (s, c) *
          (qubitSign c * (depolKraus p f)ᴴ c b) := by ring
    _ = (qubitSign b * qubitSign b) *
          (environmentSign e * (depolKraus p e b a * M (r, a) (s, c) *
            (depolKraus p f)ᴴ c b) * environmentSign f) := by
          rw [kraus_qubitSign, kraus_adjoint_qubitSign]
          ring
    _ = _ := by rw [qubitSign_sq, one_mul]

/-- Reflecting the z parameter leaves the BKM difference unchanged. -/
theorem deltaJ_reflect_ez {p ez ex β : ℝ}
    (hB : IsStrictlyPos (depolRApply p (sigmaEps ez ex)))
    (hE : IsStrictlyPos (depolCompRApply p (sigmaEps ez ex))) :
    deltaJ p (-ez) ex β = deltaJ p ez ex β := by
  have hUZ : reflectZ * reflectZᴴ = 1 := by rw [reflectZ_adjoint, reflectZ_mul_self]
  have hZU : reflectZᴴ * reflectZ = 1 := by rw [reflectZ_adjoint, reflectZ_mul_self]
  have hVE : reflectZEnvironment * reflectZEnvironmentᴴ = 1 := by
    rw [reflectZEnvironment_adjoint, reflectZEnvironment_mul_self]
  have hEV : reflectZEnvironmentᴴ * reflectZEnvironment = 1 := by
    rw [reflectZEnvironment_adjoint, reflectZEnvironment_mul_self]
  have hX := X_Eps_isHermitian ez ex β
  simp only [deltaJ, sigmaEps_reflect_z, X_Eps_reflect_z, receiver_reflect_z,
    environment_reflect_z,
    bkmMetric_unitary_conj (depolRApply_isHermitian p hX) hB hUZ hZU,
    bkmMetric_unitary_conj (depolCompRApply_isHermitian p hX) hE hVE hEV]

/-- Reflecting the x parameter leaves the BKM difference unchanged. -/
theorem deltaJ_reflect_ex {p ez ex β : ℝ}
    (hB : IsStrictlyPos (depolRApply p (sigmaEps ez ex)))
    (hE : IsStrictlyPos (depolCompRApply p (sigmaEps ez ex))) :
    deltaJ p ez (-ex) β = deltaJ p ez ex β := by
  have hUZ : reflectX * reflectXᴴ = 1 := by rw [reflectX_adjoint, reflectX_mul_self]
  have hZU : reflectXᴴ * reflectX = 1 := by rw [reflectX_adjoint, reflectX_mul_self]
  have hVE : reflectXEnvironment * reflectXEnvironmentᴴ = 1 := by
    rw [reflectXEnvironment_adjoint, reflectXEnvironment_mul_self]
  have hEV : reflectXEnvironmentᴴ * reflectXEnvironment = 1 := by
    rw [reflectXEnvironment_adjoint, reflectXEnvironment_mul_self]
  have hX := X_Eps_isHermitian ez ex β
  simp only [deltaJ, sigmaEps_reflect_x, X_Eps_reflect_x, receiver_reflect_x,
    environment_reflect_x,
    bkmMetric_unitary_conj (depolRApply_isHermitian p hX) hB hUZ hZU,
    bkmMetric_unitary_conj (depolCompRApply_isHermitian p hX) hE hVE hEV]

end

run_cmd do
  for result in #[``deltaJ_reflect_ez, ``deltaJ_reflect_ex] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
