import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrder

/-! Classical-input states in the Pauli X basis of the input qubit. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped BigOperators Matrix ComplexOrder Kronecker

/-- The projections `(I + X)/2` and `(I - X)/2` onto the two Pauli X eigenstates. -/
noncomputable def inputXProjection (plus : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (pauliI + (if plus then (1 : ℂ) else -1) • pauliX)

/-- A state is classical on the input qubit in the Pauli X basis when it
has a positive reference block for each input eigenstate. With trace one,
this is a separable state with classical input. -/
def IsClassicalOnQubitInput
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ Bplus Bminus : Matrix (Fin 2) (Fin 2) ℂ, Bplus.PosSemidef ∧ Bminus.PosSemidef ∧
    ρ = Bplus ⊗ₖ inputXProjection true + Bminus ⊗ₖ inputXProjection false

private def inputXRow (plus : Bool) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun r a =>
    if r = a.1 then (if plus then 1 else if a.2 = 0 then 1 else -1) else 0

private lemma inputXRow_mul (plus : Bool) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    inputXRow plus * (U ⊗ₖ pauliI + V ⊗ₖ pauliX) * (inputXRow plus)ᴴ =
      (2 : ℂ) • (if plus then U + V else U - V) := by
  ext r s
  cases plus <;> fin_cases r <;> fin_cases s <;>
    simp [inputXRow, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, pauliI, pauliX] <;> ring

private lemma isClassicalOnInput_of_linear_blocks (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (h : (U ⊗ₖ pauliI + V ⊗ₖ pauliX).PosSemidef) :
    IsClassicalOnQubitInput (U ⊗ₖ pauliI + V ⊗ₖ pauliX) := by
  have hBlock (plus : Bool) : (if plus then U + V else U - V).PosSemidef := by
    have hc := h.mul_mul_conjTranspose_same (inputXRow plus)
    rw [inputXRow_mul] at hc
    have hhalf : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
    have hscaled := hc.smul hhalf
    rwa [smul_smul, show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by norm_num, one_smul] at hscaled
  refine ⟨U + V, U - V, hBlock true, hBlock false, ?_⟩
  ext ⟨r, a⟩ ⟨s, b⟩
  simp [inputXProjection, Matrix.kroneckerMap_apply]
  ring

/-- The fourth-order witness family and every density perturbation in its
specified direction have positive blocks in the same input basis. -/
theorem sigmaEps_add_smul_X_Eps_isClassicalOnQubitInput (ez ex β t : ℝ)
    (h : (sigmaEps ez ex + (t : ℂ) • X_Eps ez ex β).PosSemidef) :
    IsClassicalOnQubitInput (sigmaEps ez ex + (t : ℂ) • X_Eps ez ex β) := by
  let U := (1 / 4 : ℂ) • (pauliI + (ez : ℂ) • pauliZ) + ((t : ℂ) / 2) • pauliX
  let V := ((ex : ℂ) / 4) • pauliX +
    ((t : ℂ) / 2) • ((ex : ℂ) • pauliI + ((β * ez * ex : ℝ) : ℂ) • pauliZ)
  have hEq : sigmaEps ez ex + (t : ℂ) • X_Eps ez ex β = U ⊗ₖ pauliI + V ⊗ₖ pauliX := by
    ext ⟨r, a⟩ ⟨s, b⟩
    simp [U, V, sigmaEps, X_Eps, Matrix.kroneckerMap_apply]
    ring
  rw [hEq] at h ⊢
  exact isClassicalOnInput_of_linear_blocks U V h

run_cmd do
  let axioms ← Lean.collectAxioms ``sigmaEps_add_smul_X_Eps_isClassicalOnQubitInput
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "classical-input block construction depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
