import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ShadowLiftOnlyIf
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Trace second moments of the receiver and environment for mixed input states in Lemma 3. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped Matrix Kronecker BigOperators ComplexOrder MatrixOrder

variable {B E A : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] {d : ℕ}

private def refStinespring (V : Matrix (B × E) A ℂ) :
    Matrix (Fin d × (B × E)) (Fin d × A) ℂ :=
  (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V

private def recvObservable (H : Matrix (Fin d × B) (Fin d × B) ℂ) :
    Matrix (Fin d × (B × E)) (Fin d × (B × E)) ℂ :=
  Matrix.of fun ⟨r, b, e⟩ ⟨s, b', e'⟩ => if e = e' then H (r, b) (s, b') else 0

private def envObservable (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ)
    (H : Matrix (Fin d × B) (Fin d × B) ℂ) :
    Matrix (Fin d × (B × E)) (Fin d × (B × E)) ℂ :=
  Matrix.of fun ⟨r, b, e⟩ ⟨s, b', e'⟩ => if b = b' then idTensorLift J H (r, e) (s, e') else 0

private lemma recvObservable_action (V : Matrix (B × E) A ℂ)
    (H : Matrix (Fin d × B) (Fin d × B) ℂ) (ψ : Fin d × A → ℂ) :
    (recvObservable (E := E) H * refStinespring V).mulVec ψ = recvActionVec V H ψ := by
  rw [← Matrix.mulVec_mulVec]
  ext ⟨r, b, e⟩
  simp [recvObservable, refStinespring, recvActionVec, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.of_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
    eq_comm]

private lemma envObservable_action (V : Matrix (B × E) A ℂ)
    (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ) (H : Matrix (Fin d × B) (Fin d × B) ℂ)
    (ψ : Fin d × A → ℂ) :
    (envObservable J H * refStinespring V).mulVec ψ = envActionVec V J H ψ := by
  rw [← Matrix.mulVec_mulVec]
  ext ⟨r, b, e⟩
  simp [envObservable, refStinespring, envActionVec, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.of_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
    eq_comm]

private lemma recvObservable_hermitian (H : Matrix (Fin d × B) (Fin d × B) ℂ)
    (hH : H.IsHermitian) : (recvObservable (E := E) H).IsHermitian := by
  ext ⟨r, b, e⟩ ⟨s, b', e'⟩
  have h := congrArg (fun M => M (r, b) (s, b')) hH.eq
  by_cases hEq : e = e'
  · subst e'; simpa [recvObservable, Matrix.conjTranspose_apply] using h
  · simp [recvObservable, Matrix.conjTranspose_apply, hEq, Ne.symm hEq]

private lemma envObservable_hermitian (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ)
    (hJ : IsHermitianPreserving J) (H : Matrix (Fin d × B) (Fin d × B) ℂ)
    (hH : H.IsHermitian) : (envObservable J H).IsHermitian := by
  ext ⟨r, b, e⟩ ⟨s, b', e'⟩
  have hBlock : (Matrix.of fun i j => H (r, i) (s, j)) =
      (Matrix.of fun i j => H (s, i) (r, j))ᴴ := by
    ext i j
    exact (congrArg (fun M => M (r, i) (s, j)) hH.eq).symm
  have h := congrArg (fun M : Matrix E E ℂ => M e e') (hJ (Matrix.of fun i j => H (s, i) (r, j)))
  rw [← hBlock] at h
  by_cases hEq : b = b'
  · subst b'; simpa [envObservable, idTensorLift, Matrix.conjTranspose_apply] using h.symm
  · simp [envObservable, Matrix.conjTranspose_apply, hEq, Ne.symm hEq]

private lemma trace_action_eq {I K : Type*} [Fintype I] [Fintype K]
    {Q : Matrix K K ℂ} (hQ : Q.IsHermitian) (V : Matrix K I ℂ) (ρ : Matrix I I ℂ) :
    ((Q * V) * ρ * (Q * V)ᴴ).trace = (Q * Q * (V * ρ * Vᴴ)).trace := by
  calc
    _ = (Q * (V * ρ * Vᴴ) * Q).trace := by
      simp only [Matrix.conjTranspose_mul, hQ.eq, Matrix.mul_assoc]
    _ = (Q * (Q * (V * ρ * Vᴴ))).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The printed trace inequality, on normalized positive mixed inputs and all finite
reference sizes. The observables on the Stinespring space are the respective
receiver/environment observables tensored with the identity on the unused output. -/
def RelaxedMixedSecondMomentBound (V : Matrix (B × E) A ℂ)
    (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ) (u : ℝ) : Prop :=
  ∀ (d : ℕ) (H : Matrix (Fin d × B) (Fin d × B) ℂ)
    (ρ : Matrix (Fin d × A) (Fin d × A) ℂ), H.IsHermitian → ρ.PosSemidef → ρ.trace = 1 →
    let X := refStinespring V * ρ * (refStinespring V)ᴴ
    let Q := envObservable J H
    let P := recvObservable (E := E) H
    (Q * Q * X).trace.re ≤ u ^ 2 * (P * P * X).trace.re

private lemma gram_trace_re {I K : Type*} [Fintype I] [Fintype K] (L : Matrix K I ℂ) :
    (L * Lᴴ).trace.re = ∑ i, vecNormSq (fun j => L j i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, vecNormSq]
  exact Finset.sum_comm

private lemma trace_action_sqrt {I K : Type*} [Fintype I] [Fintype K]
    (L : Matrix K I ℂ) (S : Matrix I I ℂ) :
    (L * (S * Sᴴ) * Lᴴ).trace.re = ∑ i, vecNormSq (L.mulVec (fun j => S j i)) := by
  rw [show L * (S * Sᴴ) * Lᴴ = (L * S) * (L * S)ᴴ by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc], gram_trace_re] <;> rfl

private lemma trace_action_rankOne {I K : Type*} [Fintype I] [Fintype K]
    (L : Matrix K I ℂ) (ψ : I → ℂ) :
    (L * Matrix.vecMulVec ψ (star ψ) * Lᴴ).trace.re = vecNormSq (L.mulVec ψ) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    Matrix.trace_vecMulVec, dotProduct_comm, ← vecNormSq_eq_dot, Complex.ofReal_re]

/-- The pure-vector and density-matrix formulations of relaxed second moments agree. -/
theorem lem_shadow_lift_mixed_bound_iff (V : Matrix (B × E) A ℂ)
    (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ) (hJ : IsHermitianPreserving J) (u : ℝ) :
    RelaxedMixedSecondMomentBound V J u ↔ RelaxedSecondMomentBound V J u := by
  constructor
  · intro h d H ψ hH
    by_cases hψ : ψ = 0
    · subst ψ
      simp [recvActionVec, envActionVec, vecNormSq]
    let w := vecNormSq ψ
    have hw : 0 < w := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hψ
      have hnorm : 0 < ‖ψ i‖ := norm_pos_iff.mpr hi
      exact (sq_pos_of_pos hnorm).trans_le
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖ψ j‖) (Finset.mem_univ i))
    let ρ := w⁻¹ • Matrix.vecMulVec ψ (star ψ)
    have hρ : ρ.PosSemidef := (Matrix.posSemidef_vecMulVec_self_star ψ).smul (by positivity)
    have htr : ρ.trace = 1 := by
      rw [show ρ = w⁻¹ • Matrix.vecMulVec ψ (star ψ) by rfl, Matrix.trace_smul,
        Matrix.trace_vecMulVec, dotProduct_comm, ← vecNormSq_eq_dot, Complex.real_smul,
        ← Complex.ofReal_mul]
      change ((w⁻¹ * w : ℝ) : ℂ) = 1
      rw [inv_mul_cancel₀ hw.ne', Complex.ofReal_one]
    have hBound := h d H ρ hH hρ htr
    dsimp only at hBound
    rw [← trace_action_eq (envObservable_hermitian J hJ H hH),
      ← trace_action_eq (recvObservable_hermitian H hH)] at hBound
    simp only [ρ, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      trace_action_rankOne, envObservable_action, recvObservable_action] at hBound
    apply (mul_le_mul_iff_right₀ (inv_pos.mpr hw)).1
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hBound
  · intro h d H ρ hH hρ _
    dsimp only
    rw [← trace_action_eq (envObservable_hermitian J hJ H hH),
      ← trace_action_eq (recvObservable_hermitian H hH)]
    let S := CFC.sqrt ρ
    have hS : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
    have hSq : S * Sᴴ = ρ := by
      rw [hS.eq]
      exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
    rw [← hSq, trace_action_sqrt, trace_action_sqrt, Finset.mul_sum]
    simp only [envObservable_action, recvObservable_action]
    exact Finset.sum_le_sum fun i _ => h d H (fun j => S j i) hH

/-- The exact mixed-state trace and Stinespring operator-norm equivalence from Lemma 3. -/
theorem lem_shadow_lift_mixed_iff (V : Matrix (B × E) A ℂ)
    (J : Matrix B B ℂ →ₗ[ℂ] Matrix E E ℂ) (hJ : IsHermitianPreserving J) (u : ℝ) :
    (IsUnbiasedLift V J ∧ RelaxedMixedSecondMomentBound V J u) ↔
      ∃ T : Matrix (B × E) (B × E) ℂ, OpNormLe T u ∧ SatisfiesLiftConstraints V T J := by
  rw [lem_shadow_lift_mixed_bound_iff V J hJ u]
  exact lem_shadow_lift_iff hJ

run_cmd do
  let axioms ← Lean.collectAxioms ``lem_shadow_lift_mixed_iff
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "lem_shadow_lift_mixed_iff depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
