import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing
import Lean

/-! Choi positivity and the completely positive perturbation comparison in Theorem 5. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open scoped BigOperators CStarAlgebra Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The linear map represented by a finite family of Kraus operators. -/
def krausLinear {K : Type*} [Fintype K] (operators : K → Matrix B A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun X := ∑ k, operators k * X * (operators k)ᴴ
  map_add' X Y := by
    simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z X := by
    simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Complete positivity expressed by a Kraus certificate with at most `dim A * dim B` slots. -/
def HasKrausForm (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∃ K : A × B → Matrix B A ℂ, Φ = krausLinear K

private def unnormalizedChoi (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- Choi matrix normalized by the input dimension, using the maximally entangled unit vector. -/
noncomputable def normalizedChoi (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  (Fintype.card A : ℝ)⁻¹ • unnormalizedChoi Φ

private lemma unnormalizedChoi_injective :
    Function.Injective (unnormalizedChoi (A := A) (B := B)) := by
  intro Φ Ψ hChoi
  apply LinearMap.ext
  intro X
  have hexpand : X = ∑ i : A, ∑ j : A, X i j • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have hunit (i j : A) : Φ (Matrix.single i j 1) = Ψ (Matrix.single i j 1) := by
    ext r s
    exact congrArg (fun J : Matrix (A × B) (A × B) ℂ => J (i, r) (j, s)) hChoi
  conv_lhs => rw [hexpand]
  conv_rhs => rw [hexpand]
  simp only [map_sum, map_smul, hunit]

private lemma kraus_mul_single_mul (K : Matrix B A ℂ) (i j : A) (r s : B) :
    (K * Matrix.single i j (1 : ℂ) * Kᴴ) r s = K r i * star (K s j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · exact fun h => (h (Finset.mem_univ j)).elim

private def vectorizedKraus {K : Type*} (operators : K → Matrix B A ℂ) :
    Matrix (A × B) K ℂ :=
  Matrix.of fun i k => operators k i.2 i.1

private lemma unnormalizedChoi_kraus {K : Type*} [Fintype K]
    (operators : K → Matrix B A ℂ) :
    unnormalizedChoi (krausLinear operators) =
      vectorizedKraus operators * (vectorizedKraus operators)ᴴ := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [unnormalizedChoi, Matrix.of_apply, krausLinear, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.sum_apply, kraus_mul_single_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, vectorizedKraus, Matrix.of_apply]

/-- Positivity of the normalized Choi matrix is equivalent to a finite Kraus form. -/
theorem normalizedChoi_posSemidef_iff [Nonempty A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    (normalizedChoi Φ).PosSemidef ↔ HasKrausForm Φ := by
  constructor
  · intro hChoi
    have hdim : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    have hJ : (unnormalizedChoi Φ).PosSemidef := by
      simpa [normalizedChoi, smul_smul, mul_inv_cancel₀ hdim.ne'] using hChoi.smul hdim.le
    let C := CFC.sqrt (unnormalizedChoi Φ)
    have hC : C.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (unnormalizedChoi Φ))).isHermitian
    let operators : A × B → Matrix B A ℂ := fun k => Matrix.of fun b a => C (a, b) k
    have hvec : vectorizedKraus operators = C := by ext ⟨a, b⟩ k; rfl
    refine ⟨operators, unnormalizedChoi_injective ?_⟩
    rw [unnormalizedChoi_kraus, hvec, hC.eq]
    exact (CFC.sqrt_mul_sqrt_self (unnormalizedChoi Φ) hJ.nonneg).symm
  · rintro ⟨operators, rfl⟩
    unfold normalizedChoi
    rw [unnormalizedChoi_kraus]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by positivity)

/-- The normalized Choi matrix takes the same difference of two scaled maps. -/
lemma normalizedChoi_sub_smul (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (r : ℝ) :
    normalizedChoi (Φ - (r : ℂ) • Ψ) = normalizedChoi Φ - r • normalizedChoi Ψ := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp [normalizedChoi, unnormalizedChoi, Complex.real_smul, mul_sub, mul_left_comm]

/-- The completely positive comparison from the normalized relative Choi norm.
For the positive square root `S` of the reference Choi matrix, `W` is its inverse. -/
theorem choi_perturbation_cp_lower [Nonempty A]
    (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : (normalizedChoi N).PosSemidef) (hM : (normalizedChoi M).PosSemidef)
    {S W : Matrix (A × B) (A × B) ℂ} (hS : S * Sᴴ = normalizedChoi N)
    (hSW : S * W = 1) {e : ℝ}
    (he : ‖W * (normalizedChoi M - normalizedChoi N) * Wᴴ‖ ≤ e) :
    HasKrausForm (M - ((1 - e : ℝ) : ℂ) • N) := by
  let Δ := normalizedChoi M - normalizedChoi N
  let C := W * Δ * Wᴴ
  have hΔ : Δ.IsHermitian := hM.isHermitian.sub hN.isHermitian
  have hC : IsSelfAdjoint C := by
    change Cᴴ = C
    simp [C, Matrix.conjTranspose_mul, hΔ.eq, Matrix.mul_assoc]
  have hnormPSD : (C + ‖C‖ • (1 : Matrix (A × B) (A × B) ℂ)).PosSemidef := by
    have h := IsSelfAdjoint.neg_algebraMap_norm_le_self C hC
    simpa only [Matrix.le_iff, sub_neg_eq_add, Algebra.algebraMap_eq_smul_one] using h
  have hePSD : (C + e • (1 : Matrix (A × B) (A × B) ℂ)).PosSemidef := by
    have hextra := (Matrix.PosSemidef.one (n := A × B) (R := ℂ)).smul (sub_nonneg.mpr he)
    have hrearrange : C + e • 1 = (C + ‖C‖ • 1) + (e - ‖C‖) • 1 := by
      rw [add_assoc, ← add_smul]
      congr 1
      ring
    rw [hrearrange]
    exact hnormPSD.add hextra
  have hconj := hePSD.mul_mul_conjTranspose_same S
  have hC_conj : S * C * Sᴴ = Δ := by
    unfold C
    calc
      S * (W * Δ * Wᴴ) * Sᴴ = (S * W) * Δ * (S * W)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        noncomm_ring
      _ = Δ := by rw [hSW]; simp
  rw [Matrix.mul_add, Matrix.add_mul, hC_conj] at hconj
  have he_conj : S * (e • (1 : Matrix (A × B) (A × B) ℂ)) * Sᴴ =
      e • normalizedChoi N := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS]
  rw [he_conj] at hconj
  apply (normalizedChoi_posSemidef_iff _).1
  rw [normalizedChoi_sub_smul]
  convert hconj using 1
  unfold Δ
  rw [sub_smul, one_smul]
  abel

/-- The operator norm of the Choi perturbation whitened by the reference Choi matrix. -/
noncomputable def relativeChoiNorm (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  let W := normalizedChoi N ^ (-(1 / 2) : ℝ)
  ‖W * (normalizedChoi M - normalizedChoi N) * W‖

/-- The relative Choi norm gives the lower comparison `(1 - e) N ≤CP M`. -/
theorem cp_lower_relativeChoiNorm [Nonempty A]
    (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : (normalizedChoi N).PosDef) (hM : (normalizedChoi M).PosSemidef) :
    HasKrausForm (M - ((1 - relativeChoiNorm N M : ℝ) : ℂ) • N) := by
  let J := normalizedChoi N
  let S := CFC.sqrt J
  let W := J ^ (-(1 / 2) : ℝ)
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg J)).isHermitian
  have hW : W.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp CFC.rpow_nonneg).isHermitian
  have hSsq : S * Sᴴ = J := by
    rw [hS.eq]
    exact CFC.sqrt_mul_sqrt_self J hN.posSemidef.nonneg
  have hSW : S * W = 1 := by
    unfold S W
    rw [CFC.sqrt_eq_rpow, ← CFC.rpow_add hN.isUnit]
    rw [show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num]
    exact CFC.rpow_zero J hN.posSemidef.nonneg
  refine choi_perturbation_cp_lower N M hN.posSemidef hM hSsq hSW ?_
  rw [hW.eq]
  exact le_rfl

private lemma normalizedChoi_smul (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (c : ℝ) :
    normalizedChoi ((c : ℂ) • Φ) = c • normalizedChoi Φ := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  simp [normalizedChoi, unnormalizedChoi, Complex.real_smul, mul_left_comm]

/-- The receiver mixture branch used in both perturbation bounds. Its trace preservation and
the completely positive floor follow directly from the two input maps and the Choi comparison. -/
theorem choi_perturbation_mixture [Nonempty A]
    (N M : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (hN : (normalizedChoi N).PosDef) (hM : (normalizedChoi M).PosSemidef)
    (hNtrace : ∀ X, (N X).trace = X.trace) (hMtrace : ∀ X, (M X).trace = X.trace)
    (he0 : 0 < relativeChoiNorm N M) :
    let e := relativeChoiNorm N M
    ∃ V : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ,
      M = ((1 - 2 * e : ℝ) : ℂ) • N + ((2 * e : ℝ) : ℂ) • V ∧
      HasKrausForm V ∧ (∀ X, (V X).trace = X.trace) ∧
      HasKrausForm (V - ((1 / 2 : ℝ) : ℂ) • N) := by
  dsimp only
  let e := relativeChoiNorm N M
  let V := (((2 * e)⁻¹ : ℝ) : ℂ) • (M - ((1 - 2 * e : ℝ) : ℂ) • N)
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  have h2e : (2 * (e : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) he
  have hrel :
      V - ((1 / 2 : ℝ) : ℂ) • N =
        (((2 * e)⁻¹ : ℝ) : ℂ) • (M - ((1 - e : ℝ) : ℂ) • N) := by
    apply LinearMap.ext
    intro X
    ext i j
    simp [V, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp [he, h2e] <;> ring
  have hfloor : (normalizedChoi (V - ((1 / 2 : ℝ) : ℂ) • N)).PosSemidef := by
    rw [hrel, normalizedChoi_smul]
    exact ((normalizedChoi_posSemidef_iff _).2 (cp_lower_relativeChoiNorm N M hN hM)).smul
      (by positivity)
  have hV : (normalizedChoi V).PosSemidef := by
    rw [normalizedChoi_sub_smul] at hfloor
    have h := hfloor.add (hN.posSemidef.smul (by norm_num : 0 ≤ (1 / 2 : ℝ)))
    simpa only [sub_add_cancel] using h
  refine ⟨V, ?_, (normalizedChoi_posSemidef_iff _).1 hV, ?_,
    (normalizedChoi_posSemidef_iff _).1 hfloor⟩
  · change M = ((1 - 2 * e : ℝ) : ℂ) • N + ((2 * e : ℝ) : ℂ) • V
    apply LinearMap.ext
    intro X
    ext i j
    simp [V, Matrix.smul_apply, smul_eq_mul]
    push_cast
    field_simp [he, h2e] <;> ring
  · intro X
    simp [V, Matrix.trace_smul, Matrix.trace_sub, hMtrace, hNtrace, smul_eq_mul]
    push_cast
    field_simp [he, h2e] <;> ring

run_cmd do
  for result in #[``normalizedChoi_posSemidef_iff, ``cp_lower_relativeChoiNorm,
      ``choi_perturbation_mixture] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
