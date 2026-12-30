import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.PauliWords
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.CitedInputs

/-!
# The environment of `k` uses of the biased Pauli channel (Lemma 2, environment form)

Write the input as `ρ = S Sᴴ`. The complementary output of `(Z_p ∘ X_q)^{⊗k}` is, after
relabelling, `Σ_x M_x ⊗ |ζ_x⟩⟨ζ_x|` on `E_X ⊗ E_Z`, where `M_x = d_x σ_x` is the bit-flip
environment block of label `x` and `ζ_x(α) = √p_α (-1)^{α·x}`. Concavity of conditional entropy
gives `S(E) ≥ S(Σ_x d_x |ζ_x⟩⟨ζ_x|) + Σ_x d_x S(σ_x)`, and the first term is `S(√D K √D)` by
Gram symmetry.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitRepetition QubitUniformHorizonSharp
open Known.Certificates.QuantumCapacitySingleLetter (kronMat_eq_reindex)

variable {k : ℕ}

/-! ### Word-indexed matrices -/

/-- A matrix on `Fin (2^k)` from a kernel on words. -/
def ofWords {α : Type*} (f : Word k → Word k → α) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) α :=
  Matrix.of fun i j => f ((wordIndex k).symm i) ((wordIndex k).symm j)

@[simp] theorem ofWords_apply {α : Type*} (f : Word k → Word k → α) (x y : Word k) :
    ofWords f (wordIndex k x) (wordIndex k y) = f x y := by
  simp [ofWords]

theorem matrix_ext_words {α : Type*} {M N : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) α}
    (h : ∀ x y : Word k, M (wordIndex k x) (wordIndex k y) = N (wordIndex k x) (wordIndex k y)) :
    M = N := by
  ext i j
  obtain ⟨x, rfl⟩ := (wordIndex k).surjective i
  obtain ⟨y, rfl⟩ := (wordIndex k).surjective j
  exact h x y

/-! ### General matrix facts -/

theorem matEntropy_submatrix_equiv' {a b : ℕ} (e : Fin a ≃ Fin b)
    (M : Matrix (Fin b) (Fin b) ℂ) : matEntropy (M.submatrix e e) = matEntropy M := by
  obtain rfl : a = b := by simpa using Fintype.card_congr e
  exact Bridge.matEntropy_submatrix_equiv e M

theorem kronMat_apply_finProd {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (a a' : Fin m) (b b' : Fin n) :
    kronMat A B (finProdFinEquiv (a, b)) (finProdFinEquiv (a', b')) = A a a' * B b b' := by
  rw [kronMat_eq_reindex]
  simp

theorem kronMat_smul_left {m n : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) : kronMat (c • A) B = c • kronMat A B := by
  ext i j
  simp only [kronMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem partialTraceA_sum {ι : Type*} [Fintype ι] {dA dB : ℕ}
    (M : ι → Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    partialTraceA (∑ i, M i) = ∑ i, partialTraceA (M i) := by
  ext b₁ b₂
  simp only [partialTraceA, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

theorem partialTraceA_smul {dA dB : ℕ} (c : ℂ) (M : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    partialTraceA (c • M) = c • partialTraceA M := by
  ext b₁ b₂
  simp only [partialTraceA, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-! ### The objects -/

/-- Diagonal of the bit-flipped state: `d_x = Σ_β q_β ρ_{x⊕β, x⊕β}`. -/
noncomputable def flipMass (q : ℝ) (ρ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (x : Word k) : ℝ :=
  ∑ β, noiseWord q β * (ρ (wordIndex k (xorW x β)) (wordIndex k (xorW x β))).re

/-- Normalized bit-flip environment factor of label `x`: rows `β`, columns the reference. -/
noncomputable def envFactor (q : ℝ) (d : Word k → ℝ) (S : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (x : Word k) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Matrix.of fun i r => ((rootWord q ((wordIndex k).symm i) / Real.sqrt (d x) : ℝ) : ℂ) *
    S (wordIndex k (xorW x ((wordIndex k).symm i))) r

/-- The phase-flip environment vector `ζ_x(α) = √p_α (-1)^{α·x}`. -/
noncomputable def phaseVec (p : ℝ) (x : Word k) : Fin (2 ^ k) → ℂ :=
  fun i => ((rootWord p ((wordIndex k).symm i) * wordSgn ((wordIndex k).symm i) x : ℝ) : ℂ)

theorem phaseVec_norm {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : Word k) :
    ∑ i, ‖phaseVec p x i‖ ^ 2 = 1 := by
  rw [sum_fin_eq_sum_word]
  simp only [phaseVec, Equiv.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h (α : Word k) : (rootWord p α * wordSgn α x) ^ 2 = noiseWord p α := by
    rw [mul_pow, sq, sq, wordSgn_sq, mul_one, rootWord_mul_self hp₀ hp₁]
  simp_rw [h]
  exact sum_noiseWord p k

/-- The Gram factor with `Y Yᴴ = Σ_x d_x |ζ_x⟩⟨ζ_x|` and `Yᴴ Y = √D K √D`. -/
noncomputable def gramFactor (p : ℝ) (d : Word k → ℝ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  ofWords fun α x => ((rootWord p α * wordSgn α x * Real.sqrt (d x) : ℝ) : ℂ)

/-- The matrix `A = √D K √D` with `K_{xy} = s^{d(x,y)}`. -/
noncomputable def kernelState (s : ℝ) (d : Word k → ℝ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  ofWords fun x y => ((Real.sqrt (d x) * Real.sqrt (d y) * kern s x y : ℝ) : ℂ)

theorem gramFactor_conj_mul {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (d : Word k → ℝ) :
    (gramFactor p d)ᴴ * gramFactor p d = kernelState (1 - 2 * p) d := by
  apply matrix_ext_words
  intro x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_fin_eq_sum_word, gramFactor,
    kernelState, ofWords_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← sum_noiseWord_sgn p x y]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← rootWord_mul_self hp₀ hp₁ α]
  push_cast
  ring

theorem kernelState_posSemidef {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (d : Word k → ℝ) :
    (kernelState (1 - 2 * p) d).PosSemidef := by
  rw [← gramFactor_conj_mul hp₀ hp₁]
  exact posSemidef_conjTranspose_mul_self _

/-- The flipped state's diagonal is real on a density matrix. -/
theorem flipMass_eq (q : ℝ) (ρ : DensityMatrix (2 ^ k)) (x : Word k) :
    ((flipMass q ρ.mat x : ℝ) : ℂ) =
      ∑ β, (noiseWord q β : ℂ) * ρ.mat (wordIndex k (xorW x β)) (wordIndex k (xorW x β)) := by
  unfold flipMass
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  have h := ρ.posSemidef.isHermitian.apply (wordIndex k (xorW x β)) (wordIndex k (xorW x β))
  exact Complex.ext rfl (by
    have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith)

theorem sum_xorW {M : Type*} [AddCommMonoid M] (β : Word k) (f : Word k → M) :
    ∑ x, f (xorW x β) = ∑ x, f x :=
  (xorEquiv β).sum_comp f

theorem flipMass_sum {q : ℝ} (ρ : DensityMatrix (2 ^ k)) : ∑ x, flipMass q ρ.mat x = 1 := by
  unfold flipMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have htr : ∑ y : Word k, (ρ.mat (wordIndex k y) (wordIndex k y)).re = 1 := by
    have h := congrArg Complex.re ρ.trace_one
    rw [Matrix.trace, sum_fin_eq_sum_word, Complex.re_sum] at h
    simpa using h
  simp_rw [sum_xorW _ (fun y => (ρ.mat (wordIndex k y) (wordIndex k y)).re), htr, mul_one]
  exact sum_noiseWord q k

section Factorized

variable {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
variable (ρ : DensityMatrix (2 ^ k)) (S : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)

/-- `σ_x = F_x F_xᴴ` has entries `√(q_β q_β') ρ_{x⊕β, x⊕β'} / d_x`. -/
theorem envFactor_mul_conj (hS : ρ.mat = S * Sᴴ) {d : Word k → ℝ} (hd : ∀ x, 0 < d x)
    (x β β' : Word k) :
    (envFactor q d S x * (envFactor q d S x)ᴴ) (wordIndex k β) (wordIndex k β') =
      ((rootWord q β * rootWord q β' / d x : ℝ) : ℂ) *
        ρ.mat (wordIndex k (xorW x β)) (wordIndex k (xorW x β')) := by
  rw [hS]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, envFactor, Matrix.of_apply,
    Equiv.symm_apply_apply, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsq : Real.sqrt (d x) * Real.sqrt (d x) = d x := Real.mul_self_sqrt (hd x).le
  have hne : Real.sqrt (d x) ≠ 0 := (Real.sqrt_pos.2 (hd x)).ne'
  have : (rootWord q β * rootWord q β' / d x : ℝ) =
      (rootWord q β / Real.sqrt (d x)) * (rootWord q β' / Real.sqrt (d x)) := by
    rw [div_mul_div_comm, hsq]
  rw [this]
  push_cast
  ring

include hq₀ hq₁ in
theorem envFactor_trace (hS : ρ.mat = S * Sᴴ) (hd : ∀ x, 0 < flipMass q ρ.mat x) (x : Word k) :
    (envFactor q (flipMass q ρ.mat) S x * (envFactor q (flipMass q ρ.mat) S x)ᴴ).trace = 1 := by
  rw [Matrix.trace, sum_fin_eq_sum_word]
  simp only [Matrix.diag, envFactor_mul_conj ρ S hS hd]
  have hne : ((flipMass q ρ.mat x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hd x).ne'
  have h := flipMass_eq q ρ x
  have hterm (β : Word k) : ((rootWord q β * rootWord q β / flipMass q ρ.mat x : ℝ) : ℂ) *
      ρ.mat (wordIndex k (xorW x β)) (wordIndex k (xorW x β)) =
      ((flipMass q ρ.mat x : ℝ) : ℂ)⁻¹ * ((noiseWord q β : ℂ) *
        ρ.mat (wordIndex k (xorW x β)) (wordIndex k (xorW x β))) := by
    rw [rootWord_mul_self hq₀ hq₁]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, ← h]
  exact inv_mul_cancel₀ hne

include hp₀ hp₁ hq₀ hq₁ in
/-- Lemma 2, environment form: `S(√D K √D) + Σ_x d_x S(σ_x) ≤ S(E)` in bits, where
`σ_x = F_xᴴ F_x` up to Gram symmetry. -/
theorem kernelState_add_le_env (hcite : ConditionalEntropyConcave) (hS : ρ.mat = S * Sᴴ)
    (hd : ∀ x, 0 < flipMass q ρ.mat x) :
    matEntropy (kernelState (1 - 2 * p) (flipMass q ρ.mat)) +
        ∑ x, flipMass q ρ.mat x * matEntropy ((envFactor q (flipMass q ρ.mat) S x)ᴴ *
          envFactor q (flipMass q ρ.mat) S x) ≤
      matEntropy (channelPowerCompApply (biasedPauli p q hp₀ hp₁ hq₀ hq₁) k ρ.mat) := by
  set d := flipMass q ρ.mat with hd_def
  set F := envFactor q d S with hF
  let Z : Word k → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ := fun x =>
    (Bridge.pureState (phaseVec p x) (phaseVec_norm hp₀ hp₁ x)).mat
  let ω : Word k → Matrix (Fin (2 ^ k * 2 ^ k)) (Fin (2 ^ k * 2 ^ k)) ℂ := fun x =>
    kronMat (F x * (F x)ᴴ) (Z x)
  have hσpsd (x : Word k) : (F x * (F x)ᴴ).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hσtr (x : Word k) : (F x * (F x)ᴴ).trace = 1 := envFactor_trace hq₀ hq₁ ρ S hS hd x
  have hZpsd (x : Word k) : (Z x).PosSemidef := (Bridge.pureState _ _).posSemidef
  have hZtr (x : Word k) : (Z x).trace = 1 := (Bridge.pureState _ _).trace_one
  have hZent (x : Word k) : matEntropy (Z x) = 0 := by
    simp only [Z, Bridge.matEntropy_eq_vonNeumannEntropy, Bridge.vonNeumannEntropy_pure]
  have hωpsd (x : Word k) : (ω x).PosSemidef := Bridge.kronMat_posSemidef (hσpsd x) (hZpsd x)
  have hωtr (x : Word k) : (ω x).trace = 1 := by
    simp only [ω, Bridge.kronMat_trace, hσtr, hZtr, one_mul]
  have key := hcite (Word k) (2 ^ k) (2 ^ k) d ω (fun x => (hd x).le) (flipMass_sum ρ) hωpsd hωtr
  have hterm (x : Word k) : matEntropy (ω x) - matEntropy (partialTraceA (ω x)) =
      matEntropy ((F x)ᴴ * F x) := by
    simp only [ω]
    rw [Bridge.matEntropy_kronMat (hσpsd x) (hσtr x) (hZpsd x) (hZtr x),
      Bridge.partialTraceA_kronMat, hσtr x, one_smul, hZent,
      Bridge.matEntropy_mul_conjTranspose_eq_conjTranspose_mul]
    ring
  simp_rw [hterm] at key
  have hpt : partialTraceA (∑ x, (d x : ℂ) • ω x) = gramFactor p d * (gramFactor p d)ᴴ := by
    rw [partialTraceA_sum]
    simp only [partialTraceA_smul, ω, Bridge.partialTraceA_kronMat, hσtr, one_smul]
    apply matrix_ext_words
    intro α α'
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      sum_fin_eq_sum_word, gramFactor, ofWords_apply, Z, Bridge.pureState, Matrix.of_apply,
      phaseVec, Equiv.symm_apply_apply, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsq : Real.sqrt (d x) * Real.sqrt (d x) = d x := Real.mul_self_sqrt (hd x).le
    have hsq' : ((Real.sqrt (d x) : ℝ) : ℂ) * ((Real.sqrt (d x) : ℝ) : ℂ) = (d x : ℂ) := by
      exact_mod_cast hsq
    push_cast
    linear_combination (↑(rootWord p α) * ↑(wordSgn α x) * ↑(rootWord p α') *
      ↑(wordSgn α' x) : ℂ) * hsq'.symm
  have hA : matEntropy (gramFactor p d * (gramFactor p d)ᴴ) =
      matEntropy (kernelState (1 - 2 * p) d) := by
    rw [Bridge.matEntropy_mul_conjTranspose_eq_conjTranspose_mul, gramFactor_conj_mul hp₀ hp₁]
  let e : Fin (4 ^ k) ≃ Fin (2 ^ k * 2 ^ k) := (environmentIndex k).symm.trans
    ((Equiv.prodComm _ _).trans ((Equiv.prodCongr (wordIndex k) (wordIndex k)).trans
      finProdFinEquiv))
  have hG : channelPowerCompApply (biasedPauli p q hp₀ hp₁ hq₀ hq₁) k ρ.mat =
      (∑ x, (d x : ℂ) • ω x).submatrix e e := by
    ext i j
    obtain ⟨⟨α, β⟩, rfl⟩ := (environmentIndex k).surjective i
    obtain ⟨⟨α', β'⟩, rfl⟩ := (environmentIndex k).surjective j
    rw [biasedPauli_power_compApply]
    simp only [Matrix.submatrix_apply, e, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.prodCongr_apply, Prod.map_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ω, kronMat_apply_finProd, hF,
      envFactor_mul_conj ρ S hS hd, Z, Bridge.pureState, Matrix.of_apply, phaseVec,
      Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hne : d u ≠ 0 := (hd u).ne'
    push_cast
    field_simp
  rw [hG]
  show _ ≤ matEntropy (((∑ x, (d x : ℂ) • ω x).submatrix e e :
    Matrix (Fin (4 ^ k)) (Fin (4 ^ k)) ℂ))
  rw [matEntropy_submatrix_equiv', ← hA, ← hpt]
  linarith

end Factorized

end InfoTheory.PaperProofs.QubitUnboundedHorizon
