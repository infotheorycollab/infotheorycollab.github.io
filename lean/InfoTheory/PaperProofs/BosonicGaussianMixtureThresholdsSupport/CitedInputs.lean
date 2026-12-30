import InfoTheory.PaperProofs.BosonicGaussianMixtureThresholdsSupport.QuantumObjects

/-! Published theorems used as named hypotheses (never as axioms), stated for general states,
followed by the intended statements of the paper's main results. The definitions below assert
nothing. The final section proves instances showing the hypotheses are not vacuous. -/

namespace InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace

noncomputable section

/-! ### Cited theorems -/

/-- `G_s(x) = 2^s / ((x+1)^s - (x-1)^s)`. -/
def plG (s x : ℝ) : ℝ := 2 ^ s / ((x + 1) ^ s - (x - 1) ^ s)

/-- `Λ_s(x) = ((x+1)^s + (x-1)^s) / ((x+1)^s - (x-1)^s)`. -/
def plLambda (s x : ℝ) : ℝ := ((x + 1) ^ s + (x - 1) ^ s) / ((x + 1) ^ s - (x - 1) ^ s)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Covariance with symplectic matrix `S` and symplectic spectrum `α`. -/
def williamson (S : Matrix (n ⊕ n) (n ⊕ n) ℝ) (α : n → ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  S * Matrix.diagonal (Sum.elim α α) * Sᵀ

/-- The matrix `Σ_s` of the overlap formula. -/
def plSigma (s : ℝ) (S S' : Matrix (n ⊕ n) (n ⊕ n) ℝ) (α β : n → ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  williamson S (fun i => plLambda s (α i)) + williamson S' (fun i => plLambda (1 - s) (β i))

/-- Pirandola and Lloyd, Phys. Rev. A 78, 012331 (2008), arXiv:0806.1625, Theorem 2. -/
def GaussianOverlapFormula (n : Type*) [Fintype n] [DecidableEq n] : Prop :=
  ∀ (ρ σ : DensityOp (ModeSpace n)) (μ μ' : n ⊕ n → ℝ) (S S' : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (α β : n → ℝ) (s : ℝ), 0 < s → s < 1 → IsSymplectic S → IsSymplectic S' →
    (∀ i, 1 ≤ α i) → (∀ i, 1 ≤ β i) →
    IsGaussian ρ μ (williamson S α) → IsGaussian σ μ' (williamson S' β) →
    powerOverlap s ρ σ = ENNReal.ofReal
      (2 ^ Fintype.card n * (∏ i, plG s (α i) * plG (1 - s) (β i))
        / √(plSigma s S S' α β).det
        * Real.exp (-((μ - μ') ⬝ᵥ ((plSigma s S S' α β)⁻¹ *ᵥ (μ - μ'))) / 2))

/-- Powers and Størmer, Commun. Math. Phys. 16, 1 (1970), Lemma 4.1, in its state discrimination
form with priors; the symmetric point of the quantum Chernoff bound, on any Hilbert space. -/
def BinaryErrorBound (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop :=
  ∀ (p : Prior 2) (ρ : Fin 2 → DensityOp H),
    ENNReal.ofReal (1 - guessProb p ρ) ≤
      ENNReal.ofReal √(p.w 0 * p.w 1) * powerOverlap (1 / 2) (ρ 0) (ρ 1)

/-- Furrer, Åberg and Renner, Commun. Math. Phys. 306, 165 (2011), arXiv:1004.1386: the
conditional min-entropy of a finite classical register is `-log₂` of the guessing probability,
and it is a lower bound for the conditional von Neumann entropy. -/
def MinEntropyBound (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop :=
  ∀ (r : ℕ) (p : Prior r) (ρ : Fin r → DensityOp H), (∀ i, entropyE (ρ i).op ≠ ⊤) →
    entropyE (avgOp p fun i => (ρ i).op) ≠ ⊤ →
    -Real.logb 2 (guessProb p ρ) ≤ condEntropy p fun i => (ρ i).op

/-! ### Intended statements of the two headline theorems -/

/-- Theorem 2: two pure Gaussian states, equal weights, positive coherent information. -/
def BinaryAchievability (T : Channel) (hT : T.Valid) : Prop :=
  ¬ T.AboveThreshold → ∃ (p : Prior 2) (ψ : Fin 2 → ModeSpace Unit) (hψ : ∀ i, ‖ψ i‖ = 1)
    (μ : Fin 2 → Unit ⊕ Unit → ℝ) (V : Fin 2 → Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ),
    (∀ i, IsGaussian (pureState (ψ i) (hψ i)) (μ i) (V i)) ∧
    entropyE (bobOut Unit T hT (avgOp p fun i => (pureState (ψ i) (hψ i)).op)) ≠ ⊤ ∧
    entropyE (eveOut Unit T hT (avgOp p fun i => (pureState (ψ i) (hψ i)).op)) ≠ ⊤ ∧
    0 < coherentInfo Unit T hT (avgOp p fun i => (pureState (ψ i) (hψ i)).op)

/-- Theorem 1(b): widely separated finite mixtures of pure Gaussian states on any number of
modes, with squeezing at most `S`, have negative coherent information above threshold. -/
def MixtureConverse (T : Channel) (hT : T.Valid) : Prop :=
  T.AboveThreshold → ∃ c : ℝ, 0 < c ∧ ∀ (m r : ℕ) (p : Prior r)
    (ψ : Fin r → ModeSpace (Fin m)) (hψ : ∀ i, ‖ψ i‖ = 1) (μ : Fin r → Fin m ⊕ Fin m → ℝ)
    (V : Fin r → Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) (S : ℝ), 2 ≤ r → 1 ≤ S →
    (∀ i, IsGaussian (pureState (ψ i) (hψ i)) (μ i) (V i)) →
    (∀ i, (S • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) - V i).PosSemidef) →
    (∀ i j k, i ≠ j →
      c * S ^ 11 * (m + Real.log (1 / p.w k)) ≤ (μ i - μ j) ⬝ᵥ (μ i - μ j)) →
    coherentInfo (Fin m) T hT (avgOp p fun i => (pureState (ψ i) (hψ i)).op) < 0

/-! ### Proved instances -/

section Instances

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pureState_rpow (ψ : H) (hψ : ‖ψ‖ = 1) {t : ℝ} (ht : 0 < t) :
    (pureState ψ hψ).op ^ t = (pureState ψ hψ).op := by
  have hp := rankOne_isStarProjection hψ
  have hspec := (isIdempotentElem_iff_spectrum_subset ℝ _ hp.isSelfAdjoint).mp hp.isIdempotentElem
  rw [CFC.rpow_eq_cfc_real (pureState ψ hψ).nonneg]
  conv_rhs => rw [← cfc_id ℝ (pureState ψ hψ).op hp.isSelfAdjoint]
  refine cfc_congr fun x hx => ?_
  rcases hspec hx with h | h
  · simp [h, Real.zero_rpow ht.ne']
  · rw [Set.mem_singleton_iff] at h; simp [h]

/-- The overlap functional of a pure state with itself is one. -/
theorem powerOverlap_pureState_self (ψ : H) (hψ : ‖ψ‖ = 1) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    powerOverlap s (pureState ψ hψ) (pureState ψ hψ) = 1 := by
  have hp := (rankOne_isStarProjection hψ).isIdempotentElem
  unfold powerOverlap
  rw [pureState_rpow ψ hψ (by linarith : 0 < s / 2), pureState_rpow ψ hψ (by linarith : 0 < 1 - s)]
  change posTrace (InnerProductSpace.rankOne ℂ ψ ψ * InnerProductSpace.rankOne ℂ ψ ψ *
    InnerProductSpace.rankOne ℂ ψ ψ) = 1
  rw [hp.eq, hp.eq, posTrace_rankOne hψ]

/-- The right side of the overlap formula also equals one at coincident vacuum covariances. -/
theorem overlap_formula_vacuum {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    (2 : ℝ) ^ Fintype.card n * (∏ _i : n, plG s 1 * plG (1 - s) 1)
      / √(plSigma s (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) 1 (fun _ => 1) (fun _ => 1)).det = 1 := by
  have e1 : ((1 : ℝ) - 1) ^ s = 0 := by rw [sub_self, Real.zero_rpow h0.ne']
  have e2 : ((1 : ℝ) - 1) ^ (1 - s) = 0 := by rw [sub_self, Real.zero_rpow (by linarith)]
  have p1 : (0 : ℝ) < 2 ^ s := by positivity
  have p2 : (0 : ℝ) < 2 ^ (1 - s) := by positivity
  have g1 : plG s 1 = 1 := by unfold plG; rw [e1]; norm_num; exact p1.ne'
  have g2 : plG (1 - s) 1 = 1 := by unfold plG; rw [e2]; norm_num; exact p2.ne'
  have l1 : plLambda s 1 = 1 := by unfold plLambda; rw [e1]; norm_num; exact p1.ne'
  have l2 : plLambda (1 - s) 1 = 1 := by unfold plLambda; rw [e2]; norm_num; exact p2.ne'
  have hS : plSigma s (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) 1 (fun _ => 1) (fun _ => 1)
      = Matrix.diagonal fun _ => (2 : ℝ) := by
    unfold plSigma williamson
    simp only [l1, l2, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    rcases i with i | i <;> norm_num
  rw [hS, Matrix.det_diagonal, g1, g2]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_sum, mul_one, one_pow]
  rw [pow_add, Real.sqrt_mul_self (by positivity), div_self (by positivity)]

end Instances

/-- The conclusion of the cited overlap formula holds for a pure Gaussian state of vacuum
covariance against itself, with no hypothesis assumed. -/
theorem gaussianOverlapFormula_instance (ψ : ModeSpace n) (hψ : ‖ψ‖ = 1) {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) (μ : n ⊕ n → ℝ) :
    powerOverlap s (pureState ψ hψ) (pureState ψ hψ) = ENNReal.ofReal
      (2 ^ Fintype.card n * (∏ _i : n, plG s 1 * plG (1 - s) 1)
        / √(plSigma s (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) 1 (fun _ => 1) (fun _ => 1)).det
        * Real.exp (-((μ - μ) ⬝ᵥ ((plSigma s (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) 1
          (fun _ => 1) (fun _ => 1))⁻¹ *ᵥ (μ - μ))) / 2)) := by
  rw [powerOverlap_pureState_self ψ hψ h0 h1, overlap_formula_vacuum h0 h1]
  simp

end
end InfoTheory.PaperProofs.BosonicGaussianMixtureThresholds
