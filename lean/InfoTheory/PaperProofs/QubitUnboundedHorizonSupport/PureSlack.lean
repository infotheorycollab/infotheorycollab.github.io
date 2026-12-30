import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.Posterior
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.JointState
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.CitedInputs

/-!
# Proposition 2: pure-input slack of the two-matrix inequality

At the computational-basis input `|0^k⟩` the coherent information of `(Z_p ∘ X_q)^{⊗k}` is `0`,
while the right-hand side `S(B) - S(A) - L` of Lemma 2 is strictly positive: `B = D` (the output
is diagonal), `L = 0` (every reference state `τ_x` is pure), and `S(D) - S(A) > 0` because
`A = √D K √D` has diagonal `D` but is not diagonal (strict pinching inequality, cited).
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open QubitRepetition QubitUniformHorizonSharp Bridge

variable {k : ℕ}

/-- The column `|0^k⟩`. -/
def zeroCol (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin 1) ℂ :=
  Matrix.of fun i _ => if i = wordIndex k zeroW then 1 else 0

theorem zeroCol_norm : ∑ i, ∑ j, ‖zeroCol k i j‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single (wordIndex k zeroW)]
  · simp [zeroCol]
  · intro i _ hi
    simp [zeroCol, hi]
  · simp

/-- The pure input `|0^k⟩⟨0^k|`. -/
noncomputable def zeroState (k : ℕ) : DensityMatrix (2 ^ k) := factorState (zeroCol k) zeroCol_norm

theorem zeroState_apply (x y : Word k) :
    (zeroState k).mat (wordIndex k x) (wordIndex k y) = if x = zeroW ∧ y = zeroW then 1 else 0 := by
  show (zeroCol k * (zeroCol k)ᴴ) (wordIndex k x) (wordIndex k y) = _
  simp only [Matrix.mul_apply, conjTranspose_apply, zeroCol, Matrix.of_apply, Fin.sum_univ_one,
    EmbeddingLike.apply_eq_iff_eq]
  by_cases hx : x = zeroW <;> by_cases hy : y = zeroW <;> simp [hx, hy]

theorem xorW_eq_zeroW_iff (x β : Word k) : xorW x β = zeroW ↔ β = x := by
  constructor
  · intro h; funext i
    have := congrFun h i
    simp only [xorW, zeroW] at this
    cases hx : x i <;> cases hb : β i <;> simp_all
  · rintro rfl; funext i; simp [xorW, zeroW]

theorem flipMass_zeroState (q : ℝ) (x : Word k) :
    flipMass q (zeroState k).mat x = noiseWord q x := by
  unfold flipMass
  rw [Finset.sum_eq_single x]
  · rw [zeroState_apply, if_pos ⟨(xorW_eq_zeroW_iff x x).2 rfl, (xorW_eq_zeroW_iff x x).2 rfl⟩]
    simp
  · intro β _ hβ
    rw [zeroState_apply, if_neg (fun h => hβ ((xorW_eq_zeroW_iff x β).1 h.1))]
    simp
  · simp

/-- The coherent information at a pure input is `0`. -/
theorem coherentInfoN_zeroState (N : QuantumChannel 2 2) :
    coherentInfoN N k (zeroState k) = 0 := by
  rw [coherentInfoN_eq_famInfo N k _ (zeroCol k) rfl, famInfo_one_col]

section Slack

variable {p q : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 < q) (hq₁ : q < 1)

/-- The diagonal matrix `D = diag(d_x)`, `d_x = q^{|x|}(1-q)^{k-|x|}`. -/
noncomputable def zeroDiag (q : ℝ) (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  Matrix.diagonal (fun i => ((noiseWord q ((wordIndex k).symm i) : ℝ) : ℂ))

theorem zeroDiag_apply (x y : Word k) :
    zeroDiag q k (wordIndex k x) (wordIndex k y) = if x = y then (noiseWord q x : ℂ) else 0 := by
  unfold zeroDiag
  by_cases h : x = y
  · subst h; simp
  · rw [Matrix.diagonal_apply_ne _ ((wordIndex k).injective.ne h), if_neg h]

include hp₀ hp₁ hq₀ hq₁ in
/-- At `|0^k⟩` the output of `(Z_p ∘ X_q)^{⊗k}` is the diagonal `D`: `B = D`. -/
theorem output_zeroState :
    channelPowerApply (biasedPauli p q hp₀ hp₁ hq₀.le hq₁.le) k (zeroState k).mat = zeroDiag q k := by
  apply matrix_ext_words
  intro x y
  rw [QubitUnboundedHorizon.biasedPauli_power_apply, zeroDiag_apply]
  have hs : ∑ β, (noiseWord q β : ℂ) * (zeroState k).mat (wordIndex k (xorW x β))
      (wordIndex k (xorW y β)) = if x = y then (noiseWord q x : ℂ) else 0 := by
    rw [Finset.sum_eq_single x]
    · rw [zeroState_apply]
      by_cases h : x = y
      · subst h
        rw [if_pos ⟨(xorW_eq_zeroW_iff x x).2 rfl, (xorW_eq_zeroW_iff x x).2 rfl⟩]
        simp
      · have : ¬ xorW y x = zeroW := fun e => h ((xorW_eq_zeroW_iff y x).1 e)
        simp [h, this]
    · intro β _ hβ
      rw [zeroState_apply, if_neg (fun h => hβ ((xorW_eq_zeroW_iff x β).1 h.1))]
      simp
    · simp
  rw [hs]
  by_cases h : x = y
  · subst h; simp [kern_self]
  · simp [h]

include hq₀ hq₁ in
/-- The diagonal of `A = √D K √D` is `D`. -/
theorem kernelState_diag (s : ℝ) :
    Matrix.diagonal (fun i => kernelState s (noiseWord q (n := k)) i i) = zeroDiag q k := by
  unfold zeroDiag
  congr 1
  funext i
  obtain ⟨x, rfl⟩ := (wordIndex k).surjective i
  rw [kernelState, ofWords_apply, kern_self, Equiv.symm_apply_apply,
    Real.mul_self_sqrt (noiseWord_nonneg hq₀.le hq₁.le x)]
  simp

include hq₀ hq₁ in
theorem kernelState_trace (s : ℝ) : (kernelState s (noiseWord q (n := k))).trace = 1 := by
  rw [Matrix.trace, sum_fin_eq_sum_word]
  simp only [Matrix.diag, kernelState, ofWords_apply, kern_self, mul_one]
  have : ∀ x : Word k, ((Real.sqrt (noiseWord q x) * Real.sqrt (noiseWord q x) : ℝ) : ℂ) =
      ((noiseWord q x : ℝ) : ℂ) := fun x => by
    rw [Real.mul_self_sqrt (noiseWord_nonneg hq₀.le hq₁.le x)]
  simp_rw [this]
  rw [← Complex.ofReal_sum, sum_noiseWord, Complex.ofReal_one]

include hq₀ hq₁ in
/-- `A` is not diagonal when `k ≥ 1` and `s > 0`. -/
theorem kernelState_ne_zeroDiag (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    kernelState s (noiseWord q (n := k)) ≠ zeroDiag q k := by
  intro h
  set y₀ : Word k := Function.update zeroW ⟨0, hk⟩ true
  have hne : zeroW ≠ y₀ := by
    intro e
    have := congrFun e ⟨0, hk⟩
    simp [y₀, zeroW] at this
  have := congrFun (congrFun h (wordIndex k zeroW)) (wordIndex k y₀)
  rw [zeroDiag_apply, if_neg hne, kernelState, ofWords_apply, Complex.ofReal_eq_zero] at this
  have h1 := Real.sqrt_pos.2 (noiseWord_pos hq₀ hq₁ (zeroW : Word k))
  have h2 := Real.sqrt_pos.2 (noiseWord_pos hq₀ hq₁ y₀)
  have h3 : 0 < kern s zeroW y₀ := by unfold kern; positivity
  have : 0 < Real.sqrt (noiseWord q (zeroW : Word k)) * Real.sqrt (noiseWord q y₀) *
      kern s zeroW y₀ := by
    positivity
  linarith

include hq₀ hq₁ in
/-- At `|0^k⟩` every reference state `τ_x` is pure, so `L = 0`. -/
theorem tauState_zeroState_entropy (x : Word k) :
    vonNeumannEntropy (tauState hq₀ hq₁ (zeroState k) x) = 0 := by
  set ρ₀ := zeroState k
  have hdiag : ∀ y, diagP ρ₀ y = if y = zeroW then 1 else 0 := by
    intro y
    unfold diagP
    rw [zeroState_apply]
    by_cases hy : y = zeroW <;> simp [hy]
  have hxz : xorW x zeroW = x := by funext i; simp [xorW, zeroW]
  have hmat : (tauState hq₀ hq₁ ρ₀ x).mat = (pureState (unitVec ρ₀ zeroW) (unitVec_norm ρ₀ zeroW)).mat := by
    change ∑ y, (postW q ρ₀ x y : ℂ) • (pureState (unitVec ρ₀ y) (unitVec_norm ρ₀ y)).mat = _
    rw [Finset.sum_eq_single zeroW]
    · have : postW q ρ₀ x zeroW = 1 := by
        unfold postW
        rw [hdiag, if_pos rfl, hxz, flipMass_zeroState, mul_one,
          div_self (noiseWord_pos hq₀ hq₁ x).ne']
      rw [this]; simp
    · intro y _ hy
      have : postW q ρ₀ x y = 0 := by
        unfold postW; rw [hdiag, if_neg hy]; simp
      rw [this]; simp
    · simp
  rw [← matEntropy_eq_vonNeumannEntropy, hmat, matEntropy_eq_vonNeumannEntropy,
    vonNeumannEntropy_pure]

include hp₀ hp₁ hq₀ hq₁ in
/-- **Proposition 2** (pure-input slack). For `k ≥ 1`, `0 ≤ p < 1/2` and `0 < q < 1`, at the
pure input `|0^k⟩` the coherent information of `(Z_p ∘ X_q)^{⊗k}` vanishes, while the right-hand
side `S(B) - S(A) - L` of Lemma 2 is strictly positive. Here `B` is the output, `A = √D K √D`
with `d = (X_q^{⊗k} ρ)_{xx}` and `K_{xy} = (1-2p)^{d(x,y)}`, and `L = Σ_x d_x S(τ_x)`. Given the
strict pinching inequality (cited). -/
theorem pure_slack (hpin : PinchingStrict) (hp : p < 1 / 2) (hk : 0 < k) :
    coherentInfoN (biasedPauli p q hp₀ hp₁ hq₀.le hq₁.le) k (zeroState k) = 0 ∧
      0 < matEntropy (channelPowerApply (biasedPauli p q hp₀ hp₁ hq₀.le hq₁.le) k
            (zeroState k).mat) -
          matEntropy (kernelState (1 - 2 * p) (flipMass q (zeroState k).mat)) -
          ∑ x, flipMass q (zeroState k).mat x *
            vonNeumannEntropy (tauState hq₀ hq₁ (zeroState k) x) := by
  refine ⟨coherentInfoN_zeroState _, ?_⟩
  have hd : flipMass q (zeroState k).mat = noiseWord q (n := k) := funext (flipMass_zeroState q)
  have hL : ∑ x, flipMass q (zeroState k).mat x *
      vonNeumannEntropy (tauState hq₀ hq₁ (zeroState k) x) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [tauState_zeroState_entropy hq₀ hq₁ x, mul_zero]
  rw [hL, output_zeroState hp₀ hp₁ hq₀ hq₁, hd, sub_zero, sub_pos]
  set A := kernelState (1 - 2 * p) (noiseWord q (n := k))
  have hA := hpin (2 ^ k) A (kernelState_posSemidef hp₀ hp₁ _) (kernelState_trace hq₀ hq₁ _)
    (by rw [kernelState_diag hq₀ hq₁]; exact kernelState_ne_zeroDiag hq₀ hq₁ hk (by linarith))
  rwa [kernelState_diag hq₀ hq₁] at hA

end Slack

end InfoTheory.PaperProofs.QubitUnboundedHorizon
