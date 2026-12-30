import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalBayesEvaluation
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalTolerance

/-! # The rational reward computation used at a Bernstein grid point -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Execute both Bayes decoders and the entropy calculation for one grid point. -/
def rationalRewardEvaluation {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (bits : ℕ)
    (w : Fin k → Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) : RationalBayesEvaluation :=
  let e := residualEntropyEvaluation bits w
  let a := rationalBayesLoss1Evaluation hk w d₁
  let b := rationalBayesLoss2Evaluation hl w d₂
  let ma : AtanhArithmeticStep := ⟨.mul, lam.1, a.value⟩
  let sa : AtanhArithmeticStep := ⟨.sub, e.1, ma.value⟩
  let mb : AtanhArithmeticStep := ⟨.mul, lam.2, b.value⟩
  let sb : AtanhArithmeticStep := ⟨.sub, sa.value, mb.value⟩
  ⟨sb.value, sb :: mb :: sa :: ma :: e.2 ++ a.arithmetic ++ b.arithmetic,
    a.comparisons ++ b.comparisons⟩

theorem rationalRewardEvaluation_value {k l : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 0 < k) (hl : 0 < l) (bits : ℕ) (w : Fin k → Fin l → ℚ)
    (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ) (lam : ℚ × ℚ) :
    (rationalRewardEvaluation hk hl bits w d₁ d₂ lam).value =
      terminalRewardUpper bits w d₁ d₂ lam := by
  simp only [rationalRewardEvaluation, AtanhArithmeticStep.value, AtanhOperation.eval,
    residualEntropyEvaluation_value, (rationalBayesLoss1Evaluation_spec hk w d₁).1,
    (rationalBayesLoss2Evaluation_spec hl w d₂).1, terminalRewardUpper]

theorem rationalRewardEvaluation_counts {k l : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 0 < k) (hl : 0 < l) (bits : ℕ) (w : Fin k → Fin l → ℚ)
    (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ) (lam : ℚ × ℚ) :
    (rationalRewardEvaluation hk hl bits w d₁ d₂ lam).arithmetic.length ≤
      rationalEntropyArithmeticBudget k l bits + l * ((k + 1) * (2 * k) + 1) +
        k * ((l + 1) * (2 * l) + 1) + 4 ∧
    (rationalRewardEvaluation hk hl bits w d₁ d₂ lam).comparisons.length = l * k + k * l := by
  have he := residualEntropyEvaluation_length bits w
  have h₁ := (rationalBayesLoss1Evaluation_spec hk w d₁).2
  have h₂ := (rationalBayesLoss2Evaluation_spec hl w d₂).2
  simp only [rationalRewardEvaluation, List.length_cons, List.length_append,
    h₁.1, h₁.2, h₂.1, h₂.2, and_true]
  omega

theorem rationalRewardEvaluation_for {k l : ℕ} [Nonempty (Fin k)] [Nonempty (Fin l)]
    (hk : 0 < k) (hl : 0 < l) (ε : ℚ) (w : Fin k → Fin l → ℚ)
    (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ) (lam : ℚ × ℚ) :
    (rationalRewardEvaluation hk hl (binaryPrecision (ε / 64)) w d₁ d₂ lam).value =
      terminalRewardUpperFor ε w d₁ d₂ lam :=
  rationalRewardEvaluation_value hk hl _ w d₁ d₂ lam

def rationalRewardTraceHeight (k l bits B : ℕ) : ℕ :=
  residualEntropyTraceHeight k l bits B + terminalRewardHeight k l bits B +
    (k + l) * (2 * B + 1) + B + 2

/-- Every operand of the reward's arithmetic and comparison instructions is
bounded in terms of alphabet sizes, precision and input height. -/
theorem rationalRewardEvaluation_inputsFit {k l B : ℕ} (hk : 0 < k) (hl : 0 < l) (bits : ℕ)
    (w : Fin k → Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) (hw : ∀ x y, BernsteinRatHeight (w x y) B)
    (hd₁ : ∀ x x', BernsteinRatHeight (d₁ x x') B)
    (hd₂ : ∀ y y', BernsteinRatHeight (d₂ y y') B)
    (hl₁ : BernsteinRatHeight lam.1 B) (hl₂ : BernsteinRatHeight lam.2 B) :
    let r := rationalRewardEvaluation hk hl bits w d₁ d₂ lam
    let C := rationalRewardTraceHeight k l bits B
    (∀ s ∈ r.arithmetic, s.InputsFit C) ∧
      (∀ p ∈ r.comparisons, BernsteinRatHeight p.1 C ∧ BernsteinRatHeight p.2 C) := by
  let C := rationalRewardTraceHeight k l bits B
  have hE : BernsteinRatHeight (residualEntropyEvaluation bits w).1 (residualEntropyHeight k l bits B) := by
    rw [residualEntropyEvaluation_value]
    simpa only [Fintype.card_fin] using residualEntropyUpper_height bits hw
  obtain ⟨h₁, ha₁, hc₁⟩ := rationalBayesLoss1Evaluation_height hk w d₁ hw hd₁
  obtain ⟨h₂, ha₂, hc₂⟩ := rationalBayesLoss2Evaluation_height hl w d₂ hw hd₂
  have h₁p := hl₁.mul h₁
  have h₂p := hl₂.mul h₂
  have hpart := hE.sub h₁p
  have hwidths :
      residualEntropyTraceHeight k l bits B ≤ C ∧
      residualEntropyHeight k l bits B ≤ C ∧
      k * (2 * B + 1) + B + l * (k * (2 * B + 1) + 1) ≤ C ∧
      l * (2 * B + 1) + B + k * (l * (2 * B + 1) + 1) ≤ C := by
    dsimp [C, rationalRewardTraceHeight, terminalRewardHeight]
    rw [Nat.add_mul]
    omega
  have hB : B ≤ C := by dsimp [C, rationalRewardTraceHeight]; omega
  have hC₁ : B + l * (k * (2 * B + 1) + 1) ≤ C := by
    dsimp [C, rationalRewardTraceHeight, terminalRewardHeight]
    omega
  have hC₂ : B + k * (l * (2 * B + 1) + 1) ≤ C := by
    dsimp [C, rationalRewardTraceHeight, terminalRewardHeight]
    omega
  have hCpart : residualEntropyHeight k l bits B +
      (B + l * (k * (2 * B + 1) + 1)) + 1 ≤ C := by
    dsimp [C, rationalRewardTraceHeight, terminalRewardHeight]
    omega
  constructor
  · intro s hs
    simp only [rationalRewardEvaluation, List.mem_cons, List.mem_append, or_assoc] at hs
    rcases hs with rfl | rfl | rfl | rfl | hs | hs | hs
    · exact ⟨hpart.mono hCpart, h₂p.mono hC₂⟩
    · exact ⟨hl₂.mono hB, h₂.mono (by omega)⟩
    · exact ⟨hE.mono hwidths.2.1, h₁p.mono hC₁⟩
    · exact ⟨hl₁.mono hB, h₁.mono (by omega)⟩
    · exact (residualEntropyEvaluation_inputsFit bits w hw s hs).mono hwidths.1
    · exact (ha₁ s hs).mono hwidths.2.2.1
    · exact (ha₂ s hs).mono hwidths.2.2.2
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨(hc₁ p hp).1.mono hwidths.2.2.1, (hc₁ p hp).2.mono hwidths.2.2.1⟩
    · exact ⟨(hc₂ p hp).1.mono hwidths.2.2.2, (hc₂ p hp).2.mono hwidths.2.2.2⟩

theorem rationalRewardTraceHeight_mono {k l B i j : ℕ} (h : i ≤ j) :
    rationalRewardTraceHeight k l i B ≤ rationalRewardTraceHeight k l j B := by
  unfold rationalRewardTraceHeight residualEntropyTraceHeight terminalRewardHeight
    residualEntropyHeight rationalLog2TraceHeight atanhTraceHeight atanhTermHeight
  dsimp only
  gcongr

theorem rationalRewardEvaluation_for_inputsFit {k l B : ℕ} (hk : 0 < k) (hl : 0 < l)
    (ε : ℚ) (hε : 0 < ε) (hεB : BernsteinRatHeight ε B)
    (w : Fin k → Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) (hw : ∀ x y, BernsteinRatHeight (w x y) B)
    (hd₁ : ∀ x x', BernsteinRatHeight (d₁ x x') B)
    (hd₂ : ∀ y y', BernsteinRatHeight (d₂ y y') B)
    (hl₁ : BernsteinRatHeight lam.1 B) (hl₂ : BernsteinRatHeight lam.2 B) :
    let r := rationalRewardEvaluation hk hl (binaryPrecision (ε / 64)) w d₁ d₂ lam
    let C := rationalRewardTraceHeight k l (B + 6) B
    (∀ s ∈ r.arithmetic, s.InputsFit C) ∧
      (∀ p ∈ r.comparisons, BernsteinRatHeight p.1 C ∧ BernsteinRatHeight p.2 C) := by
  have h64 : BernsteinRatHeight (64 : ℚ) 6 :=
    BernsteinRatHeight.natCast (n := 64) (B := 6) (by decide)
  have hp := binaryPrecision_bound (by positivity : 0 < ε / 64) (hεB.div h64).2
  have hC := rationalRewardTraceHeight_mono (k := k) (l := l) (B := B) hp
  obtain ⟨ha, hc⟩ := rationalRewardEvaluation_inputsFit hk hl _ w d₁ d₂ lam hw hd₁ hd₂ hl₁ hl₂
  exact ⟨fun s hs => (ha s hs).mono hC,
    fun p hp => ⟨(hc p hp).1.mono hC, (hc p hp).2.mono hC⟩⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
