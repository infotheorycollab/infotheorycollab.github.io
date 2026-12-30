import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktPairOptimality
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktSingleOptimality

/-! # Finite rational sign certificates for the actual chord kernels -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open RootExpression

@[simp] private theorem eval_one {n : ℕ} (z : Fin n → ℝ) : (1 : RootExpression n).value z = 1 := by
  change ((1 : ℚ) : ℝ) = 1
  norm_num
@[simp] private theorem eval_two {n : ℕ} (z : Fin n → ℝ) : (2 : RootExpression n).value z = 2 := by
  change ((2 : ℚ) : ℝ) = 2
  norm_num
@[simp] private theorem eval_three {n : ℕ} (z : Fin n → ℝ) : (3 : RootExpression n).value z = 3 := by
  change ((3 : ℚ) : ℝ) = 3
  norm_num
@[simp] private theorem eval_four {n : ℕ} (z : Fin n → ℝ) : (4 : RootExpression n).value z = 4 := by
  change ((4 : ℚ) : ℝ) = 4
  norm_num
@[simp] private theorem eval_nine {n : ℕ} (z : Fin n → ℝ) : (9 : RootExpression n).value z = 9 := by
  change ((9 : ℚ) : ℝ) = 9
  norm_num
@[simp] private theorem eval_sixteen {n : ℕ} (z : Fin n → ℝ) : (16 : RootExpression n).value z = 16 := by
  change ((16 : ℚ) : ℝ) = 16
  norm_num

def pairChordCoefficients (k : Fin 5) : RootExpression 5 :=
  let rL := RootExpression.coordinate 0
  let xL := RootExpression.coordinate 1
  let xR := RootExpression.coordinate 2
  let bR := RootExpression.coordinate 3
  let lam := RootExpression.coordinate 4
  let wL := (xR - 1 / 2) / (xR - xL)
  let wR := 1 - wL
  let uL := xL / rL
  let uB := 1 / (2 * bR)
  kktOddsCoefficientExpression ![xL, rL, xR, 1 - bR, bR]
    ![-wL * (1 - lam), 2 * wL * uL, wR * (1 + lam), uB * (1 - lam), -uB * (1 + lam)] k

private theorem pairChordCoefficients_value (cw : ChordWitness) (k : Fin 5) :
    (pairChordCoefficients k).value ![cw.rL, cw.xL, cw.xR, cw.bR, cw.lam] =
      kktOddsCoefficient cw.kktPairPriors cw.kktPairWeights k := by
  let z : Fin 5 → ℝ := ![cw.rL, cw.xL, cw.xR, cw.bR, cw.lam]
  change (pairChordCoefficients k).value z = _
  have hr : z 0 = cw.rL := rfl
  have hx : z 1 = cw.xL := rfl
  have hy : z 2 = cw.xR := rfl
  have hb : z 3 = cw.bR := rfl
  have hLam : z 4 = cw.lam := rfl
  unfold pairChordCoefficients
  rw [kktOddsCoefficientExpression_value]
  refine congrArg₂ (fun p w => kktOddsCoefficient p w k) ?_ ?_
  · funext i
    fin_cases i <;> simp [RootExpression.value, ChordWitness.kktPairPriors, hr, hx, hy, hb, hLam]
  · funext i
    fin_cases i <;> simp [RootExpression.value, ChordWitness.kktPairWeights, ChordWitness.wL,
      ChordWitness.wR, ChordWitness.uL1, ChordWitness.uB1, hr, hx, hy, hb, hLam]

def singleChordCoefficients (k : Fin 3) : RootExpression 3 :=
  let rL := RootExpression.coordinate 0
  let xL := RootExpression.coordinate 1
  let xR := RootExpression.coordinate 2
  let wL := (xR - 1 / 2) / (xR - xL)
  let wR := 1 - wL
  let uL := xL / rL
  kktSymmetricCoefficientExpression ![xL, rL, xR] ![-wL, 2 * wL * uL, wR] k

private theorem singleChordCoefficients_value (cw : ChordWitness) (k : Fin 3) :
    (singleChordCoefficients k).value ![cw.rL, cw.xL, cw.xR] =
      kktSymmetricCoefficient cw.kktSinglePriors cw.kktSingleWeights k := by
  let z : Fin 3 → ℝ := ![cw.rL, cw.xL, cw.xR]
  change (singleChordCoefficients k).value z = _
  have hr : z 0 = cw.rL := rfl
  have hx : z 1 = cw.xL := rfl
  have hy : z 2 = cw.xR := rfl
  unfold singleChordCoefficients
  rw [kktSymmetricCoefficientExpression_value]
  refine congrArg₂ (fun p w => kktSymmetricCoefficient p w k) ?_ ?_
  · funext i
    fin_cases i <;> simp [RootExpression.value, ChordWitness.kktSinglePriors, hr, hx, hy]
  · funext i
    fin_cases i <;> simp [RootExpression.value, ChordWitness.kktSingleWeights, ChordWitness.wL,
      ChordWitness.wR, ChordWitness.uL1, hr, hx, hy]

/-- The nonconstant coefficients and the three signs required by the pair
criterion, orientated so that every test is a strict positive bound. -/
def pairChordSignExpressions : Fin 7 → RootExpression 5 :=
  let c := pairChordCoefficients
  ![c 0, c 1, c 3, c 4,
    9 * c 0 + 3 * c 1 + c 2 + c 3 / 3 + c 4 / 9,
    - (c 0 + c 1 + c 2 + c 3 + c 4),
    c 0 / 9 + c 1 / 3 + c 2 + 3 * c 3 + 9 * c 4]

/-- The two coefficients and the two signs required by the single-auxiliary
criterion, orientated so that every test is a strict positive bound. -/
def singleChordSignExpressions : Fin 4 → RootExpression 3 :=
  let c := singleChordCoefficients
  let q := (3 / 16 : RootExpression 3)
  let r := (1 / 4 : RootExpression 3)
  ![-c 1, -c 2, c 0 + c 1 * q + c 2 * (q * q), -(c 0 + c 1 * r + c 2 * (r * r))]

theorem pairChord_signs_of_exact_intervals (cw : ChordWitness) (box : Fin 5 → RootInterval)
    (hz : ∀ i, (box i).Contains (![cw.rL, cw.xL, cw.xR, cw.bR, cw.lam] i))
    (hCert : ∀ j, positiveOnBox box (pairChordSignExpressions j) = true) :
    let c := kktOddsCoefficient cw.kktPairPriors cw.kktPairWeights
    let N := cw.kktPairOddsNumerator
    0 ≤ c 0 ∧ 0 ≤ c 1 ∧ 0 ≤ c 3 ∧ 0 ≤ c 4 ∧ 0 < N (1 / 4) ∧ N (1 / 2) < 0 ∧ 0 < N (3 / 4) := by
  intro c N
  have hs (j : Fin 7) := value_pos_of_positiveOnBox box (pairChordSignExpressions j) (hCert j) hz
  have h₀ : 0 < c 0 := by simpa [c, pairChordSignExpressions, pairChordCoefficients_value] using hs 0
  have h₁ : 0 < c 1 := by simpa [c, pairChordSignExpressions, pairChordCoefficients_value] using hs 1
  have h₃ : 0 < c 3 := by simpa [c, pairChordSignExpressions, pairChordCoefficients_value] using hs 2
  have h₄ : 0 < c 4 := by simpa [c, pairChordSignExpressions, pairChordCoefficients_value] using hs 3
  have hL : 0 < 9 * c 0 + 3 * c 1 + c 2 + c 3 / 3 + c 4 / 9 := by
    simpa [c, pairChordSignExpressions, pairChordCoefficients_value] using hs 4
  have hM : 0 < -(c 0 + c 1 + c 2 + c 3 + c 4) := by
    simpa [c, pairChordSignExpressions, pairChordCoefficients_value] using hs 5
  have hR : 0 < c 0 / 9 + c 1 / 3 + c 2 + 3 * c 3 + 9 * c 4 := by
    simpa [c, pairChordSignExpressions, pairChordCoefficients_value] using hs 6
  refine ⟨h₀.le, h₁.le, h₃.le, h₄.le, ?_, ?_, ?_⟩
  · have h := kktOddsNumerator_mul (c 0) (c 1) (c 2) (c 3) (c 4) (t := 1 / 4) (by norm_num)
    change N (1 / 4) * ((1 / 4 : ℝ) ^ 2 * (1 - 1 / 4) ^ 2) = _ at h
    norm_num at h
    linarith only [h, hL]
  · have h := kktOddsNumerator_mul (c 0) (c 1) (c 2) (c 3) (c 4) (t := 1 / 2) (by norm_num)
    change N (1 / 2) * ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) ^ 2) = _ at h
    norm_num at h
    linarith only [h, hM]
  · have h := kktOddsNumerator_mul (c 0) (c 1) (c 2) (c 3) (c 4) (t := 3 / 4) (by norm_num)
    change N (3 / 4) * ((3 / 4 : ℝ) ^ 2 * (1 - 3 / 4) ^ 2) = _ at h
    norm_num at h
    linarith only [h, hR]

theorem singleChord_signs_of_exact_intervals (cw : ChordWitness) (box : Fin 3 → RootInterval)
    (hz : ∀ i, (box i).Contains (![cw.rL, cw.xL, cw.xR] i))
    (hCert : ∀ j, positiveOnBox box (singleChordSignExpressions j) = true) :
    let c := kktSymmetricCoefficient cw.kktSinglePriors cw.kktSingleWeights
    let N := cw.kktSingleSymmetricNumerator
    c 1 < 0 ∧ c 2 ≤ 0 ∧ 0 < N (1 / 4) ∧ N (1 / 2) < 0 := by
  intro c N
  have hs (j : Fin 4) := value_pos_of_positiveOnBox box (singleChordSignExpressions j) (hCert j) hz
  have h₁ : 0 < -c 1 := by simpa [c, singleChordSignExpressions, singleChordCoefficients_value] using hs 0
  have h₂ : 0 < -c 2 := by simpa [c, singleChordSignExpressions, singleChordCoefficients_value] using hs 1
  have hL : 0 < c 0 + c 1 * (3 / 16) + c 2 * ((3 / 16) * (3 / 16)) := by
    simpa [c, singleChordSignExpressions, singleChordCoefficients_value] using hs 2
  have hM : 0 < -(c 0 + c 1 * (1 / 4) + c 2 * ((1 / 4) * (1 / 4))) := by
    simpa [c, singleChordSignExpressions, singleChordCoefficients_value] using hs 3
  refine ⟨neg_pos.mp h₁, (neg_pos.mp h₂).le, ?_, ?_⟩
  · change 0 < kktSymmetricNumerator (c 0) (c 1) (c 2) (1 / 4)
    norm_num [kktSymmetricNumerator] at hL ⊢
    linarith only [hL]
  · change kktSymmetricNumerator (c 0) (c 1) (c 2) (1 / 2) < 0
    norm_num [kktSymmetricNumerator] at hM ⊢
    linarith only [hM]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.pairChord_signs_of_exact_intervals,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.singleChord_signs_of_exact_intervals] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
