import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalEnclosures
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalBinaryPrecision

/-! # Certified rational inputs for the Bernstein LP and its dual grid -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Reward endpoint at the precision required for a Bernstein LP row. -/
def terminalRewardUpperFor [Nonempty X] [Nonempty Y] (ε : ℚ) (w : X → Y → ℚ)
    (d₁ : X → X → ℚ) (d₂ : Y → Y → ℚ) (lam : ℚ × ℚ) : ℚ :=
  terminalRewardUpper (binaryPrecision (ε / 64)) w d₁ d₂ lam

theorem terminalRewardUpperFor_spec [Nonempty X] [Nonempty Y] {ε : ℚ} (hε : 0 < ε)
    {w : X → Y → ℚ} {P : ProbDist (X × Y)} {a : ProbDist X} {b : ProbDist Y}
    (hw : ∀ x y, (w x y : ℝ) = likelihoodTable P a b x y)
    (d₁ : X → X → ℚ) (d₂ : Y → Y → ℚ) (lam : ℚ × ℚ) :
    let F := terminalReward P (fun x x' => (d₁ x x' : ℝ)) (fun y y' => (d₂ y y' : ℝ))
      (lam.1, lam.2) a b
    F ≤ (terminalRewardUpperFor ε w d₁ d₂ lam : ℝ) ∧
      (terminalRewardUpperFor ε w d₁ d₂ lam : ℝ) ≤ F + (ε : ℝ) / 16 := by
  let bits := binaryPrecision (ε / 64)
  have hwn (x : X) (y : Y) : 0 ≤ w x y := by
    have h : (0 : ℝ) ≤ (w x y : ℝ) := by
      rw [hw]
      exact likelihoodTable_nonneg P a b x y
    exact_mod_cast h
  have hmass : (∑ x, ∑ y, w x y) ≤ 1 := by
    have h : (((∑ x, ∑ y, w x y) : ℚ) : ℝ) ≤ 1 := by
      push_cast
      simp_rw [hw]
      exact totalMass_le_one P a b
    exact_mod_cast h
  have hprec := binaryPrecision_spec (tolerance := ε / 64) (by positivity)
  have hwidth : terminalRewardUpper bits w d₁ d₂ lam - terminalRewardLower bits w d₁ d₂ lam ≤ ε / 16 := by
    have hpow : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ bits := by positivity
    dsimp [bits] at hpow ⊢
    calc
      _ ≤ 4 * (∑ x, ∑ y, w x y) * (1 / 2 : ℚ) ^ binaryPrecision (ε / 64) :=
        terminalRewardEnclosure_width _ hwn d₁ d₂ lam
      _ ≤ 4 * (1 / 2 : ℚ) ^ binaryPrecision (ε / 64) := by
        simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℚ) ≤ 4)) hpow
      _ ≤ ε / 16 := by linarith
  let F := terminalReward P (fun x x' => (d₁ x x' : ℝ)) (fun y y' => (d₂ y y' : ℝ))
    (lam.1, lam.2) a b
  have hb := terminalRewardEnclosure_bounds bits hw d₁ d₂ lam
  have hwReal : (terminalRewardUpper bits w d₁ d₂ lam : ℝ) -
      (terminalRewardLower bits w d₁ d₂ lam : ℝ) ≤ (ε : ℝ) / 16 := by
    exact_mod_cast hwidth
  change F ≤ (terminalRewardUpper bits w d₁ d₂ lam : ℝ) ∧
    (terminalRewardUpper bits w d₁ d₂ lam : ℝ) ≤ F + (ε : ℝ) / 16
  exact ⟨hb.2, by linarith [hb.1]⟩

/-- Rational cut-set estimate at the precision required by the dual grid algorithm. -/
def cutSetApproximation (γ : ℚ) (p : X × Y → ℚ) : ℚ :=
  cutSetConstantUpper (binaryPrecision (γ / 32)) p

theorem cutSetApproximation_error [Nonempty X] [Nonempty Y] {γ : ℚ} (hγ : 0 < γ)
    {p : X × Y → ℚ} {P : ProbDist (X × Y)} (hp : ∀ z, (p z : ℝ) = P.pmf z) :
    |(cutSetApproximation γ p : ℝ) - cutSetConstant P| ≤ (γ : ℝ) / 8 := by
  let bits := binaryPrecision (γ / 32)
  have hpn (z : X × Y) : 0 ≤ p z := by
    have h : (0 : ℝ) ≤ (p z : ℝ) := by rw [hp]; exact P.nonneg z
    exact_mod_cast h
  have hpsum : ∑ z, p z = 1 := by
    have h : (((∑ z, p z) : ℚ) : ℝ) = 1 := by
      push_cast
      simp_rw [hp]
      exact P.sum_one
    exact_mod_cast h
  have hb := cutSetConstantEnclosure_bounds bits hp
  have hprec := binaryPrecision_spec (tolerance := γ / 32) (by positivity)
  have hwidth : cutSetConstantUpper bits p - cutSetConstantLower bits p ≤ γ / 8 :=
    (cutSetConstantEnclosure_width bits hpn hpsum).trans (by dsimp [bits]; linarith)
  have hwReal : (cutSetConstantUpper bits p : ℝ) -
      (cutSetConstantLower bits p : ℝ) ≤ (γ : ℝ) / 8 := by
    exact_mod_cast hwidth
  change |(cutSetConstantUpper bits p : ℝ) - cutSetConstant P| ≤ (γ : ℝ) / 8
  rw [abs_of_nonneg (sub_nonneg.mpr hb.2)]
  linarith [hb.1]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
