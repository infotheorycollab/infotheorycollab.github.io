import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.OrderTwoCriteria
import Mathlib.Data.Fin.VecNotation

open Set

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

structure PeakRateRow where
  q : ℕ
  left : ℝ
  right : ℝ
  peak : ℝ
  tilt : ℝ
  gain : ℝ

/-- The printed outer intervals and peak certificates of Theorem 1. -/
noncomputable def peakRateRow : Fin 5 → PeakRateRow :=
  ![⟨41, 430/1000, 472/1000, 451/1000, 84/100000, 268/10^10⟩,
    ⟨42, 387/1000, 526/1000, 456/1000, 914/100000, 312/10^8⟩,
    ⟨43, 366/1000, 558/1000, 461/1000, 1722/100000, 110/10^7⟩,
    ⟨44, 351/1000, 583/1000, 466/1000, 2506/100000, 232/10^7⟩,
    ⟨45, 340/1000, 604/1000, 471/1000, 3268/100000, 391/10^7⟩]

noncomputable def orderTwoAverageConditionalEntropy (q : ℕ) (t : ℝ) : ℝ :=
  ((1 - t) * Real.log (((50 - q : ℕ) : ℝ) / (1 - t)) + t * Real.log (2352 / t)) / q

/-- The analytic implications of the printed endpoint and peak
certificates, given the order-two construction's rate criterion. -/
theorem peakRateRow_bounds (i : Fin 5) :
    let row := peakRateRow i
    let q := row.q
    let t : ℝ := 95/1000
    let h := orderTwoAverageConditionalEntropy q t
    let a₀ := orderTwoCriticalDegree q h
    let b := firstPrefixMass q t
    let c := fullJetMass q t
    let phase (δ Δ θ : ℝ) := Δ * Real.log q * (1 + θ / Real.log 49) +
      laplacePhase (a₀ δ) (b δ) (c δ) θ
    (∀ δ ∈ Ioo 0 (1 - 1 / (q : ℝ)), ∀ Δ θ : ℝ, 0 < Δ → 0 < θ →
      a₀ δ + Δ * (Real.log q / Real.log 49) ∈ Ioo (1/3) 2 → phase δ Δ θ < 0 →
      qaryGvRate q δ + Δ ≤ floorCodeRate q δ) →
    (∀ δ ∈ Icc row.left row.right, b δ ≤ 1 ∧ 0 ≤ c δ ∧ c δ ≤ b δ) →
    1 / 3 < a₀ row.right → a₀ row.left < 2 →
    phase row.left (1 / 10^11) (1 / 10^5) < 0 →
    phase row.right (1 / 10^11) (1 / 10^5) < 0 →
    a₀ row.peak + row.gain * (Real.log q / Real.log 49) ∈ Ioo (1/3) 2 →
    phase row.peak row.gain row.tilt < 0 →
    (∀ δ ∈ Icc row.left row.right, qaryGvRate q δ < floorCodeRate q δ) ∧
      qaryGvRate q row.peak + row.gain ≤ floorCodeRate q row.peak := by
  dsimp only
  intro hcriterion hmass hA₁ hA₂ hleft hright hpeak hpeakNeg
  let row := peakRateRow i
  let q := row.q
  let t : ℝ := 95/1000
  let h := orderTwoAverageConditionalEntropy q t
  let a₀ := orderTwoCriticalDegree q h
  let b := firstPrefixMass q t
  let c := fullJetMass q t
  have hq : 2 ≤ q := by fin_cases i <;> norm_num [q, row, peakRateRow]
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlo : row.left ∈ Ioo 0 (1 - 1 / (q : ℝ)) := by
    fin_cases i <;> norm_num [q, row, peakRateRow]
  have hhi : row.right ∈ Ioo 0 (1 - 1 / (q : ℝ)) := by
    fin_cases i <;> norm_num [q, row, peakRateRow]
  have hinterval : row.left ≤ row.right := by fin_cases i <;> norm_num [row, peakRateRow]
  have hdPeak : row.peak ∈ Ioo 0 (1 - 1 / (q : ℝ)) := by
    fin_cases i <;> norm_num [q, row, peakRateRow]
  have hgain : 0 < row.gain := by fin_cases i <;> norm_num [row, peakRateRow]
  have hθPeak : 0 < row.tilt := by fin_cases i <;> norm_num [row, peakRateRow]
  have hpos : 0 ≤ (1 / 10^11 : ℝ) * Real.log q * (1 + (1 / 10^5 : ℝ) / Real.log 49) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_pos hq').le)
      (add_nonneg zero_le_one (div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le))
  have hleftDrift : a₀ row.left < b row.left + (49/48) * c row.left := by
    obtain ⟨hb, hc, hcb⟩ := hmass row.left ⟨le_rfl, hinterval⟩
    exact orderTwoDrift_of_negativePhase hb hc hcb (show (0 : ℝ) < 1/10^5 by norm_num)
      (lt_of_le_of_lt (le_add_of_nonneg_left hpos) hleft)
  have hrightDrift : a₀ row.right < b row.right + (49/48) * c row.right := by
    obtain ⟨hb, hc, hcb⟩ := hmass row.right ⟨hinterval, le_rfl⟩
    exact orderTwoDrift_of_negativePhase hb hc hcb (show (0 : ℝ) < 1/10^5 by norm_num)
      (lt_of_le_of_lt (le_add_of_nonneg_left hpos) hright)
  exact ⟨orderTwoInterval_from_endpointDrifts hq hlo hhi hA₁ hA₂ hleftDrift hrightDrift hcriterion,
    hcriterion row.peak hdPeak row.gain row.tilt hgain hθPeak hpeak hpeakNeg⟩

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
