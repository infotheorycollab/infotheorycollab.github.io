import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktOddsCoefficients

/-! # The analytic global minimum criterion for a pair of auxiliaries -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst marginalSnd)

def ChordWitness.kktPairPriors (cw : ChordWitness) : Fin 5 → ℝ :=
  ![cw.xL, cw.rL, cw.xR, 1 - cw.bR, cw.bR]

noncomputable def ChordWitness.kktPairWeights (cw : ChordWitness) : Fin 5 → ℝ :=
  ![-cw.wL * (1 - cw.lam), 2 * cw.wL * cw.uL1, cw.wR * (1 + cw.lam),
    cw.uB1 * (1 - cw.lam), -cw.uB1 * (1 + cw.lam)]

noncomputable def ChordWitness.kktPairOddsNumerator (cw : ChordWitness) : ℝ → ℝ :=
  let c := kktOddsCoefficient cw.kktPairPriors cw.kktPairWeights
  kktOddsNumerator (c 0) (c 1) (c 2) (c 3) (c 4)

private theorem ChordWitness.kktPairPriors_mem (cw : ChordWitness) (i : Fin 5) :
    cw.kktPairPriors i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i
  · change cw.xL ∈ Set.Icc (0 : ℝ) 1
    exact ⟨cw.hxL0.le, by linarith [cw.hxL_lt]⟩
  · change cw.rL ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by linarith [cw.hrL_gt], cw.hrL_lt.le.trans cw.hxR_lt.le⟩
  · change cw.xR ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by linarith [cw.hrL_gt, cw.hrL_lt], cw.hxR_lt.le⟩
  · change 1 - cw.bR ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by linarith [cw.hbR_lt], by linarith [cw.hbR_gt]⟩
  · change cw.bR ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by linarith [cw.hbR_gt], cw.hbR_lt.le⟩

private theorem ChordWitness.scalarKktPairKernel_eq (cw : ChordWitness) :
    scalarKktKernel cw.kktPairPriors cw.kktPairWeights = fun t => cw.ell1 t (1 - t) := by
  funext t
  simp [scalarKktKernel, ChordWitness.kktPairPriors, ChordWitness.kktPairWeights, ChordWitness.ell1,
    Fin.sum_univ_succ]
  ring

/-- Four coefficient signs and three point signs give unique optimality over
all Blackwell pairs, provided the two exact chord envelopes have been checked. -/
theorem ChordWitness.bssc_FGK_unique_of_odds_signs (cw : ChordWitness)
    {g₀ g₁ : ℝ} (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1) (hne : g₀ ≠ g₁)
    (hRowL : 3 * g₀ < g₁) (hRowR : 2 < 3 * g₁ - g₀)
    (hRoot : FGKStationarity cw.lam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0)
    (hEnvelope : ExactAuxiliaryChordChecks cw (auxiliaryInfo g₀ g₁)) :
    let c := kktOddsCoefficient cw.kktPairPriors cw.kktPairWeights
    let N := cw.kktPairOddsNumerator
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁ ⟨h₀.1.le, h₀.2.le⟩ ⟨h₁.1.le, h₁.2.le⟩)
    let ρ := ν.reindex (tauBoolVecEquiv 1)
    let W := bcPower binarySkewSymmetricBC 1
    let F := fun μ σ => funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo cw.lam μ σ ProbDist.uniform
    0 ≤ c 0 → 0 ≤ c 1 → 0 ≤ c 3 → 0 ≤ c 4 → 0 < N (1 / 4) → N (1 / 2) < 0 → 0 < N (3 / 4) →
    (∀ μ σ, F ν ρ ≤ F μ σ) ∧ ∀ μ σ, F μ σ = F ν ρ → μ = ν ∧ σ = ρ := by
  intro c N ν ρ W F hc₀ hc₁ hc₃ hc₄ hL hM hR
  let a := g₀ / (g₀ + g₁)
  let b := (1 - g₀) / (2 - g₀ - g₁)
  have hA : 0 < g₀ + g₁ := add_pos h₀.1 h₁.1
  have hB : 0 < 2 - g₀ - g₁ := by linarith [h₀.2, h₁.2]
  have ha : a ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨div_pos h₀.1 hA, (div_lt_iff₀ hA).mpr (by linarith)⟩
  have hb : b ∈ Set.Ioo (3 / 4 : ℝ) 1 :=
    ⟨(lt_div_iff₀ hB).mpr (by linarith), (div_lt_iff₀ hB).mpr (by linarith [h₁.2])⟩
  obtain ⟨k₀, hk₀, k₁, hk₁, hFirst, hMiddle, hLast⟩ :=
    scalarKktCurvatureSum_sign_switches_of_odds cw.kktPairPriors cw.kktPairWeights cw.kktPairPriors_mem
      hc₀ hc₁ hc₃ hc₄ hL hM hR
  obtain ⟨m, d, he₀, he₁, hD₀, hD₁⟩ := cw.kktMirror_scalar_tangencies_of_stationarity h₀ h₁ hRoot
  have he₀' : scalarKktKernel cw.kktPairPriors cw.kktPairWeights a = d + m * a := by
    rw [cw.scalarKktPairKernel_eq]
    exact he₀
  have he₁' : scalarKktKernel cw.kktPairPriors cw.kktPairWeights b = d + m * b := by
    rw [cw.scalarKktPairKernel_eq]
    exact he₁
  rw [← cw.scalarKktPairKernel_eq] at hD₀ hD₁
  obtain ⟨hGe, hStrict⟩ := scalarKktKernel_strict_minorant_of_two_switches cw.kktPairPriors cw.kktPairWeights
    cw.kktPairPriors_mem (hk₀.2.le.trans hk₁.1.le) (a := a) (b := b)
    ⟨ha.1, ha.2.trans hk₀.1⟩ ⟨hk₁.2.trans hb.1, hb.2⟩ he₀' he₁' hD₀ hD₁ hFirst hMiddle hLast
  rw [cw.scalarKktPairKernel_eq] at hGe hStrict
  apply cw.bssc_FGK_unique_of_actual_binary_contacts (lam₀ := m + d) (lam₁ := d) h₀ h₁ hne hGe hStrict
  · change cw.ell1 a (1 - a) = (m + d) * a + d * (1 - a)
    calc cw.ell1 a (1 - a) = d + m * a := he₀
      _ = _ := by ring
  · change cw.ell1 b (1 - b) = (m + d) * b + d * (1 - b)
    calc cw.ell1 b (1 - b) = d + m * b := he₁
      _ = _ := by ring
  · exact cw.bssc_FGK_attains_chord_of_scalar_checks g₀ g₁ ⟨h₀.1.le, h₀.2.le⟩ ⟨h₁.1.le, h₁.2.le⟩ hEnvelope

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let axioms ← Lean.collectAxioms ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.bssc_FGK_unique_of_odds_signs
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "The analytic FGK uniqueness theorem depends on disallowed axioms: {extra}"
