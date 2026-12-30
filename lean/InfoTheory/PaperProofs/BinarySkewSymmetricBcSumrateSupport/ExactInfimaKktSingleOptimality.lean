import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktSymmetricCoefficients

/-! # The analytic global minimum criterion for one auxiliary -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst marginalSnd)

def ChordWitness.kktSinglePriors (cw : ChordWitness) : Fin 3 → ℝ := ![cw.xL, cw.rL, cw.xR]

noncomputable def ChordWitness.kktSingleWeights (cw : ChordWitness) : Fin 3 → ℝ :=
  ![-cw.wL, 2 * cw.wL * cw.uL1, cw.wR]

noncomputable def ChordWitness.kktSingleSymmetricNumerator (cw : ChordWitness) : ℝ → ℝ :=
  let c := kktSymmetricCoefficient cw.kktSinglePriors cw.kktSingleWeights
  kktSymmetricNumerator (c 0) (c 1) (c 2)

private theorem ChordWitness.kktSinglePriors_mem (cw : ChordWitness) (i : Fin 3) :
    cw.kktSinglePriors i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i
  · change cw.xL ∈ Set.Icc (0 : ℝ) 1
    exact ⟨cw.hxL0.le, by linarith [cw.hxL_lt]⟩
  · change cw.rL ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by linarith [cw.hrL_gt], cw.hrL_lt.le.trans cw.hxR_lt.le⟩
  · change cw.xR ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by linarith [cw.hrL_gt, cw.hrL_lt], cw.hxR_lt.le⟩

private theorem ChordWitness.kktSymmetricSinglePriors_mem (cw : ChordWitness) (i : Fin 6) :
    symmetricPriors cw.kktSinglePriors i ∈ Set.Icc (0 : ℝ) 1 := by
  have hComplement {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : 1 - p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  fin_cases i
  · exact cw.kktSinglePriors_mem 0
  · exact hComplement (cw.kktSinglePriors_mem 0)
  · exact cw.kktSinglePriors_mem 1
  · exact hComplement (cw.kktSinglePriors_mem 1)
  · exact cw.kktSinglePriors_mem 2
  · exact hComplement (cw.kktSinglePriors_mem 2)

private theorem phi_1_flip_prior (t p : ℝ) : phi_1 t (1 - t) (1 - p) = phi_1 (1 - t) t p := by
  unfold phi_1
  dsimp only
  rw [sub_sub_cancel, show p * t + (1 - p) * (1 - t) = (1 - p) * (1 - t) + p * t by ring]
  ring

private theorem ChordWitness.scalarKktSingleKernel_eq (cw : ChordWitness) (hLam : cw.lam = 0) :
    scalarKktKernel (symmetricPriors cw.kktSinglePriors) (symmetricWeights cw.kktSingleWeights) =
      fun t => cw.ell1J t (1 - t) := by
  funext t
  rw [ChordWitness.ell1J_eq hLam]
  have hp₁ : (![cw.xL, cw.rL, cw.xR] : Fin 3 → ℝ) 1 = cw.rL := rfl
  have hp₂ : (![cw.xL, cw.rL, cw.xR] : Fin 3 → ℝ) 2 = cw.xR := rfl
  have hw₁ : (![-cw.wL, 2 * cw.wL * cw.uL1, cw.wR] : Fin 3 → ℝ) 1 = 2 * cw.wL * cw.uL1 := rfl
  have hw₂ : (![-cw.wL, 2 * cw.wL * cw.uL1, cw.wR] : Fin 3 → ℝ) 2 = cw.wR := rfl
  simp only [scalarKktKernel, symmetricPriors, symmetricWeights, ChordWitness.kktSinglePriors,
    ChordWitness.kktSingleWeights, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero, hp₁, hp₂, hw₁, hw₂, phi_1_flip_prior]
  ring

/-- Two coefficient signs and two point signs give unique global optimality
of the symmetric binary auxiliary in the complete Blackwell domain. -/
theorem ChordWitness.bssc_FJ_unique_of_symmetric_signs (cw : ChordWitness) (hLam : cw.lam = 0)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hRoot : FJStationarity ![a, cw.rL, cw.xL, cw.xR] = 0)
    (hEnvelope : ExactAuxiliaryChordChecks cw (auxiliaryInfo a (1 - a))) :
    let c := kktSymmetricCoefficient cw.kktSinglePriors cw.kktSingleWeights
    let N := cw.kktSingleSymmetricNumerator
    let ha₁ : a ≤ 1 := by linarith [ha.2]
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux a (1 - a) ⟨ha.1.le, ha₁⟩
      ⟨sub_nonneg.mpr ha₁, sub_le_self _ ha.1.le⟩)
    let W := bcPower binarySkewSymmetricBC 1
    let F := fun μ => funcFJ (marginalFst W).mutualInfo (marginalSnd W).mutualInfo μ ProbDist.uniform
    c 1 < 0 → c 2 ≤ 0 → 0 < N (1 / 4) → N (1 / 2) < 0 →
    (∀ μ, F ν ≤ F μ) ∧ ∀ μ, F μ = F ν → μ = ν := by
  intro c N ha₁ ν W F hc₁ hc₂ hL hM
  have ha' : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hne : a ≠ 1 / 2 := by linarith [ha.2]
  have hb : 1 - a ∈ Set.Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [ha.2], sub_lt_self _ ha.1⟩
  obtain ⟨k₀, hk₀, k₁, hk₁, hFirst, hMiddle, hLast⟩ :=
    scalarKktCurvatureSum_sign_switches_of_symmetric cw.kktSinglePriors cw.kktSingleWeights
      cw.kktSinglePriors_mem hc₁ hc₂ hL hM
  obtain ⟨he, hD₀, hD₁⟩ := cw.kktSingle_scalar_tangencies_of_stationarity hLam ha' hRoot
  let p := symmetricPriors cw.kktSinglePriors
  let w := symmetricWeights cw.kktSingleWeights
  let d := cw.ell1J a (1 - a)
  have hKernel := cw.scalarKktSingleKernel_eq hLam
  have he₀ : scalarKktKernel p w a = d + 0 * a := by
    change scalarKktKernel (symmetricPriors cw.kktSinglePriors) (symmetricWeights cw.kktSingleWeights) a = _
    rw [hKernel, zero_mul, add_zero]
  have he₁ : scalarKktKernel p w (1 - a) = d + 0 * (1 - a) := by
    change scalarKktKernel (symmetricPriors cw.kktSinglePriors) (symmetricWeights cw.kktSingleWeights) (1 - a) = _
    rw [hKernel, zero_mul, add_zero]
    exact he.symm
  rw [← hKernel] at hD₀ hD₁
  obtain ⟨hGe, hStrict⟩ := scalarKktKernel_strict_minorant_of_two_switches _ _ cw.kktSymmetricSinglePriors_mem
    (hk₀.2.le.trans hk₁.1.le) ⟨ha.1, ha.2.trans hk₀.1⟩ ⟨hk₁.2.trans hb.1, hb.2⟩
    he₀ he₁ hD₀ hD₁ hFirst hMiddle hLast
  rw [hKernel] at hGe hStrict
  simp only [zero_add] at hGe hStrict
  apply cw.bssc_FJ_unique_of_actual_symmetric_contacts hLam (lam₀ := d) (lam₁ := d) ha' hne hGe hStrict
  · change d = d * a + d * (1 - a)
    ring
  · change cw.ell1J (1 - a) (1 - (1 - a)) = d * (1 - a) + d * (1 - (1 - a))
    calc cw.ell1J (1 - a) (1 - (1 - a)) = d := he.symm
      _ = _ := by ring
  · exact cw.bssc_FJ_attains_chord_of_scalar_checks hLam a ⟨ha.1.le, ha₁⟩
      hEnvelope.innerConcave hEnvelope.innerMajorant hEnvelope.outerContact

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let axioms ← Lean.collectAxioms ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.bssc_FJ_unique_of_symmetric_signs
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "The analytic FJ uniqueness theorem depends on disallowed axioms: {extra}"
