import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaMirrorCurvature
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaStationaryWitnesses

/-! # Analytic envelope checks for the three exact stationary roots -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private theorem ChordWitness.exact_checks_of_stationary_tangencies (cw : ChordWitness) (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Icc (17 / 100 : ℝ) (1 / 5)) (h₁ : g₁ ∈ Set.Icc (79 / 100 : ℝ) (41 / 50))
    (hL : cw.xL ≤ 6 / 25) :
    let g := auxiliaryInfo g₀ g₁
    let d := fun t => g t - leftReceiverInfo t
    let L := cw.leftOuterBranch d
    let R := cw.rightOuterBranch d
    HasDerivAt d (d cw.rL / cw.rL) cw.rL → HasDerivAt R (deriv L cw.xL) cw.xR →
    R cw.xR = L cw.xL + deriv L cw.xL * (cw.xR - cw.xL) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, cw.mirrorCurve g t ≤ (cw.mirrorCurve g cw.bR / cw.bR) * t) →
    ExactAuxiliaryChordChecks cw g := by
  intro g d L R hD hDR hSec hMirror
  have h₀' : g₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have h₁' : g₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  obtain ⟨k, hk, hBefore, hAfter⟩ := receiverGapCurvature_sign_switch h₀ h₁
  have hx : cw.xL ∈ Set.Ioo (0 : ℝ) 1 := ⟨cw.hxL0, by linarith [cw.hxL_lt]⟩
  have hq : (1 - cw.xL) * g₀ + cw.xL * g₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    convex_Ioo 0 1 h₀' h₁' (sub_nonneg.mpr hx.2.le) hx.1.le (by ring)
  have hD' := (auxiliaryInfo_hasDerivAt g₀ g₁ cw.xL hq).sub (leftReceiverInfo_hasDerivAt cw.xL hx)
  have hLin := (hasDerivAt_id cw.xL).const_mul (d cw.rL / cw.rL)
  have hDL : DifferentiableAt ℝ L cw.xL :=
    (((hD'.const_mul (-((1 - cw.lam) / 2))).add hLin)).differentiableAt
  exact cw.exactAuxiliaryChordChecks_of_curvature_switch g₀ g₁ k (deriv L cw.xL) h₀' h₁'
    (hL.trans hk.1) (hk.2.trans cw.hrL_gt.le) (fun t ht => hBefore t ht.2) (fun t ht => hAfter t ht.1)
    hD hDL.hasDerivAt hDR hSec hMirror

/-- Every analytic envelope condition holds at the root in the exact
single-auxiliary dyadic box. -/
theorem fj_stationary_exact_envelope_in_box :
    ∃ a ∈ Set.Icc (189954107110431 / 10 ^ 15 : ℝ) (189954107110432 / 10 ^ 15),
      ∃ cw : ChordWitness, cw.lam = 0 ∧ ![a, cw.rL, cw.xL, cw.xR] ∈ optimizerBox fjOptimizerCenter ∧
        FJStationarity ![a, cw.rL, cw.xL, cw.xR] = 0 ∧
        ExactAuxiliaryChordChecks cw (auxiliaryInfo a (1 - a)) := by
  obtain ⟨a, ha, cw, hLam, hLeft, hBox, hRoot⟩ := fj_stationary_chord_in_box
  let z : Fin 4 → ℝ := ![a, cw.rL, cw.xL, cw.xR]
  have hOpen (i : Fin 4) : z i ∈ Set.Ioo (0 : ℝ) 1 := by
    fin_cases i
    · change a ∈ Set.Ioo (0 : ℝ) 1
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    · change cw.rL ∈ Set.Ioo (0 : ℝ) 1
      exact ⟨by linarith [cw.hrL_gt], cw.hrL_lt.trans cw.hxR_lt⟩
    · change cw.xL ∈ Set.Ioo (0 : ℝ) 1
      exact ⟨cw.hxL0, by linarith [cw.hxL_lt]⟩
    · change cw.xR ∈ Set.Ioo (0 : ℝ) 1
      exact ⟨by linarith [cw.hrL_gt, cw.hrL_lt], cw.hxR_lt⟩
  let d := fun t => auxiliaryInfo a (1 - a) t - leftReceiverInfo t
  let L := fun t => -(d t) / 2 + d cw.rL / cw.rL * t
  let R := fun t => d t / 2
  have hT := FJStationarity_envelope_tangencies z hOpen hRoot
  change HasDerivAt d (d cw.rL / cw.rL) cw.rL ∧ HasDerivAt R (deriv L cw.xL) cw.xR ∧
    R cw.xR = L cw.xL + deriv L cw.xL * (cw.xR - cw.xL) at hT
  have hLL : L = cw.leftOuterBranch d := by
    funext t
    dsimp only [L, ChordWitness.leftOuterBranch]
    rw [hLam]
    ring
  have hRR : R = cw.rightOuterBranch d := by
    funext t
    dsimp only [R, ChordWitness.rightOuterBranch]
    rw [hLam]
    ring
  rw [hLL, hRR] at hT
  have hMirror (t : ℝ) : cw.mirrorCurve (auxiliaryInfo a (1 - a)) t = 0 := by
    unfold ChordWitness.mirrorCurve
    rw [hLam, auxiliaryInfo_symmetric_prior]
    norm_num
  have h₀ : a ∈ Set.Icc (17 / 100 : ℝ) (1 / 5) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have h₁ : 1 - a ∈ Set.Icc (79 / 100 : ℝ) (41 / 50) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  refine ⟨a, ha, cw, hLam, hBox, hRoot, cw.exact_checks_of_stationary_tangencies a (1 - a) h₀ h₁ hLeft
    hT.1 hT.2.1 hT.2.2 ?_⟩
  intro t _
  rw [hMirror t, hMirror cw.bR]
  simp

/-- The exact single-auxiliary root satisfies every analytic envelope condition. -/
theorem fj_stationary_exact_envelope :
    ∃ a ∈ Set.Icc (189954107110431 / 10 ^ 15 : ℝ) (189954107110432 / 10 ^ 15),
      ∃ cw : ChordWitness, cw.lam = 0 ∧ FJStationarity ![a, cw.rL, cw.xL, cw.xR] = 0 ∧
        ExactAuxiliaryChordChecks cw (auxiliaryInfo a (1 - a)) := by
  obtain ⟨a, ha, cw, hLam, _, hRoot, hEnvelope⟩ := fj_stationary_exact_envelope_in_box
  exact ⟨a, ha, cw, hLam, hRoot, hEnvelope⟩

private theorem ChordWitness.fgk_exact_envelope_of_root (cw : ChordWitness) (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Icc (17 / 100 : ℝ) (1 / 5)) (h₁ : g₁ ∈ Set.Icc (79 / 100 : ℝ) (41 / 50))
    (hRows : (3 / 5 : ℝ) ≤ g₁ - g₀) (hSum : g₀ + g₁ ≤ 97 / 100) (hLam : cw.lam ≤ 1 / 5000)
    (hLeft : cw.xL ≤ 6 / 25) (hMiddle : 3 / 4 ≤ cw.bR)
    (hRoot : FGKStationarity cw.lam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0) :
    ExactAuxiliaryChordChecks cw (auxiliaryInfo g₀ g₁) := by
  let z : Fin 6 → ℝ := ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR]
  have h₀' : g₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h₀.1], by linarith [h₀.2]⟩
  have h₁' : g₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
  have hOpen (i : Fin 6) : z i ∈ Set.Ioo (0 : ℝ) 1 := by
    fin_cases i
    · exact h₀'
    · exact h₁'
    · change cw.rL ∈ Set.Ioo (0 : ℝ) 1
      exact ⟨by linarith [cw.hrL_gt], cw.hrL_lt.trans cw.hxR_lt⟩
    · change cw.xL ∈ Set.Ioo (0 : ℝ) 1
      exact ⟨cw.hxL0, by linarith [cw.hxL_lt]⟩
    · change cw.xR ∈ Set.Ioo (0 : ℝ) 1
      exact ⟨by linarith [cw.hrL_gt, cw.hrL_lt], cw.hxR_lt⟩
    · change cw.bR ∈ Set.Ioo (0 : ℝ) 1
      exact ⟨by linarith [cw.hbR_gt], cw.hbR_lt⟩
  obtain ⟨hD, hR, hChord, hB⟩ := FGKStationarity_envelope_tangencies cw.lam z hOpen hRoot
  exact cw.exact_checks_of_stationary_tangencies g₀ g₁ h₀ h₁ hLeft hD hR hChord
    (cw.mirrorRay_of_coarse_parameters g₀ g₁ h₀' h₁' hRows hSum hLam hMiddle hB)

/-- Every analytic envelope condition holds at the root in the exact
zero-weight dyadic box. -/
theorem fgk_stationary_exact_envelope_in_box :
    ∃ g₀ ∈ Set.Icc (173136453673063 / 10 ^ 15 : ℝ) (173136453673064 / 10 ^ 15),
      ∃ g₁ ∈ Set.Icc (793131580830799 / 10 ^ 15 : ℝ) (793131580830800 / 10 ^ 15),
        ∃ cw : ChordWitness, cw.lam = 0 ∧ ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] ∈ optimizerBox fgkOptimizerCenter ∧
          FGKStationarity 0 ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0 ∧
          ExactAuxiliaryChordChecks cw (auxiliaryInfo g₀ g₁) := by
  obtain ⟨g₀, h₀, g₁, h₁, cw, hLam, hL, hB, hBox, hRoot⟩ := fgk_stationary_chord_in_box
  refine ⟨g₀, h₀, g₁, h₁, cw, hLam, hBox, hRoot, cw.fgk_exact_envelope_of_root g₀ g₁
    ⟨by linarith [h₀.1], by linarith [h₀.2]⟩ ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    (by linarith [h₁.1, h₀.2]) (by linarith [h₁.2, h₀.2]) (by rw [hLam]; norm_num) hL hB ?_⟩
  rwa [hLam]

/-- The exact zero-weight root satisfies every analytic envelope condition. -/
theorem fgk_stationary_exact_envelope :
    ∃ g₀ ∈ Set.Icc (173136453673063 / 10 ^ 15 : ℝ) (173136453673064 / 10 ^ 15),
      ∃ g₁ ∈ Set.Icc (793131580830799 / 10 ^ 15 : ℝ) (793131580830800 / 10 ^ 15),
        ∃ cw : ChordWitness, cw.lam = 0 ∧ FGKStationarity 0 ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0 ∧
          ExactAuxiliaryChordChecks cw (auxiliaryInfo g₀ g₁) := by
  obtain ⟨g₀, h₀, g₁, h₁, cw, hLam, _, hRoot, hEnvelope⟩ := fgk_stationary_exact_envelope_in_box
  exact ⟨g₀, h₀, g₁, h₁, cw, hLam, hRoot, hEnvelope⟩

/-- Every analytic envelope condition holds at the root in the exact
positive-weight dyadic box. -/
theorem fgkWeighted_stationary_exact_envelope_in_box :
    ∃ g₀ ∈ Set.Icc (173046733679276 / 10 ^ 15 : ℝ) (173046733679277 / 10 ^ 15),
      ∃ g₁ ∈ Set.Icc (793038357576405 / 10 ^ 15 : ℝ) (793038357576406 / 10 ^ 15),
        ∃ cw : ChordWitness, cw.lam = certifiedBsscLam ∧
          ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] ∈ optimizerBox fgkWeightedOptimizerCenter ∧
          FGKStationarity certifiedBsscLam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0 ∧
          ExactAuxiliaryChordChecks cw (auxiliaryInfo g₀ g₁) := by
  obtain ⟨g₀, h₀, g₁, h₁, cw, hLam, hL, hB, hBox, hRoot⟩ := fgkWeighted_stationary_chord_in_box
  refine ⟨g₀, h₀, g₁, h₁, cw, hLam, hBox, hRoot, cw.fgk_exact_envelope_of_root g₀ g₁
    ⟨by linarith [h₀.1], by linarith [h₀.2]⟩ ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    (by linarith [h₁.1, h₀.2]) (by linarith [h₁.2, h₀.2])
    (by rw [hLam]; norm_num [certifiedBsscLam]) hL hB ?_⟩
  rwa [hLam]

/-- The exact positive-weight root satisfies every analytic envelope condition. -/
theorem fgkWeighted_stationary_exact_envelope :
    ∃ g₀ ∈ Set.Icc (173046733679276 / 10 ^ 15 : ℝ) (173046733679277 / 10 ^ 15),
      ∃ g₁ ∈ Set.Icc (793038357576405 / 10 ^ 15 : ℝ) (793038357576406 / 10 ^ 15),
        ∃ cw : ChordWitness, cw.lam = certifiedBsscLam ∧
          FGKStationarity certifiedBsscLam ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] = 0 ∧
          ExactAuxiliaryChordChecks cw (auxiliaryInfo g₀ g₁) := by
  obtain ⟨g₀, h₀, g₁, h₁, cw, hLam, _, hRoot, hEnvelope⟩ := fgkWeighted_stationary_exact_envelope_in_box
  exact ⟨g₀, h₀, g₁, h₁, cw, hLam, hRoot, hEnvelope⟩

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fj_stationary_exact_envelope_in_box,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgk_stationary_exact_envelope_in_box,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkWeighted_stationary_exact_envelope_in_box,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fj_stationary_exact_envelope,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgk_stationary_exact_envelope,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkWeighted_stationary_exact_envelope] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
