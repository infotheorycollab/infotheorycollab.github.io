import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaEvaluation

/-! # Global optimality of the actual binary auxiliary laws from the contact certificates -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst marginalSnd)

private lemma binaryL_eq_affine_contact_sum (ell : ℝ → ℝ) {g₀ g₁ lam₀ lam₁ : ℝ}
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hl : ell (g₀ / (g₀ + g₁)) = lam₀ * (g₀ / (g₀ + g₁)) + lam₁ * (1 - g₀ / (g₀ + g₁)))
    (hr : ell ((1 - g₀) / (2 - g₀ - g₁)) = lam₀ * ((1 - g₀) / (2 - g₀ - g₁)) +
      lam₁ * (1 - (1 - g₀) / (2 - g₀ - g₁))) :
    binaryL ell g₀ g₁ = lam₀ + lam₁ := by
  have hL : g₀ + g₁ ≠ 0 := (add_pos h₀.1 h₁.1).ne'
  have hR : 2 - g₀ - g₁ ≠ 0 := by linarith [h₀.2, h₁.2]
  unfold binaryL
  rw [hl, hr]
  field_simp [hL, hR] <;> ring

/-- For the actual finite binary auxiliary, an attained chord value and the finite
supporting-line certificate imply uniqueness among all pairs of Blackwell laws. -/
theorem ChordWitness.bssc_FGK_unique_of_actual_binary_contacts (cw : ChordWitness)
    {g₀ g₁ lam₀ lam₁ : ℝ} (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hne : g₀ ≠ g₁) :
    let a := g₀ / (g₀ + g₁)
    let b := (1 - g₀) / (2 - g₀ - g₁)
    let ell := fun t => cw.ell1 t (1 - t)
    let aff := fun t => lam₀ * t + lam₁ * (1 - t)
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁ ⟨h₀.1.le, h₀.2.le⟩ ⟨h₁.1.le, h₁.2.le⟩)
    let ρ := ν.reindex (tauBoolVecEquiv 1)
    let W := bcPower binarySkewSymmetricBC 1
    let F := fun μ σ => funcFGKlam (marginalFst W).mutualInfo (marginalSnd W).mutualInfo cw.lam μ σ ProbDist.uniform
    (∀ t ∈ Set.Icc (0 : ℝ) 1, aff t ≤ ell t) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ a → t ≠ b → aff t < ell t) →
    ell a = aff a → ell b = aff b →
    F ν ρ = cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo g₀ g₁) →
    (∀ μ σ, F ν ρ ≤ F μ σ) ∧ ∀ μ σ, F μ σ = F ν ρ → μ = ν ∧ σ = ρ := by
  intro a b ell aff ν ρ W F hge hstrict ha hb hAttained
  have hSum : binaryL ell g₀ g₁ = lam₀ + lam₁ := binaryL_eq_affine_contact_sum ell h₀ h₁ ha hb
  change binaryL (fun t => cw.ell1 t (1 - t)) g₀ g₁ = _ at hSum
  rw [cw.binaryL_ell1_eq g₀ g₁ ⟨h₀.1.le, h₀.2.le⟩ ⟨h₁.1.le, h₁.2.le⟩] at hSum
  have hValue : F ν ρ = cw.C0 (f_a (1 / 2)) + lam₀ + lam₁ := by linarith only [hSum, hAttained]
  exact bssc_FGK_unique_from_certified_chord cw ν (blackwell_binary_aux_distinct_contacts h₀ h₁ hne)
    (blackwell_binary_aux_contacts _ _ _ _) hge hstrict hValue

private lemma ChordWitness.binaryL_ell1J_of_symmetric (cw : ChordWitness) (a : ℝ) :
    binaryL (fun t => cw.ell1J t (1 - t)) a (1 - a) = binaryL (fun t => cw.ell1 t (1 - t)) a (1 - a) := by
  unfold binaryL ChordWitness.ell1J
  rw [show a + (1 - a) = 1 by ring, show 2 - a - (1 - a) = 1 by ring]
  simp only [div_one, one_mul, sub_sub_cancel]
  ring

/-- The corresponding symmetric binary law attains the unique global minimum
of the single-auxiliary objective once the same contact checks hold. -/
theorem ChordWitness.bssc_FJ_unique_of_actual_symmetric_contacts (cw : ChordWitness)
    (hLam : cw.lam = 0) {a lam₀ lam₁ : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hne : a ≠ 1 / 2) :
    let ell := fun t => cw.ell1J t (1 - t)
    let aff := fun t => lam₀ * t + lam₁ * (1 - t)
    let ν := dmcToBlackwellMeasure (oneBitBinaryAux a (1 - a) ⟨ha.1.le, ha.2.le⟩
      ⟨sub_nonneg.mpr ha.2.le, sub_le_self _ ha.1.le⟩)
    let W := bcPower binarySkewSymmetricBC 1
    let F := fun μ => funcFJ (marginalFst W).mutualInfo (marginalSnd W).mutualInfo μ ProbDist.uniform
    (∀ t ∈ Set.Icc (0 : ℝ) 1, aff t ≤ ell t) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ a → t ≠ 1 - a → aff t < ell t) →
    ell a = aff a → ell (1 - a) = aff (1 - a) →
    F ν = cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo a (1 - a)) →
    (∀ μ, F ν ≤ F μ) ∧ ∀ μ, F μ = F ν → μ = ν := by
  intro ell aff ν W F hge hstrict hTouch₀ hTouch₁ hAttained
  have hB : 1 - a ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩
  have hLeft : a / (a + (1 - a)) = a := by rw [show a + (1 - a) = 1 by ring, div_one]
  have hRight : (1 - a) / (2 - a - (1 - a)) = 1 - a := by
    rw [show 2 - a - (1 - a) = 1 by ring, div_one]
  have hSum : binaryL ell a (1 - a) = lam₀ + lam₁ := by
    apply binaryL_eq_affine_contact_sum ell ha hB
    · simpa only [hLeft] using hTouch₀
    · simpa only [hRight] using hTouch₁
  change binaryL (fun t => cw.ell1J t (1 - t)) a (1 - a) = _ at hSum
  rw [cw.binaryL_ell1J_of_symmetric,
    cw.binaryL_ell1_eq a (1 - a) ⟨ha.1.le, ha.2.le⟩ ⟨hB.1.le, hB.2.le⟩] at hSum
  have hValue : F ν = cw.C0 (f_a (1 / 2)) + lam₀ + lam₁ := by linarith only [hSum, hAttained]
  have hSupport := blackwell_binary_aux_contacts a (1 - a) ⟨ha.1.le, ha.2.le⟩ ⟨hB.1.le, hB.2.le⟩
  rw [hLeft, hRight] at hSupport
  have hDis : a ≠ 1 - a := by intro h; apply hne; linarith only [h]
  exact bssc_FJ_unique_from_certified_chord cw ν hLam hDis hSupport hge hstrict hValue

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.bssc_FGK_unique_of_actual_binary_contacts,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.ChordWitness.bssc_FJ_unique_of_actual_symmetric_contacts] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
