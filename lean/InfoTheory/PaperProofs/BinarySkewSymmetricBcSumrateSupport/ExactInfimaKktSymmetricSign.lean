import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktTwoContacts

/-! # The symmetric scalar KKT curvature sign pattern -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

/-- The symmetric numerator is a quadratic in `t (1 - t)`. -/
noncomputable def kktSymmetricNumerator (c₀ c₁ c₂ t : ℝ) : ℝ :=
  c₀ + c₁ * (t * (1 - t)) + c₂ * (t * (1 - t)) ^ 2

/-- A decreasing quadratic in the symmetric variable has two switches when
its quarter-point and midpoint values have opposite signs. -/
theorem kktSymmetricNumerator_sign_switches {c₀ c₁ c₂ : ℝ}
    (h₁ : c₁ < 0) (h₂ : c₂ ≤ 0)
    (hL : 0 < kktSymmetricNumerator c₀ c₁ c₂ (1 / 4))
    (hM : kktSymmetricNumerator c₀ c₁ c₂ (1 / 2) < 0) :
    ∃ a ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2), ∃ b ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4),
      (∀ t ∈ Set.Ioo (0 : ℝ) a, 0 < kktSymmetricNumerator c₀ c₁ c₂ t) ∧
      (∀ t ∈ Set.Ioo a b, kktSymmetricNumerator c₀ c₁ c₂ t ≤ 0) ∧
      (∀ t ∈ Set.Ioo b 1, 0 < kktSymmetricNumerator c₀ c₁ c₂ t) := by
  let f := kktSymmetricNumerator c₀ c₁ c₂
  let s := fun t : ℝ => t * (1 - t)
  have hCont : Continuous f := by unfold f kktSymmetricNumerator; fun_prop
  obtain ⟨a, ha, hZero⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    hCont.continuousOn (show 0 ∈ Set.Icc (f (1 / 2)) (f (1 / 4)) from ⟨hM.le, hL.le⟩)
  have haL : 1 / 4 < a := lt_of_le_of_ne ha.1 (by intro h; rw [← h] at hZero; exact hL.ne' hZero)
  have haR : a < 1 / 2 := lt_of_le_of_ne ha.2 (by intro h; rw [h] at hZero; exact hM.ne hZero)
  have hAnti : StrictAntiOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
    intro t ht u hu htu
    have hPos : 0 < 1 - (t + u) := by linarith [hu.2]
    have hs : s t < s u := by
      have h := mul_pos (sub_pos.mpr htu) hPos
      dsimp only [s]
      nlinarith only [h]
    have hst : 0 ≤ s t := mul_nonneg ht.1 (by linarith [ht.2])
    have hSq : s t ^ 2 ≤ s u ^ 2 := pow_le_pow_left₀ hst hs.le 2
    have hFirst := mul_lt_mul_of_neg_left hs h₁
    have hSecond := mul_le_mul_of_nonpos_left hSq h₂
    change c₀ + c₁ * s u + c₂ * s u ^ 2 < c₀ + c₁ * s t + c₂ * s t ^ 2
    nlinarith only [hFirst, hSecond]
  have hSym (t : ℝ) : f (1 - t) = f t := by dsimp only [f, kktSymmetricNumerator]; ring
  have hOpen : a ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, haR.le⟩
  refine ⟨a, ⟨haL, haR⟩, 1 - a, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · intro t ht
    exact hZero.ge.trans_lt (hAnti ⟨ht.1.le, ht.2.le.trans haR.le⟩ hOpen ht.2)
  · intro t ht
    by_cases h : t ≤ 1 / 2
    · exact (hAnti hOpen ⟨hOpen.1.trans ht.1.le, h⟩ ht.1).le.trans hZero.le
    · have hFlip : 1 - t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith⟩
      have h' := hAnti hOpen hFlip (show a < 1 - t by linarith [ht.2])
      rw [hSym] at h'
      exact h'.le.trans hZero.le
  · intro t ht
    have hFlip : 1 - t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := hAnti hFlip hOpen (show 1 - t < a by linarith [ht.1])
    rw [hSym] at h
    exact hZero.ge.trans_lt h

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let axioms ← Lean.collectAxioms ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.kktSymmetricNumerator_sign_switches
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "The symmetric KKT curvature theorem depends on disallowed axioms: {extra}"
