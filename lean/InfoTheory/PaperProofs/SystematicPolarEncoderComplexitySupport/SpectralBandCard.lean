import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralCentralBand

/-! Counting actual binary words in the weighted spectral obstruction. -/

open Filter
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The cardinality of any union of Hamming layers is the sum of its binomial coefficients. -/
theorem wordBand_fintypeCard (n : ℕ) (B : Finset ℕ) :
    Fintype.card {w : Word n // wordWeight w ∈ B} = ∑ j ∈ B, n.choose j := by
  classical
  let e : {w : Word n // wordWeight w ∈ B} ≃
      (Σ j : {j // j ∈ B}, {w : Word n // wordWeight w = j.val}) := {
    toFun w := ⟨⟨wordWeight w.val, w.property⟩, ⟨w.val, rfl⟩⟩
    invFun p := ⟨p.2.val, p.2.property.symm ▸ p.1.property⟩
    left_inv w := Subtype.ext rfl
    right_inv p := by
      obtain ⟨⟨j, hj⟩, ⟨w, hw⟩⟩ := p
      change wordWeight w = j at hw
      subst j
      rfl
  }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [wordWeight_fintypeCard]
  exact Finset.sum_coe_sort B (fun j => n.choose j)

private theorem binomialWordWeight_sum_eq_fraction (n : ℕ) (B : Finset ℕ) :
    (∑ j ∈ B, binomialWordWeight n j) =
      (Fintype.card {w : Word n // wordWeight w ∈ B} : ℝ) / 2 ^ n := by
  simp only [binomialWordWeight, ← Finset.sum_div, wordBand_fintypeCard, Nat.cast_sum]

/-- The spectral obstruction uses the fraction of actual words in the
central band, with the binomial layer weights obtained by exact enumeration. -/
theorem spectral_centralBand_word_fraction_thresholds {F : Type*} [Field F] [DecidableEq F]
    {C : ℝ} (hC : 0 < C) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (α : F) (K : Finset ℕ) (c : ℕ → F) (β : ℝ), α ≠ 0 → α ≠ 1 → 0 < β → β ≤ β₀ →
      let B := Finset.Icc (centralBandLo C n) (centralBandHi C n)
      let bad := B.filter fun j => (∑ k ∈ K, if j ≤ k then c k else 0) ≠ α ^ j
      (Fintype.card {w : Word n // wordWeight w ∈ bad} : ℝ) ≤
        β * Fintype.card {w : Word n // wordWeight w ∈ B} →
      (C / 2) * Real.sqrt n ≤ (K.card : ℝ) := by
  classical
  obtain ⟨β₀, hβ₀, h⟩ := spectral_centralBand_thresholds_atTop (F := F) hC
  refine ⟨β₀, hβ₀, ?_⟩
  filter_upwards [h] with n hn
  intro α K c β hα₀ hα₁ hβ hβ'
  let B := Finset.Icc (centralBandLo C n) (centralBandHi C n)
  let bad := B.filter fun j => (∑ k ∈ K, if j ≤ k then c k else 0) ≠ α ^ j
  change (Fintype.card {w : Word n // wordWeight w ∈ bad} : ℝ) ≤
      β * Fintype.card {w : Word n // wordWeight w ∈ B} → _
  intro hmatch
  apply hn α K c β hα₀ hα₁ hβ hβ'
  change (∑ j ∈ bad, binomialWordWeight n j) ≤ β * ∑ j ∈ B, binomialWordWeight n j
  rw [binomialWordWeight_sum_eq_fraction, binomialWordWeight_sum_eq_fraction, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hmatch (by positivity)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
