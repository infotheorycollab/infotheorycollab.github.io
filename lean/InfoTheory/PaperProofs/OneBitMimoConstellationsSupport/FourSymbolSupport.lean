import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolParities
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolWeights
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowSupportCompression

/-! All large-margin maximizers lie on the two antipodal receive-sign orbits. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Set

private theorem receiveSigns_neg {a₁ a₂ : Fin 2 → ℝ} (x : Fin 2 → ℝ)
    (hu : rowReadout a₁ x ≠ 0) (hv : rowReadout a₂ x ≠ 0) :
    receiveSigns a₁ a₂ (-x) = (!(receiveSigns a₁ a₂ x).1, !(receiveSigns a₁ a₂ x).2) := by
  classical
  have h (t : ℝ) (ht : t ≠ 0) : decide (0 ≤ -t) = !decide (0 ≤ t) := by
    rcases lt_or_gt_of_ne ht with h₁ | h₁
    · have hn : ¬ (0 : ℝ) ≤ t := not_le.mpr h₁
      simp [hn, neg_nonneg.mpr h₁.le]
    · have hn : ¬ (0 : ℝ) ≤ -t := not_le.mpr (neg_lt_zero.mpr h₁)
      simp [h₁.le, hn]
  simp only [receiveSigns, rowReadout_neg, h _ hu, h _ hv]

private theorem absoluteMargins_neg (a₁ a₂ x : Fin 2 → ℝ) :
    absoluteMargins a₁ a₂ (-x) = absoluteMargins a₁ a₂ x := by
  simp only [absoluteMargins, rowReadout_neg, abs_neg]

private theorem receiveSigns_neg_of_large {a₁ a₂ x : Fin 2 → ℝ}
    (hx : absoluteMargins a₁ a₂ x ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)) :
    receiveSigns a₁ a₂ (-x) = (!(receiveSigns a₁ a₂ x).1, !(receiveSigns a₁ a₂ x).2) := by
  refine receiveSigns_neg x ?_ ?_
  · intro h
    have hu : (3/2 : ℝ) ≤ |rowReadout a₁ x| := hx.1
    norm_num [h] at hu
  · intro h
    have hv : (3/2 : ℝ) ≤ |rowReadout a₂ x| := hx.2
    norm_num [h] at hv

/-- Strict convexity and central symmetry give exactly one maximizer in each
large receive orthant whenever both parities are present. -/
theorem fourSymbol_large_maximizers_eq {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0)
    {β price : ℝ} (hβ : |β| ≤ (12/100 : ℝ)) (hp : 0 ≤ price) :
    let F := twoDualPayoff a₁ a₂ β price
    let S := {x | (∀ w, F w ≤ F x) ∧ absoluteMargins a₁ a₂ x ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)}
    (∃ x ∈ S, twoSignProduct (receiveSigns a₁ a₂ x) = 1) →
    (∃ x ∈ S, twoSignProduct (receiveSigns a₁ a₂ x) = -1) →
    ∃ p ∈ S, ∃ q ∈ S, receiveSigns a₁ a₂ p = (true, true) ∧
      receiveSigns a₁ a₂ q = (true, false) ∧ S = Set.range (fourOrthantPoints p q) ∧
      Function.Injective (fourOrthantPoints p q) ∧
      ∀ y, receiveSigns a₁ a₂ (fourOrthantPoints p q y) = y := by
  let F := twoDualPayoff a₁ a₂ β price
  let S := {x | (∀ w, F w ≤ F x) ∧ absoluteMargins a₁ a₂ x ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)}
  change (∃ x ∈ S, twoSignProduct (receiveSigns a₁ a₂ x) = 1) →
    (∃ x ∈ S, twoSignProduct (receiveSigns a₁ a₂ x) = -1) → _
  intro hp' hq'
  have hneg {x : Fin 2 → ℝ} (hx : x ∈ S) : -x ∈ S := by
    refine ⟨fun w => ?_, ?_⟩
    · change F w ≤ F (-x)
      rw [show F (-x) = F x from twoDualPayoff_even a₁ a₂ x β price]
      exact hx.1 w
    · simpa only [absoluteMargins_neg] using hx.2
  obtain ⟨p₀, hp₀, hp₀sign⟩ := hp'
  obtain ⟨q₀, hq₀, hq₀sign⟩ := hq'
  have hpos : ∃ p ∈ S, receiveSigns a₁ a₂ p = (true, true) := by
    generalize hy : receiveSigns a₁ a₂ p₀ = y at hp₀sign
    rcases y with ⟨u,v⟩
    cases u <;> cases v <;> norm_num [twoSignProduct, outputSign] at hp₀sign
    · refine ⟨-p₀, hneg hp₀, ?_⟩
      simp [receiveSigns_neg_of_large hp₀.2, hy]
    · exact ⟨p₀, hp₀, hy⟩
  have hnegparity : ∃ q ∈ S, receiveSigns a₁ a₂ q = (true, false) := by
    generalize hy : receiveSigns a₁ a₂ q₀ = y at hq₀sign
    rcases y with ⟨u,v⟩
    cases u <;> cases v <;> norm_num [twoSignProduct, outputSign] at hq₀sign
    · refine ⟨-q₀, hneg hq₀, ?_⟩
      simp [receiveSigns_neg_of_large hq₀.2, hy]
    · exact ⟨q₀, hq₀, hy⟩
  obtain ⟨p, hps, hpSign⟩ := hpos
  obtain ⟨q, hqs, hqSign⟩ := hnegparity
  have hpoint (y : Bool × Bool) : fourOrthantPoints p q y ∈ S := by
    rcases y with ⟨u,v⟩
    cases u <;> cases v <;> simp only [fourOrthantPoints, Bool.false_eq_true, ite_false, ite_true]
    exacts [hneg hps, hneg hqs, hqs, hps]
  have hsign (y : Bool × Bool) : receiveSigns a₁ a₂ (fourOrthantPoints p q y) = y := by
    rcases y with ⟨u,v⟩
    cases u <;> cases v <;>
      simp [fourOrthantPoints, hpSign, hqSign, receiveSigns_neg_of_large hps.2,
        receiveSigns_neg_of_large hqs.2]
  refine ⟨p, hps, q, hqs, hpSign, hqSign, ?_, ?_, hsign⟩
  · apply Subset.antisymm
    · intro x hx
      let y := receiveSigns a₁ a₂ x
      have hy := hpoint y
      exact ⟨y, fourSymbol_same_orthant_unique hd hβ hp hy.1 hx.1 hy.2 hx.2 (hsign y)⟩
    · rintro _ ⟨y, rfl⟩
      exact hpoint y
  · intro y z he
    simpa only [hsign] using congrArg (receiveSigns a₁ a₂) he

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let axioms ← Lean.collectAxioms ``fourSymbol_large_maximizers_eq
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "the four-symbol support characterization depends on disallowed axioms: {extra}"
