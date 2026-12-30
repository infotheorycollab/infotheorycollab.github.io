import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Ceilings

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {δ γ d : ℝ}

lemma capScale (hg : 0 < γ) (hg' : γ ≤ 1) {η : ℝ} (he : 0 < η) (he' : η ≤ 1) :
    cap γ η * (γ^2*η^7) ≤ 74 := by
  calc
    _ = (32 + 5*γ^2*η^4)*(1+η) := by unfold cap; field_simp; ring
    _ ≤ 37*2 := by
      apply mul_le_mul _ (by linarith) (by positivity) (by norm_num)
      have ht := mul_le_mul (show γ^2 ≤ 1 from pow_le_one₀ hg.le hg') (show η^4 ≤ 1 from pow_le_one₀ he.le he')
        (by positivity) (by norm_num)
      linarith
    _ = _ := by norm_num

/-- An explicit uniform witness for both O(γ⁻⁹) bounds. -/
theorem cutoffGrowth (hd : 0 < d) (hδ : 0 < δ) (hg : 0 < γ) (hg' : γ ≤ 1) :
    (⌈cutoff d δ γ⌉₊:ℝ) ≤ (74 / (min (1/d) (min δ (1/4)/3))^7 + 1)/γ^9 := by
  let η := min (γ/d) (min δ (1/4)/3)
  let c := min (1/d) (min δ (1/4)/3)
  have he : 0 < η := by unfold η; positivity
  have hc : 0 < c := by unfold c; positivity
  have hu : η ≤ 1 := (min_le_right _ _).trans (by linarith [min_le_right δ (1/4)])
  have hl : γ*c ≤ η := by
    refine le_min ?_ ?_
    · have h : c ≤ 1/d := min_le_left _ _
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left h hg.le
    · exact (mul_le_of_le_one_left hc.le hg').trans (min_le_right _ _)
  have hp : 0 ≤ cap γ η := by unfold cap; positivity
  have h : cap γ η * γ^9 ≤ 74/c^7 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = cap γ η * (γ^2 * (γ*c)^7) := by ring
      _ ≤ cap γ η * (γ^2 * η^7) := by gcongr
      _ ≤ _ := capScale hg hg' he hu
  rw [le_div_iff₀ (by positivity)]
  change (⌈cap γ η⌉₊:ℝ) * γ^9 ≤ 74/c^7 + 1
  linarith [show γ^9 ≤ 1 from pow_le_one₀ hg.le hg',mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one hp).le (by positivity : 0 ≤ γ^9)]

theorem twoCeiling (C : Code k n) (D : RandAdaptiveDecoder k n 2)
    (hn : 0 < n) (hd : 0 < δ) (hg : 0 < γ) (hg' : γ ≤ 1) (hk : ⌈cutoff 36 δ γ⌉₊ ≤ k) :
    ∃ i x y, (hammingDist y (C x):ℝ) ≤ δ*n ∧ D.successProb i y (x i) ≤ max (1/2) (1-2*δ)+γ :=
  ceiling_of_count C D (twoQuery C D hn hd hg hg') (Nat.ceil_le.mp hk)

theorem threeCeiling (C : Code k n) (D : RandAdaptiveDecoder k n 3)
    (hn : 0 < n) (hd : 0 < δ) (hg : 0 < γ) (hg' : γ ≤ 1) (hk : ⌈cutoff 60 δ γ⌉₊ ≤ k) :
    ∃ i x y, (hammingDist y (C x):ℝ) ≤ δ*n ∧ D.successProb i y (x i) ≤ threeLevel δ+γ :=
  ceiling_of_count C D (threeQuery C D hn hd hg hg') (Nat.ceil_le.mp hk)

open Lean in
run_cmd do
  for nm in #[``capScale, ``cutoffGrowth, ``twoCeiling, ``threeCeiling] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
