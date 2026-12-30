import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BitOneCylinder
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ValuationFamily

/-! The valuation correction family across both divisibility spacings. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Finset

private abbrev Word (m : ℕ) := BitVector m → ZMod 2

/-- The least correction valuation for a code near half order. -/
def reserveCorrectionStart (m r : ℕ) : ℕ := if m ≤ 2*r then 1 else 2

theorem reserveCorrectionStart_range (m r : ℕ) :
    1 ≤ reserveCorrectionStart m r ∧ reserveCorrectionStart m r ≤ 2 := by
  unfold reserveCorrectionStart
  split <;> omega

/-- The combined corrections live in the two cylinders and one whole
block outside them. They realize the required valuations up to the
fill-atom valuation, with disjoint supports and uniform weight bounds. -/
theorem exists_reserve_gadget_family {s n r : ℕ}
    {a : BitVector (s+s)} (ha : a ∈ outsideTwoCylinders s)
    (hs : 4 ≤ s) (hm : 100 ≤ (s+s)+n) (hr : 49*((s+s)+n) ≤ 100*r)
    (hL : 100*(s+s+Nat.clog 2 ((s+s)+n)) ≤ (s+s)+n) :
    let m := (s+s)+n
    let J := Ico (reserveCorrectionStart m r) (m-r)
    ∃ g : ℕ → Word m,
      (∀ j ∈ J, g j ∈ reedMullerCode m r) ∧
      (∀ j ∈ J, 2^j ∣ rmWordWeight (g j) ∧ ¬2^(j+1) ∣ rmWordWeight (g j)) ∧
      (∀ j ∈ J, (rmWordWeight (g j):ℝ)/(2:ℝ)^m ≤ 3/(2:ℝ)^((m:ℝ)/7)) ∧
      (∀ j ∈ J, ∀ x,
        reservePrefix (show s+s ≤ m by omega) x ∈ outsideTwoCylinders s →
        reservePrefix (show s+s ≤ m by omega) x ≠ a → g j x = 0) ∧
      (∀ j ∈ J, ∀ k ∈ J, j ≠ k → ∀ x, g j x = 0 ∨ g k x = 0) := by
  classical
  let m := (s+s)+n
  let J := Ico (reserveCorrectionStart m r) (m-r)
  obtain ⟨g₂,h₂C,h₂V,h₂W,h₂S,h₂Dis⟩ := exists_valuation_gadget_family a hm hr hL
  have hone : ∃ g₁ : Word m, m ≤ 2*r →
      g₁ ∈ reedMullerCode m r ∧ (2 ∣ rmWordWeight g₁ ∧ ¬4 ∣ rmWordWeight g₁) ∧
      (rmWordWeight g₁:ℝ)/(2:ℝ)^m ≤ 3/(2:ℝ)^((m:ℝ)/7) ∧
      ∀ x, reservePrefix (show s+s ≤ m by dsimp [m]; omega) x ∈ outsideTwoCylinders s → g₁ x = 0 := by
    by_cases hmR : m ≤ 2*r
    · obtain ⟨f,hf⟩ := exists_bitOne_cylinder_gadget (by omega) hm hmR
      exact ⟨f,fun _ => hf⟩
    · exact ⟨0,fun h => (hmR h).elim⟩
  obtain ⟨g₁,h₁⟩ := hone
  let g (j : ℕ) : Word m := if j=1 then g₁ else g₂ j
  have h₁J (hj : 1 ∈ J) : m ≤ 2*r := by
    have hj' := (Finset.mem_Ico.1 hj).1
    by_contra! h
    simp [reserveCorrectionStart,not_le.mpr h] at hj'
  have h₂J {j : ℕ} (hj : j ∈ J) (hne : j ≠ 1) : j ∈ Ico 2 (m-r) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.1 hj
    exact Finset.mem_Ico.2
      ⟨by have hb := (reserveCorrectionStart_range m r).1; omega,hhi⟩
  have hg₁ : g 1 = g₁ := if_pos rfl
  have hg₂ {j : ℕ} (hj : j ≠ 1) : g j = g₂ j := if_neg hj
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro j hj
    rcases eq_or_ne j 1 with rfl | h
    · rw [hg₁]
      exact (h₁ (h₁J hj)).1
    · rw [hg₂ h]
      exact h₂C j (h₂J hj h)
  · intro j hj
    rcases eq_or_ne j 1 with rfl | h
    · rw [hg₁]
      simpa only [pow_one, show (2 : ℕ) ^ (1 + 1) = 4 by decide] using (h₁ (h₁J hj)).2.1
    · rw [hg₂ h]
      exact h₂V j (h₂J hj h)
  · intro j hj
    rcases eq_or_ne j 1 with rfl | h
    · rw [hg₁]
      exact (h₁ (h₁J hj)).2.2.1
    · rw [hg₂ h]
      exact h₂W j (h₂J hj h)
  · intro j hj x hx hxa
    rcases eq_or_ne j 1 with rfl | h
    · rw [hg₁]
      exact (h₁ (h₁J hj)).2.2.2 x hx
    · rw [hg₂ h]
      exact h₂S j (h₂J hj h) x hxa
  · intro j hj k hk hjk x
    have hCross {i : ℕ} (hi : i ∈ J) (hne : i ≠ 1) (hOne : 1 ∈ J) :
        g₁ x = 0 ∨ g₂ i x = 0 := by
      by_cases hx : reservePrefix (show s+s ≤ m by dsimp [m]; omega) x ∈ outsideTwoCylinders s
      · exact Or.inl ((h₁ (h₁J hOne)).2.2.2 x hx)
      · refine Or.inr (h₂S i (h₂J hi hne) x ?_)
        intro he
        exact hx (he.symm ▸ ha)
    rcases eq_or_ne j 1 with rfl | hj'
    · rw [hg₁,hg₂ (Ne.symm hjk)]
      exact hCross hk (Ne.symm hjk) hj
    · rcases eq_or_ne k 1 with rfl | hk'
      · rw [hg₂ hj',hg₁]
        exact (hCross hj hj' hk).symm
      · rw [hg₂ hj',hg₂ hk']
        exact h₂Dis j (h₂J hj hj') k (h₂J hk hk') hjk x

open Lean in
run_cmd do
  for name in #[``reserveCorrectionStart_range, ``exists_reserve_gadget_family] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
