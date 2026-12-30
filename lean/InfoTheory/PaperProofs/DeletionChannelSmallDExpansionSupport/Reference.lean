import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PrefixCost

/-! A reference distribution for coding traces. Use a uniform length,
a stationary prefix on long traces, and fair bits for the remainder. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
variable (Y : StationaryLaw)

def refWord (m : ℕ) (v : List Bool) :=
  if m ≤ v.length then Y.prob (v.take m) / 2^(v.length-m) else 1/2^v.length

theorem ref_total (m k : ℕ) : ∑ y : Word k, Y.refWord m (List.ofFn y) = 1 := by
  by_cases h : m ≤ k
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_join]
    have hh (x : Word m) (y : Word r) :
        Y.refWord m (List.ofFn x ++ List.ofFn y) = Y.prob (List.ofFn x) / 2^r := by
      have he := List.take_left (l₁ := List.ofFn x) (l₂ := List.ofFn y)
      rw [List.length_ofFn] at he
      simp [refWord,he]
    simp only [hh,sum_const,card_univ,nsmul_eq_mul]
    have hc (a : ℝ) : 2^r * (a / 2^r) = a := by field_simp
    simpa [Word,hc] using Y.total m
  · simp [Word,refWord,h]

def refOut (m n : ℕ) (y : Out n) := Y.refWord m (wordOf y) / (n+1:ℝ)

theorem refOut_total (m n : ℕ) : ∑ y, Y.refOut m n y = 1 := by
  unfold refOut wordOf
  rw [← sum_div,Fintype.sum_sigma]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  simp [Y.ref_total,hn]

open Lean in
run_cmd do
  for nm in #[``ref_total,``refOut_total] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
