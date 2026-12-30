import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedModel

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {I J : Type} [Fintype I] [Fintype J]

lemma exists_above_mean [Nonempty I] (f : I → ℝ) {b : ℝ}
    (h : b * (Fintype.card I : ℝ) ≤ ∑ i, f i) : ∃ i, b ≤ f i := by
  by_contra! hh
  have he := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => hh i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he.not_ge (by rwa [mul_comm] at h)

lemma small_choice [Nonempty I] (f : I → ℝ) {b : ℝ}
    (h : (∑ i, f i) ≤ (Fintype.card I:ℝ)*b) : ∃ i, f i ≤ b := by
  by_contra! hh
  have he := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hh i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he.not_ge h

lemma uniform_choice [Nonempty I] (f : I → J → ℝ) (h : ∀ i j, 0 ≤ f i j) :
    ∃ i, ∀ j, (Fintype.card I:ℝ) * f i j ≤ (Fintype.card J:ℝ) * ∑ u, f u j := by
  let s (j : J) := ∑ u, f u j
  let g (i : I) (j : J) := f i j / s j
  have hs (j : J) : 0 ≤ s j := Finset.sum_nonneg (fun i _ => h i j)
  have hg (i : I) (j : J) : 0 ≤ g i j := div_nonneg (h i j) (hs j)
  have hb (j : J) : ∑ i, g i j ≤ 1 := by
    unfold g
    rw [← Finset.sum_div]
    change s j / s j ≤ 1
    by_cases hz : s j = 0
    · simp [hz]
    rw [div_self hz]
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have he : (∑ i, ∑ j, g i j) ≤ (Fintype.card I:ℝ) * ((Fintype.card J:ℝ)/Fintype.card I) := by
    rw [Finset.sum_comm,mul_div_cancel₀ _ hn.ne']
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hb j)
  obtain ⟨i,hi⟩ := small_choice _ he
  refine ⟨i,fun j => ?_⟩
  have hx := (Finset.single_le_sum (f:=g i) (fun k _ => hg i k) (Finset.mem_univ j)).trans hi
  change _ ≤ _ * s j
  rcases (hs j).eq_or_lt with hz|hp
  · have ha : f i j ≤ s j := Finset.single_le_sum (f:=fun k => f k j)
      (fun k _ => h k j) (Finset.mem_univ i)
    rw [← hz,le_antisymm (ha.trans hz.ge) (h i j),mul_zero,mul_zero]
  · exact (mul_comm _ _).trans_le ((div_le_div_iff₀ hp hn).mp hx)

open Lean in
run_cmd do
  for n in #[``exists_above_mean, ``small_choice, ``uniform_choice] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
