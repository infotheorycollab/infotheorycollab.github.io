import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Orthogonality
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Variance

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {v : V} {P : Law (V → Bool)} {r t τ : ℝ}

variable {g : Fin n → V}

def flipAt (g : Fin n → V) (B : V → Bool) (j : Fin n) : ℝ :=
  if g j = 0 then 0 else flipVal (B (g j))

def weight (g : Fin n → V) (B : V → Bool) := ∑ j, flipAt g B j

def Light (g : Fin n → V) (τ : ℝ) :=
  ∀ u : V, u ≠ 0 → ((univ.filter (fun j => g j = u)).card:ℝ) < τ*n

lemma Useful.one (h : Useful v r t P) (ha : Avoids v (active g))
    (i : Fin n) (hi : g i ≠ 0) :
    P.avg (fun B => flipVal (B (g i))) = r := by
  have hs : {g i} ⊆ active g := singleton_subset_iff.mpr
    (mem_erase.mpr ⟨hi,mem_image_of_mem _ (mem_univ _)⟩)
  simpa [show allFlip {g i} = (fun B => flipVal (B (g i))) by funext; simp [allFlip]] using h.low _ ((ha.mono hs).free (by simp))

lemma Useful.two (h : Useful v r t P) (ha : Avoids v (active g))
    (i j : Fin n) (hi : g i ≠ 0) (hj : g j ≠ 0) (hne : g i ≠ g j) :
    P.avg (fun B => flipVal (B (g i))*flipVal (B (g j))) = r^2 := by
  have hs : {g i, g j} ⊆ active g := insert_subset
    (mem_erase.mpr ⟨hi,mem_image_of_mem _ (mem_univ _)⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hj,mem_image_of_mem _ (mem_univ _)⟩))
  simpa [hne,show allFlip {g i,g j} = (fun B => flipVal (B (g i))*flipVal (B (g j))) by funext; simp [allFlip,hne]] using h.low _ ((ha.mono hs).free (by simp [hne]))

lemma Useful.mean (h : Useful v r t P) (ha : Avoids v (active g)) (hr : 0 ≤ r) :
    P.avg (weight g) ≤ r*n := by
  unfold weight
  rw [P.sum]
  calc
    _ ≤ ∑ _ : Fin n, r := by
      apply sum_le_sum
      intro i _
      by_cases hi : g i = 0
      · simpa [flipAt,hi,P.const] using hr
      · simp only [flipAt,if_neg hi,h.one ha i hi,le_refl]
    _ = _ := by simp [mul_comm]

lemma Useful.variance (h : Useful v r t P) (ha : Avoids v (active g))
    (ht : 0 < τ) (hl : Light g τ) :
    P.var (weight g) ≤ τ*n^2/4 := by
  unfold weight
  rw [P.var_sum]
  calc
    _ ≤ ∑ _i : Fin n, τ*n/4 := by
      apply sum_le_sum
      intro i _
      by_cases hi : g i = 0
      · simp only [flipAt,hi,if_true,P.const,sub_self,zero_mul,sum_const_zero]
        positivity
      calc
        _ ≤ ∑ j : Fin n, if g j = g i then (1:ℝ)/4 else 0 := by
          apply sum_le_sum
          intro j _
          split
          · rename_i e
            simp only [flipAt,e,if_neg hi,← pow_two]
            apply le_trans (P.optimal (fun B => flipVal (B (g i))) (1/2))
            apply P.le
            intro B
            cases hb : B (g i) <;> norm_num [flipVal]
          · rename_i e
            by_cases hj : g j = 0
            · simp [flipAt,hj,P.const]
            simp only [flipAt,if_neg hi,if_neg hj,h.one ha i hi,h.one ha j hj,
              sub_mul,mul_sub,Law.sub,Law.mul,Law.scale,Law.const,h.two ha i j hi hj (Ne.symm e)]
            apply le_of_eq; ring
        _ ≤ _ := by
          rw [← sum_filter,sum_const,nsmul_eq_mul]
          linarith [hl (g i) hi]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; ring

open Lean in
run_cmd do
  for nm in #[``Useful.one, ``Useful.two, ``Useful.mean, ``Useful.variance] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
