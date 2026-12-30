import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseDecrement

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {Ω α β γ A I : Type} [Fintype Ω] [Nonempty Ω] [Fintype β] [Fintype A] [Fintype I]
    (U : I → Ω → α) (X : I → Ω → β) (W : Ω → γ) (S : Ω → A)
    (B : I → Ω → Finset β) (L : I → ℕ)

def penalty (i : I) (w : Ω) :=
  if X i w ∈ B i w then max (z (pair (U i) W) (X i) w - log (L i)) 0 else 0

lemma penalty_pos (i : I) (w : Ω) : 0 ≤ penalty U X W B L i w := by
  unfold penalty; split; exact le_max_right _ _; exact le_rfl

lemma penalty_bound (hB : ∀ i x w, U i x = U i w → S x = S w → B i x = B i w)
    (hl : ∀ i, 0 < L i) (hc : ∀ i w, (B i w).card ≤ L i)
    {k : ℝ} (hk : phi U X W - phi U X (pair W S) ≤ k*log (Fintype.card A)) :
    av (fun w => ∑ i, penalty U X W B L i w) ≤
      k * log (Fintype.card A) + Fintype.card I * 2 := by
  have he (i : I) : av (penalty U X W B L i) ≤
      av (z (pair (U i) W) (X i)) - av (z (pair (U i) (pair W S)) (X i)) + 2 := by
    apply listed_drop _ _ _ _ _ _ (hl i) (hc i)
    · intro x w h
      simp [pair] at h ⊢
      exact ⟨h.1,h.2.1⟩
    · intro x w h
      simp [pair] at h
      exact hB _ _ _ h.1 h.2.2
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hh
  rw [av_sum]
  exact hh.trans (add_le_add_left hk _)


open Lean in
run_cmd do
  for n in #[``penalty_pos, ``penalty_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
