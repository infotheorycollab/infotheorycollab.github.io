import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseMean

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {I : Type}

/-- The heaviest k places capture at least k/n of the total. -/
lemma top_subset (w : I → ℝ) (S : Finset I) (k : ℕ) (h : k ≤ S.card) :
    ∃ A ⊆ S, A.card = k ∧ (k:ℝ)*(∑ i ∈ S, w i) ≤ S.card*(∑ i ∈ A, w i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases h.eq_or_lt with he|he
    · exact ⟨S,Finset.Subset.refl _,he.symm,by rw [he]⟩
    by_cases hz : k = 0
    · exact ⟨∅,Finset.empty_subset _,by simp [hz],by simp [hz]⟩
    obtain ⟨x,hx,hm⟩ := S.exists_min_image w (Finset.card_pos.mp (by omega))
    obtain ⟨A,hA,ha,hk⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
      (by rw [Finset.card_erase_of_mem hx];omega)
    refine ⟨A,hA.trans (Finset.erase_subset _ _),ha,?_⟩
    have hlow : (S.card:ℝ)*w x ≤ ∑ i ∈ S, w i := by
      simpa using Finset.sum_le_sum (s:=S) (fun i hi => hm i hi)
    have hcard : ((S.erase x).card:ℝ) = S.card-1 := by
      rw [Finset.card_erase_of_mem hx,Nat.cast_sub (by omega),Nat.cast_one]
    have hb : ∑ i ∈ S.erase x, w i = (∑ i ∈ S, w i) - w x :=
      eq_sub_of_add_eq (Finset.sum_erase_add _ _ hx)
    rw [hb,hcard] at hk
    have hp : 0 < (S.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < S.card by omega))
    apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg k : 0 ≤ (k:ℝ)),
      mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg S.card : 0 ≤ (S.card:ℝ))]

lemma round_class (w : I → ℝ) (S : Finset I) {B x : ℝ}
    (hb : 0 ≤ B) (hw : ∀ i, w i ≤ B) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ A ⊆ S, (A.card:ℝ) ≤ x*S.card ∧ x*(∑ i ∈ S, w i) ≤ (∑ i ∈ A, w i)+B := by
  let k := ⌊x*(S.card:ℝ)⌋₊
  have hk : k ≤ S.card := by
    exact_mod_cast ((Nat.floor_le (mul_nonneg hx.1 (Nat.cast_nonneg S.card))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2))
  obtain ⟨A,hA,ha,he⟩ := top_subset w S k hk
  have h₁ : (k:ℝ) ≤ x*S.card := Nat.floor_le (mul_nonneg hx.1 (Nat.cast_nonneg _))
  have h₂ : x*S.card < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨A,hA,ha.symm ▸ h₁,?_⟩
  by_cases hS : S.card = 0
  · have h : S = ∅ := Finset.card_eq_zero.mp hS
    simp [h] at hA
    simp [h,hA,hb]
  have hs : (∑ i ∈ S, w i) ≤ S.card*B := by
    simpa using Finset.sum_le_sum (s:=S) (fun i _ => hw i)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < S.card)
  linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_right h₂.le (mul_nonneg (Nat.cast_nonneg S.card) hb)]


open Lean in
run_cmd do
  for n in #[``top_subset, ``round_class] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
