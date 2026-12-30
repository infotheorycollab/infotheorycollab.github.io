import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseChain

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {Ω α β γ A I : Type} [Fintype Ω] [Nonempty Ω] [Fintype β] [Fintype A] [Fintype I]

def masked (X : Ω → I → β) (D : Ω → Finset I) (w : Ω) (i : I) : Option β :=
  if i ∈ D w then some (X w i) else none

lemma masked_cell (X : Ω → I → β) (D : Ω → Finset I) (v : Ω → γ)
    (h : refines v D) (w : Ω) (i : I) :
    z v (fun x => masked X D x i) w =
      if i ∈ D w then z v (fun x => X x i) w else 0 := by
  by_cases hi : i ∈ D w
  · rw [ite_eq_left hi,z,z]
    congr 2
    apply size_eq
    intro x
    simp only [pair,Prod.mk.injEq]
    apply and_congr_right
    intro e; simp [masked,h x w e,hi]
  rw [ite_eq_right hi,z,sub_eq_zero]
  congr 1
  apply size_eq
  intro x
  simp only [pair,Prod.mk.injEq]
  exact ⟨fun e => ⟨e,by simp [masked,h x w e,hi]⟩,fun e => e.1⟩

lemma masked_bound (u : Ω → α) (v : Ω → γ) (X : Ω → I → β) (D : Ω → Finset I)
    (hu : refines v u) (hd : refines v D) :
    av (z v (masked X D)) ≤
      av (fun w => ∑ i ∈ D w, z u (fun x => X x i) w) + Fintype.card I := by
  have hh (i : I) : av (z v (fun x => masked X D x i)) ≤
      av (fun w => if i ∈ D w then z u (fun x => X x i) w else 0) + 1 := by
    let Y := fun x => X x i
    have h := positive_log (g:=fun w => z v Y w - z u Y w) (refined_ratio u v Y hu)
    apply le_trans _ (add_le_add_right h _)
    rw [← av_add]
    apply av_mono
    intro w
    rw [masked_cell X D v hd]
    change (if i ∈ D w then z v Y w else 0) ≤ (if i ∈ D w then z u Y w else 0) + _
    split <;> linarith [le_max_left (z v Y w - z u Y w) 0, le_max_right (z v Y w - z u Y w) 0]
  apply (vector_le v (masked X D)).trans
  apply (Finset.sum_le_sum (fun i _ => hh i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,← av_sum]
  simp [← Finset.sum_filter]

lemma row_bound (u : Ω → α) (X : Ω → I → β) (S : Ω → A) (D : Ω → Finset I)
    (B : Ω → Finset (I → β))
    (hb : ∀ x w, u x = u w → S x = S w → D x = D w →
      masked X D x = masked X D w → B x = B w)
    {L : ℕ} (hl : 0 < L) (hc : ∀ w, (B w).card ≤ L) (hm : ∀ w, X w ∈ B w) :
    av (z u X) ≤ av (fun w => ∑ i ∈ D w, z u (fun x => X x i) w) +
      log (Fintype.card A) + Fintype.card I*(log 2 + 1) + log L := by
  let R := pair S D
  let v := pair u R
  have he := chain_le u X R
  have hf := chain_le v X (masked X D)
  have h₁ := (pair_le u S D).trans (add_le_add (alphabet_entropy u S) (alphabet_entropy u D))
  rw [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat,log_pow] at h₁
  have h₂ := masked_bound u v X D (fun _ _ h => congrArg Prod.fst h)
    (fun _ _ h => congrArg (fun z => z.2.2) h)
  have h₃ := cap_entropy (pair v (masked X D)) X B (fun x w h => by
    simp [pair,v,R] at h
    exact hb x w h.1.1 h.1.2.1 h.1.2.2 h.2) hl hc hm
  unfold v R at *
  linarith


open Lean in
run_cmd do
  for n in #[``masked_cell, ``masked_bound, ``row_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
