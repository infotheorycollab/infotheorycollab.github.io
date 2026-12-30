import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseRatio

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {Ω α β γ : Type} [Fintype Ω] [Nonempty Ω] [Fintype β]

lemma list_ratio (u : Ω → α) (X : Ω → β) (B : Ω → Finset β)
    (hb : ∀ x w, u x = u w → B x = B w) {L : ℕ} (hl : 0 < L)
    (hc : ∀ w, (B w).card ≤ L) :
    av (fun w => if X w ∈ B w then exp (z u X w - log L) else 0) ≤ 1 := by
  let q (w : Ω) (b : β) := if b ∈ B w then (L:ℝ)⁻¹ else 0
  have hq (w : Ω) : ∑ b, q w b ≤ 1 := by
    unfold q
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv,
      div_le_one (by positivity)]
    simpa using hc w
  have h := ratio_bound u X q (fun x w e => by unfold q; rw [hb _ _ e])
    (fun _ _ => by unfold q; split <;> positivity) hq
  simpa only [q,mul_ite,mul_zero,exp_sub,exp_log (by positivity : (0:ℝ) < L),div_eq_mul_inv]
    using h

lemma univ_ratio (u : Ω → α) (X : Ω → β) {L : ℕ} (hl : 0 < L)
    (hc : Fintype.card β ≤ L) : av (fun w => exp (z u X w-log L)) ≤ 1 := by
  simpa using list_ratio u X (fun _ => Finset.univ) (fun _ _ _ => rfl) hl
    (fun _ => by simpa using hc)

lemma cap_entropy (u : Ω → α) (X : Ω → β) (B : Ω → Finset β)
    (hb : ∀ x w, u x = u w → B x = B w) {L : ℕ} (hl : 0 < L)
    (hc : ∀ w, (B w).card ≤ L) (hm : ∀ w, X w ∈ B w) :
    av (z u X) ≤ log L := by
  have h := list_ratio u X B hb hl hc
  simp only [hm,ite_true] at h
  have he := (av_mono (fun w => add_one_le_exp (z u X w-log L))).trans h
  rw [av_add,av_const,av_sub,av_const] at he
  linarith

lemma alphabet_entropy (u : Ω → α) (X : Ω → β) : av (z u X) ≤ log (Fintype.card β) := by
  have : Nonempty β := Nonempty.map X inferInstance
  exact cap_entropy u X (fun _ => Finset.univ) (fun _ _ _ => rfl)
    Fintype.card_pos (by simp) (by simp)

lemma listed_drop (u : Ω → α) (v : Ω → γ) (X : Ω → β) (h : refines v u)
    (B : Ω → Finset β) (hb : ∀ x w, v x = v w → B x = B w)
    {L : ℕ} (hl : 0 < L) (hc : ∀ w, (B w).card ≤ L) :
    av (fun w => if X w ∈ B w then max (z u X w - log L) 0 else 0) ≤
      av (z u X) - av (z v X) + 2 := by
  have h₁ := positive_log (g:=fun w => z v X w - z u X w) (refined_ratio u v X h)
  have h₂ := list_ratio v X B hb hl hc
  let f := fun w => (z u X w-z v X w) + max (z v X w-z u X w) 0 +
    (if X w ∈ B w then exp (z v X w-log L) else 0)
  have hs : av f ≤ av (z u X)-av (z v X)+2 := by
    unfold f
    rw [av_add,av_add,av_sub]
    linarith
  refine le_trans (av_mono ?_) hs
  intro w
  unfold f
  split <;> [apply max_le; skip] <;>
    linarith [le_max_left (z v X w-z u X w) 0,le_max_right (z v X w-z u X w) 0,
      add_one_le_exp (z v X w-log L),exp_pos (z v X w-log L)]


open Lean in
run_cmd do
  for n in #[``list_ratio, ``univ_ratio, ``cap_entropy, ``alphabet_entropy, ``listed_drop] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
