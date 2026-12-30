import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseMark
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseRound

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {T I : Type} [Fintype T] [Fintype I] {p ε : ℝ} (G : Grid T p ε)

lemma Grid.cost_pos (a : Option T) : 0 ≤ G.cost a := by
  cases a with
  | none => exact le_rfl
  | some t => exact (G.radius_mem t).1.le

lemma group_choice (a : I → Option T) (w : I → ℝ)
    {B : ℝ} (hb : 0 ≤ B) (hw : ∀ i, w i ≤ B) :
    ∃ A : Finset I,
      (∀ i ∈ A, a i ≠ none) ∧
      (∑ i ∈ A, G.cost (a i)) ≤ p*Fintype.card I ∧
      (∑ i, w i) ≤ (∑ i ∈ A, w i) + (∑ i, w i * G.value (a i)) +
        Fintype.card (Option T)*B := by
  let S (t : Option T) := Finset.univ.filter (fun i => a i = t)
  have hr (t : Option T) : 1-G.value t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (G.value_mem t).2,sub_le_self _ (G.value_mem t).1⟩
  choose D hd hc hv using fun t => round_class w (S t) hb hw (hr t)
  let A := Finset.univ.filter (fun i => i ∈ D (a i))
  have he (t : Option T) : A.filter (fun i => a i = t) = D t := by
    ext i
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h,e⟩; rwa [← e]
    · intro h
      have h' := (Finset.mem_filter.mp (hd t h)).2
      exact ⟨by rwa [h'],h'⟩
  refine ⟨A,?_,?_,?_⟩
  · intro i hi h
    have hn := (Finset.mem_filter.mp hi).2
    rw [h] at hn
    have hz : (D none).card = 0 := by
      have hh := hc none
      simp [Grid.value] at hh
      rw [hh]; rfl
    exact (Finset.card_pos.mpr ⟨_,hn⟩).ne' hz
  · have hx (t : Option T) :
        ∑ i ∈ A.filter (fun i => a i = t), G.cost (a i) ≤ ∑ _i ∈ S t, p := by
      rw [Finset.sum_congr rfl (g:=fun _ => G.cost t)
        (fun i hi => congrArg G.cost (Finset.mem_filter.mp hi).2),he,
        Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
      have h₁ := mul_le_mul_of_nonneg_right (hc t) (G.cost_pos t)
      linarith [mul_le_mul_of_nonneg_left (G.charge t)
        (Nat.cast_nonneg (S t).card : (0:ℝ) ≤ (S t).card)]
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => hx t)
    unfold S at hh
    rw [Finset.sum_fiberwise,Finset.sum_fiberwise] at hh
    simpa [mul_comm] using hh
  · have hx (t : Option T) :
        ∑ i ∈ S t, (w i - w i*G.value (a i)) ≤
          (∑ i ∈ A.filter (fun i => a i = t), w i)+B := by
      rw [he,Finset.sum_congr rfl (g:=fun i => (1-G.value t)*w i)
        (fun i hi => by rw [(Finset.mem_filter.mp hi).2]; ring),← Finset.mul_sum]
      exact hv t
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => hx t)
    unfold S at hh
    rw [Finset.sum_add_distrib,Finset.sum_fiberwise,Finset.sum_fiberwise,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_sub_distrib] at hh
    linarith


open Lean in
run_cmd do
  for n in #[``Grid.cost_pos, ``group_choice] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
