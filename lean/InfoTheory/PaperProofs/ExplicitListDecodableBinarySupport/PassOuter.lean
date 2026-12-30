import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassRules
import Mathlib.Algebra.Group.Fin.Basic

/-! Double counting via cyclic translates of a single list. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Finset
open scoped Classical

variable {A I C : Type} [Fintype A] [Nonempty A] [Fintype I] [Fintype C]

lemma regular_lists (A : Type) [Fintype A] [Nonempty A] {ℓ : ℕ} (h : ℓ ≤ Fintype.card A) :
    ∃ L : A → Finset A, (∀ t, (L t).card = ℓ) ∧
      ∀ a, (univ.filter (fun t => a ∈ L t)).card = ℓ := by
  let e := Fintype.equivFin A
  haveI : NeZero (Fintype.card A) := ⟨(Fintype.card_pos (α:=A)).ne'⟩
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (show ℓ ≤ (univ : Finset A).card by simpa using h)
  let F (a : A) := e.trans ((Equiv.addLeft (e a)).trans e.symm)
  let L (a : A) := S.map (F a).symm.toEmbedding
  have he (a t : A) : a ∈ L t ↔ t ∈ L a := by
    have hf : F t a = F a t := by
      change e.symm (e t+e a) = e.symm (e a+e t)
      rw [add_comm]
    simp only [L,mem_map,Equiv.toEmbedding_apply,Equiv.symm_apply_eq,hf]
  refine ⟨L,fun t => by simp [L,hS],fun a => ?_⟩
  rw [show univ.filter (fun t => a ∈ L t) = L a from
    Finset.ext fun t => by simp only [mem_filter,mem_univ,true_and,he a t]]
  simp [L,hS]

def admissible (X : C → I → A) (ℓ g L : ℕ) :=
  ∀ U : I → Finset A, (∀ i, (U i).card ≤ ℓ) →
    (univ.filter (fun x => g ≤ agree (X x) U)).card ≤ L

def mask (U : A → Finset A) (J : Finset I) (x : I → A) (t : I → A) : ℝ :=
  ∏ i ∈ J, if x i ∈ U (t i) then 1 else 0

lemma masks [DecidableEq I] {ℓ : ℕ} {U : A → Finset A}
    (hU : ∀ a, (univ.filter (fun t => a ∈ U t)).card = ℓ)
    (J : Finset I) (x : I → A) :
    ∑ t, mask U J x t = (Fintype.card A:ℝ)^Fintype.card I * ((ℓ:ℝ)/Fintype.card A)^J.card := by
  let q : ℝ := Fintype.card A
  have hq : 0 < q := by unfold q;positivity
  let F (i : I) (a : A) : ℝ := if i ∈ J then (if x i ∈ U a then 1 else 0) else 1
  have hi (i : I) : ∑ a, F i a = q*(if i ∈ J then (ℓ:ℝ)/q else 1) := by
    by_cases h : i ∈ J
    · simp only [F,h,if_true,← sum_filter,sum_const,hU,nsmul_eq_mul,mul_one]
      rw [mul_div_cancel₀ _ hq.ne']
    · simp [F,h,q]
  have ht (t : I → A) : ∏ i, F i (t i) = mask U J x t := by
    unfold F mask
    rw [Fintype.prod_ite_mem]
  have he := Fintype.prod_sum F
  simp_rw [hi,ht] at he
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.prod_ite_mem,prod_const] at he
  exact he.symm

lemma mask_cap {X : C → I → A} {ℓ g L : ℕ} (ha : admissible X ℓ g L)
    {U : A → Finset A} (hU : ∀ t, (U t).card = ℓ)
    (J : Finset I) (hj : J.card = g) (t : I → A) :
    ∑ x, mask U J (X x) t ≤ (L:ℝ) := by
  let V (i : I) := U (t i)
  have hh (x : C) : mask U J (X x) t ≤ if g ≤ agree (X x) V then (1:ℝ) else 0 := by
    by_cases h : ∀ i ∈ J, X x i ∈ V i
    · have hs : g ≤ agree (X x) V := hj ▸ card_le_card
        (show J ⊆ univ.filter (fun i => X x i ∈ V i) from
          fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩)
      rw [if_pos hs]
      have he : mask U J (X x) t = 1 := prod_eq_one fun i hi => if_pos (h i hi)
      exact he.le
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    have he : mask U J (X x) t = 0 := prod_eq_zero hi (if_neg hx)
    rw [he];split <;> norm_num
  have hs := sum_le_sum (s:=univ) fun x _ => hh x
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs
  exact hs.trans (Nat.cast_le.mpr (ha V fun i => (hU (t i)).le))

theorem outer_bound [DecidableEq I] {X : C → I → A} {ℓ g L : ℕ}
    (ha : admissible X ℓ g L) (hl : ℓ ≤ Fintype.card A) (hg : g ≤ Fintype.card I) :
    (Fintype.card C:ℝ) * ((ℓ:ℝ)/Fintype.card A)^g ≤ L := by
  obtain ⟨U,hU,hU'⟩ := regular_lists A hl
  obtain ⟨J,_,hj⟩ := exists_subset_card_eq (show g ≤ (univ : Finset I).card by simpa using hg)
  have hs := sum_le_sum (s:=univ) (fun t _ => mask_cap ha hU J hj t)
  rw [sum_comm] at hs
  simp_rw [masks hU',hj,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Nat.cast_pow] at hs
  have hq : (0:ℝ) < (Fintype.card A:ℝ)^Fintype.card I := by positivity
  apply le_of_mul_le_mul_left _ hq
  linarith only [hs]

open Lean in
run_cmd do
  for n in #[``regular_lists, ``admissible, ``mask, ``masks, ``mask_cap,
      ``outer_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
