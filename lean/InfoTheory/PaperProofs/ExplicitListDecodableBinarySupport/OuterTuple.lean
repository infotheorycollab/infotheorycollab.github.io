import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterRank
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterAmbient

/-! A common independent-tuple count for linear and unrestricted maps. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Finset
open scoped Classical

variable {Ω U V : Type} [Fintype Ω] [Fintype U] [Fintype V] [Nonempty V]
    [AddCommGroup Ω] [AddCommGroup V] {d : ℕ}

structure Trial (G : Ω → U → V) (d L : ℕ) : Prop where
  add : ∀ w z x, G (w+z) x = G w x+G z x
  sample : ∀ P : U → Prop, L < (univ.filter P).card →
    ∃ v : Fin d → U, (∀ i, P (v i)) ∧ Function.Surjective (fun w i => G w (v i))

lemma tuple_cost {G : Ω → U → V} {L : ℕ} (h : Trial G d L) (P : V → Prop) :
    count (fun w => L < (univ.filter (fun x => P (G w x))).card) ≤
      Fintype.card Ω * ((Fintype.card U:ℝ) * (count P/Fintype.card V))^d := by
  let E (v : Fin d → U) (w : Ω) :=
    Function.Surjective (fun z i => G z (v i)) ∧ ∀ i, P (G w (v i))
  have ht (w : Ω) (hw : L < (univ.filter (fun x => P (G w x))).card) : ∃ v, E v w := by
    obtain ⟨v,hv,hf⟩ := h.sample _ hw
    exact ⟨v,hf,hv⟩
  have hx (v : Fin d → U) :
      count (E v) ≤ Fintype.card Ω * (count P/Fintype.card V)^d := by
    by_cases hs : Function.Surjective (fun w i => G w (v i))
    · have ha : ∀ a b, (fun i => G (a+b) (v i)) =
          (fun i => G a (v i))+(fun i => G b (v i)) := fun a b => funext fun i => h.add _ _ _
      have he := count_onto (F:=fun w i => G w (v i)) ha hs (fun y => ∀ i, P (y i))
      erw [count_all P (Fin d),Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at he
      refine (count_mono (Q:=fun w => ∀ i, P (G w (v i))) (fun _ hi => hi.2)).trans_eq ?_
      rw [div_pow];exact he
    · have hn : count (E v) = 0 := by simp [E,hs,count]
      rw [hn]
      have := count_nonneg P
      positivity
  have hb := ((count_mono ht).trans (count_union E)).trans (sum_le_sum (s:=univ) (fun v _ => hx v))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hb
  exact hb.trans_eq (by rw [mul_pow];ring)

lemma random_functions (U V : Type) [Fintype U] [AddCommGroup V] (d : ℕ) :
    Trial (fun g : U → V => g) d (d-1) := by
  classical
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro P hi
  let S := univ.filter P
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card S by rw [Fintype.card_fin,Fintype.card_coe];unfold S;omega)
  let v (i : Fin d) := (e i).1
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  exact ⟨v,fun i => (mem_filter.mp (e i).2).2,fun y =>
    ⟨Function.extend v y 0,funext fun i => hv.extend_apply _ _ _⟩⟩

lemma random_linear {F : Type} [Field F] [Fintype F] [AddCommGroup U] [Module F U]
    [Module F V] (d : ℕ) :
    Trial (fun g : U →ₗ[F] V => ⇑g) d (Fintype.card F ^ (d-1)) := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro P hi
  obtain ⟨v,hv,h⟩ := free_tuple hi
  refine ⟨v,h,fun y => ?_⟩
  obtain ⟨g,hg⟩ := extend_tuple hv y
  exact ⟨g,funext hg⟩

open Lean in
run_cmd do
  for n in #[``Trial, ``tuple_cost, ``random_functions, ``random_linear] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
