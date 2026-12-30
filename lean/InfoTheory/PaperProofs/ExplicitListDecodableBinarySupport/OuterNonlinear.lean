import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterRisk
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterCollision

/-! Unrestricted outer codes with polynomial output size. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Real Finset
open scoped Classical

lemma restrict_admissible {A I U C : Type} [Fintype I] [Fintype U] [Fintype C]
    {X : U → I → A} {ℓ g L : ℕ} (h : Pass.admissible X ℓ g L) (e : C ↪ U) :
    Pass.admissible (X ∘ e) ℓ g L := by
  intro S hS
  rw [← card_map (f:=e)]
  exact le_trans (card_le_card (fun u hu => by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)) (h S hS)

def nonlinearFailure (q N M n : ℕ) : ℝ :=
  2*M/(q:ℝ)^N + n*exp (-(N:ℝ))

theorem nonlinear_outer (A C U I : Type) {T : Type} [Fintype T] [AddCommGroup A] [Fintype A]
    [Fintype I] [DecidableEq I] [Fintype C] [Fintype U] [Nonempty U] [DecidableEq U]
    (ℓ g : T → ℕ) (hc : 2*Fintype.card C ≤ Fintype.card U)
    (hℓ : ∀ t, 0 < ℓ t)
    (hs : ∀ t, slack (Fintype.card A) (Fintype.card I) (Fintype.card U) (ℓ t) (g t))
    (hf : nonlinearFailure (Fintype.card A) (Fintype.card I) (Fintype.card U) (Fintype.card T) < 1) :
    ∃ X : C → I → A, Function.Injective X ∧
      ∀ t, Pass.admissible X (ℓ t) (g t) (Fintype.card A-1) := by
  have ha := expurgation_cost (U:=U) (V:=I → A)
  rw [Fintype.card_fun (α:=I) (β:=A),Nat.cast_pow] at ha
  have hb := multi_risk (random_functions U (I → A) (Fintype.card A)) ℓ g
    (fun t => risk_bound Fintype.card_pos Fintype.card_pos (hℓ t) (hs t))
  have hab := (count_or _ _).trans (add_le_add ha hb)
  rw [← mul_add] at hab
  have hf' := mul_lt_mul_of_pos_left hf
    (show 0 < (Fintype.card (U → I → A):ℝ) by positivity)
  rw [mul_one] at hf'
  obtain ⟨X,hX⟩ := count_exists (hab.trans_lt hf')
  have h := not_or.mp hX
  obtain ⟨e,he⟩ := expurgate hc h.1
  exact ⟨X ∘ e,he,fun t => restrict_admissible (Classical.byContradiction (fun hn => h.2 ⟨t,hn⟩)) e⟩

open Lean in
run_cmd do
  for n in #[``restrict_admissible, ``nonlinearFailure, ``nonlinear_outer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
