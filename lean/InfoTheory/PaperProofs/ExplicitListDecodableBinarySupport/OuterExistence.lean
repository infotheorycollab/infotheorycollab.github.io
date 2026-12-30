import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterRisk
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterProject

/-! Finite existence of linear outer codes with joint list-recovery and
uniformity of every small projection, including injectivity. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Real Finset
open scoped Classical

def linearFailure (q N M k n : ℕ) : ℝ :=
  M/(q:ℝ)^N + 2^N*(q:ℝ)^k/M + n*exp (-(N:ℝ))

theorem linear_outer (F U I : Type) {T : Type} [Fintype T] [Field F] [Fintype F]
    [Fintype I] [DecidableEq I] [AddCommGroup U] [Module F U] [Fintype U]
    [FiniteDimensional F U] (k : ℕ) (ℓ g : T → ℕ)
    (hℓ : ∀ t, 0 < ℓ t)
    (hs : ∀ t, slack (Fintype.card F) (Fintype.card I) (Fintype.card U) (ℓ t) (g t))
    (hf : linearFailure (Fintype.card F) (Fintype.card I) (Fintype.card U) k (Fintype.card T) < 1) :
    ∃ X : U →ₗ[F] (I → F), Function.Injective X ∧ Pass.Uniform X k ∧
      ∀ t, Pass.admissible X (ℓ t) (g t) (Fintype.card F^(Fintype.card F-1)) := by
  let : Fintype (U →ₗ[F] (I → F)) := Fintype.ofInjective
    (fun f : U →ₗ[F] (I → F) => (⇑f : U → I → F)) DFunLike.coe_injective
  have ha := injectivity_cost (F:=F) (U:=U) (V:=I → F)
  rw [Fintype.card_fun,Nat.cast_pow] at ha
  have hb := projection_cost (F:=F) (U:=U) (I:=I) k
  have hc := multi_risk (random_linear (U:=U) (V:=I → F) (F:=F) (Fintype.card F)) ℓ g
    (fun t => risk_bound Fintype.card_pos Fintype.card_pos (hℓ t) (hs t))
  have hab := (count_or _ _).trans (add_le_add ha hb)
  have habc := (count_or _ _).trans (add_le_add hab hc)
  rw [← mul_add,← mul_add] at habc
  have hf' := mul_lt_mul_of_pos_left hf
    (show 0 < (Fintype.card (U →ₗ[F] (I → F)):ℝ) by positivity)
  rw [mul_one] at hf'
  obtain ⟨X,hX⟩ := count_exists (habc.trans_lt hf')
  push Not at hX
  exact ⟨X,hX.1.1,hX.1.2,hX.2⟩

open Lean in
run_cmd do
  for n in #[``linearFailure, ``linear_outer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
