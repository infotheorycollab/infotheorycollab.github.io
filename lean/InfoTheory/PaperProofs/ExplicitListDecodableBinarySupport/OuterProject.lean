import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterLinear
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassRS

/-! Simultaneous uniformity of small coordinate projections. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Finset
open scoped Classical

variable {F U I : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    [AddCommGroup U] [Module F U] [Fintype U] [FiniteDimensional F U]
    [Fintype (U →ₗ[F] (I → F))]

def project (F : Type) [Field F] (J : Finset I) : (I → F) →ₗ[F] (J → F) where
  toFun v i := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma project_onto (F : Type) [Field F] (J : Finset I) :
    Function.Surjective (project F J) := by
  intro y
  refine ⟨fun i => if h : i ∈ J then y ⟨i,h⟩ else 0,?_⟩
  funext i
  simp [project,i.property]

lemma projection_cost (k : ℕ) :
    count (fun g : U →ₗ[F] (I → F) => ¬Pass.Uniform (fun u => g u) k) ≤
      (Fintype.card (U →ₗ[F] (I → F)):ℝ)*
        (2^Fintype.card I*(Fintype.card F:ℝ)^k / Fintype.card U) := by
  let E (J : Finset I) (g : U →ₗ[F] (I → F)) :=
    J.card ≤ k ∧ ¬Function.Surjective ((project F J).comp g)
  have he (g : U →ₗ[F] (I → F)) (hg : ¬Pass.Uniform (fun u => g u) k) : ∃ J, E J g := by
    by_contra! hh
    apply hg
    apply Pass.uniform_of_onto (fun x y i => by simp)
    intro J hj y
    have hs : Function.Surjective ((project F J).comp g) := Classical.byContradiction fun hn => hh J ⟨hj,hn⟩
    obtain ⟨u,hu⟩ := hs y
    exact ⟨u,congrFun hu⟩
  have hb (J : Finset I) : count (E J) ≤
      (Fintype.card (U →ₗ[F] (I → F)):ℝ)*((Fintype.card F:ℝ)^k/Fintype.card U) := by
    by_cases hJ : J.card ≤ k
    · have hs := onto_cost (U:=U) (project F J) (project_onto F J)
      rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow] at hs
      refine le_trans (count_mono (fun g (h : E J g) => h.2)) (hs.trans ?_)
      gcongr
      exact_mod_cast Fintype.card_pos (α:=F)
    · have hh : count (E J) = 0 := by simp [count,E,hJ]
      rw [hh];positivity
  exact (((count_mono he).trans (count_union E)).trans
    (sum_le_sum (s:=univ) fun J _ => hb J)).trans_eq (by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat];ring)

open Lean in
run_cmd do
  for n in #[``project, ``project_onto, ``projection_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
