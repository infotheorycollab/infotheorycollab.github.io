import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterCount
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-! Rank and projection failure for uniform linear maps, by translation
symmetry on the space of maps and its dual. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Module Finset
open scoped Classical

variable {F U V W : Type} [Field F] [Fintype F]
    [AddCommGroup U] [Module F U] [Fintype U]
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W]
    [Fintype (U →ₗ[F] V)]

lemma zero_fiber {A B : Type} [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (h : ∀ x y, f (x+y) = f x+f y) (hs : Function.Surjective f) :
    count (fun x => f x = 0) = Fintype.card A * (1/(Fintype.card B:ℝ)) := by
  rw [count_onto h hs (fun x => x = 0)]
  have hz : count (fun x : B => x = 0) = 1 := by
    rw [count_set _ {0} (fun x => by simp),card_singleton,Nat.cast_one]
  rw [hz]

lemma injectivity_cost :
    count (fun g : U →ₗ[F] V => ¬Function.Injective g) ≤
      (Fintype.card (U →ₗ[F] V):ℝ)*(Fintype.card U/Fintype.card V : ℝ) := by
  let E (x : U) (g : U →ₗ[F] V) := x ≠ 0 ∧ g x = 0
  have he (g : U →ₗ[F] V) (hg : ¬Function.Injective g) : ∃ x, E x g := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hg
    push Not at hg
    obtain ⟨x,hx,hne⟩ := hg
    exact ⟨x,hne,hx⟩
  have hb (x : U) : count (E x) ≤ (Fintype.card (U →ₗ[F] V):ℝ)*(1/Fintype.card V) := by
    by_cases hx : x = 0
    · have hh : count (E x) = 0 := by simp [count,E,hx]
      rw [hh];positivity
    have hs : Function.Surjective (fun g : U →ₗ[F] V => g x) := by
      intro y
      obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F hx
      exact ⟨f.smulRight y,by simp [hf]⟩
    exact (count_mono (Q:=fun g : U →ₗ[F] V => g x = 0) (fun _ h => h.2)).trans_eq
      (zero_fiber (fun _ _ => rfl) hs)
  exact (((count_mono he).trans (count_union E)).trans
    (sum_le_sum (s:=univ) fun x _ => hb x)).trans_eq (by rw [sum_const,nsmul_eq_mul,card_univ];ring)

lemma dual_card (F W : Type) [Field F] [Fintype F] [AddCommGroup W] [Module F W]
    [Fintype W] [FiniteDimensional F W] [Fintype (Dual F W)] :
    Fintype.card (Dual F W) = Fintype.card W := by
  rw [Module.card_eq_pow_finrank (K:=F) (V:=Dual F W),Subspace.dual_finrank_eq,
    Module.card_eq_pow_finrank (K:=F) (V:=W)]

lemma onto_cost [FiniteDimensional F U] [FiniteDimensional F W]
    (π : V →ₗ[F] W) (hp : Function.Surjective π) :
    count (fun g : U →ₗ[F] V => ¬Function.Surjective (π.comp g)) ≤
      (Fintype.card (U →ₗ[F] V):ℝ)*(Fintype.card W/Fintype.card U : ℝ) := by
  let : Fintype (Dual F W) := Fintype.ofInjective (fun f : Dual F W => (⇑f : W → F)) DFunLike.coe_injective
  let : Fintype (Dual F U) := Fintype.ofInjective (fun f : Dual F U => (⇑f : U → F)) DFunLike.coe_injective
  let E (u : Dual F W) (g : U →ₗ[F] V) := u ≠ 0 ∧ u.comp (π.comp g) = 0
  have he (g : U →ₗ[F] V) (hg : ¬Function.Surjective (π.comp g)) : ∃ u, E u g := by
    have hn := mt LinearMap.range_eq_top.mp hg
    obtain ⟨f,hf,hu⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn) inferInstance
    refine ⟨f,hf,?_⟩
    ext x
    have hx : f (π.comp g x) ∈ (LinearMap.range (π.comp g)).map f :=
      ⟨_,⟨x,rfl⟩,rfl⟩
    rw [hu,Submodule.mem_bot] at hx
    exact hx
  have hb (u : Dual F W) : count (E u) ≤
      (Fintype.card (U →ₗ[F] V):ℝ)*(1/Fintype.card U) := by
    by_cases hu : u = 0
    · have hh : count (E u) = 0 := by simp [count,E,hu]
      rw [hh];positivity
    have hs : Function.Surjective (fun g : U →ₗ[F] V => u.comp (π.comp g)) := by
      obtain ⟨w,hw⟩ : ∃ w, u w ≠ 0 := by
        by_contra! h
        exact hu (LinearMap.ext h)
      obtain ⟨v,hv⟩ := hp ((u w)⁻¹ • w)
      intro z
      refine ⟨z.smulRight v,LinearMap.ext (fun x => ?_)⟩
      simp [hv,map_smul,hw]
    refine (count_mono (Q:=fun g : U →ₗ[F] V => u.comp (π.comp g) = 0)
      (fun _ h => h.2)).trans_eq ?_
    rw [zero_fiber (f:=fun g : U →ₗ[F] V => u.comp (π.comp g))
      (fun _ _ => by ext; simp) hs,dual_card]
  exact (((count_mono he).trans (count_union E)).trans
    (sum_le_sum (s:=univ) fun u _ => hb u)).trans_eq (by
      rw [sum_const,nsmul_eq_mul,card_univ,dual_card];ring)

open Lean in
run_cmd do
  for n in #[``zero_fiber, ``injectivity_cost, ``dual_card, ``onto_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
