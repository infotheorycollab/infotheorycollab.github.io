import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassChannel
import Mathlib.LinearAlgebra.Lagrange
import InfoTheory.Known.Coding

/-! Uniform projection laws by additive translations and polynomial interpolation. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Finset

theorem uniform_of_onto {A C I : Type} [AddCommGroup A] [AddCommGroup C] [Fintype A] [Fintype C]
    [Fintype I] {X : C → I → A} {k : ℕ} (hx : ∀ x y i, X (x+y) i = X x i+X y i)
    (ho : ∀ J : Finset I, J.card ≤ k → ∀ y : J → A, ∃ x, ∀ i : J, X x i = y i) :
    Uniform X k := by
  classical
  intro J hj g
  choose shift hs using ho J hj
  let L (x : C) := ∏ i ∈ J, g i (X x i)
  have he (x : C) :
      ∑ y : J → A, L (x+shift y) = ∏ i ∈ J, ∑ a, g i a := by
    let F (i : J) (a : A) := g i (X x i + a)
    have hu (i : J) : ∑ a, F i a = ∑ a, g i a :=
      Equiv.sum_comp (Equiv.addLeft (X x i)) (g i)
    have hv (y : J → A) : L (x+shift y) = ∏ i : J, F i (y i) := by
      unfold L
      rw [← prod_attach]
      exact prod_congr rfl (fun i _ => by rw [hx,hs y i])
    simp_rw [hv]
    rw [← Fintype.prod_sum F]
    simp_rw [hu]
    exact prod_attach J (fun i => ∑ a, g i a)
  have ha (y : J → A) : ∑ x, L (x+shift y) = ∑ x, L x := Equiv.sum_comp (Equiv.addRight _) _
  have hh := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun x _ => he x)
  rw [sum_comm] at hh
  simp_rw [ha,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow] at hh
  rw [prod_div_distrib,prod_const,← mul_div_assoc,eq_div_iff (by positivity)]
  rw [mul_comm]
  exact hh

variable {F : Type} [Field F] [Fintype F] {N k : ℕ}

def rs (a : Fin N → F) (k : ℕ) (x : Fin k → F) :=
  Known.reedSolomonEval F a k ((Polynomial.degreeLTEquiv F k).symm x)

theorem rs_uniform {a : Fin N → F} (ha : Function.Injective a) (k : ℕ) :
    Uniform (rs a k) k := by
  classical
  apply uniform_of_onto
  · intro x y i
    simp [rs]
  intro J hj y
  let v (i : J) := a i
  have hv : Set.InjOn v (univ : Finset J) := (ha.comp Subtype.val_injective).injOn
  let g := Lagrange.interpolate univ v y
  have hg : g ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT]
    refine (Lagrange.degree_interpolate_lt y hv).trans_le ?_
    rw [card_univ,Fintype.card_coe]
    exact_mod_cast hj
  refine ⟨Polynomial.degreeLTEquiv F k ⟨g,hg⟩,fun i => ?_⟩
  rw [rs,LinearEquiv.symm_apply_apply]
  exact Lagrange.eval_interpolate_at_node y hv (mem_univ i)

open Lean in
run_cmd do
  for n in #[``uniform_of_onto, ``rs, ``rs_uniform] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
