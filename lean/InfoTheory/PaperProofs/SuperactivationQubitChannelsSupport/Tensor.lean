import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {X B E Y C F : Type} [Fintype B] [Fintype E] [DecidableEq X]
  [Fintype C] [Fintype F] [DecidableEq Y] (N : Chan X B E)

lemma Chan.orth (x y : X) :
    (∑ b, ∑ e, conj (N.V (b,e) x) * N.V (b,e) y) = if x = y then 1 else 0 := by
  have h := congrArg (fun M => M x y) N.iso
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Complex.star_def] using h

def Chan.tensor (L : Chan Y C F) : Chan (X × Y) (B × C) (E × F) where
  V := Matrix.of fun i j => N.V (i.1.1,i.2.1) j.1 * L.V (i.1.2,i.2.2) j.2
  iso := by
    ext ⟨x,u⟩ ⟨y,v⟩
    rw [Matrix.mul_apply, Matrix.one_apply, ← Equiv.sum_comp (Equiv.prodProdProdComm B E C F)]
    simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply,Matrix.of_apply,
      Equiv.prodProdProdComm,Equiv.coe_fn_mk,Complex.star_def,map_mul]
    simp_rw [mul_mul_mul_comm (conj (N.V _ x)) (conj (L.V _ u)) (N.V _ y) (L.V _ v),
      ← Finset.mul_sum, L.orth, ← Finset.sum_mul, N.orth]
    by_cases h : x = y <;> by_cases k : u = v <;> simp [h,k]

def Chan.power (n : ℕ) : Chan (Fin n → X) (Fin n → B) (Fin n → E) where
  V := Matrix.of fun i j => ∏ a, N.V (i.1 a,i.2 a) (j a)
  iso := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply,Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      map_prod, ← Finset.prod_mul_distrib]
    let f (a : Fin n) (b : B) (e : E) := conj (N.V (b,e) (x a)) * N.V (b,e) (y a)
    have hs (b : Fin n → B) :
        (∑ e : Fin n → E, ∏ a, f a (b a) (e a)) = ∏ a, ∑ e, f a (b a) e :=
      (Fintype.prod_sum (κ := fun _ : Fin n => E) (fun a => f a (b a))).symm
    change (∑ b : Fin n → B, ∑ e : Fin n → E, ∏ a, f a (b a) (e a)) = _
    simp_rw [hs]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => B) (fun a b => ∑ e, f a b e)]
    simp only [f,N.orth]
    by_cases h : x = y
    · simp [h]
    rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def Chan.Q [Fintype X] [DecidableEq B] [DecidableEq E] :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ (N.power n).Q1 / (n:ℝ) = r}


open Lean in
run_cmd do
  for n in #[``Chan.orth, ``Chan.tensor, ``Chan.power, ``Chan.Q] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
