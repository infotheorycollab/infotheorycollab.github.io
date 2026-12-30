import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
variable {Ω : Type} [Fintype Ω] {Y X : Ω → Ω → Prop} {a b : ℕ}

def fiber (Y : Ω → Ω → Prop) (x : Ω) : Finset Ω := univ.filter (Y x)

def Flat (Y : Ω → Ω → Prop) (a : ℕ) := ∀ x, (fiber Y x).card = a

def Joint (Y X : Ω → Ω → Prop) := fun x y => Y x y ∧ X x y

theorem success_bound (hy : Equivalence Y) (ha : Flat Y a) (hb : Flat (Joint Y X) b)
    (S : Finset Ω) (hS : ∀ x ∈ S, ∀ y ∈ S, Y x y → X x y) :
    S.card * a ≤ Fintype.card Ω * b := by
  have hrow (x : Ω) : ∑ y : Ω, (if Y x y then 1 else 0 : ℕ) = a := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact ha x
  have hcol (y : Ω) : ∑ x ∈ S, (if Y x y then 1 else 0 : ℕ) ≤ b := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    by_cases h : (S.filter fun x => Y x y).Nonempty
    · obtain ⟨z,hz⟩ := h
      obtain ⟨hs,he⟩ := mem_filter.mp hz
      rw [← hb z]
      apply card_le_card
      intro x hx
      obtain ⟨ht,hx⟩ := mem_filter.mp hx
      have hz := hy.trans he (hy.symm hx)
      exact mem_filter.mpr ⟨mem_univ _,hz,hS z hs x ht hz⟩
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _
  have h := sum_le_sum (s := (univ : Finset Ω)) (fun y _ => hcol y)
  rw [sum_comm] at h
  simpa only [hrow,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] using h

open Lean in
run_cmd do
  for n in #[``fiber, ``Flat, ``Joint, ``success_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
