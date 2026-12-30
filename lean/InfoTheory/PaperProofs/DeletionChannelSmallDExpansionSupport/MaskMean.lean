import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Masks
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealDisk

/-! The mask expectation on a translated window. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask

variable {m n r : ℕ}

def slice (x : ℕ → Bool) (a m : ℕ) : Word m := fun i => x (a+i.val)

theorem slice_append (x : ℕ → Bool) (a m n : ℕ) :
    slice x a (m+n) = Fin.append (slice x a m) (slice x (a+m) n) := by
  funext i
  cases i using Fin.addCases <;> simp [slice,Fin.append_left,Fin.append_right,Nat.add_assoc]

theorem slice_left (x : Word m) (z : Word n) :
    slice (padded (Fin.append x z)) 0 m = x := by
  funext i
  simp [slice,padded,show i.val < m+n by omega]
  exact Fin.append_left _ _ _

theorem slice_right (x : Word m) (z : Word n) (a : ℕ) :
    slice (padded (Fin.append x z)) (m+a) r = slice (padded z) a r := by
  funext i
  simp only [slice,padded,Nat.add_assoc]
  by_cases h : a+i.val < n
  · rw [dite_eq_left (by omega),dite_eq_left h]
    exact Fin.append_right x z ⟨a+i.val,h⟩
  · rw [dite_eq_right (by omega),dite_eq_right h]

theorem slice_all (x : Word n) : slice (padded x) 0 n = x := by
  funext i
  simp [slice,padded]

theorem marginal (d : ℝ) (f : Word m → ℝ) (a N : ℕ) (h : a+m ≤ N) :
    (∑ D : Word N, weight d D * f (slice (padded D) a m)) =
      ∑ D : Word m, weight d D * f D := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc,← Equiv.sum_comp (joinEquiv a (m+b)),Fintype.sum_prod_type]
  have hh (x : Word a) (z : Word (m+b)) :
      slice (padded (Fin.append x z)) a m = slice (padded z) 0 m := by
    simpa using slice_right (r := m) x z 0
  simp only [joinEquiv,Equiv.coe_fn_mk,weight_append,hh,mul_assoc,← mul_sum,← sum_mul,
    total,one_mul]
  rw [← Equiv.sum_comp (joinEquiv m b),Fintype.sum_prod_type]
  simp only [joinEquiv,Equiv.coe_fn_mk,weight_append,slice_left,← sum_mul,← mul_sum,
    total,mul_one]

open Lean in
run_cmd do
  for nm in #[``slice_append,``slice_left,``slice_right,``slice_all,``marginal] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Mask
end
