import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Projection
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

variable {α : Type}

def distorted (S : Finset α) (f : α → ι → ℤ) (v : ι → ZMod q) :=
  S.filter fun x => ∃ y ∈ S, f x ≠ f y ∧ linearHash (f x) v = linearHash (f y) v

theorem distorted_le (S : Finset α) (f : α → ι → ℤ) (v : ι → ZMod q) :
    ((distorted S f v).card:ℝ) ≤ clashes S f v := by
  let E := fun x y => f x ≠ f y ∧ linearHash (f x) v = linearHash (f y) v
  let e := fun x y => if E x y then (1:ℝ) else 0
  have hn (x y) : 0 ≤ e x y := by unfold e; split <;> norm_num
  have he (x : α) (_ : x ∈ S) :
      (if ∃ y ∈ S, E x y then (1:ℝ) else 0) ≤ ∑ y ∈ S, e x y := by
    split
    next h =>
      obtain ⟨y,hy,hxy⟩ := h
      exact le_trans (by simp [e,hxy]) (Finset.single_le_sum (fun z _ => hn x z) hy)
    exact Finset.sum_nonneg fun y _ => hn x y
  have h := Finset.sum_le_sum he
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact h

theorem undistorted {S : Finset α} {f : α → ι → ℤ} {v : ι → ZMod q}
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (h : x ∉ distorted S f v)
    (he : linearHash (f x) v = linearHash (f y) v) : f x = f y := by
  by_contra hne
  exact h (Finset.mem_filter.mpr ⟨hx,y,hy,hne,he⟩)

open Lean in
run_cmd do
  for n in #[``distorted, ``distorted_le, ``undistorted] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
