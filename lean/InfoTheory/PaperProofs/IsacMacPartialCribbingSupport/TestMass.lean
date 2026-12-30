import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Guess
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Decode
variable {X S M Y : Type} [Fintype X] [Fintype S] [Fintype M] [Fintype Y] [Nonempty M]

variable (p : ProbDist X) (W : X → ProbDist Y) (f : X → S) (m : X → M)
  (Q : S → ProbDist Y) (d : S → Y → M)

def codeword (v : X × Y) := (f v.1,v.2,m v.1)

theorem code_sum (h : Function.Injective fun x => (f x,m x)) :
    ∑ v, test (p.map f) Q d (codeword f m v) ≤ 1 := by
  have hi : Function.Injective (codeword (Y:=Y) f m) := by
    rintro ⟨x,y⟩ ⟨a,b⟩ e
    simp only [codeword,Prod.mk.injEq] at e
    exact Prod.ext (h (Prod.ext e.1 e.2.2)) e.2.1
  rw [← sum_image hi.injOn]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    test_nonneg _ _ _ i).trans (test_sum _ _ _)

theorem side_lower (x : X) : p.pmf x ≤ (p.map f).pmf (f x) := by
  simpa [ProbDist.map] using single_le_sum (f:=fun u => if f u = f x then p.pmf u else 0)
    (fun u _ => by split <;> [exact p.nonneg u;exact le_rfl]) (mem_univ x)

def supports := ∀ x, 0 < p.pmf x → ∀ y, 0 < (W x).pmf y → 0 < (Q (f x)).pmf y

theorem test_pos (ha : supports p W f Q) {x : X} {y : Y}
    (hp : 0 < p.pmf x * (W x).pmf y) :
    0 < test (p.map f) Q d (codeword f m (x,y)) := by
  have hx := pos_of_mul_pos_left hp ((W x).nonneg y)
  have hy := pos_of_mul_pos_right hp (p.nonneg x)
  exact mul_pos (hx.trans_le (side_lower p f x)) (mul_pos (ha x hx y hy) (weight_pos _ _))

end Decode
open Lean in
run_cmd do
  for n in #[``Decode.codeword, ``Decode.code_sum, ``Decode.side_lower, ``Decode.supports, ``Decode.test_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
