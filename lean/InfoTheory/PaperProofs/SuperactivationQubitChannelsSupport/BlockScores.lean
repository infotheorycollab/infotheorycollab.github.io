import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockDilation
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable {R X B E : Type} [Fintype R] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq R] [DecidableEq X] [DecidableEq B] [DecidableEq E]

def tests (G : J → Op I) : Op (J × I) :=
  Matrix.of fun i k => if i.1 = k.1 then G i.1 i.2 k.2 else 0

theorem tests_herm {G : J → Op I} (hg : ∀ j, (G j).IsHermitian) :
    (tests G).IsHermitian := by
  ext ⟨j,i⟩ ⟨k,l⟩
  by_cases he : j = k
  · subst k
    simpa [tests] using (hg j).apply i l
  simp [tests,he,Ne.symm he]

theorem score_tests (G : J → Op I) (W D : Op (J × I)) :
    score W D (tests G) = ∑ j, score
      (W.submatrix (Prod.mk j) (Prod.mk j))
      (D.submatrix (Prod.mk j) (Prod.mk j)) (G j) := by
  simp [score,tests,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,
    mul_ite,← Finset.ite_sum_zero,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]

theorem instrument {V : J → Matrix I L ℂ} (hv : (∑ j, (V j)ᴴ * V j) = 1)
    {W : Op L} (hw : W.PosSemidef) (D : Op L) {u : ℝ}
    (hu : u ∈ upperBounds (scores W D)) {G : J → Op I} (hg : ∀ j, (G j).IsHermitian) :
    ∑ j, score (V j * W * (V j)ᴴ) (V j * D * (V j)ᴴ) (G j) ≤ u := by
  rw [← iso_bounds ((stack_mul V).trans hv) hw D] at hu
  have h : score _ _ (tests G) ≤ u := hu ⟨_,tests_herm hg,rfl⟩
  rw [score_tests] at h
  exact h

theorem score_sum (W D : J → Op I) (G : Op I) :
    score (∑ j, W j) (∑ j, D j) G = ∑ j, score (W j) (D j) G := by
  simp only [score,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum,
    Finset.mul_sum,Finset.sum_sub_distrib]
end Block
open Lean in
run_cmd do
  for n in #[``Block.tests, ``Block.tests_herm, ``Block.score_tests, ``Block.instrument, ``Block.score_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
