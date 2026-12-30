import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CostMatrix
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Thinning
open scoped Classical
namespace Strategy.MatrixCode
variable {A D M N : Type} [Fintype A] [Fintype D] [Fintype M] [Fintype N]
    [Nonempty M] [Nonempty N] {E : Experiment} (C : MatrixCode E A D)
    (u : M ↪ A) (v : N ↪ D)

def restrict : MatrixCode E M N where
  u := C.u ∘ u
  v := C.v ∘ v
  d z := (Function.invFun u (C.d z).1,Function.invFun v (C.d z).2)
  a := C.a ∘ u
  b := C.b ∘ v

theorem err_le (x : M) (y : N) :
    (C.restrict u v).err x y ≤ C.err (u x) (v y) := by
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
    ((E.W (C.u (u x),C.v (v y))).nonneg z)
  by_cases h : (u x,v y) = C.d z
  · simp [miss,restrict,← h,Function.leftInverse_invFun u.injective x,
      Function.leftInverse_invFun v.injective y]
  simp only [miss,if_neg h]
  split <;> norm_num

theorem matrix_le {f g : M → N → ℝ} (h : ∀ x y, f x y ≤ g x y) : matrix f ≤ matrix g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun y _ => h x y

theorem err_nonneg (x : A) (y : D) : 0 ≤ C.err x y := by
  refine sum_nonneg fun z _ => mul_nonneg ((E.W _).nonneg z) ?_
  unfold miss
  split <;> norm_num

theorem exact_code {n : ℕ} {r s δ ε : ℝ} (P : MatrixCode E (Mail r n) (Mail s n))
    (hl : matrix P.left ≤ δ) (hr : matrix P.right ≤ ε) :
    E.realizes n r s δ ε (matrix P.err) := by
  refine ⟨?_,P.u,P.v,P.d,P.a,P.b,uniform_mistake _ _ _ _,?_,?_⟩
  · unfold matrix avg
    exact div_nonneg (sum_nonneg fun x _ => div_nonneg
      (sum_nonneg fun y _ => P.err_nonneg x y) (by positivity)) (by positivity)
  · rw [uniform_risk]
    exact hl
  · rw [uniform_risk]
    unfold matrix
    rw [avg_swap]
    exact hr
end Strategy.MatrixCode
open Lean in
run_cmd do
  for n in #[``Strategy.MatrixCode.restrict, ``Strategy.MatrixCode.err_le, ``Strategy.MatrixCode.matrix_le, ``Strategy.MatrixCode.err_nonneg, ``Strategy.MatrixCode.exact_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
