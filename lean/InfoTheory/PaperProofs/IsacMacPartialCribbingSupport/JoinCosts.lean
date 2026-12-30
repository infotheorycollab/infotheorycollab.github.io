import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.JoinExperiment
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PairAverage
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Thinning
namespace Strategy.Reset
variable {E F G : Experiment} {m n : ℕ} (Z : Reset E F G m n)
  {A B C D R S : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype R] [Fintype S]
  [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] [Nonempty R] [Nonempty S]
  (P : MatrixCode E A C) (Q : MatrixCode F B D)
  (u : R ≃ A × B) (v : S ≃ C × D)

theorem joint_error :
    matrix (Z.join P Q u v).err ≤ matrix P.err + matrix Q.err := by
  have h := Thinning.combine u v P.err Q.err 1 1 1
  simp only [one_mul,div_one] at h
  exact (MatrixCode.matrix_le (Z.error P Q u v)).trans_eq h

theorem joint_left :
    matrix (Z.join P Q u v).left =
      (m*matrix P.left + n*matrix Q.left)/(m+n:ℕ) := by
  unfold MatrixCode.left
  simp only [join,Z.dl]
  exact Thinning.combine u v P.left Q.left _ _ _

theorem joint_right :
    matrix (Z.join P Q u v).right =
      (m*matrix P.right + n*matrix Q.right)/(m+n:ℕ) := by
  unfold MatrixCode.right
  simp only [join,Z.dr]
  exact Thinning.combine u v P.right Q.right _ _ _
end Strategy.Reset
open Lean in
run_cmd do
  for n in #[``Strategy.Reset.joint_error, ``Strategy.Reset.joint_left, ``Strategy.Reset.joint_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
