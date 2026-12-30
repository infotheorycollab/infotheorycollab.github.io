import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonShell
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellIntersection

/-! Double counting the same distance shell in the slice and the cube. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
open Finset Spectrum
variable {n w r : ℕ}

theorem shell_balance (hn : 2*w ≤ n) (hr : r ≤ w) :
    n.choose w*(w.choose r*(n-w).choose r) = n.choose (2*r)*commonCount n w (2*r) := by
  have h₀ : r ≤ n-w := by omega
  have h₁ : r ≤ 2*r := by omega
  have h₂ : w-r ≤ n-r := by omega
  have h₃ : w-r ≤ n-2*r := by omega
  have h : (n-r).choose (w-r)*(n-w).choose r = (n-r).choose r*(n-2*r).choose (w-r) := by
    rw [← Nat.choose_symm h₂,show n-r-(w-r)=n-w by omega,Nat.choose_mul h₀,
      show n-r-r=n-2*r by omega,← Nat.choose_symm h₃,show n-2*r-(w-r)=n-w-r by omega]
  rw [commonCount,ite_eq_left (by omega : (2*r)%2=0 ∧ 2*r/2 ≤ w),show 2*r/2=r by omega,
    ← Nat.mul_assoc,Nat.choose_mul hr,Nat.mul_assoc,h,← Nat.mul_assoc (n.choose (2*r)),
    Nat.choose_mul h₁,show 2*r-r=r by omega,Nat.mul_assoc]

theorem shell_positive (hn : 2*w ≤ n) (hr : r ≤ w) (x : Slice n w) :
    (shell x r).Nonempty := by
  rw [← Finset.card_pos,shell_card x hr]
  exact Nat.mul_pos (Nat.choose_pos hr) (Nat.choose_pos (by omega))

open Lean Elab Command in
run_cmd do
  for result in #[``shell_balance,``shell_positive] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
