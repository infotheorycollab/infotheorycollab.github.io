import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferProject
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferShare
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


variable (A : DMC X Y) (B : DMC X Z)

lemma count_share {n : ℕ} {t : ℝ} (ht : t = 1 / ((n:ℝ)+1)) (a b : ℝ) :
    ((n:ℝ)+1)*(t*a + (1-t)*b) = a+n*b := by
  have e : ((n:ℝ)+1)*t = 1 := by rw [ht,mul_one_div];exact div_self (by positivity)
  linarith only [congrArg (· * a) e, congrArg (· * b) e]

lemma uniform_share (n : ℕ) (l r : Layer X) :
    ∃ u : Layer X, l.info B + n*r.info B ≤ ((n:ℝ)+1)*u.info B ∧
      l.avg A + n*r.avg A = ((n:ℝ)+1)*u.avg A ∧
      A.mutualInfo l.mix + n*A.mutualInfo r.mix ≤ ((n:ℝ)+1)*A.mutualInfo u.mix := by
  let t := 1/((n:ℝ)+1)
  have hp : 0 < (n:ℝ)+1 := by positivity
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by unfold t;positivity,
    (div_le_iff₀ hp).mpr (by simp)⟩
  refine ⟨share t ht l r,?_,?_,?_⟩
  · rw [← count_share (n:=n) (t:=t) rfl]
    exact mul_le_mul_of_nonneg_left (share_info _ ht ..) hp.le
  · rw [share_avg,count_share (n:=n) (t:=t) rfl]
  · rw [← count_share (n:=n) (t:=t) rfl]
    exact mul_le_mul_of_nonneg_left (share_mi _ ht ..) hp.le

lemma power_zero (P : ProbDist (Fin 0 → X)) : (A.power 0).mutualInfo P = 0 := by
  have h := dmcPower_mutualInfo_le_sum A 0 P
  exact le_antisymm (by simp at h;exact h) (dmc_mutualInfo_nonneg ..)

/-- Two-output block reduction with a common witness for the weak rate, sum rate and
total channel-information bounds. No ordering of the two channels is used. -/
theorem single [Nonempty X] (n : ℕ) (l : Layer (Fin n → X)) :
    ∃ u : Layer X, l.info (B.power n) ≤ n*u.info B ∧
      l.info (B.power n) + l.avg (A.power n) ≤ n*(u.info B + u.avg A) ∧
      (A.power n).mutualInfo l.mix ≤ n*A.mutualInfo u.mix := by
  induction n with
  | zero =>
    refine ⟨⟨Unit,ProbDist.uniform,fun _ => ProbDist.uniform⟩,?_⟩
    simp [Layer.info,Layer.avg,power_zero]
  | succ n ih =>
    obtain ⟨a,b,h₁,h₂,h₃⟩ := split_block A B n l
    obtain ⟨r,g₁,g₂,g₃⟩ := ih b
    obtain ⟨u,f₁,f₂,f₃⟩ := uniform_share A B n a r
    refine ⟨u,?_⟩
    rw [Nat.cast_succ]
    exact ⟨by linarith only [h₁,g₁,f₁], by linarith only [h₂,g₂,f₁,f₂],
      by linarith only [h₃,g₃,f₃]⟩

open Lean in
run_cmd do
  for n in #[``count_share, ``uniform_share, ``power_zero, ``single] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
