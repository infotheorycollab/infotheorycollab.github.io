import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockBeta
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockRational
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

open intervalIntegral Polynomial

def focus (m : ℕ) : ℝ[X] := (C 4 * X * (C 1-X)) ^ m

theorem focus_degree (m : ℕ) : (focus m).natDegree ≤ 2*m := by
  unfold focus
  rw [natDegree_pow,mul_comm 2]
  apply Nat.mul_le_mul_left
  refine natDegree_mul_le.trans ?_
  have h : natDegree (C (4:ℝ) * X) ≤ natDegree (C (4:ℝ)) + natDegree (X : ℝ[X]) := natDegree_mul_le
  have g := natDegree_sub_le (C (1:ℝ)) X
  simp only [natDegree_C,natDegree_X] at h g
  omega

theorem focus_eval (m : ℕ) (s : ℝ) : (focus m).eval s = bump s ^ m := by
  simp [focus,bump]

theorem focus_end {m : ℕ} (hm : 0 < m) : (focus m).eval 1 = 0 := by
  rw [focus_eval]
  simp [bump,zero_pow hm.ne']

theorem focused {m : ℕ} (hm : 0 < m) {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1))
    {A B : ℝ} (h : ∀ s ∈ Ioo (0:ℝ) 1, A - B / bump s ≤ F s)
    (hg : (4*m+1:ℝ)*B < 4*m*A) :
    0 < ∫ s in (0:ℝ)..1, (focus m).eval s ^ 2 * F s := by
  have hl (k : ℕ) (v : ℝ) : IntervalIntegrable (fun s => v*bump s ^ k)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (bump_cont.pow k)).intervalIntegrable _ _
  have hu : IntervalIntegrable (fun s => (focus m).eval s ^ 2 * F s)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact ((focus m).continuous.pow 2).continuousOn.mul hc
  refine lt_of_lt_of_le ?_ (integral_mono_on_of_le_Ioo zero_le_one
    ((hl (2*m) A).sub (hl (2*m-1) B)) hu ?_)
  · rw [integral_sub (hl _ _) (hl _ _),integral_const_mul,integral_const_mul]
    change 0 < A*moment (2*m)-B*moment (2*m-1)
    have hr := moment_ratio (show 0 < 2*m by omega)
    push_cast at hr
    have hmul := mul_lt_mul_of_pos_right hg (moment_pos (2*m))
    apply pos_of_mul_pos_right _ (show 0 ≤ (4:ℝ)*m by positivity)
    linarith only [hmul,congrArg (fun x => B*x) hr]
  · intro s hs
    have hp := bump_pos hs
    rw [focus_eval,← pow_mul,Nat.mul_comm m]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h s hs) (pow_nonneg hp.le _))
    have he : bump s ^ (2*m) = bump s ^ (2*m-1)*bump s := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*m)]
    rw [he]
    field_simp
    <;> exact le_of_eq (by ring)

end Block
open Lean in
run_cmd do
  for n in #[``Block.focus_degree, ``Block.focus_eval, ``Block.focus_end, ``Block.focused] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
