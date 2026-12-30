import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferCondition
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open Split InfoTheory.Bridge


lemma ln_together {A : DMC X Y} {B : DMC X Z} (h : LN A B) (R : DMC X T) :
    LN (together R A) (together R B) := by
  intro l
  rw [info_chain,info_chain]
  exact add_le_add le_rfl (Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (h _) ((R.joint l.mix).snd.nonneg z))

lemma info_swap (l : Layer X) (A : DMC X Y) (B : DMC X Z) :
    l.info (together A B) = l.info (together B A) := by
  rw [Layer.info,Layer.info,swap,avg_swap]

lemma ln_precomp {A : DMC X Y} {B : DMC X Z} (h : LN A B) (f : T → X) :
    LN (dmcPrecomp A f) (dmcPrecomp B f) := by
  intro l
  rw [pre_info,pre_info]
  exact h _

theorem ln_power {A : DMC X Y} {B : DMC X Z} (h : LN A B) (n : ℕ) :
    LN (A.power n) (B.power n) := by
  induction n with
  | zero =>
    intro l
    simp [Layer.info,Layer.avg,power_zero]
  | succ n ih =>
    intro l
    rw [succ_info,succ_info]
    refine le_trans (ln_together (ln_precomp ih (tail n)) _ l) ?_
    rw [info_swap,info_swap l (dmcPrecomp A (head n))]
    exact ln_together (ln_precomp h (head n)) _ l

lemma middle_ln {A : DMC X Y} {B : DMC X Z} (h : LN A B) (l : Tower X) :
    l.middle B ≤ l.middle A := by
  have e (R : Type) [Fintype R] (Q : DMC X R) :
      l.middle Q = ∑ i, l.weight.pmf i * (l.inner i).info Q := by
    simp only [Tower.middle,Tower.avg,Layer.avg,Tower.outer,Layer.info,mul_sub,Finset.sum_sub_distrib]
    rfl
  rw [e Z,e Y]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (l.weight.nonneg _)

open Lean in
run_cmd do
  for n in #[``ln_together, ``info_swap, ``ln_precomp, ``ln_power, ``middle_ln] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
