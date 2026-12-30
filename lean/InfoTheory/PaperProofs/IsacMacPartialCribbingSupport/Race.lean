import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Pick
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.MeanLaws
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode
open scoped Classical
namespace Packing
variable {A W : Type} [Fintype A] [Fintype W] (P : ProbDist A)

def riskOf (f : A → Prop) := mean P (fun a => fault (f a))

theorem risk_mono {f g : A → Prop} (h : ∀ a, 0 < P.pmf a → g a → f a) :
    riskOf P f ≤ riskOf P g :=
  mean_le P fun a ha => fault_le (h a ha)

theorem risk_and (f g : A → Prop) :
    riskOf P (fun a => f a ∧ g a) ≤ riskOf P f + riskOf P g := by
  unfold riskOf
  refine (mean_le P (f:=fun a => fault (f a ∧ g a))
    (g:=fun a => fault (f a) + fault (g a)) (fun a _ => fault_and _ _)).trans_eq ?_
  simp [mean,mul_add,sum_add_distrib]

theorem risk_true : riskOf P (fun _ => True) = 0 := by
  simp [riskOf,fault,mean_const]

def toll (c : ℕ) (x : ℝ) := if 1 < c then c * x else 0

def win (trueTest : A → Prop) (wrong : W → Prop) (test : W → A → Prop) (a : A) :=
  trueTest a ∧ ∀ w, wrong w → ¬ test w a

theorem win_bound (trueTest : A → Prop) (wrong : W → Prop) (test : W → A → Prop)
    (w₀ : W) (hw : ¬ wrong w₀) (x : ℝ) (hx : 0 ≤ x)
    (hf : ∀ w, wrong w → riskOf P (fun a => ¬ test w a) ≤ x) :
    riskOf P (win trueTest wrong test) ≤ riskOf P trueTest + toll (Fintype.card W) x := by
  refine (risk_and P trueTest (fun a => ∀ w, wrong w → ¬ test w a)).trans
    (add_le_add le_rfl ?_)
  unfold toll
  split
  · let f := fun w a => fault (wrong w → ¬ test w a)
    refine le_trans (b:=mean P (fun a => ∑ w, f w a))
      (mean_le P fun a _ => fault_all (fun w => wrong w → ¬ test w a)) ?_
    rw [mean_sum P univ f]
    refine (sum_le_sum (g:=fun _ => x) ?_).trans_eq (by simp)
    intro w _
    by_cases e : wrong w
    · simpa [f,e,riskOf] using hf w e
    · simpa [f,e,fault,mean_const] using hx
  · rename_i hn
    have hs := Fintype.card_le_one_iff.mp (le_of_not_gt hn)
    refine le_trans (risk_mono P (g:=fun _ => True) ?_) (risk_true P).le
    intro a _ _ w e
    exact (hw ((hs w w₀) ▸ e)).elim
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.riskOf, ``Packing.risk_mono, ``Packing.risk_and, ``Packing.risk_true, ``Packing.toll, ``Packing.win, ``Packing.win_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
