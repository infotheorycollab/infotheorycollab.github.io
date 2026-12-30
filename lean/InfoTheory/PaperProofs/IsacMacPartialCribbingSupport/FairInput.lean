import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorModel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset
namespace Xor

def independent : Cloud Bool Bool :=
  ⟨1,ProbDist.uniform,fun _ => fair,fun _ => fair⟩

theorem id_fair : fair.map id = fair := by
  have h : ∀ p q : ProbDist Bool, (∀ x, p.pmf x = q.pmf x) → p = q := by
    rintro ⟨p,_,_⟩ ⟨q,_,_⟩ he
    congr 1
    exact funext he
  apply h
  intro x
  cases x <;> simp [ProbDist.map]

theorem budget : C.budget₁ independent = 1 ∧ C.budget₂ independent = 1 := by
  have ha : independent.avg (fun _ => shannonEntropy (fair.map id)) = 1 := by
    rw [id_fair,fair_entropy,Cloud.avg]
    simp only [mul_one,ProbDist.sum_one]
  exact ⟨ha,ha⟩

theorem uniform (v : Bool × Bool) : independent.law.pmf v = 1/4 := by
  change (∑ i : Fin 1, (ProbDist.uniform (α := Fin 1)).pmf i * (fair.prod fair).pmf v) = 1/4
  rcases v with ⟨x,y⟩
  cases x <;> cases y <;>
    norm_num [Cloud.law,Cloud.atLabel,independent,ProbDist.prod,ProbDist.uniform,
      fair,ProbDist.bernoulli]

theorem half (v : Bool × Bool) (y : Bool) :
    jointMass independent.law law (fun _ => ()) v y = 1/2 := by
  classical
  cases y <;> norm_num [jointMass,Fintype.sum_prod_type,uniform,law,output]

theorem bit_info (v : Bool × Bool) :
    ∑ y, (law v).pmf y * log2 ((law v).pmf y * fiber independent.law (fun _ => ()) v /
      jointMass independent.law law (fun _ => ()) v y) = 1 := by
  have hf : fiber independent.law (fun _ => ()) v = 1 := by
    simp [fiber,ProbDist.sum_one]
  have hl : log2 2 = 1 := div_self (log_pos (by norm_num)).ne'
  simp only [hf,half]
  rcases v with ⟨x,z⟩
  cases x <;> cases z <;> norm_num [law,output,hl]

theorem joint_bit : C.joint independent = 1 := by
  have hu : gain independent.law law (fun _ => ()) = 1 := by
    simp only [gain,bit_info,mul_one,ProbDist.sum_one]
  change stateGain fair fair independent.law (fun _ _ => law) (fun _ => ()) = 1
  simp only [stateGain,hu,mul_one,ProbDist.sum_one]

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.id_fair, ``Xor.budget, ``Xor.uniform, ``Xor.half, ``Xor.bit_info, ``Xor.joint_bit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
