import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTrueWord
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceKL
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.Geometry

/-! Four-input example. Concrete receiver and warden laws and receiver moments, in nats. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def fourP : Option (Fin 4) → ProbDist (Fin 4)
  | none => ⟨![1/2,1/8,1/4,1/8],by intro y; fin_cases y <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩
  | some i => if i.val < 2 then
      ⟨![1/2,1/2,0,0],by intro y; fin_cases y <;> norm_num,
        by norm_num [Fin.sum_univ_succ]⟩
    else ⟨![1,0,0,0],by intro y; fin_cases y <;> norm_num,
      by norm_num [Fin.sum_univ_succ]⟩

def fourU : Fin 4 → Fin 3 → ℝ :=
  ![![3/8,-1/8,-1/4],![1/8,-3/8,1/4],![1/4,-1/4,0],![5/8,-3/8,-1/4]]

def fourQ : Option (Fin 4) → ProbDist (Fin 3)
  | none => ⟨fun _ => 1/3,by intros; norm_num,by norm_num [Fin.sum_univ_succ]⟩
  | some i => ⟨fun z => (1+fourU i z)/3,
    by intro z; fin_cases i <;> fin_cases z <;> norm_num [fourU],
    by fin_cases i <;> norm_num [Fin.sum_univ_succ,fourU]⟩

theorem fourP_pos (y) : 0 < (fourP none).pmf y := by
  fin_cases y <;> norm_num [fourP]

theorem fourQ_pos (i z) : 0 < (fourQ i).pmf z := by
  cases i with
  | none => norm_num [fourQ]
  | some i => fin_cases i <;> fin_cases z <;> norm_num [fourQ,fourU]

theorem fourReceiver (i : Fin 4) :
    klNats (fourP (some i)) (fourP none) = log 2 ∧
    trueRowVar (fourP none) (fourP (some i)) = if i.val < 2 then (log 2)^2 else 0 := by
  have h4 : log 4 = 2*log 2 := by
    have he := log_pow (2:ℝ) 2; norm_num at he; exact he
  fin_cases i <;> norm_num [klNats_eq_sum,trueRowVar,trueRowMean,trueRowLog,fourP,
    Fin.sum_univ_succ,h4] <;> constructor <;> ring

end
open Lean in
run_cmd do
  for decl in [``fourP,
      ``fourU,
      ``fourQ,
      ``fourP_pos,
      ``fourQ_pos,
      ``fourReceiver] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
