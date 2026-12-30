import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Channel
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Paths
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Constants
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset
namespace Xor

def output (v : Bool × Bool) := v.1 ^^ v.2

def law (v : Bool × Bool) : ProbDist Bool where
  pmf y := if output v = y then 1 else 0
  nonneg _ := by split <;> norm_num
  sum_one := by simp

def C : Channel Bool Bool Bool Bool Bool Bool Bool (Bool × Bool) (Bool × Bool) :=
  ⟨fair,fair,id,id,fun _ _ => law,andLoss,andLoss⟩

theorem tag_inj : Function.Injective C.tag := fun _ _ h => h

theorem first_inj : Function.Injective C.first :=
  fun _ _ h => tag_inj (congrArg Prod.fst h)

theorem second_inj : Function.Injective C.second :=
  fun _ _ h => tag_inj (congrArg Prod.fst h)

theorem cut_zero {T : Type} {g : Bool × Bool → T} (hg : Function.Injective g)
    (V : Cloud Bool Bool) : C.cut V g = 0 := by
  simp [Channel.cut,Cloud.avg,fun i => state_revealed C.a C.b (V.atLabel i) C.W hg]

theorem bit_bound (p : ProbDist Bool) : shannonEntropy p ≤ 1 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  simpa [log2,hl.ne'] using Bridge.shannonEntropy_le_log2_card p

theorem fair_entropy : shannonEntropy fair = 1 := by
  rw [entropy_bit]
  change binEntropy (1/2) / log 2 = 1
  rw [binEntropy_eq_log_two.mpr (by norm_num),div_self (log_pos (by norm_num)).ne']

theorem process_bound (t : ℕ) : C.region t ⊆ paths t := by
  rintro x ⟨z,hz,U,hx⟩
  obtain ⟨_,_,hd,he,r,s,_,_,hr,hs,h₁,h₂,_,_⟩ := hx
  rw [cut_zero first_inj] at h₁
  rw [cut_zero second_inj] at h₂
  have ha : C.budget₁ U ≤ 1 := U.avg_le fun _ => bit_bound _
  have hb : C.budget₂ U ≤ 1 := U.avg_le fun _ => bit_bound _
  apply protocol_paths hz _ (add_le_add hd he)
  have hf : shannonEntropy C.a = 1 := fair_entropy
  have hg : shannonEntropy C.b = 1 := fair_entropy
  unfold total
  linarith only [hr,hs,h₁,h₂,ha,hb,hf,hg]

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.tag_inj, ``Xor.first_inj, ``Xor.second_inj, ``Xor.cut_zero, ``Xor.bit_bound, ``Xor.fair_entropy, ``Xor.process_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
