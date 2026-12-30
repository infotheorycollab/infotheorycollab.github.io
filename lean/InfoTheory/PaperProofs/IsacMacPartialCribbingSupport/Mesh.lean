import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Round
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset
namespace Xor

def node (N i : ℕ) : ℝ := 1/2+(i:ℝ)/(2*N)

theorem first_node (N : ℕ) : node N 0 = 1/2 := by simp [node]

theorem last_node {N : ℕ} (hN : 0 < N) : node N N = 1 := by
  unfold node
  field_simp
  <;> ring

theorem node_pos (N i : ℕ) : 1/2 ≤ node N i := by
  unfold node
  exact le_add_of_nonneg_right (by positivity)

theorem node_step (N i : ℕ) : node N (i+1)-node N i = 1/(2*(N:ℝ)) := by
  unfold node
  push_cast
  ring

theorem node_mono {N i j : ℕ} (h : i ≤ j) : node N i ≤ node N j := by
  unfold node
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))

def param {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) : Param :=
  ⟨node N i, (show (0:ℝ) ≤ 1/2 by norm_num).trans (node_pos N i),
    (node_mono hi).trans_eq (last_node hN)⟩

def payoff (N : ℕ) := ∑ i ∈ range N, contribution (node N i) (node N (i+1))

theorem tail_rounds {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    residualAt (param hN hi) (2*(N-i))
      (∑ j ∈ Finset.Ico i N, contribution (node N j) (node N (j+1))) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have h : param hN (le_refl N) = Xor.hi := Subtype.ext (last_node hN)
    rw [h]; simpa using base
  | of_succ i hik ih =>
    rw [sum_eq_sum_Ico_succ_bot hik,show 2*(N-i) = 2*(N-(i+1))+2 by omega]
    exact advance (u := param hN (by omega : i ≤ N))
      (v := param hN hik) ((by norm_num : (0:ℝ) < 1/2).trans_le (node_pos N i))
      (node_mono (Nat.le_succ i)) ih

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.first_node, ``Xor.last_node, ``Xor.node_pos, ``Xor.node_step, ``Xor.node_mono, ``Xor.tail_rounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
