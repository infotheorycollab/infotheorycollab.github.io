import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.EightRates
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.EightZero
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.BinBudget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
open Filter Real
open scoped Topology

theorem eight_positive {c : ℝ} (hc : 0 < c) :
    capacity (EightExact true true c) = ENNReal.ofReal (1/2) := by
  refine le_antisymm (capacity_upper fun _ h => h.limit.cut) (capacity_lower ?_)
  intro r hr hu
  obtain ⟨R,hR,hR'⟩ := exists_between hu
  refine ⟨hr,?_⟩
  filter_upwards [link_budget hc,bin_budget hr hR,double_messages hr hR,
    (target_limit hR').eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    eventually_gt_atTop 0] with t hl hb hd ht hn
  let m := messages t R
  obtain ⟨f,g,S,hs,he⟩ := random_count (Fin m) (Fin m × Fin m) t
    (show 0 ≤ gap R by unfold gap; linarith)
  have hh : estimate t m (m*m) (gap R) ≤ 1/4 := by
    apply le_trans _ ((estimate_bound t (hr.trans hR.le)).trans (le_of_lt ht))
    change estimate t m (m*m) (gap R) ≤ estimate t (m^2) m (gap R)
    unfold estimate
    push_cast
    exact le_of_eq (by ring)
  rw [show Fintype.card (Fin m × Fin m) = m*m by simp,Fintype.card_fin] at he
  have hm := square_fits t hr hu.le
  obtain ⟨a,ha,hz⟩ := dense_zero hm hl (msg_pos t R) hd hb (union_budget hm hn)
    hs (he.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
  exact ⟨a,fun _ => ha,hz⟩

open Lean in
run_cmd do
  for n in #[``eight_positive] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
