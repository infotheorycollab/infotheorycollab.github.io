import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Potential
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Filter
open scoped Topology

theorem branch_limit {α : Type} {l : Filter α} {p q : α → ℝ} {a b : ℝ}
    (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 b))
    (h : ∀ᶠ i in l, 0 ≤ q i ∧ q i ≤ p i ∧ p i ≤ 1) :
    Tendsto (fun i => branch (p i) (q i)) l (𝓝 (branch a b)) := by
  have hm : Tendsto (fun i => q i * log (p i)) l (𝓝 (b * log a)) := by
    by_cases ha : a = 0
    · subst a
      rw [log_zero,mul_zero]
      have hh : Tendsto (fun i => p i * log (p i)) l (𝓝 0) := by
        simpa [Function.comp_def] using (continuous_mul_log.tendsto 0).comp hp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
      · filter_upwards [h] with i hi
        exact mul_le_mul_of_nonpos_right hi.2.1 (log_nonpos (hi.1.trans hi.2.1) hi.2.2)
      · filter_upwards [h] with i hi
        exact mul_nonpos_of_nonneg_of_nonpos hi.1 (log_nonpos (hi.1.trans hi.2.1) hi.2.2)
    exact hq.mul (hp.log ha)
  exact (((tendsto_const_nhds.sub hq).mul ((binEntropy_continuous.tendsto a).comp hp)).sub hm
    |>.sub (hq.mul (tendsto_const_nhds.sub hp))).div_const (log 2)

def square := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

theorem continuous_F : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) square := by
  intro z _
  apply branch_limit (continuousWithinAt_fst.max continuousWithinAt_snd)
    (continuousWithinAt_fst.min continuousWithinAt_snd)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨le_min ht.1.1 ht.2.1,(min_le_left _ _).trans (le_max_left _ _),
    max_le ht.1.2 ht.2.2⟩

theorem slice {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun p => F p q) (Icc (0:ℝ) 1) :=
  by
    intro p hp
    have hc : ContinuousOn (fun x : ℝ => (x,q)) (Icc (0:ℝ) 1) := by fun_prop
    exact (continuous_F.comp hc (fun _ hx => ⟨hx,hq⟩)) p hp

open Lean in
run_cmd do
  for n in #[``branch_limit, ``continuous_F, ``slice] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
