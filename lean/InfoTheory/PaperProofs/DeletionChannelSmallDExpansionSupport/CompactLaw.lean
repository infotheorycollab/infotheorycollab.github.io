import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Extend
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.InfoBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Compactness in the coordinatewise topology and continuity of each
finite mutual information. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

theorem compact_process : IsCompact {p | Process p} := by
  have hc : IsCompact {p : Law | ∀ w, p w ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  refine hc.of_isClosed_subset ?_ (fun p hp w => ⟨(show Process p from hp).nn w,
    (show Process p from hp).le_one w⟩)
  have he : {p | Process p} = {p : Law | p [] = 1} ∩
      (⋂ w, {p : Law | 0 ≤ p w}) ∩
      (⋂ w, {p : Law | p (w ++ [false]) + p (w ++ [true]) = p w}) := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.start,h.nn⟩,h.right⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he]
  exact ((isClosed_eq (continuous_apply _) continuous_const).inter (isClosed_iInter
    fun _ => isClosed_le continuous_const (continuous_apply _))).inter
    (isClosed_iInter fun _ => isClosed_eq (by fun_prop)
      (continuous_apply _))

def continuousInfo (d : ℝ) (n : ℕ) (p : Law) :=
  (∑ y : Out n, negMulLog (mixture p d n (wordOf y))) -
    ∑ x : Word n, p (List.ofFn x) *
      ∑ y : Out n, negMulLog (deletionProb d (List.ofFn x) (wordOf y))

theorem continuous_info (d : ℝ) (n : ℕ) : Continuous (continuousInfo d n) := by
  unfold continuousInfo mixture
  fun_prop

theorem continuousInfo_eq {d : ℝ} (hd : 0 ≤ d) (hu : d < 1) {p : Law} {n : ℕ}
    (hp : Good p n) : continuousInfo d n p = info p d n := by
  rw [info_eq hd hu hp]
  change _ = ((∑ y : Out n, negPLogP (mixture p d n (wordOf y))) - ∑ x : Word n,
    p (List.ofFn x) * ∑ y : Out n, negPLogP (deletionProb d (List.ofFn x) (wordOf y))) * log 2
  rw [sub_mul,sum_mul,sum_mul]
  simp only [continuousInfo,negMulLog_eq_neg,nats (mix_nonneg hd hu hp _),
    mul_assoc (p _),sum_mul,nats (kernel_nonneg hd hu _ _),neg_mul]

open Lean in
run_cmd do
  for nm in #[``compact_process,``continuous_info,``continuousInfo_eq] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
