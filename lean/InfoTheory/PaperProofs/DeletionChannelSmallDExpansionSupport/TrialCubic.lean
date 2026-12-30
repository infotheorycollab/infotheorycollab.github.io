import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapExpansion
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialCompare
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CubicReflection

/-! Three-term gap expansion in nats with a common quantitative error, for every representative of the benchmark excess. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open scoped Topology

def gapNats (E : ℝ → ℝ) (n : ℕ) := gapCoeff E n * log 2

theorem IsGapExpansion.cubic {E : ℝ → ℝ} (h : IsGapExpansion E) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ d in 𝓝[≥] (0:ℝ), 0 < d → ∀ hd : 0 ≤ d, ∀ hu : d < 1,
      ∀ X, Source d X →
      |excess d - stationaryExcess hd hu X -
        cubicEval 0 (gapNats E 1) (gapNats E 2) (gapNats E 3) d| ≤ D*d^4 := by
  obtain ⟨D,r,hD,hr,he⟩ := h 3
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨D*log 2,by positivity,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)] with d hh hp hd hu X hx
  obtain ⟨I,hi,_,hb⟩ := (he d hp hh).2 X hx
  obtain ⟨J,hj,hm⟩ := (stationary_variational hd hu).1 X
  rw [tendsto_nhds_unique hj hi] at hm
  have ht := mul_le_mul_of_nonneg_right hb hl.le
  conv at ht => lhs; rhs; rw [← abs_of_pos hl]
  rw [← abs_mul] at ht
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd,pow_one] at ht
  rw [excess,← hm,cubicEval,gapNats,gapNats,gapNats]
  convert ht using 1
  · congr 1
    ring
  ring

open Lean in
run_cmd do
  for nm in #[``gapNats,``IsGapExpansion.cubic] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
