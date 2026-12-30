import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Slopes

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def excess (g : ℝ → ℝ) (t : ℝ) := (g t + g (-t) - 2*g 0)/t

theorem excess_limit {s : Set ℝ} (hc : ConvexOn ℝ s f) (hs : s ∈ 𝓝 (0:ℝ)) :
    Tendsto (excess f) (𝓝[>] 0) (𝓝 (jump f 0)) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((show ContinuousAt (fun t : ℝ => -t) 0 by fun_prop).continuousWithinAt (s := Ioi (0:ℝ))).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change -t < 0
      exact neg_neg_of_pos (show 0 < t from ht)
  refine ((right_slope hc hs).sub ((left_slope hc hs).comp hn)).congr ?_
  intro t
  simp only [excess,Function.comp_apply,slope_def_field,sub_zero,div_neg]
  ring

theorem ratio_right {a v m : ℝ} (h : 0 < a*(v-m)) :
    Tendsto (ratio a v m) (𝓝[>] 0) (𝓝[>] a) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨ratio_tendsto a v m,?_⟩
  filter_upwards [self_mem_nhdsWithin,pos_linear m] with t ht hm
  rw [mem_Ioi,← sub_pos,ratio_sub hm]
  exact div_pos (mul_pos h ht) hm

theorem ratio_left {a v m : ℝ} (h : a*(v-m) < 0) :
    Tendsto (ratio a v m) (𝓝[>] 0) (𝓝[<] a) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨ratio_tendsto a v m,?_⟩
  filter_upwards [self_mem_nhdsWithin,pos_linear m] with t ht hm
  rw [mem_Iio,← sub_neg,ratio_sub hm]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h ht) hm

open Lean in
run_cmd do
  for n in #[``excess, ``excess_limit, ``ratio_right, ``ratio_left] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
