import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Bound

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}

open Duo
variable {M z : ℝ}

theorem Generator.limit_deriv (hg : Generator f) (hf : Smooth f)
    (hm : Tendsto (ratioF f) atTop (𝓝 M)) : Tendsto (deriv f) atTop (𝓝 M) := by
  have half : Tendsto (fun x : ℝ => x/2) atTop atTop := tendsto_id.atTop_div_const zero_lt_two
  have twice : Tendsto (fun x : ℝ => x*2) atTop atTop := tendsto_id.atTop_mul_const zero_lt_two
  have he : 2*M-M = M := by ring
  have hl := (hm.const_mul 2).sub (hm.comp half)
  have hu := ((hm.comp twice).const_mul 2).sub hm
  rw [he] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    refine le_trans ?_ (hg.1.slope_le_deriv (x := x/2) (half_pos hx) hx (by linarith) (hf _ hx))
    change 2*(f x/x) - f (x/2)/(x/2) ≤ _
    rw [slope_def_field,show x-x/2 = x/2 by ring]
    exact le_of_eq (by field_simp <;> ring)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    refine le_trans (hg.1.deriv_le_slope (y := x*2) hx (mul_pos hx zero_lt_two) (by linarith) (hf _ hx)) ?_
    change _ ≤ 2*(f (x*2)/(x*2)) - f x/x
    rw [slope_def_field,show x*2-x = x by ring]
    exact le_of_eq (by field_simp <;> ring)

theorem bounded_slope (hg : Generator f) (h : Subadd f)
    (hz : Tendsto f (𝓝[>] 0) (𝓝 z)) (hm : Tendsto (fun x => f x/x) atTop (𝓝 M)) :
    z + 2*deriv f 1 + deriv (deriv f) 1 ≤ M := by
  obtain ⟨hf,hk,h4⟩ := (characterization hg).2.2.mp h
  exact Duo.bounded h4 (hf 1 one_pos).continuousAt hg.2 hk.continuousAt hz hm
    (hg.limit_deriv hf hm)

theorem curvature_nonneg (hg : Generator f) (h : Subadd f) : 0 ≤ deriv (deriv f) 1 := by
  obtain ⟨hf,hk,_⟩ := (characterization hg).2.2.mp h
  apply ge_of_tendsto hk.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr
    (hg.1.monotoneOn_deriv hf (show (1:ℝ) ∈ Ioi 0 from by simp) (show (1+t) ∈ Ioi 0 from add_pos one_pos hp) (le_add_of_nonneg_right hp.le)))

open Lean in
run_cmd do
  for n in #[``Generator.limit_deriv, ``bounded_slope, ``curvature_nonneg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
