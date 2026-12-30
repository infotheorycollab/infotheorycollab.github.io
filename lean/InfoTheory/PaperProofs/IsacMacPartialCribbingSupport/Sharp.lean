import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Tangent
import Mathlib.Analysis.Calculus.LHopital
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Filter
open scoped Topology

theorem sharp_aux {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun x => (F a a + slope a a*(x-a) - F x a)/(x-a)^3)
      (𝓝[>] a) (𝓝 (1/(6*(a^2*(1-a)*log 2)))) := by
  have hi : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo (0:ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ha)
  have hx : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  have hz : Tendsto (fun x => x-a) (𝓝[>] a) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi a)
      ((continuous_id.sub continuous_const).tendsto a) : Tendsto (fun x : ℝ => x-a) _ (𝓝 (a-a)))
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => slope a a-slope x a)
    (g' := fun x => 3*(x-a)^2)
  · filter_upwards [hi] with x h
    simpa using! ((((hasDerivAt_id' x).sub_const a).const_mul (slope a a)).const_add
      (F a a)).sub (has_slope h a)
  · exact Eventually.of_forall fun x => by
      simpa using! (((hasDerivAt_id' x).sub_const a).pow 3)
  · filter_upwards [hx] with x h
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_pos.mpr h).ne')
  · have h := (has_slope ha a).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))
    simpa using ((tendsto_const_nhds (x := F a a)).add (hz.const_mul (slope a a))).sub h
  · simpa using hz.pow 3
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => curvature x a)
    (g' := fun x => 6*(x-a))
  · filter_upwards [hi] with x h
    simpa using (has_curvature h a).const_sub (slope a a)
  · filter_upwards with x
    convert ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul (3:ℝ)) using 1
    <;> norm_num <;> ring
  · filter_upwards [hx] with x h
    exact mul_ne_zero (by norm_num) (sub_pos.mpr h).ne'
  · have h := (has_curvature ha a).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))
    simpa using h.const_sub (slope a a)
  · simpa using (hz.pow 2).const_mul 3
  have ht : ContinuousAt (fun x : ℝ => 1/(6*(x^2*(1-x)*log 2))) a := by
    have := ha.1
    have := sub_pos.mpr ha.2
    have hl := log_pos (by norm_num : (1:ℝ) < 2)
    fun_prop (disch := positivity)
  apply (ht.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hx] with x h
  rw [curvature,max_eq_left (sub_nonneg.mpr h.le)]
  have h₀ := (sub_pos.mpr h).ne'

  field_simp
  <;> ring

theorem sharp :
    let a : ℝ := 2/3
    Tendsto (fun x => (F a a + deriv (fun t => F t a) a*(x-a) - F x a)/(x-a)^3)
      (𝓝[>] a) (𝓝 coeff) := by
  intro a
  have ha : a ∈ Ioo (0:ℝ) 1 := by unfold a; constructor <;> norm_num
  rw [(has_slope ha a).deriv,show coeff = 1/(6*(a^2*(1-a)*log 2)) by
    unfold coeff a; ring]
  exact sharp_aux ha

open Lean in
run_cmd do
  for n in #[``sharp_aux, ``sharp] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
