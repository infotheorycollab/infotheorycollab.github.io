import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Scaled

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



namespace Duo

theorem limit_b : Tendsto b (𝓝[>] 0) (𝓝 1) := by
  have hb : ContinuousAt b 0 := by unfold b; fun_prop (disch := norm_num)
  simpa [show b 0 = 1 by norm_num [b]] using (hb.continuousWithinAt (s := Ioi 0)).tendsto

theorem limit_c : Tendsto c (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt c 0 := by unfold c b; fun_prop (disch := norm_num)
  simpa [show c 0 = 1 by norm_num [c]] using (hc.continuousWithinAt (s := Ioi 0)).tendsto

theorem limit_low : Tendsto low (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hl : ContinuousAt low 0 := by unfold low c b; fun_prop (disch := norm_num)
    simpa [show low 0 = 0 by norm_num [low]] using (hl.continuousWithinAt (s := Ioi 0)).tendsto
  · exact eventually_small.mono fun _ h =>
      div_pos (mul_pos h.1 (mul_pos (b_pos h) (b_pos h))) (c_pos h)

theorem limit_t : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

theorem limit_big : Tendsto big (𝓝[>] 0) atTop := by
  unfold big
  simp only [one_div]
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using limit_t.pow 2, eventually_small.mono fun t h => pow_pos h.1 2⟩

theorem limit_high : Tendsto high (𝓝[>] 0) atTop := by
  unfold high
  simp only [one_div]
  apply tendsto_inv_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa using (limit_t.pow 3).mul limit_c,
    eventually_small.mono fun t h => mul_pos (pow_pos h.1 3) (c_pos h)⟩
end Duo

open Lean in
run_cmd do
  for n in #[``Duo.limit_b, ``Duo.limit_c, ``Duo.limit_low, ``Duo.limit_t, ``Duo.limit_big, ``Duo.limit_high] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
