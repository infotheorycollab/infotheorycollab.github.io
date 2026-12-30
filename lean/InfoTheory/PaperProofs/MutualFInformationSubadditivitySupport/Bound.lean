import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.DuoLimits

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



namespace Duo
variable {f : ℝ → ℝ} {M z : ℝ}

theorem mean_limit (hc : ContinuousAt f 1) (h1 : f 1 = 0)
    (hm : Tendsto (ratioF f) atTop (𝓝 M)) :
    Tendsto (meanF f) (𝓝[>] 0) (𝓝 0) := by
  unfold meanF
  simpa [Function.comp_def,h1] using
    (((limit_t.pow 3).const_sub 1).mul (hc.tendsto.comp limit_b)).add (limit_t.mul (hm.comp limit_big))

theorem grad_limit (hc : ContinuousAt (deriv f) 1)
    (hm : Tendsto (deriv f) atTop (𝓝 M)) :
    Tendsto (meanGrad f) (𝓝[>] 0) (𝓝 (deriv f 1)) := by
  unfold meanGrad
  simpa [Function.comp_def] using
    (((limit_t.pow 3).const_sub 1).mul (limit_b.mul (hc.tendsto.comp limit_b))).add
      (limit_t.mul (hm.comp limit_big))

theorem J_limit (hz : Tendsto f (𝓝[>] 0) (𝓝 z)) (hm : Tendsto (ratioF f) atTop (𝓝 M)) :
    Tendsto (scaledJ f) (𝓝[>] 0) (𝓝 (z+M)) := by
  unfold scaledJ
  simpa [Function.comp_def] using
    (limit_c.mul (((limit_t.pow 3).const_sub 1).mul (hz.comp limit_low))).add (hm.comp limit_high)

theorem T_limit (h : ContinuousAt (deriv f) 1)
    (hm : Tendsto (deriv f) atTop (𝓝 M)) (hf : Tendsto (meanF f) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (scaledT f) (𝓝[>] 0) (𝓝 (M + (0-deriv f 1))) := by
  unfold scaledT
  simpa [Function.comp_def] using
    ((limit_t.mul (((limit_t.pow 3).const_sub 1).mul
      ((limit_b.mul (limit_b.sub_const 1)).mul (h.tendsto.comp limit_b)))).add
      (((limit_t.pow 2).const_sub 1).mul (hm.comp limit_big))).add
      ((limit_c.sub limit_t).mul (hf.sub (grad_limit h hm)))

theorem bounded (h4 : Four f) (hc : ContinuousAt f 1) (h1 : f 1 = 0)
    (hd : ContinuousAt (deriv f) 1) (hz : Tendsto f (𝓝[>] 0) (𝓝 z))
    (hm : Tendsto (ratioF f) atTop (𝓝 M)) (hm' : Tendsto (deriv f) atTop (𝓝 M)) :
    z + 2*deriv f 1 + deriv (deriv f) 1 ≤ M := by
  have hf := mean_limit hc h1 hm
  have ht := T_limit hd hm' hf
  have he := le_of_tendsto_of_tendsto
    (((J_limit hz hm).sub (limit_t.mul hf)).sub (limit_t.mul hf))
    ((ht.add ht).sub ((limit_c.sub limit_t).const_mul (deriv (deriv f) 1)))
    (eventually_small.mono fun _ hs => scaled_bound f h4 hs)
  linarith

end Duo

open Lean in
run_cmd do
  for n in #[``Duo.mean_limit, ``Duo.grad_limit, ``Duo.J_limit, ``Duo.T_limit, ``Duo.bounded] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
