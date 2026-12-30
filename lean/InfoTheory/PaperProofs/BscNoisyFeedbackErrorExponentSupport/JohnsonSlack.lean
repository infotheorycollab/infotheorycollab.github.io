import Mathlib.Analysis.SpecialFunctions.Sqrt
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BurnashevInterval
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SphereDerivative

/-! A positive linear rate margin absorbs the second-order loss at the LP2 endpoint. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Filter Topology Set
variable {p a t d : ℝ}

theorem left_gap {f : ℝ → ℝ} {l : ℝ} (hf : HasDerivAt f l t) (hl : 0 < l) :
    ∀ᶠ s in 𝓝[<] t, f s < f t := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  filter_upwards [h.eventually (lt_mem_nhds hl),self_mem_nhdsWithin] with s hs hst
  change 0 < slope f t s at hs
  rw [slope_def_field] at hs
  have hh : s < t := hst
  exact sub_neg.mp (by simpa using (lt_div_iff_of_neg (sub_neg.mpr hh)).mp hs)

theorem cost_gap (hd : 0 < d ∧ d < 1/2) (ht : 0 < t ∧ t < 1/2)
    {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g t) (hgt : g t = d) :
    ∀ᶠ s in 𝓝[<] t, binEntropy s + bernCost (g s) d < binEntropy t := by
  have he : HasDerivAt (fun x => bernCost x d) 0 (g t) := by
    rw [hgt]
    simpa using bern_deriv hd hd
  have hf := (hasDerivAt_binEntropy ht.1.ne' (show t ≠ 1 by linarith [ht.2])).add
    (he.comp t hg.hasDerivAt)
  have hh := left_gap hf (by
    simp only [zero_mul,add_zero]
    exact sub_pos.mpr (log_lt_log ht.1 (by linarith [ht.2])))
  simpa [Function.comp_def,hgt,bernCost] using hh

theorem perturb {E : ℝ} (hd : 0 < d ∧ d < 1/2) (ht : 0 < t ∧ t < 1/2)
    (hg : lpDistance a t = d) (hE : 0 < E) :
    ∀ᶠ s in 𝓝[<] t,
      let e := lpDistance a s + (t-s)
      0 < s ∧ s < t ∧ lpDistance a s < e ∧ 0 < e ∧ e < 1/2 ∧
      bernCost e d < E ∧ binEntropy s + bernCost e d < binEntropy t := by
  let g := fun s => lpDistance a s + (t-s)
  have hgt : g t = d := by simp [g,hg]
  have h₀ : 0 < t*(1-t) := mul_pos ht.1 (by linarith [ht.2])
  have h₁ : 0 < 1+2*sqrt (t*(1-t)) := by positivity
  have hh : DifferentiableAt ℝ g t := by
    unfold g lpDistance
    fun_prop (disch := first | exact h₀.ne' | exact h₁.ne')
  have hg' : Tendsto g (𝓝[<] t) (𝓝 d) := hgt ▸ hh.continuousAt.continuousWithinAt
  have hc := (bernCost_cont d).continuousAt.tendsto.comp hg'
  have hc' : bernCost d d < E := by simpa [bernCost] using hE
  filter_upwards [cost_gap hd ht hh hgt,hg'.eventually (lt_mem_nhds hd.1),
    hg'.eventually (gt_mem_nhds hd.2),hc.eventually (gt_mem_nhds hc'),
    (show ∀ᶠ s in 𝓝[<] t, 0 < s from nhdsWithin_le_nhds (lt_mem_nhds ht.1)),
    self_mem_nhdsWithin] with s hgap hpos hlt he hs hst
  exact ⟨hs,hst,lt_add_of_pos_right _ (sub_pos.mpr hst),hpos,hlt,he,hgap⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``left_gap,``cost_gap,``perturb] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
