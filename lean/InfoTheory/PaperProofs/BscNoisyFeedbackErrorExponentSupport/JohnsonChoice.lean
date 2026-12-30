import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonInterior

/-! Choose strict parameters before taking integer parts. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Real Set Filter Topology
variable {p a t d z E : ℝ}

theorem strict_choice (hp : 0 < p ∧ p < 1/2) (hE : 0 < E) :
    ∃ a s e : ℝ, 0 < s ∧ s < a ∧ a ≤ 1/2 ∧ lpDistance a s < e ∧ 0 < e ∧ e < 1/2 ∧
      bernCost e (shellDistance p) < E ∧
      log 2 - binEntropy a + binEntropy s + bernCost e (shellDistance p) < burnashevRate p ∧
      0 < conditionalBias a e ∧ conditionalBias a e < 1 ∧
      2*sqrt (p*(1-p)) < shellFactor a e := by
  obtain ⟨a,t,ht,hta,ha,hg,hb⟩ := interior hp
  let d := shellDistance p
  let z := 2*sqrt (p*(1-p))
  have hd : 0 < d ∧ d < 1/2 := ⟨(random_parameters hp).1,(random_parameters hp).2.1⟩
  have hz : 0 < z := (bsc_factor_range hp).1
  obtain ⟨hu,hu',hc⟩ := tilt_strict (t:=t) (d:=d) hz rfl ⟨ht,hta⟩ ha hg
  have hg' : ContinuousAt (fun s => lpDistance a s+(t-s)) t := by
    unfold lpDistance
    fun_prop (disch := positivity)
  have hgt : Tendsto (fun s => lpDistance a s+(t-s)) (𝓝[<] t) (𝓝 d) := by
    simpa only [sub_self,add_zero,hg,d] using
      hg'.continuousWithinAt (s:=Iio t) |>.tendsto
  have h₀ : ContinuousAt (conditionalBias a) d := by
    unfold conditionalBias
    fun_prop (disch := linarith [hd.2])
  have h₁ : ContinuousAt (shellFactor a) d := by
    unfold shellFactor
    fun_prop
  have h₂ := h₀.tendsto.comp hgt
  have h₃ := h₁.tendsto.comp hgt
  have h := perturb hd ⟨ht,hta.trans_le ha⟩ hg hE
  obtain ⟨s,⟨hs,hst,hg₁,he,he',hg₂,hg₃⟩,hb₁,hb₂,hb₃⟩ := (h.and
    ((h₂.eventually (lt_mem_nhds hu)).and ((h₂.eventually (gt_mem_nhds hu')).and
      (h₃.eventually (lt_mem_nhds hc))))).exists
  refine ⟨a,s,lpDistance a s+(t-s),hs,hst.trans hta,ha,hg₁,he,he',hg₂,?_,hb₁,hb₂,hb₃⟩
  rw [← hb]
  unfold d at hg₃
  linarith only [hg₃]

end
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``strict_choice do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "strict_choice depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
