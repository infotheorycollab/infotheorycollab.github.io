import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexRiskBound

/-! Vanishing total error at every strict pair of constraints. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig

open Filter Topology
variable {θ p x β : ℝ} (K : ChainConfig θ p x β)

theorem envelope_limit (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (hb : 0 < β*x) (A : ℝ)
    {D : ℕ → ℕ} (hD : ∀ᶠ n : ℕ in atTop, β*x*Real.log n ≤ (D n:ℝ)) :
    Tendsto (fun n => K.envelope A (D n) n) atTop (𝓝 0) := by
  have hi : 0 < K.first True := K.hI
  have hh : 1-θ < β*x*K.first False := K.hH
  have ht : θ < β*x*K.last True := K.hT
  have hf : 1 < β*x*K.last False := K.hF
  have h₁ := rate_tail hi (mul_pos hb hi) hD
  have h₂ := rate_tail (pos_of_mul_pos_right ((sub_pos.mpr hθ.2).trans hh) hb.le) hh hD
  have h₃ := rate_tail (pos_of_mul_pos_right (hθ.1.trans ht) hb.le) ht hD
  have h₄ := rate_tail (pos_of_mul_pos_right (zero_lt_one.trans hf) hb.le) hf hD
  have h₀ : Tendsto (fun n : ℕ => 2/(n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => (le_add_of_nonneg_right zero_le_one : (n:ℝ) ≤ n+1)) tendsto_natCast_atTop_atTop)
  simpa only [envelope,Real.rpow_zero,one_mul,Real.rpow_one,mul_zero,add_zero] using
    (h₀.add ((h₁.add (h₂.const_mul 2)).const_mul (3*A))).add (h₃.add h₄)

theorem group_limit (hθ : 0 < θ) {q : ℝ} (hq : 0 < q) (L : ℕ) :
    Tendsto (fun n : ℕ => (L:ℝ)*Real.exp (-(⌊(n:ℝ)^θ⌋₊:ℝ)*q)) atTop (𝓝 0) := by
  have hk : Tendsto (fun n : ℕ => (⌊(n:ℝ)^θ⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hh := Real.tendsto_exp_atBot.comp (hk.const_mul_atTop_of_neg (neg_lt_zero.mpr hq))
  simpa only [Function.comp_apply,mul_zero,neg_mul,mul_comm q] using hh.const_mul (L:ℝ)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig in
run_cmd do
  for result in [``envelope_limit,``group_limit] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
