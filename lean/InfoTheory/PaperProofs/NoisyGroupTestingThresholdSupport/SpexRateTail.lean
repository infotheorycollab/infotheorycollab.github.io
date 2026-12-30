import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainProfile

/-! Exponential margins for polynomially many items and floor sparsity. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Filter Topology

theorem rate_tail {b d u : ℝ} (hd : 0 < d) (hu : u < b*d)
    {D : ℕ → ℕ} (hD : ∀ᶠ n : ℕ in atTop, b*Real.log n ≤ (D n:ℝ)) :
    Tendsto (fun n : ℕ => (n:ℝ)^u*Real.exp (-(D n:ℝ)*d)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hu)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hD,eventually_gt_atTop (0:ℕ)] with n hD hn
  have hn' : (0:ℝ) < n := by positivity
  simp only [Function.comp_apply,Real.rpow_def_of_pos hn',← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hD hd.le]

theorem sparse_floor {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, (0:ℝ) < ⌊(n:ℝ)^θ⌋₊ ∧
      (n:ℝ) ≤ 2*(⌊(n:ℝ)^θ⌋₊:ℝ)*(n:ℝ)^(1-θ) := by
  have h := (tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)] with n hn h0
  change 2 ≤ (n:ℝ)^θ at hn
  have hn' : (0:ℝ) < n := by positivity
  have hf := Nat.lt_floor_add_one ((n:ℝ)^θ)
  refine ⟨by linarith,?_⟩
  calc
    _ = (n:ℝ)^θ*(n:ℝ)^(1-θ) := by rw [← Real.rpow_add hn']; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``rate_tail,``sparse_floor] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
