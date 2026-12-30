import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainWeights
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexUniformDrift
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexOpenSlack
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexOpenMargin

/-! A single expansion tolerance and two strictly separated score tests. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Set Finset
open scoped Classical

theorem init_slack {p θ β x d : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hx : 0 < x) (hb : 0 < β) (hi : 1-θ < β*rowInformation p x) (hd : 0 < d) :
    ∃ (s : ℕ) (w : ℕ → Bool → ℚ) (τ : ℚ) (ε z C : ℝ),
      0 < s ∧ 0 < ε ∧ z ∈ Ioo (0:ℝ) d ∧ 0 < C ∧
      (∀ j : Fin s, ∀ y, |(w j.val y : ℝ)| ≤ C) ∧
      (∀ j, 0 ≤ meanScore p (w j) ∧ w j false ≤ w j true) ∧
      DriftCond p x ε z s w ∧ (1-θ)/(β*x)+2*ε < τ ∧
      (τ:ℝ)+2*ε < avgGain p x s w := by
  obtain ⟨s,w,hs,hw,hr⟩ := monotone_initializer hp hx hb hi
  have hg : (1-θ)/(β*x) < avgGain p x s w := by
    rw [div_lt_iff₀ (mul_pos hb hx),avgGain]
    convert hr using 1
    ring
  obtain ⟨τ,h₁,h₂⟩ := exists_rat_btwn hg
  let ε := min ((τ:ℝ)-(1-θ)/(β*x)) (avgGain p x s w-τ)/3
  have he : 0 < ε := div_pos (lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (by norm_num)
  obtain ⟨z,hz,hD⟩ := uniform_drift (fun j => (hw j).1) he hd
  let f (a : Fin s × Bool) := |(w a.1.val a.2 : ℝ)|
  let C := 1+∑ a, f a
  have hf (a) (_ : a ∈ Finset.univ) : 0 ≤ f a := abs_nonneg _
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg hf)
  refine ⟨s,w,τ,ε,z,C,hs,he,hz,hC,?_,(fun j => (hw j).2),hD,?_,?_⟩
  · intro j y
    exact (single_le_sum hf (Finset.mem_univ (j,y))).trans (le_add_of_nonneg_left zero_le_one)
  · have h : 3*ε ≤ (τ:ℝ)-(1-θ)/(β*x) := by
      unfold ε
      linarith only [min_le_left ((τ:ℝ)-(1-θ)/(β*x)) (avgGain p x s w-τ)]
    linarith only [h,he]
  · have h : 3*ε ≤ avgGain p x s w-τ := by
      unfold ε
      linarith only [min_le_right ((τ:ℝ)-(1-θ)/(β*x)) (avgGain p x s w-τ)]
    linarith only [h,he]

theorem cleanup_slack {p x θ β : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hx : 0 < x) (hb : 0 < β)
    (hl : spexLocalStrict θ p x β) :
    ∃ u ∈ Ioo (0:ℝ) (1/2), ∃ d > (0:ℝ), ∃ c : ℚ, 0 < c ∧ ∃ η₀ > (0:ℝ),
      ∀ η ≤ η₀, θ < β*x*penalty p u (Real.exp (-(x+d))) c η True ∧
      1 < β*x*penalty p u (Real.exp (-(x+d))) c η False := by
  obtain ⟨u,hu,d,hd,c,hc,η₀,hη,h₁,h₂⟩ := open_slack hp hθ hx hb hl
  have hL : 0 < logLikelihoodStep p :=
    Real.log_pos ((one_lt_div hp.1).mpr (by linarith [hp.2]))
  refine ⟨u,hu,d,hd,c,hc,η₀,hη,?_⟩
  intro η h
  simp only [penalty,tiltStep,ite_true,ite_false,neg_mul,← sub_eq_add_neg]
  constructor
  · exact h₁.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl h)
        (mul_pos hu.1 hL).le) _) (mul_pos hb hx).le)
  · exact h₂.trans_le (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left h _)
        (mul_pos (show 0 < 1-u by linarith [hu.2]) hL).le)) (mul_pos hb hx).le)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``init_slack,``cleanup_slack] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
