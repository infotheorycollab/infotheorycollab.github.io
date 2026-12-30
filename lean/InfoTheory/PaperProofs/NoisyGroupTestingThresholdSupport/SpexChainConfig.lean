import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainSlack
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainTail

/-! All shape parameters are constants, independent of the blocklength. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Set

structure ChainConfig (θ p x β : ℝ) where
  s : ℕ
  w : ℕ → Bool → ℚ
  τ : ℚ
  c : ℚ
  ε : ℝ
  z : ℝ
  C : ℝ
  d : ℝ
  u : ℝ
  η : ℝ
  hs : 0 < s
  he : 0 < ε
  hz : z ∈ Ioo (0:ℝ) d
  hC : 0 < C
  hu : u ∈ Ioo (0:ℝ) (1/2)
  hη : 0 < η
  hw : ∀ j : Fin s, ∀ y, |(w j.val y : ℝ)| ≤ C
  ho : ∀ j, 0 ≤ meanScore p (w j) ∧ w j false ≤ w j true
  hD : DriftCond p x ε z s w
  hI : 0 < initPenalty p x ε z s w τ (η*C) True
  hH : 1-θ < β*x*initPenalty p x ε z s w τ (η*C) False
  hT : θ < β*x*penalty p u (Real.exp (-(x+d))) c η True
  hF : 1 < β*x*penalty p u (Real.exp (-(x+d))) c η False

theorem config_exists {p x θ β : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hθ : θ ∈ Ioo (0:ℝ) 1) (hx : 0 < x) (hb : 0 < β)
    (hi : 1-θ < β*rowInformation p x) (hl : spexLocalStrict θ p x β) :
    Nonempty (ChainConfig θ p x β) := by
  obtain ⟨u,hu,d,hd,c,_,η₀,hη,hp'⟩ := cleanup_slack hp hθ hx hb hl
  obtain ⟨s,w,τ,ε,z,C,hs,he,hz,hC,hw,ho,hD,h₁,h₂⟩ := init_slack hp hx hb hi hd
  let η := min η₀ (ε/C)
  have hy : 0 < η := lt_min hη (div_pos he hC)
  have hy' : η*C ≤ ε := (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨hT,hF⟩ := hp' η (min_le_left _ _)
  refine ⟨⟨s,w,τ,c,ε,z,C,d,u,η,hs,he,hz,hC,hu,hy,hw,ho,hD,?_,?_,hT,hF⟩⟩
  · simp only [initPenalty,ite_true]
    exact mul_pos hz.1 (by linarith only [h₂,hy'])
  · simp only [initPenalty,ite_false]
    rw [mul_comm,← div_lt_iff₀ (mul_pos hb hx)]
    linarith only [h₁,hy']

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``config_exists
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
