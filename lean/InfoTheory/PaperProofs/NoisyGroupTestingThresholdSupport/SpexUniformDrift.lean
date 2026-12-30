import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexDrift

/-! A fixed positive tilt valid at all offsets. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Set Filter Topology

def DriftCond (p x ε z : ℝ) (s : ℕ) (w : ℕ → Bool → ℚ) : Prop :=
  ∀ j : Fin s, let t := load x s j.val;
    expScore (negativeProb p (t+z)) (w j.val) ≤ 1+ε ∧
    weightedGain p x s w j.val - ε/2 ≤ Real.exp (t-x-z)*meanScore p (w j.val) ∧
    tiltedResponse p (w j.val) z - 1 ≤ z*(ε/2-meanScore p (w j.val))

theorem uniform_drift {p x ε d : ℝ} {s : ℕ} {w : ℕ → Bool → ℚ}
    (he : ∀ j, expScore (negativeProb p (load x s j)) (w j) ≤ 1)
    (hε : 0 < ε) (hd : 0 < d) :
    ∃ z ∈ Ioo (0:ℝ) d, DriftCond p x ε z s w := by
  have h : ∀ᶠ z in 𝓝[>] (0:ℝ), DriftCond p x ε z s w := by
    unfold DriftCond
    exact eventually_all.mpr fun j => drift_small p _ x _ (he j.val) hε
  have ha : ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo (0:ℝ) d := Ioo_mem_nhdsGT hd
  exact (ha.and h).exists

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``uniform_drift
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
