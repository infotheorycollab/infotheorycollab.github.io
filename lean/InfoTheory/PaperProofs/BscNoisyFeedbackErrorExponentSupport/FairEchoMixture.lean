import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-- The fixed-seed nonfeedback encoder induced by a causal echo encoder. -/
def seedEncoder {m n : ℕ} (enc : FeedbackEncoder m n) (z : Fin n → Bool) :
    FeedbackEncoder m n := fun t i _ => enc t i (prefixOf z t)

/-- A fair echo path has constant weight; conditioning on it gives a fixed
nonfeedback code operating on the forward BSC. -/
theorem noisyOutputProb_half {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (i : Fin m) (y : Fin n → Bool) :
    noisyOutputProb p (1/2) enc i y =
      (1/(2:ℝ)^n) * ∑ z : Fin n → Bool, bscProb p (seedEncoder enc z) i y := by
  classical
  unfold noisyOutputProb bscProb seedEncoder
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.prod_mul_distrib]
  have h : (∏ t : Fin n, if z t = y t then (1 : ℝ) - 1/2 else 1/2) = (1/2 : ℝ)^n := by
    calc
      _ = ∏ _t : Fin n, (1/2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro t _
        split_ifs <;> norm_num
      _ = _ := by simp
  rw [h]
  simp only [one_div, inv_pow]
  ring

/-- Average error with fair feedback is the uniform average of the induced
fixed-seed nonfeedback-code errors. -/
theorem noisyAvgError_half {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (dec : Decoder m n) :
    noisyAvgError p (1/2) enc dec =
      (1/(2:ℝ)^n) * ∑ z : Fin n → Bool, avgErrorProb p (seedEncoder enc z) dec := by
  classical
  unfold noisyAvgError avgErrorProb
  simp_rw [noisyOutputProb_half, Finset.mul_sum, Finset.ite_sum_zero, mul_ite, mul_zero]
  have hswap (F : Fin m → (Fin n → Bool) → (Fin n → Bool) → ℝ) :
      (∑ i, ∑ y, ∑ z, F i y z) = ∑ z, ∑ i, ∑ y, F i y z := by
    calc
      _ = ∑ i, ∑ z, ∑ y, F i y z := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> ring

/-- A fair-feedback code can be derandomized to a fixed-seed nonfeedback
code with no larger uniform-message average error. -/
theorem fairEcho_exists_nonfeedback_seed {m n : ℕ} (p : ℝ)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    ∃ z : Fin n → Bool, avgErrorProb p (seedEncoder enc z) dec ≤ noisyAvgError p (1/2) enc dec := by
  classical
  let f : (Fin n → Bool) → ℝ := fun z => avgErrorProb p (seedEncoder enc z) dec
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨z, ?_⟩
  have hs : (2 : ℝ)^n * f z ≤ ∑ w : Fin n → Bool, f w := by
    have hh : (∑ _w : Fin n → Bool, f z) ≤ ∑ w : Fin n → Bool, f w :=
      Finset.sum_le_sum fun w hw => hz w hw
    simpa [Fintype.card_fun] using hh
  have hp : 0 < (2 : ℝ)^n := by positivity
  rw [noisyAvgError_half]
  change f z ≤ (1/(2:ℝ)^n) * ∑ w, f w
  have h : f z ≤ (∑ w, f w) / (2:ℝ)^n :=
    (le_div_iff₀ hp).2 (by simpa [mul_comm] using hs)
  convert h using 1 <;> ring

open Lean Elab Command in
run_cmd do
  for result in #[``noisyOutputProb_half, ``noisyAvgError_half, ``fairEcho_exists_nonfeedback_seed] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
