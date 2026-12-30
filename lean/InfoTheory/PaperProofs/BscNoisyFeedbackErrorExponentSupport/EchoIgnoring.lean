import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.FairEchoOptimal

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-- The echo kernel is normalized for every fixed forward-output word. -/
theorem echo_kernel_sum (n : ℕ) (q : ℝ) (y : Fin n → Bool) :
    (∑ z : Fin n → Bool, ∏ t : Fin n, if z t = y t then 1-q else q) = 1 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun t b => if b = y t then (1:ℝ)-q else q)
  rw [Fintype.piFinset_univ] at h
  have hh : (∏ t : Fin n, ∑ b : Bool, if b = y t then (1:ℝ)-q else q) = 1 := by
    apply Finset.prod_eq_one
    intro t _
    cases y t <;> norm_num [Fintype.sum_bool]
  simpa using h.symm.trans hh

/-- A fixed nonfeedback encoder has the same output law at every feedback
crossover, including the two boundary values. -/
theorem noisyOutputProb_seed {m n : ℕ} (p q : ℝ) (enc : FeedbackEncoder m n)
    (z : Fin n → Bool) (i : Fin m) (y : Fin n → Bool) :
    noisyOutputProb p q (seedEncoder enc z) i y = bscProb p (seedEncoder enc z) i y := by
  classical
  unfold noisyOutputProb bscProb seedEncoder
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  rw [echo_kernel_sum]
  ring

/-- The same embedding preserves average decoding error for every q. -/
theorem noisyAvgError_seed {m n : ℕ} (p q : ℝ) (enc : FeedbackEncoder m n)
    (z : Fin n → Bool) (dec : Decoder m n) :
    noisyAvgError p q (seedEncoder enc z) dec = avgErrorProb p (seedEncoder enc z) dec := by
  simp [noisyAvgError, avgErrorProb, noisyOutputProb_seed]

/-- Every valid noisy-feedback code has nonnegative average error. -/
theorem noisyAvgError_nonneg {m n : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (enc : FeedbackEncoder m n) (dec : Decoder m n) :
    0 ≤ noisyAvgError p q enc dec := by
  classical
  unfold noisyAvgError noisyOutputProb
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro y _
  split_ifs with he
  · apply Finset.sum_nonneg
    intro z _
    apply Finset.prod_nonneg
    intro t _
    apply mul_nonneg <;> split_ifs <;> linarith
  · exact le_rfl

/-- Ignoring feedback embeds every nonfeedback code, so feedback cannot
increase the optimal finite-block average error. -/
theorem noisyMinError_le_nonfeedback {n m : ℕ} (hm : 0 < m) {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    noisyMinError p q n m ≤ nonfeedbackMinError p n m := by
  classical
  let E := {e : ℝ | ∃ (enc : FeedbackEncoder m n) (dec : Decoder m n), e = noisyAvgError p q enc dec}
  let F := {e : ℝ | ∃ (enc : FeedbackEncoder m n) (z : Fin n → Bool) (dec : Decoder m n),
    e = avgErrorProb p (seedEncoder enc z) dec}
  have hF : F.Nonempty := ⟨_, fun _ _ _ => false, fun _ => false, fun _ => ⟨0,hm⟩, rfl⟩
  have hEb : BddBelow E := ⟨0, by rintro _ ⟨enc,dec,rfl⟩; exact noisyAvgError_nonneg hp hp' hq hq' enc dec⟩
  change sInf E ≤ sInf F
  apply le_csInf hF
  rintro _ ⟨enc,z,dec,rfl⟩
  apply csInf_le hEb
  exact ⟨seedEncoder enc z, dec, (noisyAvgError_seed p q enc z dec).symm⟩

open Lean Elab Command in
run_cmd do
  for result in #[``echo_kernel_sum, ``noisyOutputProb_seed, ``noisyAvgError_seed, ``noisyAvgError_nonneg, ``noisyMinError_le_nonfeedback] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
