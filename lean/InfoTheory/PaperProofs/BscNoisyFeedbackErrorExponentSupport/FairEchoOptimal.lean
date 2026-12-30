import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.FairEchoMixture

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-- Nonfeedback optimum: the causal encoder is frozen to a deterministic
feedback-history seed, leaving only message and time dependence. -/
noncomputable def nonfeedbackMinError (p : ℝ) (n m : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ (enc : FeedbackEncoder m n) (z : Fin n → Bool) (dec : Decoder m n),
    e = avgErrorProb p (seedEncoder enc z) dec}

private theorem fair_noise_error_nonneg {m n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (enc : FeedbackEncoder m n) (dec : Decoder m n) : 0 ≤ noisyAvgError p (1/2) enc dec := by
  rw [noisyAvgError_half]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun z _ => avgErrorProb_nonneg hp hp' _ _

private theorem seed_fair_error {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (z : Fin n → Bool) (dec : Decoder m n) :
    noisyAvgError p (1/2) (seedEncoder enc z) dec = avgErrorProb p (seedEncoder enc z) dec := by
  rw [noisyAvgError_half]
  have h : ∀ w, seedEncoder (seedEncoder enc z) w = seedEncoder enc z := by
    intro w
    rfl
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (2 : ℝ)^n ≠ 0 := by positivity
  field_simp

/-- At fair feedback the optimized error equals the nonfeedback optimum,
for the actual finite-block causal coding model. -/
theorem noisyMinError_half {n m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    noisyMinError p (1/2) n m = nonfeedbackMinError p n m := by
  classical
  let E := {e : ℝ | ∃ (enc : FeedbackEncoder m n) (dec : Decoder m n), e = noisyAvgError p (1/2) enc dec}
  let F := {e : ℝ | ∃ (enc : FeedbackEncoder m n) (z : Fin n → Bool) (dec : Decoder m n),
    e = avgErrorProb p (seedEncoder enc z) dec}
  have hE : E.Nonempty := ⟨_, fun _ _ _ => false, fun _ => ⟨0,hm⟩, rfl⟩
  have hF : F.Nonempty := ⟨_, fun _ _ _ => false, fun _ => false, fun _ => ⟨0,hm⟩, rfl⟩
  have hEb : BddBelow E := ⟨0, by rintro _ ⟨enc,dec,rfl⟩; exact fair_noise_error_nonneg hp hp' enc dec⟩
  have hFb : BddBelow F := ⟨0, by rintro _ ⟨enc,z,dec,rfl⟩; exact avgErrorProb_nonneg hp hp' _ _⟩
  change sInf E = sInf F
  apply le_antisymm
  · apply le_csInf hF
    rintro _ ⟨enc,z,dec,rfl⟩
    apply csInf_le hEb
    exact ⟨seedEncoder enc z, dec, (seed_fair_error p enc z dec).symm⟩
  · apply le_csInf hE
    rintro _ ⟨enc,dec,rfl⟩
    obtain ⟨z,hz⟩ := fairEcho_exists_nonfeedback_seed p enc dec
    exact (csInf_le hFb ⟨enc,z,dec,rfl⟩).trans hz

open Lean Elab Command in
run_cmd do
  for result in #[``noisyMinError_half] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
