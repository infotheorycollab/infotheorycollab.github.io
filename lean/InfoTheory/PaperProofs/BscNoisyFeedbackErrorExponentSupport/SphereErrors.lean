import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SpherePairs
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.FairEchoOptimal

/-! Turning the signed pair count into a lower bound on the error of any
nonfeedback decoder. At a received word at most one message can be correct. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
noncomputable section
namespace Spectrum
variable {M n : ℕ} {p : ℝ}

def weight (p : ℝ) (n r : ℕ) := p^r*(1-p)^(n-r)

theorem kernel_weight (p : ℝ) (x y : Word n) :
    wordKernel p x y = weight p n (wordDistance x y) := by
  let E : FeedbackEncoder 1 n := fun k _ _ => x k
  have he : mismatchCount E 0 y = wordDistance x y := by
    simp [mismatchCount,wordDistance,E,Finset.card_filter]
  change bscProb p E 0 y = _
  rw [bscProb_eq_pow,he]
  rfl

def errorAt (p : ℝ) (C : Fin M → Word n) (y : Word n) (u : Fin M) :=
  ∑ i, if u ≠ i then wordKernel p (C i) y else 0

theorem errors_of_list (hp : 0 ≤ p ∧ p ≤ 1) (C : Fin M → Word n) (y : Word n)
    (r : ℕ) (u : Fin M) :
    ((sphere C y r).erase u).card * weight p n r ≤ errorAt p C y u := by
  let S := (sphere C y r).erase u
  calc
    _ = ∑ _i ∈ S, weight p n r := by simp [S]
    _ = ∑ i ∈ S, if u ≠ i then wordKernel p (C i) y else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
      rw [ite_eq_left (Ne.symm hne),kernel_weight,(Finset.mem_filter.mp hi).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
      split
      · exact word_nonneg hp _ _
      exact le_rfl

def sphereScore (C : Fin M → Word n) (r : ℕ) (b : ℝ) :=
  ∑ y, signedPairs C (sphere C y r) (radiusCost n r b)

theorem sphere_charge (hp : 0 ≤ p ∧ p ≤ 1) (C : Fin M → Word n) (dec : Word n → Fin M)
    (r : ℕ) (b : ℝ) (hD : 0 ≤ radiusCost n r b) :
    sphereScore C r b * weight p n r ≤ 2*radiusCost n r b * ∑ y, errorAt p C y (dec y) := by
  rw [sphereScore,Finset.sum_mul,Finset.mul_sum]
  have hw : 0 ≤ weight p n r := mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)
  refine Finset.sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_right (pairs_wrong C y r b hD (dec y)) hw
  rw [mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (errors_of_list hp C y r (dec y)) (by positivity))

theorem min_error_of_scores (hp : 0 ≤ p ∧ p ≤ 1) (hM : 0 < M) {B : ℝ}
    (h : ∀ C : Fin M → Word n, ∃ (r : ℕ) (b : ℝ), 0 < radiusCost n r b ∧
      2*radiusCost n r b * (M*B) ≤ sphereScore C r b * weight p n r) :
    B ≤ noisyMinError p (1/2) n M := by
  rw [noisyMinError_half hM hp.1 hp.2]
  apply le_csInf
  · exact ⟨_,fun _ _ _ => false,fun _ => false,fun _ => ⟨0,hM⟩,rfl⟩
  rintro _ ⟨enc,z,dec,rfl⟩
  let C : Fin M → Word n := fun i t => enc t i (prefixOf z t)
  obtain ⟨r,b,hb,hs⟩ := h C
  have hh := hs.trans (sphere_charge hp C dec r b hb.le)
  have hu := le_of_mul_le_mul_left hh (by positivity : 0 < 2*radiusCost n r b)
  rw [avgErrorProb,Finset.sum_comm,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  exact hu

end Spectrum
end
open Lean Elab Command Spectrum in
run_cmd do
  for result in #[``kernel_weight,``errors_of_list,``sphere_charge,``min_error_of_scores] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
