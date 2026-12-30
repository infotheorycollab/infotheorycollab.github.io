import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SphereErrors
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellIntersection

/-! Exact reduction of the signed shell bound to a univariate distance spectrum. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
namespace Spectrum
variable {M n : ℕ}

def pairSum (C : Fin M → Word n) (f : ℕ → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else f (wordDistance (C i) (C j))

def charge (n r : ℕ) (b : ℝ) (d : ℕ) :=
  (commonCount n r d : ℝ) * ((d:ℝ)-radiusCost n r b)

theorem score_eq_pairSum (C : Fin M → Word n) (r : ℕ) (b : ℝ) :
    sphereScore C r b = pairSum C (charge n r b) := by
  let f := fun (y : Word n) i j => if i=j then 0 else
    if y ∈ commonOutputs (C i) (C j) r then (wordDistance (C i) (C j) : ℝ)-radiusCost n r b else 0
  have hz (y) : signedPairs C (sphere C y r) (radiusCost n r b) = ∑ i, ∑ j, f y i j := by
    unfold signedPairs sphere
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : wordDistance (C i) y = r
    · simp only [hi,↓reduceIte]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i=j <;> by_cases hj : wordDistance (C j) y = r <;>
        simp [f,h,commonOutputs,hi,hj]
    · simp [hi,f,commonOutputs]
  have he (i j) : (∑ y, f y i j) =
      if i=j then 0 else charge n r b (wordDistance (C i) (C j)) := by
    by_cases h : i=j
    · simp [f,h]
    simp only [f,ite_eq_right h,charge,← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,common_count]
  rw [sphereScore]
  simp_rw [hz]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => he i j

theorem min_error_of_spectrum {p B : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hM : 0 < M)
    (h : ∀ C : Fin M → Word n, ∃ (r : ℕ) (b : ℝ), 0 < radiusCost n r b ∧
      2*radiusCost n r b * (M*B) ≤ pairSum C (charge n r b) * weight p n r) :
    B ≤ noisyMinError p (1/2) n M := by
  apply min_error_of_scores hp hM
  simpa only [score_eq_pairSum] using h

end Spectrum
end
open Lean Elab Command Spectrum in
run_cmd do
  for result in #[``score_eq_pairSum,``min_error_of_spectrum] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
