import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Pauli
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterPartial

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter


namespace Noise

abbrev Tuple := Fin 4 → ℝ
abbrev Vector := Fin 3 → ℝ

def bloch (p : Tuple) : Vector :=
  ![p 0+p 1-p 2-p 3,p 0-p 1+p 2-p 3,p 0-p 1-p 2+p 3]

def coeffs {R : Type} [Field R] (m : Fin 3 → R) : Fin 4 → R :=
  ![(1+m 0+m 1+m 2)/4,(1+m 0-m 1-m 2)/4,
    (1-m 0+m 1-m 2)/4,(1-m 0-m 1+m 2)/4]

def conv (p q : Tuple) : Tuple :=
  ![p 0*q 0+p 1*q 1+p 2*q 2+p 3*q 3,
    p 1*q 0+p 0*q 1+p 3*q 2+p 2*q 3,
    p 2*q 0+p 3*q 1+p 0*q 2+p 1*q 3,
    p 3*q 0+p 2*q 1+p 1*q 2+p 0*q 3]

lemma coeff_sum (m : Vector) : ∑ i, coeffs m i = 1 := by
  simp [coeffs,Fin.sum_univ_four]
  ring

lemma coeff_cast (m : Fin 3 → ℚ) :
    (fun i => ((coeffs (R:=ℚ) m i):ℝ)) = coeffs (fun j => (m j:ℝ)) := by
  funext i
  fin_cases i <;> simp [coeffs]

lemma inverse {p : Tuple} (hp : Weights p) : coeffs (bloch p) = p := by
  have h := hp.2
  rw [Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp [coeffs,bloch] <;> linarith

lemma compose (m n : Vector) : conv (coeffs m) (coeffs n) = coeffs (fun i => m i * n i) := by
  funext i
  fin_cases i <;> simp [conv,coeffs] <;> ring

lemma compose_div {p : Tuple} (hp : Weights p) (hμ : ∀ i, bloch p i ≠ 0) (m : Vector) :
    conv p (coeffs (fun i => m i / bloch p i)) = coeffs m := by
  have he (i : Fin 3) : bloch p i * (m i / bloch p i) = m i := by
    rw [mul_div_cancel₀ _ (hμ i)]
  have h := compose (bloch p) (fun i => m i / bloch p i)
  simp_rw [he] at h
  rwa [inverse hp] at h

lemma coeff_noise {p : Tuple} (hp : Weights p) (s : ℝ) :
    coeffs (fun i => (1-s)*bloch p i) = (fun i => (1-s)*p i+s/4) := by
  have h := hp.2
  rw [Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp [coeffs,bloch] <;> linear_combination ((s-1)/4) * h

end Noise

open Lean in
run_cmd do
  for n in #[``Noise.coeff_sum, ``Noise.coeff_cast, ``Noise.inverse, ``Noise.compose, ``Noise.compose_div, ``Noise.coeff_noise] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
