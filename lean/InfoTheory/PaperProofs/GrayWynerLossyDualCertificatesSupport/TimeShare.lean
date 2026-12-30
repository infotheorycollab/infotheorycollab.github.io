import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.BinaryLayers
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Known Set
namespace Binary

theorem flip {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1-x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

theorem half : (1:ℝ)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num

variable {t x e p : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1)
    (he : e ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)

def share (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) : Split (law (1/2)) where
  n := 3
  w := ![t/2,t/2,1-t]
  r := ![law x,law (1-x),law (1/2)]
  weights := by
    constructor
    · intro i
      fin_cases i <;> simp <;> linarith [ht.1,ht.2]
    · simp [Fin.sum_univ_succ]
      ring
  rows := by
    intro i
    fin_cases i
    · exact law_mem hx
    · exact law_mem (flip hx)
    · exact law_mem half
  mean := by
    funext b
    cases b <;> simp [Fin.sum_univ_succ,law] <;> ring

theorem average (f : Functional Bool) :
    (share ht hx).avg f = t/2*f (law x) + t/2*f (law (1-x)) + (1-t)*f (law (1/2)) := by
  change (∑ i : Fin 3, ![t/2,t/2,1-t] i * f (![law x,law (1-x),law (1/2)] i)) = _
  simp [Fin.sum_univ_succ,add_assoc]

theorem erasure_rate :
    (E he).common (share ht hx) = t*e*(1-binaryEntropy x) := by
  rw [Layer.common,average,erasure_H he half,erasure_H he hx,erasure_H he (flip hx),
    ← binaryEntropy_symm x,binaryEntropy_half]
  ring

theorem crossover_rate :
    (S hp).common (share ht hx) = t*(binaryEntropy (mix p x) - binaryEntropy x) := by
  rw [Layer.common,average,crossover_H hp half,crossover_H hp hx,crossover_H hp (flip hx),
    show mix p (1/2) = 1/2 by unfold mix; ring,
    show mix p (1-x) = 1-mix p x by unfold mix; ring,← binaryEntropy_symm x,
    ← binaryEntropy_symm (mix p x)]
  ring

theorem erasure_bound :
    (share ht hx).avg (E he).e ≤ e*(t*x + (1-t)/2) := by
  rw [average]
  have h := div_nonneg ht.1 (show (0:ℝ) ≤ 2 by norm_num)
  have h₁ : (E he).e (law x) ≤ e*x := erasure_cost he false
  have h₂ : (E he).e (law (1-x)) ≤ e*x := by
    simpa [law] using erasure_cost (x := 1-x) he true
  have h₃ : (E he).e (law (1/2)) ≤ e*(1/2) := erasure_cost he false
  linarith only [mul_le_mul_of_nonneg_left h₁ h,mul_le_mul_of_nonneg_left h₂ h,
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr ht.2)]

theorem crossover_bound :
    (share ht hx).avg (S hp).e ≤ t*x + (1-t)*p := by
  rw [average]
  have h := div_nonneg ht.1 (show (0:ℝ) ≤ 2 by norm_num)
  have h₁ : (S hp).e (law x) ≤ x := crossover_cost hp false
  have h₂ : (S hp).e (law (1-x)) ≤ x := by
    simpa [law] using crossover_cost (x := 1-x) hp true
  linarith only [mul_le_mul_of_nonneg_left h₁ h,mul_le_mul_of_nonneg_left h₂ h,
    mul_le_mul_of_nonneg_left (crossover_side (x := 1/2) hp) (sub_nonneg.mpr ht.2)]

end Binary

open Lean in
run_cmd do
  for n in #[``Binary.flip, ``Binary.half, ``Binary.average, ``Binary.erasure_rate, ``Binary.crossover_rate, ``Binary.erasure_bound, ``Binary.crossover_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
