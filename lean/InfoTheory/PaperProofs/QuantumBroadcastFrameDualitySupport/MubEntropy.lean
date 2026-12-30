import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Projector
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.MubResidual

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Mub
open Matrix Spectral
open scoped Classical Matrix ComplexConjugate
variable {D I : Type} [Fintype D] [Nonempty D] [Fintype I] [Nonempty I]

/-- Exact entropy of the uniform conjugate-basis mixture in natural units. -/
theorem entropy (A : I → Basis D) (h : ∀ i, A i * (A i)ᴴ = 1)
    (h' : ∀ i, (A i)ᴴ * A i = 1)
    (hm : ∀ i j, i ≠ j → ∀ x y,
      conj (((A i)ᴴ * A j) x y) * (((A i)ᴴ * A j) x y) = (Fintype.card D : ℂ)⁻¹) :
    Real.log (Fintype.card I) + Real.log (Fintype.card D) +
      negS ((((Fintype.card I : ℂ) * Fintype.card D)⁻¹) • (∑ i, plane (A i))) =
      Real.log (Fintype.card I) / Fintype.card D := by
  let c : ℝ := (Fintype.card D : ℝ)⁻¹
  let e : ℝ := ((Fintype.card I : ℝ)*Fintype.card D)⁻¹
  let R (i : I) := (e:ℂ) • residual (A i)
  have he (i : I) := residual_project (A i) (h i) (h' i)
  have ho (i j : I) (hij : i ≠ j) : R i * R j = 0 := by
    simp [R,Matrix.smul_mul,Matrix.mul_smul,
      orthogonal _ _ (h i) (h j) (h' i) (h' j) (hm i j hij)]
  have hb : ((c:ℂ) • bell D) * (∑ i, R i) = 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by
      simp [R,Matrix.smul_mul,Matrix.mul_smul,(he i).2.2.2.1]
  have hs (i : I) : negS (R i) = e * ((Fintype.card D:ℝ)-1) * Real.log e := by
    unfold R
    rw [projector (he i).2.1 (he i).1,(he i).2.2.2.2]
    simp
  rw [spectrum]
  have hc : ((Fintype.card D : ℂ)⁻¹) = (c:ℂ) := by simp [c]
  have hd : ((Fintype.card I : ℂ) * Fintype.card D)⁻¹ = (e:ℂ) := by simp [e]
  rw [hc,hd,Finset.smul_sum,negS_add hb,orthogonal_sum R _ ho,
    projector (self_bell D) (bell_sq D),bell_trace]
  simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.one_re,mul_one]
  have hv := gain (d:=(Fintype.card D:ℝ)) (t:=(Fintype.card I:ℝ))
    (by positivity) (by positivity)
  rw [one_div,one_div] at hv
  dsimp only [c,e]
  linarith only [hv]

open Lean in
run_cmd do
  for ax in ← collectAxioms ``entropy do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Mub
end
