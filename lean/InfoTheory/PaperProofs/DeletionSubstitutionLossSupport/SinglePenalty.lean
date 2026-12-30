import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameErrorBound
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SingleFrame
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

open MeasureTheory
open Bridge
open Profile (Space)
open Observation (bitInfo)
open Tiling (changeAt knotTime excess)
variable {α : Type} [Fintype α] {n h b m : ℕ} [NeZero h] [NeZero b]
variable {ρ q w T δ c s : ℝ} {A : Space b m} {M : ℕ → Measure (Joined n b)}

theorem word_penalty (hr : ρ ∈ Interior) (hr' : ρ ≤ 1/2)
    (hq : q ∈ Interior) (hw : 0 < w) (hT : 0 < T) (hδ : 0 ≤ δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hc : c = ρ^2*w)
    (hU : ∀ i : Fin b, knotTime δ i ∈ Set.Icc 0 T)
    (hC : ∀ k ≤ n, CountBridge k T (knotTime δ)
      (fun u => roundedVector u T w (knotTime δ)) (M k)) {E R : ℝ}
    (he : (∑ a, (masks hq n).pmf a * ∫ y, knotError T w δ y ∂M (count a)) ≤ E)
    (hR : ∀ i : Fin n, (∑ a, (masks hq n).pmf a *
      |Tiling.residual q (knotTime δ (Tiling.cellAt b i)/T) a i|) / w ≤ R) (x : Word n) :
    (∑ z : FrameState h n, (framePrior hq h n).pmf z *
      bitInfo hr (fiberLaw (framePrior hq h n) frameLabel (frameLabel z))
        (frameInput (frameLabel z) x)) ≤
      Profile.alignment (Profile.bridge T (knotTime δ)) id δ s A +
        n*q*(22*ρ^4) + (h/w+2*(E+R))*c*(∑ i, changeAt x i) +
        2*√T * excess c δ s A x := by
  let L := framePrior hq h n
  let F (z : FrameState h n) := ∫ y, alignmentError x A q w T δ c s (bucketMap z y,y.2)
    ∂bucketMeasure hq M z
  let K := Profile.alignment (Profile.bridge T (knotTime δ)) id δ s A
  let D := c*(h/w)*(∑ i, changeAt x i)
  have ht' := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left
      (bucket_compare hr hr' hq hw hT hδ hs ht hc A x z M hC (bucket_integrable hq hC z))
      (L.nonneg z)
  change _ ≤ ∑ z, L.pmf z * (K + (count z.2:ℝ)*(22*ρ^4) + D + F z/2) at ht'
  have hm : (∑ z : FrameState h n, L.pmf z * ((count z.2:ℝ)*(22*ρ^4))) =
      n*q*(22*ρ^4) := by
    rw [framePrior_sum hq (fun u => (count u:ℝ)*(22*ρ^4))]
    simp_rw [← mul_assoc,← Finset.sum_mul,count_mean]
  have hf : (∑ z, L.pmf z * (F z/2)) = (∑ z, L.pmf z * F z)/2 := by
    simp only [mul_div_assoc,Finset.sum_div]
  simp only [mul_add,Finset.sum_add_distrib] at ht'
  rw [hm,hf,← Finset.sum_mul,← Finset.sum_mul,L.sum_one,one_mul,one_mul] at ht'
  have hi : (∑ z, L.pmf z * F z) ≤
      4*c*(∑ i, changeAt x i)*(E+R) + 4*√T * excess c δ s A x :=
    average_error hq hT (hc ▸ by positivity) hU hC he hR
  unfold D K at ht'
  linarith only [ht',hi]

end

run_cmd do
  for result in #[``word_penalty] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
