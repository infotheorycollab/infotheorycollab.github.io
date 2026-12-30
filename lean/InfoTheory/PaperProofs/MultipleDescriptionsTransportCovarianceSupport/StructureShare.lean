import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureRegion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology


/-- Allocate the total slack between the two corners of the dominant face. -/
theorem split_rates (a b s x y : ℝ) (ha : a ≤ x) (hb : b ≤ y) (hc : s ≤ x+y) :
    ∃ p ∈ Icc (0:ℝ) 1, p*a+(1-p)*(s-b) ≤ x ∧ p*(s-a)+(1-p)*b ≤ y := by
  by_cases h : s-a ≤ y
  · exact ⟨1,by simp,by simpa using ha,by simpa using h⟩
  have hd : 0 < s-a-b := by linarith
  refine ⟨(y-b)/(s-a-b),⟨div_nonneg (by linarith) hd.le,(div_le_one hd).mpr (by linarith)⟩,?_,?_⟩
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hd.le]
  · field_simp;apply le_of_eq;ring

def corner (k : Fin 6) (v : Fin 6 → ℝ) (first : Bool) :=
  if first then (if k = 1 then v 5-v 0 else v k)
  else (if k = 0 then v 5-v 1 else v k)

lemma mean_corner {I : Type} [Fintype I] (w : I → ℝ) (v : I → Fin 6 → ℝ)
    (k : Fin 6) (first : Bool) :
    ∑ i, w i * corner k (v i) first = corner k (fun j => ∑ i, w i * v i j) first := by
  cases first <;> by_cases hk : k = 0 <;> by_cases h : k = 1 <;>
    simp [corner,hk,h,mul_sub,Finset.sum_sub_distrib]

lemma choose_corner {v : Fin 6 → ℝ} {r : Point} (h : ∀ k, v k ≤ cap r k) :
    ∃ p ∈ Icc (0:ℝ) 1, ∀ k, p*corner k v true+(1-p)*corner k v false ≤ cap r k := by
  obtain ⟨p,hp,ha,hb⟩ := split_rates (v 0) (v 1) (v 5) (r 0) (r 1) (h 0) (h 1) (h 5)
  refine ⟨p,hp,?_⟩
  intro k
  by_cases h0 : k = 0
  · subst k;simpa [corner,cap] using ha
  by_cases h1 : k = 1
  · subst k;simpa [corner,cap] using hb
  simp only [corner,↓reduceIte,h0,h1,Bool.false_eq_true]
  linarith only [h k]

open Lean in
run_cmd do
  for n in #[``split_rates, ``mean_corner, ``choose_corner] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
