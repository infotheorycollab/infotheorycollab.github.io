import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Path
import Mathlib.Analysis.Calculus.Darboux

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem Smooth.cont (hf : Smooth f) (hg : Generator f) {a : ℝ} (ha : 0 < a) :
    ContinuousAt (deriv f) a := by
  have mono := hg.1.monotoneOn_deriv hf
  have image := ordConnected_Ioi.image_deriv (s := Ioi (0 : ℝ)) hf
  have hmem : deriv f a ∈ deriv f '' Ioi 0 := mem_image_of_mem _ ha
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨x,hx,hxa,hbx⟩ : ∃ x, 0 < x ∧ x < a ∧ b < deriv f x := by
      by_cases h : b < deriv f (a/2)
      · exact ⟨a/2,by linarith,by linarith,h⟩
      obtain ⟨y,hy,hy'⟩ := exists_between hb
      obtain ⟨x,hx,he⟩ := image.out
        (mem_image_of_mem _ (show a/2 ∈ Ioi (0:ℝ) from half_pos ha)) hmem
        (show y ∈ Icc _ _ from ⟨(le_of_not_gt h).trans hy.le,hy'.le⟩)
      refine ⟨x,hx,?_,he.symm ▸ hy⟩
      by_contra! hax
      exact hy'.not_ge (he ▸ mono ha hx hax)
    filter_upwards [lt_mem_nhds hxa] with t ht
    exact hbx.trans_le (mono hx (hx.trans ht) ht.le)
  · intro b hb
    obtain ⟨x,hx,hax,hxb⟩ : ∃ x, 0 < x ∧ a < x ∧ deriv f x < b := by
      by_cases h : deriv f (2*a) < b
      · exact ⟨2*a,by linarith,by linarith,h⟩
      obtain ⟨y,hy,hy'⟩ := exists_between hb
      obtain ⟨x,hx,he⟩ := image.out hmem
        (mem_image_of_mem _ (show 2*a ∈ Ioi (0:ℝ) from mul_pos zero_lt_two ha))
        (show y ∈ Icc _ _ from ⟨hy.le,hy'.le.trans (le_of_not_gt h)⟩)
      refine ⟨x,hx,?_,he.symm ▸ hy'⟩
      by_contra! hxa
      exact hy.not_ge (he ▸ mono hx ha hxa)
    filter_upwards [gt_mem_nhds hax,lt_mem_nhds ha] with t ht ht'
    exact (mono ht' hx ht.le).trans_lt hxb

open Lean in
run_cmd do
  for n in #[``Smooth.cont] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
