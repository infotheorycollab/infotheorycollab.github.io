import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Span
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open InfoTheory.Bridge Filter Topology
variable {X Y Z A B C : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C]


/-- Full symmetric rank is stable under arbitrary continuous column perturbations. -/
theorem span_stable (w : ℝ → Z → X → ℝ) (hw : ∀ z x, ContinuousAt (fun r => w r z x) 0)
    (h : QuadraticSpan (w 0)) : ∀ᶠ r in 𝓝 (0:ℝ), QuadraticSpan (w r) := by
  classical
  let S := Submodule.span ℝ (Set.range (fun z => outer (w 0 z)))
  let n := Module.finrank ℝ S
  obtain ⟨v,hv,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range (fun z => outer (w 0 z)))
  choose z hz using hv
  let F : ℝ → Fin n → X → X → ℝ := fun r i => outer (w r (z i))
  have he : F 0 = v := funext hz
  have ht : ContinuousAt F 0 := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun x => continuousAt_pi.mpr fun y => ?_
    exact (hw (z i) x).mul (hw (z i) y)
  have ht' : Tendsto F (𝓝 0) (𝓝 v) := by rw [← he];exact ht
  filter_upwards [ht'.eventually hi.eventually] with r hr
  let S' := Submodule.span ℝ (Set.range (F r))
  have hs : S' ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h _ (fun x y => mul_comm _ _)
  have eq : S' = S := Submodule.eq_of_le_of_finrank_eq hs
    (by rw [show S' = Submodule.span ℝ (Set.range (F r)) by rfl,finrank_span_eq_card hr,
      Fintype.card_fin])
  intro M hM
  have hm : M ∈ S := h M hM
  rw [← eq] at hm
  exact Submodule.span_mono (show Set.range (F r) ⊆ Set.range (fun i => outer (w r i)) by
    rintro _ ⟨i,rfl⟩;exact ⟨z i,rfl⟩) hm

theorem noisy_span {w : Z → X → ℝ} (h : QuadraticSpan w) (b : ℝ) :
    ∀ᶠ r in 𝓝 (0:ℝ), QuadraticSpan (fun z x => (1-r)*w z x + r*b) := by
  apply span_stable (fun r z x => (1-r)*w z x + r*b) (by intros;fun_prop)
  simpa using h

open Lean in
run_cmd do
  for n in #[``span_stable, ``noisy_span] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
end
