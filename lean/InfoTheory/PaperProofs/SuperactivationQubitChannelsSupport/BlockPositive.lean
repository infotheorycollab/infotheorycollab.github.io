import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Set Filter Topology
namespace Block

theorem positive_step (f : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (Function.uncurry f) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
    (h : 0 < ∫ s in (0:ℝ)..1, f 0 s) :
    ∃ x ∈ Ioc (0:ℝ) 1, 0 < ∫ s in (0:ℝ)..1, f x s := by
  let r (x : ℝ) := min 1 (max 0 x)
  have hr (x) : r x ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have he (x) (hx : x ∈ Icc (0:ℝ) 1) : r x = x := by
    unfold r; rw [max_eq_right hx.1,min_eq_right hx.2]
  let g := fun x s => f (r x) (r s)
  have hg : Continuous (Function.uncurry g) :=
    hc.comp_continuous (f := fun z : ℝ × ℝ => (r z.1,r z.2))
      (by unfold r; fun_prop) (fun z => ⟨hr _,hr _⟩)
  have hu : Continuous (fun x => ∫ s in (0:ℝ)..1, g x s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := g) hg _ _
  have hi (x) (hx : x ∈ Icc (0:ℝ) 1) :
      (∫ s in (0:ℝ)..1, g x s) = ∫ s in (0:ℝ)..1, f x s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs
    simp only [g,he x hx,he s hs]
  have hp : 0 < ∫ s in (0:ℝ)..1, g 0 s := by rw [hi 0 ⟨le_rfl,zero_le_one⟩]; exact h
  have hh := (hu.continuousAt (x := 0)).eventually (lt_mem_nhds hp)
  obtain ⟨x,hx,hg'⟩ := (Eventually.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))) (hh.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨x,hx,?_⟩
  rw [← hi x ⟨hx.1.le,hx.2⟩]
  exact hg'

end Block
open Lean in
run_cmd do
  for n in #[``Block.positive_step] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
