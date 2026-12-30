import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BranchFactor

/-! A real zero of a holomorphic approximation to the affine function on a fixed disk. A real intermediate value argument suffices. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Set

structure RootWindow (F : ℂ → ℂ) (ε : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ F {z | ‖z‖ ≤ 10}
  value : F 0 = 1
  axis : ∀ x : ℝ, x ∈ Icc (-2:ℝ) 0 → (F x).im = 0
  close : ∀ z : ℂ, ‖z‖ ≤ 10 → ‖F z - (z+1)‖ ≤ ε
  error : ε ≤ 1/8

variable {F : ℂ → ℂ} {ε : ℝ}

theorem RootWindow.real_zero (h : RootWindow F ε) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 2 ∧ |s-1| ≤ ε ∧ F (-(s:ℂ)) = 0 := by
  have hb (x : ℝ) (hx : x ∈ Icc (-2:ℝ) 0) : ‖(x:ℂ)‖ ≤ 10 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have he (x : ℝ) (hx : x ∈ Icc (-2:ℝ) 0) : |(F x).re - (x+1)| ≤ ε := by
    simpa only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.one_re] using
      (Complex.abs_re_le_norm _).trans (h.close _ (hb x hx))
  have hc : ContinuousOn (fun x : ℝ => (F x).re) (Icc (-2:ℝ) 0) := by
    intro x hx
    exact (Complex.continuous_re.continuousAt.comp
      ((h.analytic _ (hb x hx)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hn : (F ((-2:ℝ):ℂ)).re ≤ 0 := by
    linarith [(abs_le.mp (he (-2) (by simp))).2,h.error]
  have hp : 0 ≤ (F ((0:ℝ):ℂ)).re := by simp [h.value]
  obtain ⟨x,hx,hy⟩ := intermediate_value_Icc (by norm_num : (-2:ℝ) ≤ 0) hc
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hn,hp⟩)
  change (F x).re = 0 at hy
  have hu : |-x-1| ≤ ε := by
    have hh := he x hx
    rw [hy] at hh
    rwa [show -x-1 = 0-(x+1) by ring]
  refine ⟨-x,by linarith [(abs_le.mp hu).1,h.error],by linarith [hx.1],hu,?_⟩
  rw [Complex.ofReal_neg,neg_neg]
  exact Complex.ext (by simpa using hy) (by simpa using h.axis x hx)

open Lean in
run_cmd do
  for nm in #[``RootWindow.real_zero] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
