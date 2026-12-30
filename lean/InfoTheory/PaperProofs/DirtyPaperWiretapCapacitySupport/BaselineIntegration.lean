import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open Set

/-- Integrating the paper's pointwise I--MMSE upper bound produces the
wiretap baseline. This deterministic step also permits v=0. -/
theorem baseline_gap_of_derivative (F F' : ℝ → ℝ) (v b a : ℝ)
    (hv : 0 ≤ v) (hb : 0 < b) (hba : b < a)
    (hF : ∀ t ∈ Icc b a, HasDerivAt F (F' t) t)
    (hbound : ∀ t ∈ Ioo b a, F' t ≤ v / (2 * (1+t*v))) :
    F a - F b ≤ Real.log ((1+a*v)/(1+b*v)) / 2 := by
  let L : ℝ → ℝ := fun t => Real.log (1+t*v)/2
  let D : ℝ → ℝ := fun t => F t - L t
  have hL (t : ℝ) (ht : 0 < t) : HasDerivAt L (v/(2*(1+t*v))) t := by
    have hp : 0 < 1+t*v := by positivity
    have h := (((hasDerivAt_id t).mul_const v).const_add 1).log hp.ne'
    convert h.div_const 2 using 1 <;> simp [L] <;> field_simp [hp.ne'] <;> ring
  have hD (t : ℝ) (ht : t ∈ Icc b a) :
      HasDerivAt D (F' t - v/(2*(1+t*v))) t :=
    (hF t ht).sub (hL t (hb.trans_le ht.1))
  have hDc : ContinuousOn D (Icc b a) := by
    intro t ht
    exact (hD t ht).continuousAt.continuousWithinAt
  have hDd : DifferentiableOn ℝ D (interior (Icc b a)) := by
    intro t ht
    exact (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hDn : ∀ t ∈ interior (Icc b a), deriv D t ≤ 0 := by
    intro t ht
    have ht' : t ∈ Ioo b a := by simpa [interior_Icc] using ht
    rw [(hD t (interior_subset ht)).deriv]
    exact sub_nonpos.mpr (hbound t ht')
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc b a) hDc hDd hDn
  have hh := hanti (left_mem_Icc.mpr hba.le) (right_mem_Icc.mpr hba.le) hba.le
  have ha0 : 0 < a := hb.trans hba
  have ha : 0 < 1+a*v := by positivity
  have hb' : 0 < 1+b*v := by positivity
  have hlog : Real.log ((1+a*v)/(1+b*v)) = Real.log (1+a*v) - Real.log (1+b*v) :=
    Real.log_div ha.ne' hb'.ne'
  dsimp [D, L] at hh
  rw [hlog]
  linarith

open Lean in
run_cmd do
  for decl in #[``baseline_gap_of_derivative] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
