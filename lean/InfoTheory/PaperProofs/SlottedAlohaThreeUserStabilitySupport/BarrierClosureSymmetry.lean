import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Separation.Hausdorff
import Lean.Util.CollectAxioms

/-! Conjugation symmetry of a continuous closed-domain chart follows
from conjugation symmetry on its dense interior. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

open Complex Set

theorem barrier_conjugate_on_closure {U : Set ℂ} {f F : ℂ → ℂ}
    (hsym : MapsTo (starRingEnd ℂ) U U) (hF : ContinuousOn F (closure U))
    (he : EqOn F f U)
    (hf : ∀ x ∈ U, f (starRingEnd ℂ x) = starRingEnd ℂ (f x)) :
    ∀ x ∈ closure U, F (starRingEnd ℂ x) = starRingEnd ℂ (F x) := by
  let G := F ∘ (starRingEnd ℂ)
  let H := (starRingEnd ℂ) ∘ F
  have hG : ContinuousOn G (closure U) :=
    hF.comp continuous_conj.continuousOn (hsym.closure continuous_conj)
  have hH : ContinuousOn H (closure U) := continuous_conj.comp_continuousOn hF
  have heg : EqOn G H U := by
    intro x hx
    change F (starRingEnd ℂ x) = starRingEnd ℂ (F x)
    rw [he (hsym hx), he hx, hf x hx]
  exact heg.of_subset_closure hG hH subset_closure (fun _ hx => hx)

/-- A real-preserving closed chart takes real arguments to real values. -/
theorem barrier_real_chart_on_closure {U : Set ℂ} {F : ℂ → ℂ}
    (hf : ∀ x ∈ closure U, F (starRingEnd ℂ x) = starRingEnd ℂ (F x))
    (t : ℝ) (ht : (t : ℂ) ∈ closure U) :
    (F t).im = 0 := by
  have h := congrArg Complex.im (hf t ht)
  simp only [Complex.conj_ofReal, Complex.conj_im] at h
  linarith

open Lean Elab Command in
run_cmd do
  for n in [``barrier_conjugate_on_closure, ``barrier_real_chart_on_closure] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
