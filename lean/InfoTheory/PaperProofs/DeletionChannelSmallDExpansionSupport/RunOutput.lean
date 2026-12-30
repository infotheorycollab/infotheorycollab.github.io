import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunInverse
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunTotal
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunUnique

/-! The thinned process has the stationary residual-cylinder factorization of a renewal law. The continuation after the first change is independent of the residual run length. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ d : ℝ}

theorem Residual.proportional (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (a b : Bool) (w z : List Bool) (n : ℕ) :
    let Y := X.thinned hd hu
    changed Y b z 0 * changed Y a w n = changed Y a w 0 * changed Y b z n := by
  let Y := X.thinned hd hu
  apply unit_unique (changed_unit Y a w) (changed_unit Y b z)
    (changed_unit Y b z 0).1 (changed_unit Y a w 0).1
  intro s hs hv
  unfold Y
  rw [h.ratio hd hu hs.le hv,h.ratio hd hu hs.le hv]
  ring

theorem Residual.symmetric (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1) (a b : Bool) :
    changed (X.thinned hd hu) a [] 0 = changed (X.thinned hd hu) b [] 0 := by
  have hv := (p.pgf_bound hd hu.le).1
  rw [h.changed_zero hd hu,h.changed_zero hd hu]
  apply congrArg (transform d p.tail * ·)
  apply mul_left_cancel₀ (show 1 + p.pgf d ≠ 0 by positivity)
  exact (h.observe_first hd hu (!a)).trans (h.observe_first hd hu (!b)).symm

theorem Residual.output (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1) :
    ∃ q : RunLaw, ∃ ν : ℝ, Residual (X.thinned hd hu) q ν := by
  let Y := X.thinned hd hu
  let r := changed Y false []
  obtain ⟨hr,q,hq,hm⟩ := inverse_tail (changed_unit Y false []) (changed_decreasing Y false)
    (h.changed_sum hd hu false)
  change 0 < r 0 at hr
  change ∀ k, q.tail k * r 0 = r k at hq
  let ν := 1/(2*r 0)
  have hn : 0 < ν := by unfold ν; positivity
  refine ⟨q,ν,hn,hm,fun a w => changed Y (!a) w 0 / r 0,?_,?_⟩
  · intro a
    exact (congrArg (· / r 0) (h.symmetric hd hu (!a) false)).trans (div_self hr.ne')
  · intro a k w
    simp only [Bool.not_not]
    have ht : r 0 * changed Y a w k = changed Y a w 0 * r k :=
      h.proportional hd hu a false w [] k
    rw [← hq k] at ht
    change changed Y a w k = _
    have he : changed Y a w k = q.tail k * changed Y a w 0 := by
      apply mul_left_cancel₀ hr.ne'
      linarith
    rw [he]
    unfold ν
    field_simp

open Lean in
run_cmd do
  for nm in #[``Residual.proportional,``Residual.symmetric,``Residual.output] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
