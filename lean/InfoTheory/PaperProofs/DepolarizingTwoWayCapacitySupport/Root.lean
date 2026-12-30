import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Parameters
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman

theorem root_strict : StrictMonoOn rootEq (Set.Ioo (1:ℝ) (√2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun a ha => (root_deriv (side_params ha)).continuousAt.continuousWithinAt
  rw [isOpen_Ioo.interior_eq]
  intro a ha
  have h := side_params ha
  have h₁ := h.al
  have h₂ := h.bl
  have hl : 0 < log ((a+1)/(a-1)) := Real.log_pos (by
    rw [one_lt_div (by linarith : 0 < a-1)]
    linarith)
  rw [(root_deriv h).deriv]
  positivity

/-- The finite interval checks in verify_bounds.py, verify_theorem4.
The endpoints are the last two binary64 values with separated signs.
The bounds in the implication hold for the entire final interval. -/
structure Bracket (l u : ℝ) : Prop where
  lo : 1.5081533007185 < l
  hi : u < 1.5081533007186
  order : l < u
  left : rootEq (√l) < log 3
  right : log 3 < rootEq (√u)
  box : ∀ a b, Params a b → a^2 ∈ Set.Icc l u →
    0.1650400303175 < objective a b ∧ objective a b < 0.1650400303180 ∧
    9.6035 < (log 3/log 2)/objective a b ∧ beta a b < b

theorem root_exists {l u : ℝ} (h : Bracket l u) :
    ∃ a, Params a (side a) ∧ rootEq a = log 3 ∧ a^2 ∈ Set.Icc l u := by
  have hl : 1 < √l := by
    have he : 0 < l := by linarith [h.lo]
    nlinarith [h.lo,Real.sq_sqrt he.le,Real.sqrt_nonneg l]
  have hu : √u < √2 := Real.sqrt_lt_sqrt (by linarith [h.lo,h.order]) (by linarith [h.hi])
  have hs : Set.Icc (√l) (√u) ⊆ Set.Ioo (1:ℝ) (√2) :=
    fun _ hx => ⟨hl.trans_le hx.1,hx.2.trans_lt hu⟩
  have hc : ContinuousOn rootEq (Set.Icc (√l) (√u)) :=
    fun a ha => (root_deriv (side_params (hs ha))).continuousAt.continuousWithinAt
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (Real.sqrt_le_sqrt h.order.le)
    hc (show log 3 ∈ Set.Icc _ _ from ⟨h.left.le,h.right.le⟩)
  refine ⟨a,side_params (hs ha),he,?_⟩
  constructor
  · nlinarith [Real.sq_sqrt (by linarith [h.lo] : 0 ≤ l),ha.1]
  nlinarith [Real.sq_sqrt (by linarith [h.lo,h.order] : 0 ≤ u),ha.1,ha.2]

theorem root_unique {a b a' b' : ℝ} (h : Params a b) (h' : Params a' b')
    (he : rootEq a = log 3) (he' : rootEq a' = log 3) : a = a' ∧ b = b' := by
  have ha := root_strict.injOn (show a ∈ Set.Ioo (1:ℝ) (√2) from ⟨h.al,h.au⟩)
    ⟨h'.al,h'.au⟩ (he.trans he'.symm)
  exact ⟨ha,by rw [← h.side_eq,← h'.side_eq,ha]⟩

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.root_strict, ``Carleman.root_exists, ``Carleman.root_unique] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
