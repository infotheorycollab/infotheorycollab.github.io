import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunTrace

/-! Unroll the marked-word recurrences for an arbitrary segment and for a fresh run whose symbol is fully deleted before a specified opposite output. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ d s : ℝ} {a : Bool}
  {u : ℕ → List Bool} {g : ℕ → ℝ}

theorem Segment.transfer (h : Segment X d a u g) (hd : 0 ≤ d) (hu : d < 1)
    (hs : 0 ≤ s) (hv : s < 1) (w : List Bool) :
    transform s (curve a w (follow X d u 0)) =
      transform (d+(1-d)*s) g * transform s (curve a w (observe X d (!a))) := by
  have hf (k) : box (follow X d u k) := follow_bound X hd hu u k
  refine resolve (f := fun k => transform s (curve a w (follow X d u k)))
    (fun k => ((hf k).curve_unit a w).interval hs hv) h.unit (by nlinarith)
    (by nlinarith) ?_
  intro k
  have he (j) : curve a w (follow X d u k) j =
      1 * curve a w (move d a (follow X d u (k+1))) j +
      g k * curve a w (observe X d (!a)) j := by
    rw [one_mul]
    cases j with
    | zero => exact h.step hd hu k (!a) w
    | succ j =>
      simp only [curve,marked_succ]
      exact h.step hd hu k a _
  have ht := UnitSeq.linear (((hf (k+1)).move_unit hd hu a).curve_unit a w)
    ((observe_bound X hd hu (!a)).curve_unit a w) he hs hv
  rw [ht,one_mul,move_curve (hf _) hd hu hs hv]

theorem Residual.start_skip (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (a : Bool) (w : List Bool) :
    start X d (!a) 0 (a::w) = transform d p.mass * observe X d a (a::w) := by
  refine resolve (f := fun k => start X d (!a) k (a::w))
    (fun k => follow_bound X hd hu (fun i => (!(!a))::runPrefix (!a) i) k (a::w))
    p.mass_unit hd hu ?_
  intro k
  have ht := (h.full_segment (!a) d).step hd hu k a w
  cases a <;> simpa [move,follow,start] using ht

theorem Residual.complete (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hs : 0 ≤ s) (hv : s < 1) (a : Bool) (w : List Bool) :
    transform s (curve a w (observe X d a)) =
      p.pgf (d+(1-d)*s) * transform s (curve a w (observe X d (!a))) := by
  have hf : box (start X d a 0) := follow_bound X hd hu (fun k => (!a)::runPrefix a k) 0
  have ht : transform s (curve a w (start X d a 0)) =
      transform (d+(1-d)*s) p.mass * transform s (curve a w (observe X d (!a))) :=
    (h.full_segment a d).transfer hd hu hs hv w
  rw [show observe X d a = move d a (start X d a 0) from rfl,move_curve hf hd hu hs hv,
    ht,← mul_assoc,p.mass_transform]

open Lean in
run_cmd do
  for nm in #[``Segment.transfer,``Residual.start_skip,``Residual.complete] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
