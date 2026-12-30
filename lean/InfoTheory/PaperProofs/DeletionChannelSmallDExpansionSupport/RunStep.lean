import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunFactor
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunResolve

/-! Within a constant input run the next site either prolongs the run or starts the next complete one. The same recursion applies to an initial residual run. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ d : ℝ} {a : Bool}
  {u : ℕ → List Bool} {g : ℕ → ℝ}

def move (d : ℝ) (a : Bool) (f : Law) : Law
  | [] => f []
  | b::w => d*f (b::w) + if b = a then (1-d)*f w else 0

def observe (X : StationaryLaw) (d : ℝ) (a : Bool) := move d a (start X d a 0)

def follow (X : StationaryLaw) (d : ℝ) (u : ℕ → List Bool) (k : ℕ) (w : List Bool) :=
  future X.prob d w (u k)

structure Segment (X : StationaryLaw) (d : ℝ) (a : Bool) (u : ℕ → List Bool)
    (g : ℕ → ℝ) : Prop where
  unit : UnitSeq g
  same : ∀ k, u k ++ [a] = u (k+1)
  change : ∀ k w, future X.prob d w (u k ++ [!a]) = g k * start X d (!a) 0 w

theorem extend (a : Bool) (k : ℕ) : runPrefix a k ++ [a] = runPrefix a (k+1) := by
  unfold runPrefix
  rw [← List.replicate_succ']

theorem Residual.first_segment (h : Residual X p μ) (a : Bool) (d : ℝ) :
    Segment X d a (runPrefix a) p.tail :=
  ⟨p.tail_unit,extend a,h.rest_change a⟩

theorem Residual.full_segment (h : Residual X p μ) (a : Bool) (d : ℝ) :
    Segment X d a (fun k => (!a)::runPrefix a k) p.mass :=
  ⟨p.mass_unit, by intro k; rw [List.cons_append,extend],h.start_change a⟩

theorem follow_bound (X : StationaryLaw) (hd : 0 ≤ d) (hu : d < 1)
    (u : ℕ → List Bool) (k : ℕ) (w : List Bool) :
    0 ≤ follow X d u k w ∧ follow X d u k w ≤ 1 := by
  obtain ⟨hl,hg⟩ := future_bounds X.consistent X.nonneg hd hu w (u k)
  exact ⟨(mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.le) _) (X.nonneg _)).trans hl,
    hg.trans (X.atom_le _)⟩

theorem Segment.step (h : Segment X d a u g) (hd : 0 ≤ d) (hu : d < 1)
    (k : ℕ) (b : Bool) (w : List Bool) :
    follow X d u k (b::w) = move d a (follow X d u (k+1)) (b::w) +
      g k * observe X d (!a) (b::w) := by
  unfold follow observe
  rw [X.gap_step hd hu,move,move]
  have hs := h.same k
  have hh := h.change k
  cases a <;> cases b <;> simp only [Bool.not_false,Bool.not_true] at hh ⊢ <;>
    simp [hs,hh] <;> ring

open Lean in
run_cmd do
  for nm in #[``extend,``Residual.first_segment,``Residual.full_segment,``follow_bound,``Segment.step] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
