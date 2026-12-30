import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunMean

/-! The alternating continuation after a change has independent complete runs with the claimed common mass function, including zero mass atoms. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ : ℝ}

def completeLaw (X : StationaryLaw) (μ : ℝ) (a : Bool) (w : List Bool) :=
  (2*μ)*X.prob ((!a)::a::w)

theorem Residual.continuation (h : Residual X p μ) (a : Bool) (k : ℕ) (w : List Bool) :
    X.prob (runPrefix a k ++ ((!a)::w)) =
      p.tail k / (2*μ) * completeLaw X μ (!a) w := by
  obtain ⟨f,hf,he⟩ := h.factor
  have hh := he a 0 w
  rw [p.tail_zero,one_mul] at hh
  rw [completeLaw,Bool.not_not,he]
  change _ = p.tail k / (2*μ) * ((2*μ) * X.prob (runPrefix a 0 ++ ((!a)::w)))
  rw [hh]
  have := h.pos
  field_simp

theorem Residual.initial (h : Residual X p μ) (a : Bool) :
    completeLaw X μ a [] = 1 := by
  have ht := h.first (!a) 0
  rw [p.tail_zero,Bool.not_not] at ht
  change (2*μ)*X.prob (runPrefix (!a) 0 ++ [a]) = 1
  rw [ht]
  have := h.pos
  field_simp

theorem Residual.regeneration (h : Residual X p μ) (a : Bool) (k : ℕ) (w : List Bool) :
    completeLaw X μ a (List.replicate k a ++ ((!a)::w)) =
      p.mass k * completeLaw X μ (!a) w := by
  have ht := h.continuation a (k+1) w
  rw [runPrefix_step,List.cons_append] at ht
  have hl := (X.consistent.2 (runPrefix a k ++ ((!a)::w))).1
  rw [h.continuation a k w,p.tail_step k] at hl
  change (2*μ) * X.prob ((!a)::(runPrefix a k ++ ((!a)::w))) = _
  have := h.pos
  field_simp at ht hl
  cases a <;> simp only [Bool.not_false,Bool.not_true] at * <;> linarith

open Lean in
run_cmd do
  for nm in #[``Residual.continuation,``Residual.initial,``Residual.regeneration] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
