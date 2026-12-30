import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunTransfer

/-! At the first complete run the opposite output symbol can occur only if all input bits in that run disappear. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ d : ℝ}

theorem Residual.observe_sum (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (a : Bool) :
    observe X d a [a] + observe X d a [!a] = 1 / (2*μ) := by
  have hh := X.gap_right hd hu [] ((!a)::runPrefix a 0)
  have he := h.first (!a) 0
  rw [p.tail_zero,Bool.not_not] at he
  change X.prob ((!a)::runPrefix a 0) = _ at he
  have future_nil (w) : future X.prob d [] w = X.prob w := rfl
  simp only [List.nil_append,future_nil] at hh
  rw [observe,move,move]
  unfold start
  cases a <;> simp only [Bool.not_false,Bool.not_true] at he hh ⊢ <;>
    simp only [ite_true,Bool.true_eq_false,Bool.false_eq_true,ite_false,future_nil] <;>
    linarith [congrArg (fun x => d*x) hh]

theorem Residual.observe_first (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (a : Bool) :
    (1+p.pgf d) * observe X d a [a] = 1/(2*μ) := by
  have he (b : Bool) : observe X d (!b) [!b] + p.pgf d * observe X d b [b] = 1/(2*μ) := by
    have ht := h.observe_sum hd hu (!b)
    rw [Bool.not_not,show observe X d (!b) [b] = d * start X d (!b) 0 [b] by
      cases b <;> simp [observe,move],h.start_skip hd hu b [],← mul_assoc,p.mass_transform] at ht
    exact ht
  have h₁ := he a
  have h₂ := he (!a)
  rw [Bool.not_not] at h₂
  have hv := (p.pgf_bound hd hu.le).2.trans_lt hu
  have hh : observe X d a [a] = observe X d (!a) [!a] := by
    apply mul_left_cancel₀ (sub_pos.mpr hv).ne'
    linarith
  linarith

open Lean in
run_cmd do
  for nm in #[``Residual.observe_sum,``Residual.observe_first] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
