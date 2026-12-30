import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunTransfer

/-! The first retained symbol in a complete run either starts an output run or merges with the previous one. Summation uses the common multiplier for a fully deleted intervening run. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {X : StationaryLaw} {p : RunLaw} {μ d s : ℝ}

theorem Residual.merge (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hs : 0 ≤ s) (hv : s < 1) (a : Bool) (w : List Bool) :
    let G := transform s (curve a w (observe X d (!a)))
    (1 - p.pgf d * p.pgf (d+(1-d)*s)) * G =
      (1 - p.pgf d ^ 2) * observe X d (!a) ((!a)::w) := by
  let r := curve a w (observe X d (!a))
  let q := curve a w (observe X d a)
  have hr : UnitSeq r := (observe_bound X hd hu (!a)).curve_unit a w
  have hq : UnitSeq q := (observe_bound X hd hu a).curve_unit a w
  have he (j : ℕ) : r (j+1) = p.pgf d * q (j+1) := by
    unfold r q curve
    rw [marked_succ,show observe X d (!a) = move d (!a) (start X d (!a) 0) from rfl,
      move,h.start_skip hd hu,← mul_assoc,p.mass_transform]
    cases a <;> simp
  have ht : transform s (fun k => r (k+1)) = p.pgf d * transform s (fun k => q (k+1)) := by
    rw [transform,transform,← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [he]
    ring
  have hz : q 0 = p.pgf d * r 0 := by
    have hx := h.complete hd hu (show (0:ℝ) ≤ 0 from le_rfl) zero_lt_one a w
    have h₁ := hr.restart le_rfl zero_lt_one
    have h₂ := hq.restart le_rfl zero_lt_one
    simp only [zero_mul,add_zero] at h₁ h₂
    simp only [mul_zero,add_zero] at hx
    exact h₂.symm.trans (hx.trans (congrArg (p.pgf d * ·) h₁))
  have hx : transform s q = p.pgf (d+(1-d)*s) * transform s r := h.complete hd hu hs hv a w
  have ha := hr.restart hs hv
  rw [ht] at ha
  have hb := hq.restart hs hv
  rw [hz, hx] at hb
  change (1 - p.pgf d * p.pgf (d+(1-d)*s)) * transform s r = (1 - p.pgf d ^ 2) * r 0
  linarith [congrArg (fun x => p.pgf d*x) hb]

open Lean in
run_cmd do
  for nm in #[``Residual.merge] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
