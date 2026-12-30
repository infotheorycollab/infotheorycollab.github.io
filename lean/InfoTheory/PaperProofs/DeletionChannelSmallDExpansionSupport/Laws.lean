import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ThinnedLaw

/-! Stationary laws are specified by normalized, consistent, nonnegative
cylinders. The stationary output is indexed from a retained symbol. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {μ : Law} {d : ℝ}

theorem thin_eq (h : Consistent μ) (hp : ∀ w, 0 ≤ μ w) (hd : 2*|d| < 1)
    (w : List Bool) : thin μ d w = future μ d w [] := by
  cases w with
  | nil => rfl
  | cons a w =>
    have he := future_step hd (input_bdd h hp) w [] a
    simp only [List.nil_append, future_stationary h hp hd (a::w) []] at he
    have hs : 1-d ≠ 0 := by linarith [le_abs_self d]
    rw [thin]
    apply mul_left_cancel₀ hs
    linarith [future_stationary h hp hd (a::w) []]

theorem thin_consistent (h : Consistent μ) (hp : ∀ w, 0 ≤ μ w) (hd : 2*|d| < 1) :
    Consistent (thin μ d) := by
  refine ⟨h.1, fun w => ⟨?_,?_⟩⟩
  · rw [thin, thin, thin_eq h hp hd w]
    exact future_stationary h hp hd w []
  · simp_rw [thin_eq h hp hd]
    exact future_right h hp hd w []

structure StationaryLaw where
  prob : Law
  consistent : Consistent prob
  nonneg : ∀ w, 0 ≤ prob w

def StationaryLaw.output (X : StationaryLaw) (d : ℝ) (hd : 0 ≤ d) (hu : d < 1/2) :
    StationaryLaw where
  prob := thin X.prob d
  consistent := thin_consistent X.consistent X.nonneg (by rw [abs_of_nonneg hd]; linarith)
  nonneg w := le_trans (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1-d) _) (X.nonneg _))
    (zero_skip X.consistent X.nonneg hd (by linarith) w)

open Lean in
run_cmd do
  for nm in #[``thin_eq, ``thin_consistent, ``StationaryLaw.output] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
