import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceUpper

/-! A centered second moment controls all short traces, without any
independence assumption between length and output content. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {d : ℝ}

theorem squared_length (x : List Bool) (c : ℝ) :
    traces d x (fun y => ((y.length:ℝ)-c)^2) =
      x.length * d * (1-d) + ((1-d)*x.length-c)^2 := by
  induction x generalizing c with
  | nil => simp [traces]
  | cons a x ih =>
    have hh (y : List Bool) : (((a::y).length:ℝ)-c)^2 = ((y.length:ℝ)-(c-1))^2 := by
      simp; ring
    rw [traces,ih,funext hh,ih,List.length_cons]
    push_cast
    ring

namespace StationaryLaw
variable (X : StationaryLaw) (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem variance (n : ℕ) :
    ∑ y, X.traceLaw d n y * (((wordOf y).length:ℝ)-(1-d)*n)^2 = n*d*(1-d) := by
  rw [X.trace_expect hd hu n (fun w => ((w.length:ℝ)-(1-d)*n)^2)]
  simp only [squared_length,List.length_ofFn,sub_self,zero_pow (by decide : 2 ≠ 0),
    add_zero,← sum_mul,X.total,one_mul]

theorem short_bound (n m : ℕ) {c : ℝ} (hc : 0 ≤ c) (hm : m ≤ (1-d)*n - c) :
    X.shortMass d n m * c^2 ≤ n*d*(1-d) := by
  rw [shortMass,sum_mul,← X.variance hd hu n]
  apply sum_le_sum
  intro y _
  have hp := X.trace_nonneg hd hu n y
  split
  · rw [zero_mul]; positivity
  · rename_i h
    have hw : ((wordOf y).length:ℝ) < m := by exact_mod_cast lt_of_not_ge h
    apply mul_le_mul_of_nonneg_left _ hp
    rw [← neg_sq (((wordOf y).length:ℝ)-(1-d)*n)]
    exact pow_le_pow_left₀ hc (by linarith) _

end StationaryLaw

open Lean in
run_cmd do
  for nm in #[``squared_length,``StationaryLaw.variance,``StationaryLaw.short_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
