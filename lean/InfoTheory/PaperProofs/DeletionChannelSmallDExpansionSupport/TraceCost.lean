import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceSum
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceScore

/-! Conditional trace entropy equals mask entropy minus log multiplicity.
The zero-probability case also covers both endpoints of the channel. -/
noncomputable section
open Finset Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {d : ℝ}

theorem nats {p : ℝ} (hp : 0 ≤ p) : negPLogP p * log 2 = -p * log p := by
  unfold negPLogP log2
  split
  · have : p = 0 := by linarith
    simp [this]
  · rw [mul_assoc, div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem affine_length (x : List Bool) (a b : ℝ) :
    traces d x (fun y => a + b * (y.length:ℝ)) = a + b * (1-d) * x.length := by
  induction x generalizing a with
  | nil => simp [traces]
  | cons c x ih =>
    rw [traces,ih]
    have hh (y : List Bool) : a + b * ((c::y).length:ℝ) = a+b + b*(y.length:ℝ) := by
      simp; ring
    rw [funext hh, ih, List.length_cons]
    push_cast
    ring

def maskCost (d : ℝ) (n : ℕ) (y : List Bool) :=
  -(n:ℝ) * log d + (log d - log (1-d)) * y.length

theorem mask_mean (hd : 0 ≤ d) (hu : d ≤ 1) (x : List Bool) :
    traces d x (maskCost d x.length) = x.length * binaryEntropy d * log 2 := by
  unfold maskCost binaryEntropy
  rw [affine_length,mul_assoc (x.length:ℝ),add_mul,nats hd,nats (sub_nonneg.mpr hu)]
  ring

theorem trace_cost (hd : 0 ≤ d) (hu : d ≤ 1) (x y : List Bool) :
    negPLogP (deletionProb d x y) * log 2 =
      deletionProb d x y * maskCost d x.length y -
        deletionProb d x y * log (subseqCount x y : ℝ) := by
  rw [kernel_raw,nats (by have : 0 ≤ 1-d := sub_nonneg.mpr hu; positivity)]
  by_cases h : (subseqCount x y : ℝ) * (1-d)^y.length * d^(x.length-y.length) = 0
  · rw [h]; ring
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hc,he⟩ := mul_ne_zero_iff.mp ha
  have hl : y.length ≤ x.length := le_of_not_gt fun hl => hc (by simp [longer_zero hl])
  rw [log_mul ha hb,log_mul hc he,log_pow,log_pow,Nat.cast_sub hl]
  unfold maskCost
  ring

theorem conditional_cost (hd : 0 ≤ d) (hu : d ≤ 1) (x : List Bool) {n : ℕ} (hx : x.length ≤ n) :
    (∑ y : Out n, negPLogP (deletionProb d x (wordOf y))) * log 2 =
      x.length * binaryEntropy d * log 2 - ambiguity d x := by
  rw [← mask_mean hd hu x,ambiguity,trace_eq_sum hd hu x hx,
    trace_eq_sum hd hu x hx,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl (fun y _ => trace_cost hd hu _ _)

open Lean in
run_cmd do
  for nm in #[``nats,``affine_length,``mask_mean,``trace_cost,``conditional_cost] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
