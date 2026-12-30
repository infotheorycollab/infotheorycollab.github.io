import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceLower
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Reference

/-! Atomwise Gibbs inequality for the trace reference code. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

variable (X : StationaryLaw) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)
include hd hu

theorem code_atom (n m : ℕ) (y : Out n) :
    let p := X.traceLaw d n y
    let v := wordOf y
    let Y := X.thinned hd hu
    negPLogP p * log 2 ≤
      p * (if m ≤ v.length then -log (Y.prob (v.take m)) else 0) +
      p * log (n+1:ℝ) + p * (v.length:ℝ) * log 2 -
      p * (m * log 2) + (if m ≤ v.length then 0 else p) * (m * log 2) +
      Y.refOut m n y - p := by
  let Y := X.thinned hd hu
  let v := wordOf y
  let p := X.traceLaw d n y
  have hp : 0 ≤ p := X.trace_nonneg hd hu n y
  have hq : p ≤ Y.prob (v.take m) := X.trace_le_prefix hd hu n m y
  have hr : 0 ≤ Y.refOut m n y := by
    unfold refOut refWord
    have := Y.nonneg ((wordOf y).take m)
    split <;> positivity
  change negPLogP p * log 2 ≤ p * (if m ≤ v.length then -log (Y.prob (v.take m)) else 0) +
    p * log (n+1:ℝ) + p * (v.length:ℝ) * log 2 - p * (m * log 2) +
    (if m ≤ v.length then 0 else p) * (m * log 2) + Y.refOut m n y - p
  rw [nats hp,neg_mul]
  have hh := atom_bound hp hr (by norm_num : (0:ℝ) ≤ 1) (fun h =>
    ⟨by
      have := h.trans_le hq
      unfold refOut refWord
      change 0 < (if m ≤ v.length then Y.prob (v.take m) / 2^(v.length-m)
        else 1/2^v.length) / (n+1:ℝ)
      split <;> positivity,one_pos⟩) 0
  simp only [log_one,exp_zero,mul_zero,zero_mul,sub_zero,one_mul,mul_one] at hh
  refine hh.trans ?_
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  have hx := h.trans_le hq
  have he : Y.refOut m n y =
      (if m ≤ v.length then Y.prob (v.take m) / 2^(v.length-m)
        else 1/2^v.length) / (n+1:ℝ) := rfl
  rw [he]
  split
  · rename_i hle
    rw [log_div (by positivity) (by positivity),log_div hx.ne' (by positivity),
      log_pow,Nat.cast_sub hle]
    exact le_of_eq (by ring)
  · rw [log_div (by positivity) (by positivity),log_div one_ne_zero (by positivity),
      log_pow,log_one]
    exact le_of_eq (by ring)

open Lean in
run_cmd do
  for ax in ← collectAxioms ``code_atom do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
