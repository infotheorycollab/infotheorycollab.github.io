import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Exponent
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Regularized
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
variable {p t f K a Δ : ℝ} {n : ℕ}

theorem deviation_le (hp : 0 < p) (hu : p < 1/2) (ht : 0 < t) (ha : 0 ≤ a) :
    deviation p t a ≤ √(a*log 2/(2*t))/p := by
  let y := deviation p t a
  have h₁ : y ≤ 1 := min_le_left _ _
  have h₂ : y ≤ (3/2-p)/p*(a*log 2/t) := min_le_right _ _
  have h₃ : 0 ≤ y := by
    have : 0 ≤ 3/2-p := by linarith
    unfold y deviation
    positivity
  have h₄ : p*(3/2-p) ≤ 1/2 := by nlinarith
  rw [le_div_iff₀ hp]
  apply Real.le_sqrt_of_sq_le
  calc
    (y*p)^2 ≤ y*p^2 := by nlinarith [mul_le_of_le_one_right (show 0 ≤ y*p^2 by positivity) h₁]
    _ ≤ (3/2-p)/p*(a*log 2/t)*p^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = p*(3/2-p)*(a*log 2/t) := by field_simp
    _ ≤ (1/2)*(a*log 2/t) := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = a*log 2/(2*t) := by ring

theorem rate_overlap (hp : 0 < p) (hu : p < 1/2)
    (hf : 0 < f) (hK : 0 < K) (hn : 0 < n) (hs : OneShot n p f (1/K)) :
    rate n K ≤ D p + decayRate n f + sInf (overlapCosts p (decayRate n f)) ∧
      sInf (overlapCosts p (decayRate n f)) = optimum p (decayRate n f) := by
  have ha := decayRate_nonneg hp (by linarith) hf hs
  refine ⟨?_,overlapCost_inf hp ha⟩
  rw [overlapCost_inf hp ha,← sub_le_iff_le_add']
  apply (overlapCost_glb hp ha).2
  rintro _ ⟨t,ht,rfl⟩
  have h := rate_bound hp hu ht hf hK hn hs
  rw [← regularized hp (by linarith)] at h
  unfold overlapCost
  linarith only [h,deviation_le hp hu ht ha]

theorem fidelity_decayRate (hf : 0 < f) (hn : 0 < n) :
    f = (2:ℝ)^(-(n:ℝ)*decayRate n f) := by
  rw [Real.rpow_def_of_pos (by norm_num),decayRate,rate]
  conv_lhs => rw [← Real.exp_log hf]
  congr 1
  field_simp [Real.log_pos (by norm_num : (1:ℝ)<2)]

/-- Both finite-rank exponential bounds of Theorem 2. -/
theorem strong_converse (hp : 0 < p) (hu : p < 1/2)
    (hf : 0 < f) (hK : 0 < K) (hn : 0 < n) (hs : OneShot n p f (1/K))
    (hd : 0 < Δ) (hr : D p + Δ ≤ rate n K) :
    f ≤ (2:ℝ)^(-(n:ℝ)*exponent Δ (1+3*constant p)) ∧
      (2:ℝ)^(-(n:ℝ)*exponent Δ (1+3*constant p)) ≤ (2:ℝ)^(-(n:ℝ)*exponent Δ (3+1/p)) := by
  obtain ⟨h,h'⟩ := rate_overlap hp hu hf hK hn hs
  rw [h'] at h
  have he := exponent_bound (p := p) (decayRate_nonneg hp (by linarith) hf hs) hd
    (by linarith only [hr,h])
  constructor
  · rw [fidelity_decayRate hf hn]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr (Nat.cast_nonneg _)))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonpos_left (exponent_comparison hp hd) (neg_nonpos.mpr (Nat.cast_nonneg _)))

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.deviation_le, ``PPT.rate_overlap, ``PPT.fidelity_decayRate, ``PPT.strong_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
