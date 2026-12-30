import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Strong
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT

/-- A supplementary bound from one-sided localization before relaxing to
the symmetric square-root expression in the manuscript. -/
theorem quadratic_exponent {p Δ K f : ℝ} {n : ℕ}
    (hp : 0 < p) (hu : p < 1/2) (hf : 0 < f) (hK : 0 < K)
    (hn : 0 < n) (hs : OneShot n p f (1/K))
    (hd : 0 < Δ) (hr : D p + Δ ≤ rate n K) :
    f ≤ (2:ℝ)^(-(n:ℝ)*(Δ^2/(2*Δ+8*(3/2-p)*log 2/p))) := by
  have h := rate_bound hp hu (show 0 < Δ/4 by positivity) hf hK hn hs
  rw [← regularized hp (by linarith)] at h
  let a := decayRate n f
  have hw : Δ ≤ a+2*(Δ/4)+(3/2-p)/p*(a*log 2/(Δ/4)) := by
    unfold deviation at h
    have h' := min_le_right (1:ℝ) ((3/2-p)/p*(a*log 2/(Δ/4)))
    change rate n K ≤ D p + a + 2*(Δ/4) + min 1 ((3/2-p)/p*(a*log 2/(Δ/4))) at h
    linarith only [hr,h,h']
  have ha : 0 < 3/2-p := by linarith
  have he : Δ^2/(2*Δ+8*(3/2-p)*log 2/p) ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    field_simp at hw ⊢
    linarith only [hw]
  rw [fidelity_decayRate hf hn]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr (Nat.cast_nonneg _)))

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.quadratic_exponent] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
