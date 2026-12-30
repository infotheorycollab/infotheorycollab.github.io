import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Maximum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology
variable {R L q s t : ℝ} {b k n B : ℕ}

/-- The small penalty and padding consume O(1/k) of the rate. -/
theorem margin (hr : 0 ≤ R)
    (hm : (b:ℝ)*R*log 2 < -log L) :
    ∀ᶠ k : ℕ in atTop, ((k:ℝ)+4)*R*log 2 + log 9 + log 3 <
      (k:ℝ)^2*(-log L - b*R*log 2) := by
  let D := -log L - b*R*log 2
  let C := 5*R*log 2 + log 9 + log 3
  have hD : 0 < D := sub_pos.mpr hm
  have he : ∀ᶠ k : ℕ in atTop, C/D < k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [he,eventually_ge_atTop 1] with k hk hk'
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
  have hc := mul_lt_mul_of_pos_left ((div_lt_iff₀ hD).mp hk) (show (0:ℝ) < k by positivity)
  have hi : 0 ≤ 4*R*log 2 + log 9 + log 3 := by positivity
  unfold C D at hc
  linarith only [hc,mul_nonneg (sub_nonneg.mpr hk1) hi]

theorem block_rate (hL : 0 < L) (hr : 0 ≤ R) (hn : 0 < n) (hb : B ≤ n)
    (hk : ((k:ℝ)+4)*R*log 2 + log 9 + log 3 < (k:ℝ)^2*(-log L - b*R*log 2)) :
    ((↑(k*n^2+((k*n)^2*b+n^2*2+B*n) : ℕ) : ℝ)+1)*R*log 2 <
      -log (L^((k*n)^2)*9^(n^2)*3^(B*n)) := by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  have hbn : (B:ℝ)*n ≤ (n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _)
  have hn' : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  have h := mul_lt_mul_of_pos_left hk (show (0:ℝ) < (n:ℝ)^2 by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right hbn (show 0 ≤ log 3 by positivity),
    mul_le_mul_of_nonneg_right (add_le_add hbn hn') (show 0 ≤ R*log 2 by positivity)]

theorem curvature_budget (hq : 0 < q) (hu : q < 1) (ht : |t| ≤ 1)
    (he : (B:ℝ)^2*t^2/2 = (k:ℝ)^2*s) (hn : 0 < n) (hb : B ≤ n) :
    -(q*(1-q)) * (-(↑((k*n)^2)*s+↑(n^2)) + ↑(B*n)*(↑(B*n)-1)*t^2/2) < 2*↑(n^2) := by
  push_cast
  have hbn : (B:ℝ)*n ≤ (n:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _)
  have hm : (B:ℝ)*n*t^2 ≤ (n:ℝ)^2 :=
    (mul_le_of_le_one_right (by positivity)
      (by nlinarith [(abs_le.mp ht).1,(abs_le.mp ht).2] : t^2 ≤ 1)).trans hbn
  have hq' : q*(1-q) ≤ 1 := by nlinarith
  have hs := mul_le_of_le_one_left
    (show 0 ≤ (n:ℝ)^2+(B:ℝ)*n*t^2/2 by positivity) hq'
  linarith only [hs,hm,show (0:ℝ) < (n:ℝ)^2 by positivity,
    congrArg (fun y : ℝ => q*(1-q)*(n:ℝ)^2*y) he]

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.margin, ``PPT.block_rate, ``PPT.curvature_budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
