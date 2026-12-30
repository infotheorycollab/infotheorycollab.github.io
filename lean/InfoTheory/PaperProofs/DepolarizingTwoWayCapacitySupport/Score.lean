import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Variational
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Tilt
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT

theorem score_sum {x y h : ℝ} {k m : ℕ} (hk : 0 < k)
    (hx : x ≤ ((k:ℝ)+m+2)*log 2) (hy : x ≤ ((k:ℝ)+m+2)*log 2*(y+h)) :
    x ≤ k*log 2*(y+h) + ((m:ℝ)+2)*log 2 := by
  rcases le_total 1 (y+h) with ht|ht
  · linarith only [hx,mul_le_mul_of_nonneg_left ht (show 0 ≤ (k:ℝ)*log 2 by positivity)]
  linarith only [hy,mul_le_mul_of_nonneg_left ht (show 0 ≤ ((m:ℝ)+2)*log 2 by positivity)]

theorem localized_score {F : ℝ → ℝ} {p q K f : ℝ} {k m n : ℕ}
    (hp : 0 < p) (hu : p < 1) (hq : 0 < q) (hv : q < 1)
    (hf : 0 < f) (hK : 0 < K) (hk : 0 < k) (hn : 0 < n)
    (he : 0 < F q) (hw : Block (k*n+m+2) ((1/K)^k*2^m*9) F)
    (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, F x ≤ F q)
    (hb : f^k * (p*(1-p)) ≤ F q) :
    k*(log f + log K) + log (p*(1-p)) ≤
      k*n*log 2*(V p+max (p-q) 0/p) + (2*m+2)*log 2 + log 9 := by
  have h : 0 < (↑(k*n+m+2 : ℕ) : ℝ) := by positivity
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  obtain ⟨h₁,h₃⟩ := peak_scores hp hu (by positivity) hq hv (by positivity) hw he hm
  rw [div_le_iff₀ h₂,div_le_iff₀ h] at h₁ h₃
  push_cast at h₁ h₃
  have hs := score_sum (k := k*n) (m := m) (y := V p) (h := max (p-q) 0/p)
    (x := log (F q)-log ((1/K)^k*2^m*9)) (by positivity)
    (by push_cast;linarith only [h₁]) (by push_cast;linarith only [h₃])
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,one_div,Real.log_inv] at hs
  push_cast at hs
  have hg : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hu)
  have hl := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) hg.ne',Real.log_pow] at hl
  linarith only [hs,hl]

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.score_sum, ``PPT.localized_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
