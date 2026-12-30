import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Giant
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Derivatives

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {d τ t : ℝ}

lemma short_chord (hq : 3 ≤ q) (hu : q ≤ 10) (ht : t ∈ Icc (0:ℝ) 1) :
    H q t ≤ (2-t)*log q := by
  refine (H_chord (by omega) ht).trans ?_
  linarith [mul_le_mul_of_nonneg_left (low_assortative hq hu).le (sub_nonneg.mpr ht.2)]

theorem giant_branch (hq : 3 ≤ q) (hu : q ≤ 10) (ht : t ∈ Ioo (0:ℝ) 1)
    (hd : 1 < d) (hd' : d ≤ (t^2)⁻¹) (hp : τ ∈ Ioo (0:ℝ) 1)
    (he : τ * exp (-τ) = d * exp (-d)) :
    d*F q t ≤ 2*log q*((1-τ)/(1-τ/d)) := by
  have hq2 : 2 ≤ q := by omega
  have hd0 : 0 < d := by linarith
  have hr := sqrt_pos.mpr hd0
  have hr1 : 1 < √d := by nlinarith [sq_sqrt hd0.le]
  have ht0 := ht.1
  have hlim : t ≤ 1/√d := by
    rw [le_div_iff₀ hr]
    rw [← one_div,le_div_iff₀ (by positivity)] at hd'
    have hs : (t*√d)^2 ≤ 1 := by
      rw [mul_pow,sq_sqrt hd0.le]
      first | exact hd' | rw [mul_comm]; exact hd'
    nlinarith
  have hh : 1/√d ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hr).mpr hr1.le⟩
  have eq : d*(1/√d)^2 = 1 := by rw [div_pow,one_pow,sq_sqrt hd0.le,mul_div_cancel₀ _ hd0.ne']
  calc
    _ ≤ d * F q (1/√d) := mul_le_mul_of_nonneg_left
      ((F_strict hq2).monotoneOn (Ioo_subset_Icc_self ht) hh hlim) hd0.le
    _ = H q (1/√d) := by rw [F_eq,mul_left_comm,eq,mul_one]
    _ ≤ _ := (short_chord hq hu hh).trans (by
      linarith [mul_le_mul_of_nonneg_right (giant_lower hd hp he) (log_pos (q_gt hq2)).le])

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
