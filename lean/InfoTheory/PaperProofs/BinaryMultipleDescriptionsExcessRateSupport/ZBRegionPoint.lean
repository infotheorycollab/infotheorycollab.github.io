import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Regions
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Prop1

/-!
# Proposition 1(b),(c) in the closed ZB region

`zb_point_RZB`: for `d ∈ [0,1/2)` and `u ∈ [0,1/16]` the lifted ZB code of Proposition 1 gives a
point of the closed ZB region `RZB` itself (no cited input): the law `pLaw u d` meets the
single-letter ZB constraints with auxiliary `W`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- **Proposition 1(b),(c) in `R_ZB`.** For `d ∈ [0,1/2)` and `u ∈ [0,1/16]`, the closed ZB region
contains `((1 - h(d) + σ_ZB(u))/2, (1 - h(d) + σ_ZB(u))/2, d, D_*(d) - A_d 2qu, D_*(d) - A_d 2qu)`. -/
theorem zb_point_RZB (d u : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) :
    ((1 - InfoTheory.binaryEntropy d + sigmaZB u) / 2, (1 - InfoTheory.binaryEntropy d + sigmaZB u) / 2,
      d, DZB d u, DZB d u) ∈ RZB := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := pLaw_isLaw u d hu0 hu1 hd0 (by linarith)
  set S := 1 - InfoTheory.binaryEntropy d + sigmaZB u with hS
  have hA0 : 0 ≤ Ad d := by unfold Ad; linarith
  have hA1 : Ad d ≤ 1 := by unfold Ad; linarith
  have hmono : InfoTheory.binaryEntropy (1 / 2 - u) ≤ InfoTheory.binaryEntropy (1 / 2 - u * Ad d) := by
    rw [InfoTheory.Known.binaryEntropy_eq_binEntropy (by linarith) (by linarith),
      InfoTheory.Known.binaryEntropy_eq_binEntropy (by nlinarith) (by nlinarith)]
    apply div_le_div_of_nonneg_right _ hl.le
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨by linarith, by norm_num; linarith⟩
      ⟨by nlinarith, by norm_num; nlinarith⟩ (by nlinarith)
  have hXW := MIf_XW u d hu0 hu1 hd0 hd1
  have hcmi := CMIf_Y12 u d hu0 hu1 hd0 hd1
  have hsum := sum_ZB u d hu0 hu1 hd0 hd1
  set Z := 2 * MIf (pLaw u d) Xv Wv + CMIf (pLaw u d) Xv (fun ω => (Y0v ω, Y1v ω, Y2v ω)) Wv
      + CMIf (pLaw u d) Y1v Y2v Wv with hZ
  have hZS : Z / Real.log 2 ≤ S := by
    rw [hsum, hXW, hcmi, div_le_iff₀ hl, hS]
    unfold sigmaZB
    have : MI (slice u) / Real.log 2 * Real.log 2 = MI (slice u) := by field_simp
    nlinarith
  have hsh := shannon_equal_rates (pLaw u d) hp Xv Y0v Y1v Y2v Wv
  rw [symm_rates u d hu0 hu1 hd0 hd1] at hsh
  have hR : MIf (pLaw u d) Xv (fun ω => (Wv ω, Y1v ω)) / Real.log 2 ≤ S / 2 := by
    rw [div_le_iff₀ hl]
    have : Z ≤ S * Real.log 2 := (div_le_iff₀ hl).mp hZS
    linarith
  refine subset_closure ⟨_, inferInstance, Bool, inferInstance, inferInstance, pLaw u d, Xv, Y0v,
    Y1v, Y2v, Wv, hp, push_X u d, hR, ?_, ?_, ?_, ?_, ?_⟩
  · rw [symm_rates u d hu0 hu1 hd0 hd1]; exact hR
  · simp only; linarith
  · exact le_of_eq (dist0_ZB u d)
  · exact le_of_eq (dist1_ZB u d)
  · exact le_of_eq (dist2_ZB u d)

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
