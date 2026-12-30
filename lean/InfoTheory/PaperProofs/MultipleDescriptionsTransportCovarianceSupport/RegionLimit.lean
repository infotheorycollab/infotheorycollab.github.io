import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveBase

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Set Structure Global

theorem avg_sqrt {n : ℕ} (w z : Fin n → ℝ) (hw : w ∈ stdSimplex ℝ (Fin n))
    (hz : ∀ i, 0 ≤ z i) :
    ∑ i, w i * Real.sqrt (z i) ≤ Real.sqrt (∑ i, w i * z i) := by
  let a := ∑ i, w i * Real.sqrt (z i)
  have hv : 0 ≤ ∑ i, w i * (z i - 2 * a * Real.sqrt (z i) + a^2) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) ?_
    nlinarith [sq_nonneg (Real.sqrt (z i) - a), Real.sq_sqrt (hz i)]
  have he (i : Fin n) : w i * (z i - 2 * a * Real.sqrt (z i) + a^2) =
      w i * z i - 2*a*(w i * Real.sqrt (z i)) + w i * a^2 := by ring
  simp_rw [he] at hv
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hw.2] at hv
  change 0 ≤ (∑ i, w i * z i) - 2*a*a + 1*a^2 at hv
  apply Real.le_sqrt_of_sq_le
  change a^2 ≤ _
  nlinarith

/-- A uniform local estimate survives the averaging over all common-layer slices. -/
theorem region_bound {eg : Bool} {d : ℝ} (hd : 0 < d) (hd' : d < 1/2)
    (hu : Uniform eg d) {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ Δ : ℝ, ∀ r ∈ rates eg d Δ,
      0 ≤ r ∧ Δ ≤ (1+η)*Real.sqrt (r/(gamma eg*K)) + C*r := by
  obtain ⟨C,hC,hb⟩ := hu η hη
  have hLam := slope_pos hd hd'
  refine ⟨C + 1/slope d, by positivity, ?_⟩
  rintro Δ r ⟨u,v,a,b,⟨n,w,z,⟨hw,_,hc⟩,he⟩,hΔ,rfl⟩
  have hl (i : Fin n) := hb (z i) (fun h => he h i)
  have h₂ := hc 2
  have h₃ := hc 3
  have h₄ := hc 4
  have h₅ := hc 5
  simp [cap,caps] at h₂ h₃ h₄ h₅
  let e := d - ∑ i, w i * costs dHam Global.fair (z i) 2
  have he0 : 0 ≤ e := sub_nonneg.mpr h₂
  have hr : 0 ≤ ∑ i, w i * slack d (z i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) (hl i).1
  have hfull : (∑ i, w i * slack d (z i)) + slope d * e ≤ u+v-1+binaryEntropy d := by
    unfold e
    have h₀ := mul_le_mul_of_nonneg_left h₂ (slope_pos hd hd').le
    have hf (i : Fin n) : w i * slack d (z i) =
        w i * costs dHam Global.fair (z i) 5 - w i * (1 - binaryEntropy d) +
        slope d * (w i * costs dHam Global.fair (z i) 2 - w i * d) := by
      unfold slack
      ring
    simp_rw [hf]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw.2]
    linarith
  have hm := (le_add_of_nonneg_right (mul_nonneg hLam.le he0)).trans hfull
  have hoff : e ≤ 1/slope d * (u+v-1+binaryEntropy d) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hLam]
    linarith
  have hgain : Δ - 1/slope d * (u+v-1+binaryEntropy d) ≤ ∑ i, w i * improvement d (z i) := by
    have hf (i : Fin n) : w i * improvement d (z i) =
        w i * star d - (w i * costs dHam Global.fair (z i) 3 +
          w i * costs dHam Global.fair (z i) 4)/2 +
        (1-s)*(w i * costs dHam Global.fair (z i) 2 - w i*d) := by
      unfold improvement
      ring
    simp_rw [hf]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hw.2]
    have hse := mul_nonneg s_pos.le he0
    unfold e at hse hoff
    linarith
  have hg : 0 < gamma eg*K := mul_pos (gamma_pos _) K_pos
  have ht := avg_sqrt w (fun i => slack d (z i)/(gamma eg*K)) hw
    (fun i => div_nonneg (hl i).1 hg.le)
  simp only [← mul_div_assoc, ← Finset.sum_div] at ht
  have ht' := ht.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hm hg.le))
  refine ⟨le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) (hl i).1) hm, ?_⟩
  have heach (i : Fin n) : w i * improvement d (z i) ≤
      (1+η)*(w i*Real.sqrt (slack d (z i)/(gamma eg*K))) + C*(w i * slack d (z i)) := by
    exact (mul_le_mul_of_nonneg_left (hl i).2 (hw.1 i)).trans_eq (by ring)
  have hh := hgain.trans (Finset.sum_le_sum fun i _ => heach i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  have hfinal := hh.trans (add_le_add (mul_le_mul_of_nonneg_left ht' (by linarith))
    (mul_le_mul_of_nonneg_left hm hC.le))
  linarith

run_cmd do
  for result in [``avg_sqrt, ``region_bound] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
