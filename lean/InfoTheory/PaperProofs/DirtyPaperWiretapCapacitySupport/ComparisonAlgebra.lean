import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Binning

/-! The sign and equality thresholds of the Gaussian comparison
information formulas in Lemma 3. -/

open Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- The variance of the scalar auxiliary (U=T-lambda G). -/
noncomputable def comparisonAuxiliaryVariance (v k ℓ : ℝ) : ℝ :=
  v-k^2+(k-ℓ)^2

/-- The scalar conditional signal variance furnished by Gaussian
regression on the auxiliary. -/
noncomputable def comparisonConditionalVariance (v k ℓ : ℝ) : ℝ :=
  ℓ^2*(v-k^2)/comparisonAuxiliaryVariance v k ℓ

/-- The Gaussian covariance formula for auxiliary/state information. -/
noncomputable def comparisonStateInfo (v k ℓ : ℝ) : ℝ :=
  Real.log (comparisonAuxiliaryVariance v k ℓ/(v-k^2))/2

/-- The Gaussian covariance formula for auxiliary/receiver information. -/
noncomputable def comparisonReceiverInfo (A v k ℓ : ℝ) : ℝ :=
  gaussianRate A v-gaussianRate A (comparisonConditionalVariance v k ℓ)

/-- The closed-form receiver and state information expressions are
ordered exactly at the manuscript's threshold, including equality. -/
theorem comparison_information_threshold {P Q B v k ℓ : ℝ}
    (hB : 0 < B) (hfeas : (v,k) ∈ feasible P Q) (hr : 0 < v-k^2)
    (hl : ℓ ≤ k) :
    (comparisonReceiverInfo B v k ℓ ≤ comparisonStateInfo v k ℓ ↔
      ℓ ≤ equalityParameter B (v,k)) ∧
    (comparisonReceiverInfo B v k ℓ = comparisonStateInfo v k ℓ ↔
      ℓ = equalityParameter B (v,k)) := by
  let r := v-k^2
  let s := Real.sqrt (v+B)
  let u := comparisonAuxiliaryVariance v k ℓ
  let d := comparisonConditionalVariance v k ℓ
  let G := (1+v/B)/(1+d/B)
  let H := u/r-G
  let l := equalityParameter B (v,k)
  have hv : 0 ≤ v := hfeas.1
  have hs : s^2 = v+B := Real.sq_sqrt (by linarith)
  have hds : 0 < s-k := sub_pos.mpr (hfeas.2.2.1.trans_lt (Real.sqrt_lt_sqrt hv (by linarith)))
  have hu : 0 < u := by dsimp [u,comparisonAuxiliaryVariance]; linarith [sq_nonneg (k-ℓ)]
  have hdu : d*u = ℓ^2*r := div_mul_cancel₀ _ hu.ne'
  have hd : 0 ≤ d := by
    dsimp [d,comparisonConditionalVariance]
    exact div_nonneg (mul_nonneg (sq_nonneg ℓ) hr.le) hu.le
  have hvb : 0 < 1+v/B := by positivity
  have hdb : 0 < 1+d/B := by positivity
  have hG : 0 < G := div_pos hvb hdb
  have hinfo : comparisonReceiverInfo B v k ℓ = Real.log G/2 := by
    unfold comparisonReceiverInfo gaussianRate
    rw [← sub_div, Real.log_div hvb.ne' hdb.ne']
  have hpoly : B*(u-r)+u*d-v*r =
      ((k-ℓ)*s-(v-ℓ*k))*((k-ℓ)*s+(v-ℓ*k)) := by
    rw [mul_comm u d,hdu]
    dsimp [u,comparisonAuxiliaryVariance,r]
    linear_combination -(k-ℓ)^2*hs
  have hlin : (k-ℓ)*s-(v-ℓ*k) = (s-k)*(l-ℓ) := by
    have he : l*(s-k) = k*s-v := by
      change ((k*s-v)/(s-k))*(s-k) = _
      exact div_mul_cancel₀ _ hds.ne'
    linear_combination -he
  have hpos : 0 < (k-ℓ)*s+(v-ℓ*k) := by
    have hk : 0 ≤ k := hfeas.2.1
    have hks : 0 ≤ k-ℓ := sub_nonneg.mpr hl
    have hss : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith only [hr,mul_nonneg hk hks,mul_nonneg hss hks]
  have hf : (B*r*(1+d/B))*H = ((s-k)*((k-ℓ)*s+(v-ℓ*k)))*(l-ℓ) := calc
    _ = B*(u-r)+u*d-v*r := by
      dsimp [H,G]
      rw [mul_sub, mul_assoc (B*r) (1+d/B) ((1+v/B)/(1+d/B)),
        mul_div_cancel₀ _ hdb.ne']
      have hr' : 0 < r := hr
      field_simp [hB.ne', hr'.ne'] <;> ring
    _ = _ := by rw [hpoly,hlin]; ring
  have hscale : 0 < B*r*(1+d/B) := mul_pos (mul_pos hB hr) hdb
  have hcoeff : 0 < (s-k)*((k-ℓ)*s+(v-ℓ*k)) := mul_pos hds hpos
  have hH₁ : 0 ≤ H ↔ ℓ ≤ l := by
    rw [← mul_nonneg_iff_of_pos_left hscale, hf, mul_nonneg_iff_of_pos_left hcoeff, sub_nonneg]
  have hH₂ : H = 0 ↔ ℓ = l := by
    rw [← mul_eq_zero_iff_left hscale.ne', hf, mul_eq_zero_iff_left hcoeff.ne', sub_eq_zero]
    exact eq_comm
  have hstate : comparisonStateInfo v k ℓ = Real.log (u/r)/2 := rfl
  rw [hinfo,hstate]
  constructor
  · rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2),
      Real.log_le_log_iff hG (div_pos hu hr), ← sub_nonneg]
    exact hH₁
  · rw [div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0),
      Real.log_injOn_pos.eq_iff (show G ∈ Ioi 0 from hG)
        (show u/r ∈ Ioi 0 from div_pos hu hr)]
    exact (eq_comm.trans sub_eq_zero.symm).trans hH₂

open Lean in
run_cmd do
  let result := ``comparison_information_threshold
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
