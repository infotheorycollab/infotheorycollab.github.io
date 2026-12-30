import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ComparisonAlgebra
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.InteriorEndpoint

/-! The optimization identity for the actual scalar formulas in
the three Gaussian binning regimes. -/

open Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

private theorem costa_denominator {v k r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hvr : v = r+k^2) :
    let ℓ := k/(1+t*r)
    r+(k-ℓ)^2+t*ℓ^2*r = r*(1+t*v)/(1+t*r) := by
  intro ℓ
  have hd : 0 < 1+t*r := by positivity
  have hl : ℓ*(1+t*r) = k := div_mul_cancel₀ _ hd.ne'
  rw [hvr]
  apply (eq_div_iff hd.ne').mpr
  linear_combination (ℓ*(1+t*r)-k) * hl

/-- At Costa's parameter the auxiliary difference is the residual
Gaussian capacity. This is the scalar identity used in the genie regime. -/
theorem comparison_costa_gap {A v k : ℝ} (hA : 0 < A) (hr : 0 < v-k^2) :
    let ℓ := costaParameter A (v,k)
    comparisonReceiverInfo A v k ℓ - comparisonStateInfo v k ℓ = gaussianRate A (v-k^2) := by
  intro ℓ
  let r := v-k^2
  let u := comparisonAuxiliaryVariance v k ℓ
  let d := comparisonConditionalVariance v k ℓ
  have hv : 0 ≤ v := by nlinarith [sq_nonneg k]
  have hvr : v = r+k^2 := by dsimp [r]; ring
  have hu : 0 < u := by dsimp [u,comparisonAuxiliaryVariance]; linarith [sq_nonneg (k-ℓ)]
  have hd : 0 ≤ d := by
    dsimp [d, comparisonConditionalVariance]
    exact div_nonneg (mul_nonneg (sq_nonneg ℓ) hr.le) hu.le
  have hda : 0 < 1+d/A := by positivity
  have hra : 0 < 1+r/A := by positivity
  have hva : 0 < 1+v/A := by positivity
  have hmul : u*d = ℓ^2*r := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hu.ne'
  have he := costa_denominator (t := 1/A) hr (by positivity) hvr
  simp only [one_div, inv_mul_eq_div] at he
  change u+ℓ^2/A*r = r*(1+v/A)/(1+r/A) at he
  have hden : u*(1+d/A) = r*(1+v/A)/(1+r/A) := by
    rw [mul_add, mul_one, ← mul_div_assoc, hmul]
    convert he using 1
    ring
  have hratio : ((1+v/A)/(1+d/A))/(u/r) = 1+r/A := by
    rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div, mul_comm (1+d/A) u, hden]
    have hr' : 0 < r := hr
    field_simp [hr'.ne', hva.ne', hra.ne'] <;> ring
  change Real.log (1+v/A)/2-Real.log (1+d/A)/2-Real.log (u/r)/2 =
    Real.log (1+r/A)/2
  rw [← sub_div, ← sub_div, ← Real.log_div hva.ne' hda.ne',
    ← Real.log_div (div_pos hva hda).ne' (div_pos hu hr).ne', hratio]

/-- The three scalar binning branches give the exact optimization
objective, including the shared value at the switch. -/
theorem comparison_binning_value {P Q A B v k : ℝ} (hA : 0 < A) (hAB : A < B)
    (hfeas : (v,k) ∈ feasible P Q) (hr : 0 < v-k^2) :
    let ℓ := binningParameter A B (v,k)
    comparisonReceiverInfo A v k ℓ -
      max (comparisonStateInfo v k ℓ) (comparisonReceiverInfo B v k ℓ) = phi A B (v,k) := by
  intro ℓ
  let ℓ₀ := equalityParameter B (v,k)
  let ℓC := costaParameter A (v,k)
  let w := tradeoff B (v,k)
  have hB := hA.trans hAB
  have hk : 0 ≤ k := hfeas.2.1
  have hv : 0 ≤ v := hfeas.1
  have hD : 0 < Real.sqrt (v+B)-k :=
    sub_pos.mpr (hfeas.2.2.1.trans_lt (Real.sqrt_lt_sqrt hv (by linarith)))
  have hℓC₀ : 0 ≤ ℓC := div_nonneg hk (by change 0 ≤ 1+(v-k^2)/A; positivity)
  have hℓCk : ℓC ≤ k := by
    change k/(1+(v-k^2)/A) ≤ k
    have hd : 0 < 1+(v-k^2)/A := by positivity
    apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_nonneg hk (div_nonneg hr.le hA.le)]
  have hℓ0k : ℓ₀ ≤ k := by
    change w/(Real.sqrt (v+B)-k) ≤ k
    apply (div_le_iff₀ hD).mpr
    dsimp [w,tradeoff]
    linarith
  have hswitch := comparison_threshold hA hAB hfeas hr
  by_cases hw₀ : w ≤ 0
  · have hℓ₀ : ℓ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hw₀ hD.le
    have hℓ : ℓ = 0 := by
      change min ℓC (max ℓ₀ 0) = 0
      rw [max_eq_right hℓ₀,min_eq_right hℓC₀]
    have hth := comparison_information_threshold hB hfeas hr hk
    have hm : comparisonStateInfo v k 0 ≤ comparisonReceiverInfo B v k 0 := by
      by_contra! h
      have h' := hth.1.mp h.le
      exact (ne_of_lt h) (hth.2.mpr (le_antisymm h' hℓ₀))
    have hd : comparisonConditionalVariance v k 0 = 0 := by simp [comparisonConditionalVariance]
    have hp : penalty B (v,k) = 0 := by
      change (max w 0)^2/(B-2*w) = 0
      simp [max_eq_right hw₀]
    have hwA : tradeoff B (v,k) ≤ A := hw₀.trans hA.le
    rw [hℓ,max_eq_right hm,phi,if_pos hwA,hp]
    simp only [comparisonReceiverInfo,hd,wiretapRate,gaussianRate,zero_div,add_zero,Real.log_one,sub_zero]
  · have hw : 0 < w := lt_of_not_ge hw₀
    obtain ⟨hℓ₀,hm,hd⟩ := interior_matching hB hfeas hr hw
    by_cases hwA : w ≤ A
    · have hℓ₀C : ℓ₀ ≤ ℓC := by
        rcases hwA.lt_or_eq with h | h
        · exact le_of_not_gt (fun hh => h.not_ge (hswitch.1.mp hh.le))
        · exact (hswitch.2.mpr h).le
      have hℓ : ℓ = ℓ₀ := by
        change min ℓC (max ℓ₀ 0) = ℓ₀
        rw [max_eq_left hℓ₀.le,min_eq_right hℓ₀C]
      have hth := comparison_information_threshold hB hfeas hr hℓ0k
      have he := hth.2.mpr rfl
      have hu : 0 < comparisonAuxiliaryVariance v k ℓ₀ := by
        unfold comparisonAuxiliaryVariance
        linarith [sq_nonneg (k-ℓ₀)]
      have hpen : comparisonConditionalVariance v k ℓ₀ = penalty B (v,k) := by
        apply (div_eq_iff hu.ne').mpr
        exact hm.symm
      rw [hℓ, ← he, max_self, phi, if_pos hwA]
      simp only [comparisonReceiverInfo,hpen,wiretapRate]
      ring
    · have hℓC₀' : ℓC ≤ ℓ₀ := hswitch.1.mpr (le_of_not_ge hwA)
      have hℓ : ℓ = ℓC := by
        change min ℓC (max ℓ₀ 0) = ℓC
        rw [max_eq_left hℓ₀.le,min_eq_left hℓC₀']
      have hm' := (comparison_information_threshold hB hfeas hr hℓCk).1.mpr hℓC₀'
      rw [hℓ,max_eq_left hm',phi,if_neg hwA]
      exact comparison_costa_gap hA hr

open Lean in
run_cmd do
  for result in #[``comparison_costa_gap, ``comparison_binning_value] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
