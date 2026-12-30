import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorCover

/-! For a bounded shortfall in weight, the true codeword threshold approaches the receiver dispersion quantile. The sign of that quantile is unrestricted. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_cutoff {D W : ℝ} (hD : 0 < D) (hw : 0 < W) (V ε : ℝ)
    {t C : ℝ} (ht : √V*gaussQinv (1-ε)/√W < t) (hc : 0 < C) (d : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ w : ℝ, x-w ≤ C →
      √x/2 ≤ √w ∧ binaryRate D V ε x+d ≤ D*w+√(w*W)*t := by
  let b := √V*gaussQinv (1-ε)
  let L := t*√W-b
  have hl : 0 < L := sub_pos.mpr ((div_lt_iff₀ (sqrt_pos.mpr hw)).mp ht)
  let R := 2*D*C+b^2/(2*D)+d
  have ht' : Tendsto (fun x : ℝ => log x/√x) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow] using (isLittleO_log_rpow_atTop
      (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hr : Tendsto (fun x : ℝ => R/√x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hh := hr.add ht'
  rw [zero_add] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (half_pos hl)),eventually_ge_atTop (2*C),
    eventually_ge_atTop 1] with x hn hx hx1 w hw'
  have hx0 := zero_lt_one.trans_le hx1
  have hw0 : 0 < w := by linarith
  have hroot : √x/2 ≤ √w := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,sq_sqrt hx0.le]
    linarith
  refine ⟨hroot,?_⟩
  rw [← add_div,div_lt_iff₀ (by positivity)] at hn
  have hs : (√x-√w)^2 ≤ w-x+2*C := by
    rcases le_total x w with h|h
    · nlinarith only [sq_sqrt hx0.le,sq_sqrt hw0.le,hc,
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg x)]
    nlinarith only [sq_sqrt hx0.le,sq_sqrt hw0.le,hw',
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg w)]
  have hb : b*(√x-√w) ≤ D/2*(w-x+2*C)+b^2/(2*D) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (D*(√x-√w)-b),
      mul_le_mul_of_nonneg_left hs (sq_nonneg D)]
  have hL := mul_le_mul_of_nonneg_left hroot hl.le
  unfold R at hn
  unfold L at hn hL
  rw [sqrt_mul hw0.le]
  change D*x + b*√x + (if 0 < V then (1:ℝ)/2 else 0)*log x +d ≤ _
  split <;> linarith only [hb,hL,hn,log_nonneg hx1,mul_le_mul_of_nonneg_left hw' hD.le,mul_pos hD hc]

end
open Lean in
run_cmd do
  for decl in [``floor_cutoff] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
