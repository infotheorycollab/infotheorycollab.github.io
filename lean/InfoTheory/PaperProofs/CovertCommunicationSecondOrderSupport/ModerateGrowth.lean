import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateKLBudget

/-! A strict exponent gap absorbs both optimization remainders, also at the endpoint. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_growth {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) (C H : ℝ) :
    ∀ᶠ n : ℕ in atTop, C + H*moderateGap a n < (n:ℝ)^b := by
  have hp := ha.trans_lt hb
  have h1 : Tendsto (fun n : ℕ => C/(n:ℝ)^b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)^a/(n:ℝ)^b) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (n:ℝ)^(-(b-a)) = _
    rw [neg_sub,Real.rpow_sub (by positivity)]
  have h3 : Tendsto (fun n : ℕ => log n/(n:ℝ)^b) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := h1.add ((h2.add h3).const_mul H)
  rw [zero_add,zero_add,mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hp'
  rw [← add_div,← mul_div_assoc,← add_div,div_lt_one (by positivity)] at hn
  exact hn

theorem moderate_kl_growth {a r : ℝ} (ha : 0 ≤ a) (hr : r < 3/4-a) (C H : ℝ) :
    ∀ᶠ n : ℕ in atTop, C + H*moderateGap a n <
      (n:ℝ)^(1/4:ℝ)/4 * (1/(n:ℝ)^r/2) * √n := by
  filter_upwards [moderate_growth ha (show a < 3/4-r by linarith) (8*C) (8*H),
    eventually_gt_atTop 0] with n hn hp
  have he : (n:ℝ)^(3/4-r) = (n:ℝ)^(1/4:ℝ)/4 * (1/(n:ℝ)^r/2) * √n * 8 := by
    rw [sqrt_eq_rpow,Real.rpow_sub (by positivity),show (3:ℝ)/4 = 1/4+1/2 by norm_num,
      Real.rpow_add (by positivity)]
    ring
  linarith only [hn,he]

end
open Lean in
run_cmd do
  for decl in [``moderate_growth,
      ``moderate_kl_growth] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
