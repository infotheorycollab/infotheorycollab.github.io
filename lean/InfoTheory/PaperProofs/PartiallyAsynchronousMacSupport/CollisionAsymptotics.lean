import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollisionMac
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The right-hand quadratic error bound for the small-delay collision-MAC expansion. -/

open MeasureTheory Filter Topology Asymptotics

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private theorem E_alpha_estimates {α : ℝ} (hα : 0 < α) :
    1 ≤ E_alpha α ∧ E_alpha α ≤ 1 / (8 * α) + 1 := by
  let f := fun x : ℝ => max (1 : ℝ) (Nat.ceil (x / (2 * α)) : ℝ)
  have hf : Monotone f := fun x y hxy =>
    max_le_max_left 1 (Nat.cast_le.mpr (Nat.ceil_mono (div_le_div_of_nonneg_right hxy (by positivity))))
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hfi : IntervalIntegrable f volume 0 (1 / 2) := hf.intervalIntegrable
  have hlow := intervalIntegral.integral_mono_on hhalf intervalIntegrable_const hfi
    (fun x _ => show (1 : ℝ) ≤ f x from le_max_left _ _)
  have hlinear : IntervalIntegrable (fun x : ℝ => x / (2 * α)) volume 0 (1 / 2) :=
    (continuous_id.div_const _).intervalIntegrable _ _
  have hhigh := intervalIntegral.integral_mono_on hhalf hfi (hlinear.add intervalIntegrable_const)
    (fun x hx => show f x ≤ x / (2 * α) + 1 from
      have hxdiv : 0 ≤ x / (2 * α) := div_nonneg hx.1 (by positivity)
      max_le (by linarith) (Nat.ceil_lt_add_one hxdiv).le)
  rw [intervalIntegral.integral_const] at hlow
  rw [intervalIntegral.integral_add hlinear intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id] at hhigh
  constructor
  · unfold E_alpha
    change 1 ≤ 2 * ∫ x in (0 : ℝ)..(1 / 2), f x
    norm_num at hlow
    linarith
  · unfold E_alpha
    change 2 * (∫ x in (0 : ℝ)..(1 / 2), f x) ≤ _
    have heq : (2 : ℝ) * ((1 / 2 ^ 2 / 2) / (2 * α) + 1 / 2) = 1 / (8 * α) + 1 := by
      field_simp [hα.ne']
      ring
    norm_num at hhigh
    rw [← heq]
    norm_num
    linarith

/-- The correction to the two-slot TDMA value is between zero and (10α²). -/
theorem cStar_tdma_quadratic_error {α : ℝ} (hα : 0 < α) (hhalf : α < 1 / 2) :
    0 ≤ cStar α - (1 / 2 - α) ∧ cStar α - (1 / 2 - α) ≤ 10 * α ^ 2 := by
  have hlo := cStar_ge_tdma hα hhalf
  have hhi := cStar_le_mStar_E_alpha hα hhalf
  obtain ⟨hE1, hEhi⟩ := E_alpha_estimates hα
  let E := E_alpha α
  let s := Real.sqrt (4 * E ^ 2 + 1)
  let d := (1 / 2 : ℝ) - mStar E
  have hE : 0 ≤ E := le_trans (by norm_num : (0 : ℝ) ≤ 1) hE1
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 4 * E ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hslo : 2 * E ≤ s := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hshi : s ≤ 2 * E + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hd : d = (s - 2 * E) / 2 := by unfold d mStar s; ring
  have hd0 : 0 ≤ d := by linarith
  have hidentity : d * (2 * (s + 2 * E)) = 1 := by rw [hd]; nlinarith only [hsq]
  have hupper : 2 * (s + 2 * E) ≤ 1 / α + 10 := by
    have heq : 8 * (1 / (8 * α)) = 1 / α := by field_simp
    change E ≤ _ at hEhi
    linarith only [hshi, hEhi, heq]
  have hmul := mul_le_mul_of_nonneg_left hupper hd0
  rw [hidentity] at hmul
  have hscaled := mul_le_mul_of_nonneg_right hmul hα.le
  have hcancel : (1 / α + 10) * α = 1 + 10 * α := by field_simp [hα.ne']
  rw [mul_assoc, hcancel, one_mul] at hscaled
  have hdα : d ≤ α := by
    change cStar α ≤ mStar E at hhi
    dsimp only [d]
    linarith only [hlo, hhi]
  have hquad := mul_le_mul_of_nonneg_left hdα (show 0 ≤ 10 * α by positivity)
  refine ⟨sub_nonneg.mpr hlo, ?_⟩
  change cStar α ≤ mStar E at hhi
  dsimp only [d] at hquad hscaled
  nlinarith only [hhi, hscaled, hquad]

/-- Proposition 1(2), (c^*(α) = 1/2 - α + O(α^2)) as (αdownarrow 0). -/
theorem proposition1_part2_small_alpha :
    (fun α : ℝ => cStar α - (1 / 2 - α)) =O[𝓝[>] (0 : ℝ)] (fun α : ℝ => α ^ 2) := by
  apply IsBigO.of_bound 10
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
  obtain ⟨hlo, hhi⟩ := cStar_tdma_quadratic_error hα.1 hα.2
  simpa only [Real.norm_of_nonneg hlo, Real.norm_of_nonneg (sq_nonneg α)] using hhi

open Lean in
run_cmd do
  for decl in [``cStar_tdma_quadratic_error, ``proposition1_part2_small_alpha] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
