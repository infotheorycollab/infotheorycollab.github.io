import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorJointWord

/-! The sharp Gaussian self-likelihood mass before linearization. Only the positive weight shortfall is charged. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def floorRate (D b x : ℝ) := D*x+b*√x+log x/2

def floorSelf (b W x : ℝ) := stdNormalCDF ((b+log x/(2*√x))/√W)

theorem floor_self {D W : ℝ} (hd : 0 < D) (hv : 0 < W) (b : ℝ) :
    ∃ C > 0, ∀ {x w : ℝ}, 1 ≤ x → x/2 ≤ w → 0 ≤ floorRate D b x →
      stdNormalCDF ((floorRate D b x-D*w)/(√w*√W)) ≤
        floorSelf b W x + C*max (x-w) 0/√x := by
  let B := |b|+1
  have hB : 0 < B := by unfold B; positivity
  let C := 2*(D+B)/√W
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro x w hx hw hm
  have hx' := zero_lt_one.trans_le hx
  have hw' := (half_pos hx').trans_le hw
  have hr : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have hr' : √x/2 ≤ √w := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,sq_sqrt hx'.le]
    linarith
  have hp := sqrt_pos.mpr hx'
  let m := floorRate D b x
  let a := b+log x/(2*√x)
  have he : m-D*x = a*√x := by unfold m floorRate a; field_simp; ring
  have he' : a/√W = (m-D*x)/(√x*√W) := by rw [he]; field_simp
  have ht : 0 ≤ max (x-w) 0 := le_max_right _ _
  change stdNormalCDF ((m-D*w)/(√w*√W)) ≤ stdNormalCDF (a/√W) + _
  apply floor_cdf_upper (by positivity)
  rcases le_total x w with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [he',div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) hm
    have h2 : x*√w ≤ w*√x := by
      have hh := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (show 0 ≤ √x*√w by positivity)
      nlinarith only [hh,congrArg (fun z => z*√w) (sq_sqrt hx'.le),
        congrArg (fun z => z*√x) (sq_sqrt hw'.le)]
    change (m-D*w)*(√x*√W) ≤ (m-D*x)*(√w*√W)
    change m*√x ≤ m*√w at h1
    linarith only [mul_le_mul_of_nonneg_right h1 (sqrt_nonneg W),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ D*√W by positivity)]
  have ha : a ≤ B := by
    have hlog : log x ≤ 2*√x := by
      have h := Real.log_le_sub_one_of_pos hp
      rw [log_sqrt hx'.le] at h
      linarith
    exact add_le_add (le_abs_self _) ((div_le_one (by positivity)).mpr hlog)
  have hsq : √x-√w ≤ x-w := by
    have h₁ := sub_nonneg.mpr (sqrt_le_sqrt h)
    nlinarith only [sq_sqrt hx'.le,sq_sqrt hw'.le,
      mul_le_mul_of_nonneg_right hr h₁,mul_nonneg h₁ (sqrt_nonneg w)]
  have hgap : m-D*w-a*√w ≤ (D+B)*(x-w) := by
    linarith only [he,mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (sqrt_le_sqrt h)),
      mul_le_mul_of_nonneg_left hsq hB.le]
  rw [max_eq_left (sub_nonneg.mpr h),← sub_le_iff_le_add']
  change (m-D*w)/(√w*√W)-a/√W ≤ C*(x-w)/√x
  rw [show a/√W = a*√w/(√w*√W) by field_simp,← sub_div,div_le_div_iff₀ (by positivity) hp]
  have hC : C*√W = 2*(D+B) := div_mul_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hgap hp.le,
    mul_le_mul_of_nonneg_right hr' (mul_nonneg (mul_pos hc (sqrt_pos.mpr hv)).le (sub_nonneg.mpr h)),
    congrArg (fun t => t*(x-w)*√x) hC]

end
open Lean in
run_cmd do
  for decl in [``floorRate,
      ``floorSelf,
      ``floor_self] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
