import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Lean.Util.CollectAxioms

/-! Scalar construction and comparison for the symmetric ALOHA barrier. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

/-- A monic quadratic with negative constant has a unique positive
root. Its sign on the nonnegative axis is exactly the sign of distance
from that root. -/
theorem symmetric_quadratic_positive_root (B D : ℝ) (hD : 0 < D) :
    ∃ y : ℝ, 0 < y ∧ y^2+B*y-D=0 ∧
      ∀ x : ℝ, 0 ≤ x →
        (x^2+B*x-D < 0 ↔ x < y) ∧ (0 < x^2+B*x-D ↔ y < x) := by
  have hd : 0 ≤ B^2+4*D := by positivity
  let s := Real.sqrt (B^2+4*D)
  have hs : s^2 = B^2+4*D := Real.sq_sqrt hd
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hBs : B < s := by
    by_contra! h
    have hsq := pow_le_pow_left₀ hs0 h 2
    nlinarith only [hsq, hs, hD]
  let y := (s-B)/2
  have hy : 0 < y := by dsimp [y]; linarith only [hBs]
  have hyq : y^2+B*y-D=0 := by dsimp [y]; nlinarith only [hs]
  have hyB : 0 < y+B := by
    by_contra! h
    have hm := mul_nonpos_of_nonneg_of_nonpos hy.le h
    nlinarith only [hyq, hm, hD]
  refine ⟨y,hy,hyq,?_⟩
  intro x hx
  have hfact : x^2+B*x-D = (x-y)*(x+(y+B)) := by
    linear_combination hyq
  rw [hfact]
  have hp : 0 < x+(y+B) := add_pos_of_nonneg_of_pos hx hyB
  constructor
  · simpa only [zero_mul, sub_neg] using (mul_lt_mul_iff_left₀ hp :
      (x-y)*(x+(y+B)) < 0*(x+(y+B)) ↔ x-y < 0)
  · simpa only [zero_mul, sub_pos] using (mul_lt_mul_iff_left₀ hp :
      0*(x+(y+B)) < (x-y)*(x+(y+B)) ↔ 0 < x-y)

/-- The endpoint matching equation yields the unique positive barrier
parameter, with (y>1) under the reciprocal endpoint inequality. -/
theorem symmetric_barrier_endpoint_root (p K₀ K₁ : ℝ) (h₀ : 0 < K₀) (h₁ : 0 < K₁)
    (hend : 2*p-1 < K₀⁻¹-K₁⁻¹) :
    ∃ y : ℝ, 1 < y ∧ K₀*y^2+(2*p-1)*K₀*K₁*y-K₁=0 ∧
      ∀ z : ℝ, 0 < z → K₀*z^2+(2*p-1)*K₀*K₁*z-K₁=0 → z=y := by
  obtain ⟨y,hy,heq,hsign⟩ := symmetric_quadratic_positive_root ((2*p-1)*K₁) (K₁/K₀) (div_pos h₁ h₀)
  have h := (show (2*p-1)*K₁ < (K₀⁻¹-K₁⁻¹)*K₁ from
    mul_lt_mul_of_pos_right hend h₁)
  simp only [sub_mul, inv_mul_cancel₀ h₁.ne'] at h
  have h : (1 : ℝ)^2 + ((2*p-1)*K₁)*1-K₁/K₀ < 0 := by
    rw [div_eq_mul_inv]
    nlinarith only [h]
  have hy1 := ((hsign 1 (by norm_num)).1).1 h
  refine ⟨y,hy1,?_,?_⟩
  · have h := congrArg (K₀ * ·) heq
    field_simp [h₀.ne'] at h
    nlinarith only [h]
  · intro z hz hzq
    have hnorm : z^2+(2*p-1)*K₁*z-K₁/K₀=0 := by
      field_simp [h₀.ne']
      nlinarith only [hzq]
    obtain ⟨hl,hr⟩ := hsign z hz.le
    rw [hnorm] at hl hr
    exact le_antisymm (le_of_not_gt (fun h => lt_irrefl _ (hr.2 h))) (le_of_not_gt (fun h => lt_irrefl _ (hl.2 h)))

open Lean Elab Command in
run_cmd do
  for n in [``symmetric_quadratic_positive_root, ``symmetric_barrier_endpoint_root] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
