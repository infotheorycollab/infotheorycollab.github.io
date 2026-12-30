import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorInverse

/-! Inversion at the exact missed-detection floor. A fixed strictly positive lower bound on the Gaussian density yields the cubic scale. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_md_cubic {W A χ C : ℝ} (hv : 0 < W) (ha : 0 < A) (hp : 0 < χ)
    (hc : 0 < C) (b t : ℝ) :
    ∃ K > 0, ∀ {x n : ℝ}, 1 ≤ x → 1 ≤ log n → x ≤ n → x ≤ A*√n →
      stdNormalCDF (b/√W) * stdNormalCDF t ≤
        floorSelf b W x * stdNormalCDF (t-x*√χ/√n)+C/√x →
      x*√x ≤ K*√n*log n := by
  let a := stdNormalCDF (b/√W)
  let p := gaussianPdf1D 1 (|t|+A*√χ)
  let J := 1/(2*√W)
  let K := (J+C)/(a*p*√χ)
  have ha0 : 0 < a := (multiTesting_range _).1
  have hpos : 0 < p := gaussianPdf1D_pos (by norm_num) _
  have hj : 0 < J := by unfold J; positivity
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  intro x n hx hn hxn hA h
  have hx0 := zero_lt_one.trans_le hx
  have hn0 := hx0.trans_le hxn
  let s := x*√χ/√n
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ A*√χ := by
    rw [show s = x*√χ/√n from rfl,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hA (sqrt_nonneg χ)]
  have h₁ : p*(t-(t-s)) ≤ stdNormalCDF t-stdNormalCDF (t-s) :=
    (normalCDF_increment_bounds (sub_le_self _ hs)
      (show -(|t|+A*√χ) ≤ t-s by linarith [neg_le_abs t])
      (by linarith [le_abs_self t,show 0 ≤ A*√χ by positivity])).1
  have h₂ : floorSelf b W x ≤ a+J*log n/√x := by
    have hl := log_le_log hx0 hxn
    have hn1 := zero_le_one.trans hn
    unfold floorSelf a
    apply floor_cdf_upper (by positivity)
    refine le_trans (div_le_div_of_nonneg_right (add_le_add le_rfl
      (div_le_div_of_nonneg_right hl (show 0 ≤ 2*√x by positivity))) (sqrt_nonneg _)) ?_
    unfold J
    field_simp
    <;> linarith
  have h₃ : a*p*s ≤ (J+C)*log n/√x := by
    change a*stdNormalCDF t ≤ floorSelf b W x * stdNormalCDF (t-s)+C/√x at h
    have hq := multiTesting_range (t-s)
    have h₄ := mul_le_mul_of_nonneg_right h₂ hq.1.le
    have h₅ := mul_le_mul_of_nonneg_left hq.2.le (show 0 ≤ J*log n/√x by positivity)
    rw [add_mul,add_div]
    have h₆ : C/√x ≤ C*log n/√x := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hc.le hn) (sqrt_nonneg x)
    linarith only [h,h₄,h₅,mul_le_mul_of_nonneg_left h₁ ha0.le,h₆]
  unfold s at h₃
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at h₃
  unfold K
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h₃]

theorem floor_md_scale {x n K : ℝ} (hx : 0 ≤ x) (hn : 0 < n) (hl : 0 < log n)
    (hk : 0 < K) (h : x*√x ≤ K*√n*log n) :
    x ≤ K^(2/3:ℝ)*n^(1/3:ℝ)*(log n)^(2/3:ℝ) := by
  have h' := Real.rpow_le_rpow (show 0 ≤ x*√x by positivity) h (by norm_num : (0:ℝ) ≤ 2/3)
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_one_add' hx (by norm_num : (1:ℝ)+1/2 ≠ 0),
    ← Real.rpow_mul hx,Real.mul_rpow (by positivity) hl.le,Real.mul_rpow hk.le (by positivity),
    ← Real.rpow_mul hn.le] at h'
  norm_num at h'
  exact h'

end
open Lean in
run_cmd do
  for decl in [``floor_md_cubic,
      ``floor_md_scale] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
