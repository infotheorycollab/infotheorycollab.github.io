import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveCode

/-! Conversion of the finite expectation reserve from weight to blocklength. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def equalPositiveGap (a : ℝ) (n : ℕ) := 1 + (n:ℝ)^a/√(log n)

theorem equalPositive_cost_bound {a A C : ℝ} (ha : 0 ≤ a) (hA : 0 < A) (hC : 0 < C) :
    ∃ L > 0, ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, A/2*√n ≤ (w:ℝ) → (w:ℝ) ≤ A*√n →
      equalPositiveCost a C w * √n ≤ L*equalPositiveGap a n ∧
      1/(w:ℝ)^10 ≤ 4/(n:ℝ)^4 := by
  let H := C*A^(2*a)
  have hh : 0 < H := by unfold H; positivity
  let L := (1+2*H)*(2/A)
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (equalZero_backoff (H := 0) (show 0 < A/2 by positivity))
  have ht : Tendsto (fun n : ℕ => A/2*√n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine ⟨L,hl,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop (max (N:ℝ) (max 2 (2/A)) : ℝ)),
    eventually_gt_atTop 1] with n hn hn' w hw hw'
  obtain ⟨hN',hh'⟩ := max_le_iff.mp (hn.trans hw)
  obtain ⟨hw2,hwa⟩ := max_le_iff.mp hh'
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn'
  have hn0 := zero_lt_one.trans hn1
  have hw1 : (1:ℝ) < w := by linarith only [hw2]
  have hw0 := zero_lt_one.trans hw1
  refine ⟨?_,?_⟩
  · have hs : √n ≤ 2/A*(w:ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hA]
      linarith
    have hlog : √(log n) ≤ 2*√(log w) := by
      have hh := log_le_log (sqrt_pos.mpr hn0) (hs.trans
        (mul_le_mul_of_nonneg_right hwa hw0.le))
      rw [log_sqrt hn0.le,log_mul hw0.ne' hw0.ne'] at hh
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow,sq_sqrt (log_pos hw1).le]
      exact ⟨by positivity,by linarith⟩
    have hpow : (w:ℝ)^(2*a) ≤ A^(2*a)*(n:ℝ)^a := by
      have hh := Real.rpow_le_rpow hw0.le hw' (show 0 ≤ 2*a by positivity)
      rwa [Real.mul_rpow hA.le (sqrt_nonneg _),sqrt_eq_rpow,← Real.rpow_mul hn0.le,
        show (1:ℝ)/2*(2*a) = a by ring] at hh
    have hdiv : C*(w:ℝ)^(2*a)/√(log w) ≤ 2*H*((n:ℝ)^a/√(log n)) := by
      have h1 := log_pos hw1
      have h2 := log_pos hn1
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hlog
        (sqrt_nonneg _) (by positivity)
      unfold H
      linarith only [h]
    let u := (n:ℝ)^a/√(log n)
    have hu : 0 ≤ u := by unfold u; positivity
    have hcost : equalPositiveCost a C w * w ≤ (1+2*H)*(1+u) := by
      unfold equalPositiveCost
      rw [Real.rpow_sub_one hw0.ne',show
        (1/(w:ℝ)^2+C*((w:ℝ)^(2*a)/w)/√(log w))*w =
          1/(w:ℝ)+C*(w:ℝ)^(2*a)/√(log w) by field_simp]
      change _ ≤ 2*H*u at hdiv
      have hi := one_div_le_one_div_of_le zero_lt_one hw1.le
      rw [div_one] at hi
      linarith only [hdiv,hu,hh,hi]
    have hp : 0 ≤ equalPositiveCost a C w := by unfold equalPositiveCost; positivity
    refine (mul_le_mul_of_nonneg_left hs hp).trans ?_
    unfold L equalPositiveGap
    unfold u at hcost
    linarith only [mul_le_mul_of_nonneg_right hcost (by positivity : 0 ≤ 2/A)]
  · apply le_trans _ (hN w (by exact_mod_cast hN') n (by omega) (by simpa using hw))
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end
open Lean in
run_cmd do
  for decl in [``equalPositiveGap,
      ``equalPositive_cost_bound] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
