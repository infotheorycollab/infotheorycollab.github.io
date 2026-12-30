import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.EntropyPolynomial

/-! Uniform perturbation of the truncated normalized entropy density. -/

open Finset

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem entropy_term_diff {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (i : ℕ) :
    |x * ((1-x)^(i+1) / ((i:ℝ)+1)) - y * ((1-y)^(i+1) / ((i:ℝ)+1))| ≤ 2*|x-y| := by
  have ha := sub_nonneg.mpr hx'
  have hb := sub_nonneg.mpr hy'
  have hm : max |1-x| |1-y| ≤ 1 := by
    rw [abs_of_nonneg ha,abs_of_nonneg hb]
    exact max_le (sub_le_self _ hx) (sub_le_self _ hy)
  have h := (abs_pow_sub_pow_le (1-x) (1-y) (i+1)).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hm))
  rw [sub_sub_sub_cancel_left,abs_sub_comm y x,Nat.cast_succ] at h
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (i:ℝ)+1),
    div_le_iff₀ (by positivity)]
  have h₁ := mul_le_of_le_one_right (abs_nonneg (x-y))
    (pow_le_one₀ (n := i+1) ha (sub_le_self _ hx))
  have h₂ := mul_le_of_le_one_left (abs_nonneg ((1-x)^(i+1)-(1-y)^(i+1))) hy'
  rw [show x*(1-x)^(i+1) - y*(1-y)^(i+1) =
    (x-y)*(1-x)^(i+1) + y*((1-x)^(i+1)-(1-y)^(i+1)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg ha _),abs_of_nonneg hy]
  nlinarith only [h,h₁,h₂,show 0 ≤ |x-y| *(i:ℝ) by positivity]

theorem entropyPoly_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (N : ℕ) :
    |entropyPoly N x - entropyPoly N y| ≤ 2*N*|x-y| := by
  rw [entropyPoly,entropyPoly,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun i _ => entropy_term_diff hx hx' hy hy' i).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

open Lean in
run_cmd do
  let decl := ``entropyPoly_lipschitz
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
