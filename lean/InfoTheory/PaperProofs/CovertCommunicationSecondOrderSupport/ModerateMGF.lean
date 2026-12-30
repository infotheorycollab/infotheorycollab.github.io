import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateScore

/-! Cubic remainder in the physical score moment generating function. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_mgf (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    {A : ℝ} (ha : 0 < A) :
    let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, finiteMean (iidDist (dmcRow W false) n)
      (fun z => exp (∑ i, A/√n*moderateScore W (z i))) ≤ exp (A^2*χ/2+C/√n) := by
  intro χ
  let u := moderateScore W
  let P := dmcRow W false
  let b := 1+∑ z, |u z|
  have hb : 0 < b := by unfold b; positivity
  have hbound (z) : |u z| ≤ b := (single_le_sum (fun y _ => abs_nonneg (u y))
    (mem_univ z)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨hm,hv,_⟩ := moderate_moments W hw
  refine ⟨(A*b)^3,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (A*b)),eventually_gt_atTop 0] with n he hn
  let t := A/√(n:ℝ)
  have htp : 0 ≤ t := by unfold t; positivity
  have htb : t*b ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    exact he
  let F := fun z => P.pmf z * exp (t*u z)
  have h := klBook_rowMGF P u hm hbound htp htb
  rw [hv] at h
  have hp : 0 ≤ ∑ z, F z := sum_nonneg fun z _ => mul_nonneg (P.nonneg z) (exp_pos _).le
  have hh := pow_le_pow_left₀ hp h n
  rw [← Real.exp_nat_mul] at hh
  have he' : (n:ℝ)*(t^2/2*χ+(t*b)^3) = A^2*χ/2+(A*b)^3/√n := by
    unfold t
    field_simp
    ring_nf
    rw [show √(n:ℝ)^3 = n*√n by rw [pow_succ,sq_sqrt (Nat.cast_nonneg _)],sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [he'] at hh
  refine le_trans (le_of_eq ?_) hh
  unfold finiteMean
  simp_rw [exp_sum]
  change (∑ z : Fin n → Z, (∏ i, P.pmf (z i)) * ∏ i, exp (t*u (z i))) = _
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin n => F)]
  simp

theorem moderate_decay (hn : 0 < n) :
    exp (-((n:ℝ)^(1/4:ℝ))/4) ≤ 64/√n := by
  let q := (n:ℝ)^(1/4:ℝ)
  have hp : 0 < q := by unfold q; positivity
  have he : q^2 = √n := by
    unfold q
    rw [sqrt_eq_rpow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ q/8)
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (q/8))) 2
  rw [sq (exp _),← exp_add,show q/8+q/8 = q/4 by ring] at h
  rw [neg_div,exp_neg,← he,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  change 1*q^2 ≤ 64*exp (q/4)
  linarith only [h]

end
open Lean in
run_cmd do
  for decl in [``moderate_mgf,
      ``moderate_decay] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
