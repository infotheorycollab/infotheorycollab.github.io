import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Budget

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {t : ℕ} {r θ η : ℝ}

lemma drift_scalar {p m d b c : ℝ} (h : p = m+d) (hm : |m| ≤ 1) (hd : |d| ≤ 2*η)
    (he : 0 ≤ η) (he' : η ≤ 1/3) (hc : 0 ≤ c) (hb : c ≤ b) (hs : b+c ≤ 1/2) :
    (c*m - b*(m-d))/2 * p ≤ η/2 := by
  have h1 : m*d ≤ 2*η := (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans hd)
  have h2 : d^2 ≤ 2*η := by
    rw [← sq_abs, pow_two]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hd
  rw [h]
  linarith [mul_le_mul_of_nonneg_left h1 hc,mul_le_mul_of_nonneg_left h2 (hc.trans hb),
    mul_le_mul_of_nonneg_right hb (sq_nonneg m),mul_le_mul_of_nonneg_right hs he]

lemma MixParams.drift (M : MixParams q t r θ) (hr : r ≤ 1/4)
    (he : 0 ≤ η) (he' : η ≤ 1/3) (P Q : Law (Word n)) (J : Finset (Fin n))
    (hs : Small t η P Q J) (j : Fin n) :
    M.slope (midpoint P Q) Q j * level P j ≤ η/2 + if j ∈ J then 1/2 else 0 := by
  split
  · have h1 : |M.slope (midpoint P Q) Q j * level P j| ≤ 1/4 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_level P j)).trans
        (M.slope_abs hr _ _ j)
    linarith [abs_le.mp h1]
  · rename_i hj
    let m := level (midpoint P Q) j
    let d := (level P j - level Q j)/2
    have hm : m = (level P j + level Q j)/2 := rfl
    have hp : level P j = m+d := by unfold d; linarith
    have hq : level Q j = m-d := by unfold d; linarith
    rw [slope,hq,add_zero]
    exact drift_scalar hp (abs_level _ _) (hs.one M.tpos hj) he he' M.cn M.cb
      (by linarith [M.total,M.aeq])

lemma MixParams.budget_mean (M : MixParams q t r θ) (hr : r ≤ 1/4)
    (he : 0 ≤ η) (he' : η ≤ 1/3) (P Q : Law (Word n)) (J : Finset (Fin n))
    (hj : (J.card : ℝ) < η*n) (hs : Small t η P Q J) :
    P.avg (fun x => Q.avg (M.costAt (midpoint P Q) x)) ≤ (r+η)*n := by
  simp_rw [M.avg_cost]
  rw [P.add,P.const]
  unfold projection
  rw [P.sum]
  have ht := sum_le_sum (s := univ) (fun j _ => M.drift hr he he' P Q J hs j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at ht
  simp only [Law.scale]
  change (n:ℝ)*r + (∑ j, M.slope (midpoint P Q) Q j * level P j) ≤ _
  linarith

open Lean in
run_cmd do
  for nm in #[``drift_scalar, ``MixParams.drift, ``MixParams.budget_mean] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
