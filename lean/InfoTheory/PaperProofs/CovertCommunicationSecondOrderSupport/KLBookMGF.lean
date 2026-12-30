import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookExpectation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessDeleted

/-! Finite log-moment bound on the physical binary product rows with
quadratic coefficient equal to half the information variance. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem klBook_rowMGF (P : ProbDist Z) (g : Z → ℝ) (h0 : ∑ z, P.pmf z * g z = 0)
    {b t : ℝ} (hg : ∀ z, |g z| ≤ b) (ht : 0 ≤ t) (hbt : t*b ≤ 1) :
    (∑ z, P.pmf z * exp (t*g z)) ≤
      exp (t^2/2*(∑ z, P.pmf z*(g z)^2) + (t*b)^3) := by
  have hp (z : Z) : exp (t*g z) ≤ 1 + t*g z + t^2/2*(g z)^2 + (t*b)^3 := by
    have he : |t*g z| ≤ t*b := by
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (hg _) ht
    have h := (le_abs_self _).trans (Real.exp_bound (he.trans hbt) (n := 3) (by decide))
    norm_num [sum_range_succ,Nat.factorial] at h
    rw [← abs_mul] at h
    linarith only [h,pow_le_pow_left₀ (abs_nonneg _) he 3,pow_nonneg (abs_nonneg (t*g z)) 3]
  apply le_trans (sum_le_sum (s := univ) (fun z _ => mul_le_mul_of_nonneg_left (hp z) (P.nonneg z)))
  apply le_trans _ (Real.add_one_le_exp _)
  simp only [mul_add,mul_one,sum_add_distrib,← sum_mul,P.sum_one,one_mul,
    mul_left_comm (P.pmf _) t,mul_left_comm (P.pmf _) (t^2/2),← mul_sum,h0,mul_zero]
  exact le_of_eq (by ring)

theorem klBook_wordMGF (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z) :
    let D := klNats (dmcRow W true) (dmcRow W false)
    let V := binaryVariance W
    ∃ b > 0, ∀ {n w : ℕ} (X : ShellWord n w) (t H : ℝ), 0 ≤ t → t*b ≤ 1 →
      let N := iidDist (dmcRow W false) n
      let P := trueWordLaw (keylessRows W X)
      (∑ z, P.pmf z * exp (t*(log (P.pmf z / N.pmf z)-H))) ≤
        exp (w*(t^2/2*V + (t*b)^3) + t*(w*D-H)) := by
  intro D V
  let Q := dmcRow W false
  obtain ⟨B,hB⟩ := trueRow_bound Q (dmcRow W)
  let b := 1+|B|
  refine ⟨b,by unfold b; positivity,?_⟩
  intro n w X t H ht htb N P
  let R := keylessRows W X
  let g := fun (i : Fin n) (z : Z) => trueRowLog Q (R i) z - trueRowMean Q (R i)
  let F := fun i z => (R i).pmf z * exp (t*g i z)
  let U := t^2/2*V + (t*b)^3
  let u := fun i : Fin n => if i ∈ X.val then U else 0
  have hu : (∑ i, u i) = w*U := by
    unfold u
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      (mem_powersetCard.mp X.property).2]
  have hi (i : Fin n) : (∑ z, F i z) ≤ exp (u i) := by
    by_cases h : i ∈ X.val
    · have hz : (∑ z, (R i).pmf z * g i z) = 0 := by
        simp only [g,mul_sub,sum_sub_distrib,← sum_mul,ProbDist.sum_one,one_mul,trueRowMean,sub_self]
      have hg (z) : |g i z| ≤ b := (hB (decide (i ∈ X.val)) z).trans
        ((le_abs_self B).trans (le_add_of_nonneg_left zero_le_one))
      apply le_trans (klBook_rowMGF _ _ hz hg ht htb)
      have he : R i = dmcRow W true := by simp [R,keylessRows,h]
      simp only [g,u,h,ite_true,he]
      exact le_rfl
    have he : R i = Q := by simp [R,keylessRows,h,Q]
    have hz (z) : trueRowLog Q Q z = 0 := by
      rw [trueRowLog,div_self (show Q.pmf z ≠ 0 from (hw _).ne'),log_one]
    simp [F,g,u,h,he,hz,trueRowMean,Q.sum_one]
  have hprod : (∑ z : Fin n → Z, ∏ i, F i (z i)) ≤ exp (w*U) := by
    rw [← Fintype.prod_sum F,← hu,Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => sum_nonneg fun z _ =>
      mul_nonneg ((R i).nonneg z) (exp_pos _).le) (fun i _ => hi i)
  have he (z : Fin n → Z) : P.pmf z * exp (t*(log (P.pmf z / N.pmf z)-H)) =
      (∏ i, F i (z i)) * exp (t*(w*D-H)) := by
    have hprod' : (∏ i, F i (z i)) = P.pmf z * exp (t*∑ i, g i (z i)) := by
      simp only [F,prod_mul_distrib,mul_sum,Real.exp_sum]
      rfl
    rw [hprod']
    by_cases h : P.pmf z = 0
    · simp [h]
    have hm : (∑ i, trueRowMean Q (R i)) = w*D := keylessRows_mean W X hw
    have hx : log (P.pmf z / N.pmf z) = ∑ i, trueRowLog Q (R i) (z i) :=
      trueWord_log Q R hw z h
    rw [hx,mul_assoc,← exp_add]
    simp only [g,sum_sub_distrib,hm]
    ring_nf
  simp_rw [he]
  rw [← sum_mul,exp_add]
  exact mul_le_mul_of_nonneg_right hprod (exp_pos _).le

end
open Lean in
run_cmd do
  for decl in [``klBook_rowMGF,
      ``klBook_wordMGF] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
