import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookPoint

/-! Theorem 3. Finite expectation of the empirical KL integrand at one
output. The deleted diagonal leaves only independent pairs. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

variable {A : Type*} [Fintype A] {L : ℕ}

theorem klBook_mean (P : ProbDist A) (x : A → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hL : 0 < L) {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (ht' : t ≤ 1) :
    let f := finiteMean P x
    let R := fun X : Fin L → A => (∑ i, x (X i))/L
    finiteMean (iidDist P L) (fun X => R X * log (R X)) ≤
      f * log f + η + finiteMean P (fun a => x a *
        exp (t*(log (x a)-log L-log η))/t) := by
  intro f R
  let q := iidDist P L
  let g := fun a => x a * exp (t*(log (x a)-log L-log η))/t
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hf : 0 ≤ f := sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (hx a)
  have each (i : Fin L) : (∑ X, q.pmf X * (x (X i) * log (R X))) ≤
      f * log f + η + finiteMean P g := by
    let y := fun X : Fin L → A => (∑ j ∈ univ.erase i, x (X j))/L
    have hpair : (∑ X, q.pmf X * (x (X i) * y X)) ≤ f*f := by
      simp only [y,← mul_div_assoc,mul_sum,← sum_div]
      rw [sum_comm]
      apply (div_le_iff₀ hl).mpr
      calc
        _ = ∑ _ ∈ univ.erase i, f*f := by
          refine sum_congr rfl fun j hj => ?_
          exact iidDist_sum_two_coords P x x (Ne.symm (mem_erase.mp hj).1)
        _ ≤ ∑ _ : Fin L, f*f :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => mul_nonneg hf hf
        _ = _ := by simp [mul_comm]
    have hpt (X : Fin L → A) : x (X i)*log (R X) ≤ x (X i)*log (f+η) +
        (x (X i)*y X - x (X i)*f)/(f+η) + g (X i) := by
      have hy : 0 ≤ y X := div_nonneg (sum_nonneg fun j _ => hx _) hl.le
      have hh := klBook_point (hx (X i)) hy hf hη hl ht ht'
      rw [mul_sub] at hh
      have he : R X = y X + x (X i)/L := by
        unfold R y
        rw [← add_div,sum_erase_add _ _ (mem_univ i)]
      rw [he]
      exact hh
    have hm : (∑ X, q.pmf X * x (X i)) = f := iidDist_sum_coord P x i
    have hg : (∑ X, q.pmf X * g (X i)) = finiteMean P g := iidDist_sum_coord P g i
    have hs := sum_le_sum (s := univ) fun X _ =>
      mul_le_mul_of_nonneg_left (hpt X) (q.nonneg X)
    simp only [mul_add,← mul_div_assoc,mul_sub,← mul_assoc,sum_add_distrib,← sum_div,
      sum_sub_distrib,← sum_mul,hm,hg] at hs
    have hsub : (∑ X, q.pmf X*x (X i)*y X) ≤ f*f := by simpa only [mul_assoc] using hpair
    apply le_trans (b := f*log (f+η) + ((∑ X, q.pmf X*x (X i)*y X)-f*f)/(f+η)
      + finiteMean P g)
    · simpa only [← mul_assoc] using hs
    exact add_le_add (le_trans (add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsub) (by positivity)))
      (klBook_regularize hf hη)) le_rfl
  have hu := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  apply le_trans _ ((div_le_iff₀ hl).mpr ((hu.trans_eq (mul_comm _ _))))
  apply le_of_eq
  unfold finiteMean
  rw [sum_div]
  refine sum_congr rfl fun X _ => ?_
  simp only [R,← mul_sum,← sum_mul]
  ring

end
open Lean in
run_cmd do
  for decl in [``klBook_mean] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
