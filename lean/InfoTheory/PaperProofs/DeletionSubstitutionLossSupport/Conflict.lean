import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Insertion

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory
variable {n k : ℕ} {q R : ℝ} (hq : q ∈ Interior)

theorem count_deviation (n : ℕ) (hR : 0 < R) (hv : (n:ℝ)*q*(1-q) ≤ R^2) :
    ∑ u, (masks hq n).pmf u * |(count u:ℝ)-n*q| ≤ R := by
  let P := masks hq n
  have hi (u : Word n) : 2*R * |(count u:ℝ)-n*q| ≤ ((count u:ℝ)-n*q)^2 + R^2 := by
    nlinarith [sq_nonneg (|(count u:ℝ)-n*q|-R),sq_abs ((count u:ℝ)-n*q)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun u _ => mul_le_mul_of_nonneg_left
    (hi u) (P.nonneg u)
  simp only [mul_left_comm (P.pmf _) (2*R),mul_add,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,P.sum_one,one_mul] at h
  unfold P at h
  rw [Bridge.count_variance] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*R)
  linarith

noncomputable def conflict (x : Word n) (i : Fin n) (k : ℕ) :=
  ∑ u, (masks hq n).pmf u * gap (x i) (digit (survivors x u) k)

noncomputable def sitePart (x : Word n) (D : ℕ) (i : Fin n) :=
  ∑ u, (masks hq n).pmf u * marked x u i D

noncomputable def rankPart (x : Word n) (D k : ℕ) :=
  ∑ u, (masks hq n).pmf u * localError (survivors x u) D k

theorem rank_error (i : Fin n) (hR : 0 < R) (hv : (n:ℝ)*q*(1-q) ≤ R^2)
    (hi : |(k:ℝ)-i.val*q| ≤ 1) :
    ∑ u, (masks hq i.val).pmf u * (q * (1 + |(k:ℝ)-count u|)) ≤ q*(2+R) := by
  have hv' : (i.val:ℝ)*q*(1-q) ≤ R^2 :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hq.1.le)
      (sub_nonneg.mpr hq.2.le)) hv
  have h (u : Word i.val) : 1 + |(k:ℝ)-count u| ≤ 2 + |(count u:ℝ)-i.val*q| := by
    have he := abs_sub_le (k:ℝ) (i.val*q) (count u)
    rw [abs_sub_comm (i.val*q)] at he
    linarith
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h u) hq.1.le) ((masks hq i.val).nonneg _))
  simp only [mul_left_comm ((masks hq i.val).pmf _) q,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hq.1.le
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul]
  exact add_le_add le_rfl (count_deviation hq _ hR hv')

theorem conflict_bound (x : Word n) (D : ℕ) (i : Fin n)
    (hR : 0 < R) (hv : (n:ℝ)*q*(1-q) ≤ R^2) (hi : |(k:ℝ)-i.val*q| ≤ 1) :
    (D:ℝ)*conflict hq x i k ≤ sitePart hq x D i / q + rankPart hq x D k + (2+R) := by
  have h := (site_difference hq x i D k).trans (rank_error hq i hR hv hi)
  let P := masks hq n
  have he (u : Word n) : q*D * gap (x i) (digit (survivors x u) k) ≤
      difference q x u i D k + marked x u i D + q*localError (survivors x u) D k := by
    unfold difference
    linarith [mul_le_mul_of_nonneg_left (smooth (survivors x u) (x i) D k) hq.1.le]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    mul_le_mul_of_nonneg_left (he u) (P.nonneg u)
  simp only [mul_add,mul_left_comm (P.pmf _) (q*D),mul_left_comm (P.pmf _) q,
    Finset.sum_add_distrib,← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ hq.1
  rw [mul_add,mul_add,mul_div_cancel₀ _ hq.1.ne']
  unfold P at hh
  unfold conflict sitePart rankPart
  linarith

run_cmd do
  for result in #[``count_deviation, ``rank_error, ``conflict_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
